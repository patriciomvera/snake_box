import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s20122 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 864777994168942620) (lf 90119) (lf 90119)) (node (lf 57727649128457) (lf 9395699724) (lf 57727649128457) (lf 57727649128457)) (lf 1614019) (lf 139104664461493)) (node (node (lf 5033271307) (lf 113260301500446) (lf 5033271307) (lf 5033271307)) (node (lf 61026184060967) (lf 96768029491236) (lf 61026184060967) (lf 61026184060967)) (lf 1712209) (lf 1153061709118619838)) (node (node (lf 99516071190661) (lf 9298023804341949300790) (lf 99516071190661) (lf 99516071190661)) (node (lf 6863008549520194945170) (lf 8781505960878864318514) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 2097368) (lf 3490133)) (node (node (lf 532505) (lf 15570985064) (lf 532505) (lf 532505)) (lf 138001260109995) (lf 7449960491) (lf 837769597188259894))) (node (node (node (lf 1597587) (lf 1144009971319816220) (lf 1597587) (lf 1597587)) (node (lf 1044931881915941000) (lf 90169483231246) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15503777927) (lf 17114783927)) (node (node (lf 11610988683) (lf 116559507521576) (lf 11610988683) (lf 11610988683)) (node (lf 131403519221931) (lf 6567806593440074252326) (lf 131403519221931) (lf 131403519221931)) (lf 102762974726248130400632852) (lf 3514795)) (node (node (lf 12282175639) (lf 7822320312737077985344) (lf 12282175639) (lf 12282175639)) (node (lf 99517816152213) (lf 114361960628286) (lf 99517816152213) (lf 99517816152213)) (lf 1925283) (lf 3457393)) (node (node (lf 99517413531813) (lf 639585917635510280) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148527) (lf 139104127639725) (lf 900803493189877784))) (node (node (node (lf 13221798021) (lf 954873077803057180) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 130851414065166) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8560262142083443769480) (lf 16846315707)) (node (node (lf 927837191354310794) (lf 7084369475098456277038) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8781505959783715651750) (lf 8560226090190170095654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1728663) (lf 3162411)) (node (node (lf 118757524684948) (lf 138552693194836) (lf 118757524684948) (lf 118757524684948)) (node (lf 105015642841239) (lf 140753327095916) (lf 105015642841239) (lf 105015642841239)) (lf 15906676933) (lf 3408255)) (node (node (lf 88859811120685952419553314) (lf 8781415865796572561416) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 106115691372703) (lf 1144045712696983726) (lf 7084306412609045069848))) (node (node (node (lf 4899151881) (lf 7084360459103108497438) (lf 4899151881) (lf 4899151881)) (node (lf 130303739125925) (lf 104463537258516) (lf 130303739125925) (lf 130303739125925)) (lf 15906414733) (lf 139105000128748)) (node (node (lf 663601) (lf 6863008549512073887796) (lf 663601) (lf 663601)) (node (lf 97318457409704) (lf 140748897910826) (lf 97318457409704) (lf 97318457409704)) (lf 1728715) (lf 3375425)) (node (node (lf 86441664369572064459407374) (lf 950373880517230612) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 31339638497305) (lf 16577781927) (lf 837761900606865448)) (node (node (lf 22542605918217) (lf 8781505937789120135176) (lf 22542605918217) (lf 22542605918217)) (lf 9371810785588751548574) (lf 13577380159482652917808) (lf 7379562404179991855128)))) (node (node (node (node (lf 1138821) (lf 1134993975837704220) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 1044912086343680012) (lf 128104447402149) (lf 128104447402149)) (lf 11953940565910645915652) (lf 1135041812513980596)) (node (node (lf 10403029131) (lf 139648580960286) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 1044925280483213348) (lf 61026049810471) (lf 61026049810471)) (lf 663625) (lf 2105473)) (node (node (lf 810731505810817156) (lf 116560447045686) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8929061901273685835922) (lf 15570108472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 106994141370981130044981282) (lf 3391835)) (node (node (lf 417827) (lf 16376291444) (lf 417827) (lf 417827)) (lf 1126004372998013082) (lf 15906726091) (lf 12886237248))) (node (node (node (lf 2483134469) (lf 864791188308672540) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 91268994875406) (lf 58827831894059) (lf 58827831894059)) (lf 99135754527527676485877768) (lf 8389615675)) (node (node (lf 3154370575) (lf 100067101294636) (lf 3154370575) (lf 3154370575)) (node (lf 105015240155279) (lf 8560081975002093977638) (lf 105015240155279) (lf 105015240155279)) (lf 972894631594852500) (lf 3490077)) (node (node (lf 12282224791) (lf 9371873836529263165504) (lf 12282224791) (lf 12282224791)) (node (lf 99517749035156) (lf 134153170223166) (lf 99517749035156) (lf 99517749035156)) (lf 7852597349) (lf 3449251)) (node (node (lf 125906229469349) (lf 666607515399782408) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 16980484269) (lf 6198817661073102192664))) (node (node (node (lf 9597689991) (lf 1144027563506122780) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 9445804900524521013262) (lf 59926672416811) (lf 59926672416811)) (lf 1695947) (lf 70926889558125)) (node (node (lf 3288457229) (lf 7600896323561772761134) (lf 3288457229) (lf 3288457229)) (node (lf 1450033) (lf 97867943788586) (lf 1450033) (lf 1450033)) (lf 1777753) (lf 3162419)) (node (node (lf 1269787) (lf 950340894362599432) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 8707908152260916215888) (lf 855784546461073558) (lf 855784546461073558)) (lf 15369543845) (lf 3539327)) (node (node (lf 100616656707719) (lf 855758700152291336) (lf 100616656707719) (lf 100616656707719)) (lf 140200686117023) (lf 7449976937) (lf 94568200896536))) (node (node (node (lf 92919001325703) (lf 100066161770526) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304007577741) (lf 134150351650836) (lf 130304007577741) (lf 130304007577741)) (lf 129755929673868) (lf 115457138711704186634616894)) (node (node (lf 12013707411) (lf 7822284277342989189172) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 107763951239216) (lf 1466419) (lf 1466419)) (lf 1663131) (lf 3342661)) (node (node (lf 87421510402190) (lf 116009617260582) (lf 87421510402190) (lf 87421510402190)) (lf 11511056563710483300376) (lf 7047274569) (lf 810742501865848876)) (node (node (lf 57727649128487) (lf 9445804897225986129928) (lf 57727649128487) (lf 57727649128487)) (lf 1581121) (lf 16846332147) (lf 9298023787849274884120)))) (node (node (node (node (lf 1138823) (lf 954857684640038940) (lf 1138823) (lf 1138823)) (node (lf 97318121808009) (lf 114358605185036) (lf 97318121808009) (lf 97318121808009)) (lf 8412670170696942895236) (lf 1135041811574325428)) (node (node (lf 11476787339) (lf 7379508369780556333096) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 129753378816036) (lf 34637770711055) (lf 34637770711055)) (lf 1712329) (lf 17249067261)) (node (node (lf 954862087049461892) (lf 9298023806540972556346) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325255864371) (lf 17180917816) (lf 64325255864371) (lf 64325255864371)) (lf 1876163) (lf 3195235)) (node (node (lf 1466531) (lf 1071972722542493758) (lf 1466531) (lf 1466531)) (lf 35738356244535) (lf 16040943787) (lf 14228676692))) (node (node (node (lf 10000343173) (lf 12482723868) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 8781415869095107444750) (lf 129204361732267) (lf 129204361732267)) (lf 128107132035269) (lf 8255266875)) (node (node (lf 113810124955787) (lf 109962706092076) (lf 113810124955787) (lf 113810124955787)) (node (lf 96218744414351) (lf 1044926379994841126) (lf 96218744414351) (lf 96218744414351)) (lf 974919) (lf 3227941)) (node (node (lf 1677893641) (lf 113263120072776) (lf 1677893641) (lf 1677893641)) (node (lf 1098977826827436180) (lf 127557308317776) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7315693605) (lf 3391869)) (node (node (lf 6641602578041397330052) (lf 90169080578056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216607263) (lf 8523735087) (lf 7600770210677578252312))) (node (node (node (lf 10134610055) (lf 6641584558137745408030) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 93468420816916) (lf 26941055082509) (lf 26941055082509)) (lf 15906513099) (lf 14020102025498824900700)) (node (node (lf 401423) (lf 9371810776238875213870) (lf 401423) (lf 401423)) (node (lf 3288703017) (lf 1098971775351849002) (lf 3288703017) (lf 3288703017)) (lf 14564368537) (lf 3211577)) (node (node (lf 10671579275) (lf 1098994316682887176) (lf 10671579275) (lf 10671579275)) (node (lf 1107989974220062870) (lf 9003083094431732973676) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7449927719) (lf 98966985670684)) (node (node (lf 6715398561535624495238) (lf 1071931485487300616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 105015911243935) (lf 7449944145) (lf 9297942723055982067736))) (node (node (node (lf 110512261111941) (lf 9371783745845017919518) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707655931444491223180) (lf 747687701855387684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 114912858300559) (lf 141304358985967)) (node (node (lf 1220629) (lf 113261777895476) (lf 1220629) (lf 1220629)) (node (lf 92484965266054652776169490) (lf 134152230699056) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241820701) (lf 3244363)) (node (node (lf 855771350710796430) (lf 14161412144) (lf 855771350710796430) (lf 855771350710796430)) (lf 11585104751532957909018) (lf 128108541542600) (lf 11544059948)) (node (node (lf 31339370061861) (lf 90169349013516) (lf 31339370061861) (lf 31339370061861)) (lf 12953567408) (lf 16846315699) (lf 113259898847256)))) (node (node (node (node (lf 1204363) (lf 837765192095219740) (lf 1204363) (lf 1204363)) (node (lf 792726454291169416) (lf 134149814779916) (lf 792726454291169416) (lf 792726454291169416)) (lf 13893181639) (lf 7986798647)) (node (node (lf 7453250302387237781643) (lf 7379562412976084877352) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 9445615761434799013924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1990867) (lf 141304291885248)) (node (node (lf 3691175943) (lf 116560715481146) (lf 3691175943) (lf 3691175943)) (node (lf 31339638464533) (lf 1044949469739221048) (lf 31339638464533) (lf 31339638464533)) (lf 1892547) (lf 3285391)) (node (node (lf 88255274414894044227608610) (lf 1099008065611399276) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 35738356211743) (lf 1941613) (lf 756688302966538264))) (node (node (node (lf 11074117765) (lf 12885426204) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 1062927584633225230) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 119311039013001) (lf 16980598971)) (node (node (lf 113811198828687) (lf 6862999539014284247086) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458746023) (lf 130853024677926) (lf 131404458746023) (lf 131404458746023)) (lf 2023641) (lf 3162407)) (node (node (lf 84122774184073) (lf 139651399532616) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638441930791) (lf 129757942218856) (lf 34638441930791) (lf 34638441930791)) (lf 16443580645) (lf 3506557)) (node (node (lf 8412526040113556504708) (lf 8560036922513145774088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 140203773485231) (lf 9371657641756916432920))) (node (node (node (lf 13356032135) (lf 6862972508620426952734) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292645) (lf 97866467393556) (lf 97318390292645) (lf 97318390292645)) (lf 15906463885) (lf 141304224719085)) (node (node (lf 401421) (lf 116559910174766) (lf 401421) (lf 401421)) (node (lf 97318524526761) (lf 127554758180906) (lf 97318524526761) (lf 97318524526761)) (lf 1007709) (lf 3506491)) (node (node (lf 837756402512576650) (lf 1098994316951322636) (lf 837756402512576650) (lf 837756402512576650)) (lf 31339772813337) (lf 15638257831) (lf 1597468)) (node (node (lf 8486322024707295297670) (lf 129751499767816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 8657936489) (lf 7379517368183718068248))) (node (node (node (lf 900812293645844612) (lf 105563719991326) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 8707610890496253411364) (lf 1433647) (lf 1433647)) (lf 1071971074416656582) (lf 141304358887615)) (node (node (lf 46732801187861) (lf 102266795671606) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816485367955) (lf 129754318340146) (lf 102816485367955) (lf 102816485367955)) (lf 778271) (lf 3457359)) (node (node (lf 532511) (lf 127557509644344) (lf 532511) (lf 532511)) (lf 105015911276699) (lf 128108407095464) (lf 837765199141748782)) (node (node (lf 57728185999397) (lf 93467883945996) (lf 57728185999397) (lf 57728185999397)) (lf 140750441922736) (lf 68727329169461) (lf 139648178307096))))) (node (node (node (node (node (lf 155655) (lf 927828389891653660) (lf 155655) (lf 155655)) (node (lf 57728185999369) (lf 855760899175546892) (lf 57728185999369) (lf 57728185999369)) (lf 1630403) (lf 139104664330421)) (node (node (lf 2885804043) (lf 9298086841542593069086) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060943) (lf 8560081973902582349860) (lf 61026184060943) (lf 61026184060943)) (lf 5436465225) (lf 1153061709118554302)) (node (node (lf 117108257235077) (lf 9371810780636921724982) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929061901273753084066) (lf 12751192120) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 2097360) (lf 3424599)) (node (node (lf 303139) (lf 15570108511) (lf 303139) (lf 303139)) (lf 855786745484361882) (lf 7181262891) (lf 13087752250))) (node (node (node (lf 7158066364012550996100) (lf 864790088797028380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 7010501416418004992014) (lf 1400875) (lf 1400875)) (lf 8486430125394151096454) (lf 16577781943)) (node (node (lf 11610988677) (lf 138549740404776) (lf 11610988677) (lf 11610988677)) (node (lf 105015240155303) (lf 93469628776486) (lf 105015240155303) (lf 105015240155303)) (lf 134704738771141) (lf 3326217)) (node (node (lf 10671546515) (lf 109964048269376) (lf 10671546515) (lf 10671546515)) (node (lf 134702322573477) (lf 127556100358206) (lf 134702322573477) (lf 134702322573477)) (lf 1990851) (lf 3482023)) (node (node (lf 95119098552453) (lf 78074452492296) (lf 95119098552453) (lf 95119098552453)) (lf 34638576148511) (lf 16980484325) (lf 954846689523630104))) (node (node (node (lf 1105927) (lf 13422362652) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 140747018862606) (lf 1417261) (lf 1417261)) (lf 8560262142083443753096) (lf 16846250171)) (node (node (lf 927837191354310790) (lf 7600878309163263246382) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8781505959783715651726) (lf 8707800042780114944038) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1630359) (lf 3244331)) (node (node (lf 972861642219094152) (lf 139652204838996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802505322675) (lf 140753461313646) (lf 135802505322675) (lf 135802505322675)) (lf 15906676901) (lf 3441023)) (node (node (lf 88859811084653856798556166) (lf 96766150443016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117047) (lf 1076488969238724782) (lf 92369177608216))) (node (node (node (lf 4899282953) (lf 98966650126366) (lf 4899282953) (lf 4899282953)) (node (lf 130303739125901) (lf 127553281785876) (lf 130303739125901) (lf 130303739125901)) (lf 129756332376260) (lf 140754468897004)) (node (node (lf 1204243) (lf 7600878312461798129716) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 97868346441776) (lf 105564995961004) (lf 105564995961004)) (lf 2056403) (lf 3547567)) (node (node (lf 87421577519247) (lf 1062965520469164052) (lf 87421577519247) (lf 87421577519247)) (lf 94298575369917379513745432) (lf 15503777959) (lf 864783498371137576)) (node (node (lf 57727112241189) (lf 8560226073697495678984) (lf 57727112241189) (lf 57727112241189)) (lf 9371810785588751483038) (lf 13577380158383141290032) (lf 7600923333064909127704)))) (node (node (node (node (lf 1204357) (lf 810740295393411100) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 1062926485121597452) (lf 97318121824393) (lf 97318121824393)) (lf 14295834821) (lf 1135041812513849524)) (node (node (lf 11476770955) (lf 94569274638376) (lf 11476770955) (lf 11476770955)) (node (lf 34637770743823) (lf 104464611000356) (lf 34637770743823) (lf 34637770743823)) (lf 14027448521) (lf 8658083965)) (node (node (lf 954846693886673028) (lf 138550679928886) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1482805) (lf 15838576696) (lf 1482805) (lf 1482805)) (lf 1892581) (lf 3318163)) (node (node (lf 1351843) (lf 17181597824) (lf 1351843) (lf 1351843)) (lf 1126002723126591642) (lf 15906726059) (lf 13087801408))) (node (node (node (lf 2483200005) (lf 12214255644) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 7010510423617259749390) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 128107132035271) (lf 8523833459)) (node (node (lf 5301854223) (lf 9371765739143089799212) (lf 5301854223) (lf 5301854223)) (node (lf 131404458762415) (lf 97867675353126) (lf 131404458762415) (lf 131404458762415)) (lf 1098997070630109332) (lf 3490079)) (node (node (lf 12282159239) (lf 116561118134336) (lf 12282159239) (lf 12282159239)) (node (lf 134152566751396) (lf 140750240088126) (lf 134152566751396) (lf 134152566751396)) (lf 7047258181) (lf 3187075)) (node (node (lf 125905424130181) (lf 81372987424776) (lf 125905424130181) (lf 125905424130181)) (lf 34638307647519) (lf 1135037413930598572) (lf 6420178589958019465240))) (node (node (node (lf 10134560903) (lf 14227767324) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 90169885884436) (lf 24741897609229) (lf 24741897609229)) (lf 1925323) (lf 14020102025499227619436)) (node (node (lf 5435940877) (lf 102266258800686) (lf 5435940877) (lf 5435940877)) (node (lf 3288719405) (lf 9002812842170206535722) (lf 3288719405) (lf 3288719405)) (lf 5973385289) (lf 3195187)) (node (node (lf 3959660571) (lf 116007603994632) (lf 3959660571) (lf 3959660571)) (node (lf 1107989974220161190) (lf 9003074085033454960744) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9003074085041038983332) (lf 810737553325326360)) (node (node (lf 127005875314855) (lf 936823494652919816) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 8657952877) (lf 6641611576436974796824))) (node (node (node (lf 110511187370119) (lf 9371765731446508404766) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 140747421515796) (lf 130303739076749) (lf 130303739076749)) (lf 100949364644900102929465414) (lf 115457138711704186097745982)) (node (node (lf 12013723795) (lf 105565196386356) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 127555160834096) (lf 32439284441139) (lf 32439284441139)) (lf 2056347) (lf 3375433)) (node (node (lf 104464276209814) (lf 14161330214) (lf 104464276209814) (lf 104464276209814)) (lf 1531963) (lf 7047258185) (lf 819749701120606252)) (node (node (lf 31338833174537) (lf 78074720927756) (lf 31338833174537) (lf 31338833174537)) (lf 4362592313) (lf 16443662515) (lf 9371810764144247308312)))) (node (node (node (node (lf 1204359) (lf 11543085084) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 127552744914956) (lf 128104984289445) (lf 128104984289445)) (lf 5302198343) (lf 2023543)) (node (node (lf 13624270987) (lf 98967321215016) (lf 13624270987) (lf 13624270987)) (node (lf 61027123585063) (lf 130852890460196) (lf 61027123585063) (lf 61027123585063)) (lf 696403) (lf 141304359002305)) (node (node (lf 954862087250813060) (lf 9371810782835944980538) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 29140480991253) (lf 936853181466918968) (lf 29140480991253) (lf 29140480991253)) (lf 1876131) (lf 3228003)) (node (node (lf 1351717) (lf 1062965523690389572) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 16846250155) (lf 16913031292))) (node (node (node (lf 11074084997) (lf 1144016568389681180) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 96766553096206) (lf 102815948431499) (lf 102815948431499)) (lf 114912455598217) (lf 17114833147)) (node (node (lf 113811198697611) (lf 138550008840236) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105904783) (lf 104464745218086) (lf 105015105904783) (lf 105015105904783)) (lf 103367511432038938879508502) (lf 3260709)) (node (node (lf 3825410069) (lf 9298086864632337252424) (lf 3825410069) (lf 3825410069)) (node (lf 134152566636692) (lf 129756331606096) (lf 134152566636692) (lf 134152566636692)) (lf 7852564517) (lf 3416479)) (node (node (lf 8412526040113757855906) (lf 8560027915313891016712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 96111964126363120197550110) (lf 7449731119) (lf 7822131139562495524888))) (node (node (node (lf 11208351879) (lf 92369580261406) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 9002776801278559600660) (lf 59926672416805) (lf 59926672416805)) (lf 14027415693) (lf 141304224768245)) (node (node (lf 663567) (lf 109962840309806) (lf 663567) (lf 663567)) (node (lf 401453) (lf 104465013653546) (lf 401453) (lf 401453)) (lf 1777865) (lf 3277113)) (node (node (lf 12550660251) (lf 950340894631034892) (lf 12550660251) (lf 12550660251)) (node (lf 9076653868811560468630) (lf 9445831973799331790956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040927463) (lf 286748)) (node (node (lf 8486322024707362447522) (lf 104462731952136) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 140200551866543) (lf 7449944113) (lf 7084360455804573614104))) (node (node (node (lf 110512261243017) (lf 7379562407478526738462) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062946280693907596) (lf 91270471270436) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 131405666967695) (lf 141304358985919)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 11945836594) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8389369885) (lf 3293515)) (node (node (lf 2080612377) (lf 14161428530) (lf 2080612377) (lf 2080612377)) (lf 11585104751532957843482) (lf 128108541542568) (lf 11543273516)) (node (node (lf 26940786647049) (lf 91268860657676) (lf 26940786647049) (lf 26940786647049)) (lf 140750441922736) (lf 9224480056519836713138) (lf 9371873814539030609944)))) (node (node (node (node (lf 1335435) (lf 927837185984806940) (lf 1335435) (lf 1335435)) (node (lf 1044931881915957412) (lf 140746884644876) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 15503794375) (lf 17114783987)) (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 8560226089090658467876) (lf 97318524510375) (lf 97318524510375)) (lf 1728659) (lf 3195139)) (node (node (lf 10268893331) (lf 138550948364346) (lf 10268893331) (lf 10268893331)) (node (lf 64325255864357) (lf 1062963868517138488) (lf 64325255864357) (lf 64325255864357)) (lf 1892515) (lf 3375473)) (node (node (lf 88255274378863047984037892) (lf 1153052355081388115) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956087) (lf 8389500973) (lf 783709901133414424))) (node (node (node (lf 13221601413) (lf 1135012667535654940) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695816810658) (lf 104463134605326) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 128107132035209) (lf 17114816755)) (node (node (lf 783713206178758790) (lf 7084360467899201519662) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 140748629475366) (lf 131403384938639) (lf 131403384938639)) (lf 1777815) (lf 3211559)) (node (node (lf 119307280490633) (lf 116562057658446) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680295) (lf 130857453863016) (lf 34638307680295) (lf 34638307680295)) (lf 15638241477) (lf 3539325)) (node (node (lf 1368103) (lf 765686707202113544) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 140203773452463) (lf 6641584554839210524696))) (node (node (node (lf 7305658333200028598407) (lf 7084333437505344225310) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 9932570644) (lf 97318390292621) (lf 97318390292621)) (lf 15906513093) (lf 1153060609606975724)) (node (node (lf 663565) (lf 138550143057966) (lf 663565) (lf 663565)) (node (lf 106114751783085) (lf 129753781469226) (lf 106114751783085) (lf 106114751783085)) (lf 1007691) (lf 3522875)) (node (node (lf 1946329101) (lf 14161133582) (lf 1946329101) (lf 1946329101)) (lf 35737953558553) (lf 16577847527) (lf 810737553727979550)) (node (node (lf 1384489) (lf 130851011411976) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 7315726417) (lf 100065759117336))) (node (node (node (lf 900812294652502150) (lf 9298023791147809767454) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941189349391) (lf 9445480653445977653284) (lf 26941189349391) (lf 26941189349391)) (lf 936862535504150670) (lf 140204578824383)) (node (node (lf 83417800140907063963435012) (lf 9297996782744185028662) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 133603213615283) (lf 130853829984306) (lf 133603213615283) (lf 133603213615283)) (lf 17248755921) (lf 3490127)) (node (node (lf 237593) (lf 134154579509304) (lf 237593) (lf 237593)) (lf 105015911211163) (lf 1925227) (lf 837768497676632116)) (node (node (lf 57727112224777) (lf 8560054939110678544396) (lf 57727112224777) (lf 57727112224777)) (lf 17181450416) (lf 139104664576213) (lf 756691601501437980))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954849988058529820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 882782497342423052) (lf 97318121824421) (lf 97318121824421)) (lf 1663171) (lf 134705544077493)) (node (node (lf 5033517067) (lf 116558836432926) (lf 5033517067) (lf 5033517067)) (node (lf 34637770743847) (lf 97867541135396) (lf 34637770743847) (lf 34637770743847)) (lf 5436465225) (lf 1153061708850118846)) (node (node (lf 117110136316053) (lf 109963377180726) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 13153894456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 942181) (lf 3490135)) (node (node (lf 319523) (lf 15839420524) (lf 319523) (lf 319523)) (lf 1126004372998078634) (lf 16040960235) (lf 1144016570873266234))) (node (node (node (lf 2483101701) (lf 12080021532) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 8781388847497343172622) (lf 32438747504683) (lf 32438747504683)) (lf 1646665) (lf 1144050111280365750)) (node (node (lf 94567463469188) (lf 139649252048936) (lf 94567463469188) (lf 94567463469188)) (node (lf 97318524477583) (lf 792724797640802342) (lf 97318524477583) (lf 97318524477583)) (lf 134704470204565) (lf 3277077)) (node (node (lf 12282159251) (lf 7822347334334842257472) (lf 12282159251) (lf 12282159251)) (node (lf 134702322573461) (lf 129755123646526) (lf 134702322573461) (lf 134702322573461)) (lf 1990819) (lf 3506545)) (node (node (lf 125905692598437) (lf 7010402333927667777544) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705591) (lf 139104127590573) (lf 10200776728))) (node (node (node (lf 2617319431) (lf 954876376337989660) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 8781505941087655018510) (lf 26941055131685) (lf 26941055131685)) (lf 1663051) (lf 9372081034555501134010)) (node (node (lf 1006739465) (lf 100067235512366) (lf 1006739465) (lf 1006739465)) (node (lf 8781505959783715618958) (lf 96768432144426) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2023575) (lf 3309867)) (node (node (lf 118757524684936) (lf 9372081013107238862932) (lf 118757524684936) (lf 118757524684936)) (node (lf 105015642742935) (lf 140753863966836) (lf 105015642742935) (lf 105015642742935)) (lf 16443547845) (lf 3473791)) (node (node (lf 88859811120682653817520134) (lf 97865662087176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 106115691307167) (lf 1144045712696787118) (lf 9297915701458217795608))) (node (node (node (lf 40134926082057) (lf 6863008537417445982238) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 129752305074196) (lf 97318390243469) (lf 97318390243469)) (lf 114362766885004) (lf 2089087)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961000) (lf 11811618864) (lf 105564995961000) (lf 105564995961000)) (lf 1728667) (lf 3195205)) (node (node (lf 105014032031887) (lf 14161313828) (lf 105014032031887) (lf 105014032031887)) (lf 11511056563710617616424) (lf 9076870068535266164902) (lf 11275624488)) (node (node (lf 31339370061863) (lf 8781695088973470040072) (lf 31339370061863) (lf 31339370061863)) (lf 9371810785588483047582) (lf 7852679219) (lf 7822284261949826400280)))) (node (node (node (node (lf 1335429) (lf 900812289282998300) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 104463000387596) (lf 128104984289447) (lf 128104984289447)) (lf 15369674949) (lf 1103514964915290292)) (node (node (lf 13624254603) (lf 6862999535715749363752) (lf 13624254603) (lf 13624254603)) (node (lf 61027123585067) (lf 114360215797796) (lf 61027123585067) (lf 61027123585067)) (lf 1712335) (lf 8658083905)) (node (node (lf 954862087250813074) (lf 139650191573046) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339638579237) (lf 15972810808) (lf 31339638579237) (lf 31339638579237)) (lf 1925349) (lf 3514795)) (node (node (lf 1368227) (lf 1044951124778221630) (lf 1368227) (lf 1368227)) (lf 9224227823600260169882) (lf 16846282987) (lf 1144019869408149568))) (node (node (node (lf 4630814725) (lf 1144014369366392860) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 8707610878401625505806) (lf 102816082665643) (lf 102816082665643)) (lf 114912455614601) (lf 8523833451)) (node (node (lf 5301985295) (lf 102266124582956) (lf 5301985295) (lf 5301985295)) (node (lf 131403519221903) (lf 11140530214) (lf 131403519221903) (lf 131403519221903)) (lf 9002984002601856041108) (lf 3178789)) (node (node (lf 6715326495144419672198) (lf 138551351017536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134152566751380) (lf 129755526299716) (lf 134152566751380) (lf 134152566751380)) (lf 7047258149) (lf 3219847)) (node (node (lf 99517413499013) (lf 8559955857719852957704) (lf 99517413499013) (lf 99517413499013)) (lf 69823216672815) (lf 1957999) (lf 6641539518842936737816))) (node (node (node (lf 11208302727) (lf 16912449564) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 6567806583544469602324) (lf 59926403964965) (lf 59926403964965)) (lf 1663115) (lf 14020102025499227619420)) (node (node (lf 122889) (lf 7600923345159537033262) (lf 122889) (lf 122889)) (node (lf 3288719401) (lf 11408965674) (lf 3288719401) (lf 3288719401)) (lf 1777877) (lf 3522871)) (node (node (lf 3959676955) (lf 14161084424) (lf 3959676955) (lf 3959676955)) (node (lf 1107989974220161174) (lf 9003083092232709718120) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1892455) (lf 13087473688)) (node (node (lf 100617059360903) (lf 1044909887320424456) (lf 100617059360903) (lf 100617059360903)) (lf 105015911309471) (lf 7449976913) (lf 7600842268271616311320))) (node (node (node (lf 110512261111943) (lf 7084387480700872769566) (lf 110512261111943) (lf 110512261111943)) (node (lf 792728653582860428) (lf 9445615752638705991700) (lf 792728653582860428) (lf 792728653582860428)) (lf 100949364644900102929465358) (lf 115457138711701987074490430)) (node (node (lf 12013756563) (lf 9371810779537410097204) (lf 12013756563) (lf 12013756563)) (node (lf 32439284424723) (lf 129754184122416) (lf 32439284424723) (lf 32439284424723)) (lf 137453047988378) (lf 3424585)) (node (node (lf 104464276209806) (lf 1071972720931880998) (lf 104464276209806) (lf 104464276209806)) (lf 34638576115755) (lf 7047028777) (lf 837764099630121004)) (node (node (lf 57728185999399) (lf 8781289767206029213708) (lf 57728185999399) (lf 57728185999399)) (lf 11806492703664705568816) (lf 16846348531) (lf 7600959361861928157208)))) (node (node (node (node (lf 1335431) (lf 810743593928343580) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 129751768203276) (lf 128104447385737) (lf 128104447385737)) (lf 6912811079) (lf 8523800691)) (node (node (lf 11476885643) (lf 100066832859176) (lf 11476885643) (lf 11476885643)) (node (lf 61026049777679) (lf 134151425392676) (lf 61026049777679) (lf 61026049777679)) (lf 1745107) (lf 17249067201)) (node (node (lf 3691192343) (lf 109963645616186) (lf 3691192343) (lf 3691192343)) (node (lf 64324987412517) (lf 1071961172301299768) (lf 64324987412517) (lf 64324987412517)) (lf 1925351) (lf 3178861)) (node (node (lf 29140078370853) (lf 1071972722945146948) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244511) (lf 15772246187) (lf 17047249022))) (node (node (node (lf 13221568645) (lf 927847081589604380) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 9529917454) (lf 102816082649227) (lf 102816082649227)) (lf 128106595131529) (lf 16980599027)) (node (node (lf 96217938911367) (lf 139649520484396) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746027) (lf 127554489745446) (lf 131404458746027) (lf 131404458746027)) (lf 1777875) (lf 3309861)) (node (node (lf 31337759285257) (lf 116561655005256) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 130855843250256) (lf 1499191) (lf 1499191)) (lf 6778560549) (lf 3441021)) (node (node (lf 8412490009117514285188) (lf 747672308692598792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96114251527134608588390430) (lf 69826438291535) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 94568603549726) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 96766955749396) (lf 59926672416781) (lf 59926672416781)) (lf 15906463941) (lf 141304224768237)) (node (node (lf 106505) (lf 113261375242286) (lf 106505) (lf 106505)) (node (lf 401449) (lf 107763548586026) (lf 401449) (lf 401449)) (lf 1777817) (lf 3391803)) (node (node (lf 12550627475) (lf 14161117196) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558581) (lf 9445831974898843418734) (lf 35737953558581) (lf 35737953558581)) (lf 16577798375) (lf 1335324)) (node (node (lf 8486285992611741450374) (lf 114358336749576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866527) (lf 8657952849) (lf 98966247473176))) (node (node (node (lf 756688309476966532) (lf 7600923336363444011038) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062944631225090188) (lf 7674593222366639472676) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 113813078204559) (lf 141304358953199)) (node (node (lf 46731190542357) (lf 139650057355316) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816619602099) (lf 104465550524466) (lf 102816619602099) (lf 102816619602099)) (lf 778319) (lf 3359055)) (node (node (lf 253981) (lf 1728568) (lf 253981) (lf 253981)) (lf 94905178124557991190806554) (lf 1049465172316979368) (lf 13087637548)) (node (node (lf 57727649128485) (lf 8707610877302113878028) (lf 57727649128485) (lf 57727649128485)) (lf 17181450430) (lf 2007157) (lf 116558433779736)))) (node (node (node (node (lf 1597579) (lf 11677319196) (lf 1597579) (lf 1597579)) (node (lf 1044928033423917192) (lf 8560145011103226118156) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15503843527) (lf 16577880247)) (node (node (lf 1946263557) (lf 109962437656616) (lf 1946263557) (lf 1946263557)) (node (lf 105015240155307) (lf 9445777891021384646692) (lf 105015240155307) (lf 105015240155307)) (lf 1744981) (lf 3227907)) (node (node (lf 10671562903) (lf 139650460008506) (lf 10671562903) (lf 10671562903)) (node (lf 64325255864341) (lf 1062977062656868408) (lf 64325255864341) (lf 64325255864341)) (lf 1990891) (lf 3408241)) (node (node (lf 88255274414891845003001860) (lf 76974940848136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 69823350956079) (lf 13429788191944845590572) (lf 810731499300290584))) (node (node (node (lf 11074183301) (lf 1144019866924613660) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 127552879132686) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8560226109437932765320) (lf 17114816747)) (node (node (lf 927828394254614662) (lf 98967723868206) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131404458745999) (lf 8781505954281794551846) (lf 131404458745999) (lf 131404458745999)) (lf 1728711) (lf 3227943)) (node (node (lf 84122707067016) (lf 139651802185806) (lf 84122707067016) (lf 84122707067016)) (node (lf 93696104730989123407757334) (lf 130857722298476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638241445) (lf 3359103)) (node (node (lf 30239724216359) (lf 93467615510536) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117051) (lf 140203773255855) (lf 6715371531134182948888))) (node (node (node (lf 1122313) (lf 95668115193886) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 1062930883168108564) (lf 130304007577771) (lf 130304007577771)) (lf 14027366541) (lf 140754468946164)) (node (node (lf 401417) (lf 139649654702126) (lf 401417) (lf 401417)) (node (lf 106114751783081) (lf 130853293113386) (lf 106114751783081) (lf 106114751783081)) (lf 614427) (lf 3277119)) (node (node (lf 10478164980977407000588) (lf 1071972719321268238) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 31339772715033) (lf 16040911047) (lf 864777994370547742)) (node (node (lf 26940786663461) (lf 134149546344456) (lf 26940786663461) (lf 26940786663461)) (lf 140200551768223) (lf 8657903697) (lf 7084387477402337886232))) (node (node (node (lf 900812294652502148) (lf 9371810767442782191646) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026184060971) (lf 93469494558756) (lf 61026184060971) (lf 61026184060971)) (lf 1071971074416656526) (lf 140204310388927)) (node (node (lf 99516071190675) (lf 9371783759039157452854) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816619585683) (lf 134152364916786) (lf 102816619585683) (lf 102816619585683)) (lf 17181638864) (lf 3391829)) (node (node (lf 4362313753) (lf 14161526846) (lf 4362313753) (lf 4362313753)) (lf 138001528610987) (lf 7315742795) (lf 1135006073083625524)) (node (node (lf 31339370061833) (lf 96766418878476) (lf 31339370061833) (lf 31339370061833)) (lf 565315) (lf 139104664576181) (lf 783713199668314140))))) (node (node (node (node (node (lf 1106053) (lf 10603446300) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 936825693676175372) (lf 92919941079177) (lf 92919941079177)) (lf 11953940559313576148996) (lf 1135041812513980628)) (node (node (lf 9597722763) (lf 138549069316126) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 11006312484) (lf 25841409253391) (lf 25841409253391)) (lf 663631) (lf 1148555360443678910)) (node (node (lf 117110136283269) (lf 113261912113206) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929061900174174208146) (lf 13959299128) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 876647) (lf 3359067)) (node (node (lf 352291) (lf 15973638254) (lf 352291) (lf 352291)) (lf 1126004372998078618) (lf 16846266603) (lf 927847087293972544))) (node (node (node (lf 4630585349) (lf 837769590141796380) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 9445471634152094990350) (lf 58827831877675) (lf 58827831877675)) (lf 57729259970569) (lf 8523849851)) (node (node (lf 1171471) (lf 98967589650476) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 96768163708966) (lf 131403519221927) (lf 131403519221927)) (lf 1098997070630109380) (lf 3391773)) (node (node (lf 10671546503) (lf 113262583201856) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 130854635290686) (lf 134702322458773) (lf 134702322458773)) (lf 8929278100447367282850) (lf 3252619)) (node (node (lf 99517145063557) (lf 8781289765007005958152) (lf 99517145063557) (lf 99517145063557)) (lf 69823216705583) (lf 15906676909) (lf 1134990677302804504))) (node (node (node (lf 2617368583) (lf 13825064988) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 8781713106670514438158) (lf 26941055131661) (lf 26941055131661)) (lf 12175328513094792527882) (lf 2072701)) (node (node (lf 122893) (lf 7084387489496965791790) (lf 122893) (lf 122893)) (node (lf 8781505959233624260750) (lf 801734195918815274) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1108004269683425430) (lf 3457327)) (node (node (lf 118757524668552) (lf 139654889193596) (lf 118757524668552) (lf 118757524668552)) (node (lf 135802505322663) (lf 7674728344649111994430) (lf 135802505322663) (lf 135802505322663)) (lf 16443547813) (lf 3506559)) (node (node (lf 100617059377319) (lf 9127264264) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117039) (lf 1144045712428351662) (lf 9371702677753190219800))) (node (node (node (lf 79791760605869319544422404) (lf 7084369466302363254814) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577765) (lf 130851816718356) (lf 130304007577765) (lf 130304007577765)) (lf 129756332376204) (lf 115457138711704186634747998)) (node (node (lf 10403094675) (lf 7600896326860307644468) (lf 10403094675) (lf 10403094675)) (node (lf 105564995944616) (lf 1044931877552980016) (lf 105564995944616) (lf 105564995944616)) (lf 2056395) (lf 3293509)) (node (node (lf 105014031999119) (lf 1071972720797663268) (lf 105014031999119) (lf 105014031999119)) (lf 11511056563710617518104) (lf 1908841) (lf 13087604776)) (node (node (lf 26940786663433) (lf 9445777875628221857800) (lf 26940786663433) (lf 26940786663433)) (lf 9371806279240076607646) (lf 16577896691) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 11274616860) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 107761535320076) (lf 128104447402121) (lf 128104447402121)) (lf 14295801989) (lf 9298262528114529304756)) (node (node (lf 10403045515) (lf 7084360464600666636328) (lf 10403045515) (lf 10403045515)) (node (lf 61026049810447) (lf 127554355527716) (lf 61026049810447) (lf 61026049810447)) (lf 14027448521) (lf 8658067521)) (node (node (lf 7822230218758660702340) (lf 105565599039546) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638579221) (lf 16375513144) (lf 31339638579221) (lf 31339638579221)) (lf 1990885) (lf 3162467)) (node (node (lf 1400995) (lf 1062965523287736382) (lf 1400995) (lf 1400995)) (lf 1564735) (lf 16040943819) (lf 13826023502))) (node (node (node (lf 9463472261) (lf 864793387331960860) (lf 9463472261) (lf 9463472261)) (node (lf 96218878664843) (lf 93468018163726) (lf 96218878664843) (lf 96218878664843)) (lf 128106595147913) (lf 8523833403)) (node (node (lf 96217938911371) (lf 105564659515436) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105904807) (lf 936839987327336486) (lf 105015105904807) (lf 105015105904807)) (lf 1098995421161226388) (lf 3195173)) (node (node (lf 1253401) (lf 139650862661696) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 130855037943876) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7315693637) (lf 3375485)) (node (node (lf 125906229502117) (lf 8707529810309797806088) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 8523735119) (lf 7084261376612771282968))) (node (node (node (lf 13355786375) (lf 17046683676) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 765693304271880212) (lf 59926403964941) (lf 59926403964941)) (lf 14027415749) (lf 14020102025499227553884)) (node (node (lf 3288457225) (lf 105564793733166) (lf 3288457225) (lf 3288457225)) (node (lf 401455) (lf 1044928579018096682) (lf 401455) (lf 401455)) (lf 14564368585) (lf 3178809)) (node (node (lf 10671579283) (lf 1071972718918615048) (lf 10671579283) (lf 10671579283)) (node (lf 1107986125593821334) (lf 9445831971600308535400) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7047274535) (lf 92369915805724)) (node (node (lf 127005875298439) (lf 1062924286098341896) (lf 127005875298439) (lf 127005875298439)) (lf 140200551866551) (lf 8657952873) (lf 95667712540696))) (node (node (node (lf 92919001325701) (lf 102265185058846) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062946280693907620) (lf 6494001601647080685604) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 100949364644900102929432590) (lf 115457101795695841518534718)) (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 63225878470707) (lf 130853695766576) (lf 63225878470707) (lf 63225878470707)) (lf 8389369941) (lf 3162443)) (node (node (lf 104464276177038) (lf 14161362986) (lf 104464276177038) (lf 104464276177038)) (lf 67624193450027) (lf 128108608430249) (lf 11543085091)) (node (node (lf 57727112241161) (lf 81373255860236) (lf 57727112241161) (lf 57727112241161)) (lf 141300197744817) (lf 16577880243) (lf 109961363914776)))) (node (node (node (node (lf 1597575) (lf 819750793317302300) (lf 1597575) (lf 1597575)) (node (lf 128104984289417) (lf 130851279847436) (lf 128104984289417) (lf 128104984289417)) (lf 6912794631) (lf 8523800631)) (node (node (lf 13624500363) (lf 102265856147496) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585039) (lf 140748495257636) (lf 61027123585039) (lf 61027123585039)) (lf 1728707) (lf 17249050817)) (node (node (lf 3691241495) (lf 113262180548666) (lf 3691241495) (lf 3691241495)) (node (lf 64324987412501) (lf 936856480001851448) (lf 64324987412501) (lf 64324987412501)) (lf 1990887) (lf 3244397)) (node (node (lf 88253503491431971867082756) (lf 1071986467847127148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956091) (lf 9224444023324234301610) (lf 711652306021744664))) (node (node (node (lf 10000375941) (lf 954868679756480540) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 855761998687174670) (lf 129205167055019) (lf 129205167055019)) (lf 128107668971721) (lf 16980599019)) (node (node (lf 113811198697607) (lf 6715425586424339398702) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403384971407) (lf 129753513033766) (lf 131403384971407) (lf 131403384971407)) (lf 1777863) (lf 3326245)) (node (node (lf 3825410057) (lf 138551887888456) (lf 3825410057) (lf 3825410057)) (node (lf 31339772796967) (lf 140751448047696) (lf 31339772796967) (lf 31339772796967)) (lf 15906709733) (lf 3473789)) (node (node (lf 8412526037914533249156) (lf 91268592222216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405495) (lf 69826438094895) (lf 9297870665461944008728))) (node (node (node (lf 11208417415) (lf 6715398556030482104350) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 9002803822876323872788) (lf 59926403915789) (lf 59926403915789)) (lf 13624713357) (lf 139105067245805)) (node (node (lf 3288440841) (lf 9298086850338686091310) (lf 3288440841) (lf 3288440841)) (node (lf 532529) (lf 114360618450986) (lf 532529) (lf 532529)) (lf 14564270233) (lf 3473723)) (node (node (lf 12550627467) (lf 950367282910494732) (lf 12550627467) (lf 12550627467)) (lf 31339772813353) (lf 15638257863) (lf 548892)) (node (node (lf 8486322021408760414342) (lf 127552476479496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015642808479) (lf 7449747505) (lf 7084369463003828371480))) (node (node (node (lf 900803497552822404) (lf 7822284265248361283614) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062946280693858444) (lf 8560036937906308562980) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 131405532684431) (lf 141304358953151)) (node (node (lf 46732801155093) (lf 7084387493895012302902) (lf 46732801155093) (lf 46732801155093)) (node (lf 133602945179827) (lf 127555295051826) (lf 133602945179827) (lf 133602945179827)) (lf 1040479) (lf 3408207)) (node (node (lf 253977) (lf 116011630624824) (lf 253977) (lf 253977)) (lf 105015911276715) (lf 128108541313192) (lf 810743601377476654)) (node (node (lf 31338833158153) (lf 765688906225369100) (lf 31338833158153) (lf 31338833158153)) (lf 140750441922736) (lf 68727329300565) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 1135002771930857500) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957384) (lf 8707908114877520871436) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 13893165191) (lf 17114783975)) (node (node (lf 3020136461) (lf 113260972589096) (lf 3020136461) (lf 3020136461)) (node (lf 97318524510351) (lf 9445795905419894161444) (lf 97318524510351) (lf 97318524510351)) (lf 64327135043605) (lf 3252619)) (node (node (lf 10268893319) (lf 7600959383852160712768) (lf 10268893319) (lf 10268893319)) (node (lf 64324987297813) (lf 107764890763326) (lf 64324987297813) (lf 64324987297813)) (lf 1925315) (lf 3441009)) (node (node (lf 88255274414894044026257412) (lf 6272532570977943535624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956063) (lf 16980484331) (lf 864774695634042904))) (node (node (node (lf 13221666949) (lf 927851479636181020) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 129751902421006) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8560262138234951729288) (lf 17114816699)) (node (node (lf 927837190347636870) (lf 6863008546213539004462) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7010555477762724118670) (lf 7674728331454972461094) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 2023635) (lf 3260711)) (node (node (lf 972861642219094152) (lf 9372081009808703979598) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642841255) (lf 134156257230956) (lf 105015642841255) (lf 105015642841255)) (lf 16443613413) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 7010528434717234380808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372719) (lf 1144045712696983758) (lf 6862945483724127797272))) (node (node (node (lf 2751668233) (lf 9297942726354516951070) (lf 2751668233) (lf 2751668233)) (node (lf 95119232770189) (lf 1098959680723943444) (lf 95119232770189) (lf 95119232770189)) (lf 15906513037) (lf 140754468946156)) (node (node (lf 663561) (lf 9372080992216517935150) (lf 663561) (lf 663561)) (node (lf 106114751766697) (lf 134151828045866) (lf 106114751766697) (lf 106114751766697)) (lf 104576584825608356753915930) (lf 3350935)) (node (node (lf 4228112399) (lf 14161182740) (lf 4228112399) (lf 4228112399)) (lf 35737953542169) (lf 16040911015) (lf 13087522846)) (node (node (lf 31338833174565) (lf 140746616209416) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588751548590) (lf 13577380159482921353264) (lf 102264782405656))) (node (node (node (lf 1006739467) (lf 109961766567966) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 792723698129174564) (lf 34637904994343) (lf 34637904994343)) (lf 1071970524325265550) (lf 1153061709118619886)) (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (node (lf 133603213631667) (lf 140749434781746) (lf 133603213631667) (lf 133603213631667)) (lf 1769680) (lf 3424597)) (node (node (lf 532509) (lf 14161576004) (lf 532509) (lf 532509)) (lf 102816351084699) (lf 7315742763) (lf 1144013272338382900)) (node (node (lf 57728186064937) (lf 97865930522636) (lf 57728186064937) (lf 57728186064937)) (lf 614467) (lf 139104664461525) (lf 810734797835190300))))))
set_option maxRecDepth 524288 in
private def p20122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d525b5c18f16d517160c785c48373062c0dc41b7831606da208c401082117ce24c85f281df126c07741b3831606ca0dac18b036906c60c581b083af06340eb41d9831a076211cc18f047107560c681d483a706340e941d1831a0742257c495095d12a624a84a8895b125425644238806108a120c18f048108ee0c7823a847f063c11f423d831e08f2183c191060d0c260c88308860b0644182430183220c02181c19106052d660c88b589863134c6274bc7878630c25dbc18f178d2de60c68bb6969b063c5a6425984b22de2630c11b027d317e26985008837106c263410f8026043a62ec44908cd316e0a983d102d93166017807497c7145c2b9461f8c3e2f8a62bc4c50281315618e831f150d19362fc864c8e3f123c27f46ed8e3e1bb2326c49309e61932629c7010e71314634485008dff04840a1464d8c9a03e437f4c4f892213fa220c4c3088131362248c4b891a118a60ac105185d1b860c58c1487db1b841f64c498c6e18d42934c4789d61982622c7290dd92f9e31784f7074a185c33446d597ce1b52621c62f074a3072255c4d109552f4e1ed8bd298831c6c2f04429882610a238fc7290e3d30fe0c5832a987b0cac61e832c8957180c2554c3d807a06d2380c70d0e0130ee26a85008deb1cfc37a4c39805e029261bc17f115d2fbe0c78bee867b0eb419e4bd997da1c6a253c495094d1c8e24a8bd88e431c8c39043d587aa2f7219ec1bd067930d63a286c78e461b1a1a5c44909d90d261a484c5069530ce354870d0e7130c63108c2a985f0484616c4d1028130ae3498c20985311cc0604c2789a23012612c7330da916e62dc861b8c36187c2934c238e8a1be639186f8984318cc3404c1f8d2e140260ec2eb028d306e2eb8aec8957125408284aa97eb13dc1d88bf48aeb15642ba4c1996b6008a60bc6350cb9305629e81b298270f04608804902dd30461e08bf317b6053c0114c0f87762d72606c15102d11cf631c865c8dc31b8439e4c0b87921a04275816a981318f431d8526980f0a3c5774c05892a12aa253c40b094d300e29b85aa98031254253407d81d20c0203dc07b000e01f25ffc55317fb14dc2ba45bb8b7216ec2934bfb85ea0e0a5fcc6290c992fde1758af497eb16c43354bf387822fc6094816a8d9b1b8c3664bef8b1608f25f6c73f0e791cd617a834c8e631ccc39846ff8e6a128439486fe97d70f340948b5c97d31cc45f3c7330e812f9608e814097c7154c33f4be182420502355c70d0d551a9e39986a68dc31cfc3704bdf8c4e19325eec11d16b92f6e0a8816a833700b40cd4bd9881612a25ebc5630ac2131a5eac5910b812f4e3108680973706342b18b9a846308c42934bd1811602925e7c03716b602925e6c5370ae52f2e29c8572979300dc0524bc78b16022c131823e85270ce42a88292978b2e9c1364bc38abe17025e0c09509d92efe14e858b04752e760c88b9c977b0ab41714bbb8a6e15641068572976306445d84bb98a8a1822041c581051e020c1154bb7854a15641068b88976b05d43cf4bb382f6203a5d8c0e9064a2d525d7c083050e08aa5d6c3ef05c90a4e0c181df052607025d5c091175510261fe84088dcf1c2c3734bab853e08f25d4c6b90d592e9e22c84ec974b03a45d1c037021115fe2bf859c9743096c11f4b9f8322145428e81d900260c225cec0110032076428b8308973701640eb4b998b0a16aa5cbc15702aa008a5cac6c30d3e270234dc69b00092e4e2a185aa82cf059c05d4b918b2613b222ac45509d91b2639586c8971f142438a872b0e1d2e3602a84c6971701642634b8980a607525c3c1d103a6004428a82409697062c5a546b98e561ae235ec18b008215240db469f8d3e1af223bc40300aa11dc2ae84228b13161c2c484ec970b16142e04b83880a13b20e7c5270046073c29380230c462e06095835096f308140c5829b170206d4285850d16f12e06003800903aa145411e4b7f853608ea5bec2a905c52dee20080410a921042360c72b0d811b2e39686ca96f30754008823c96ef12ec1a84b558bd60c1a5a9c18b008215240da4b5184ca2d3e01c80a48d631c9c3584b4d8b2a025c11f47138d3e1c4c2844b4b86020c0c005850f0371278626684fe9383061c0238287038526962a98570818714ec2b840c18182004406145cb938226945a585cb169d27064d28b4c937f01142a781c2934f222c2b688b0934b26942ec85c916a926965a885cf16a5267e10f82190a7a15c214bc5eb0a72181a146c9a5051a269c14589c0851b0a5c146899e934b26fc4d2828f13c115e643f856d10a515de2bc850b0aed2dd624a84cd098d2dce246844908f52dc6045825b01492dbe2c885c296db0ddc184851d04812dae2c9823c8b1f163c2df4b698716190632186410a4d110e0a88022887b110c25b843c96cf09e405487b08b1f163c2c684ec8f631eac05687b096c3135c0a246fd8e661bf237dc18b031a0872350c6a10df5106620c844916c12d9631c8b63845a0e225b0c48f08f5171e31c86608b8b164412043858b8e14542e2414782960dc209ec147097604f21c1c38509d60e0a5afc5390ae116962cf85a30a4d16862d085a50a4d2d760a9816a8b9b17442e68b3886b72d741ad88ff06b223aa5aec7e70fb60d543ea435b86be0d6c4724b5b811202342764b5981d20c125abc1830335) (ReplayFast.packedGroup 6 0x355e2af81d49aab0ce40e041c5808a07126a9c049017d0a5602382951a9d354602680229a9f15440e14d4d90fa05d441e4d4b82ea203a6a4c0870179351e2af8b889a8b0c6454a4d4382ea2152096c13902592eae2c5825d175535062f583049a7f10d429d8035082131f6073808f004523263178c7c9187230c5f388c89a7b04a41e0816e9a7727f4540825715d9273611d8241011609da1abc9cd06ae0d643e149cd8faa0d7444949b3939a2a2453b81eb136527364e681df03ee26e24e6c9cd03c22ac269ccad9151e09145754d37951e284c1288aea9a6b168c32f49ff950a2b2412589fe9a672a341258a109a630ccc697c0e9061134866978d2113f209344f84d21849e3482697ca151522092c56d4d2d83c60662695c0090032042a694c0070026042a693cb2515a6093c506476b8a8606d23b4c76b0ed11db6591836d15b11dae3b582eb0ed913f624684fc9a4b286c1258ae09a47151c0d94d2184ae29f268fc039036134761b68a0c9a3700340524d198542164411d4c2b985612e460f4d1796b633e40524d1598020442689c5430365344601b81109a1f13342804d0d8aaa1892637c153070e0e0c637816c9a1700f42574d09807a01042544d078a26003429281090c12301267fc5530ae214342e144db8322063c1c1877a88d7136c2354cfd899a33f42f58b5919fd34162f58d038a7e182267dc4cd180233ec6024d018b42197a67fc6090a8a12a267ecc05180203a467dc03f02111c8e5eb81d8899f133c3914cf9806e00ec254444399da05bc0b68127088533de30d8684999f00e46674683810e02fa2dcc6810b721a0a67ac4e708c533ce1dd8153070d33c60a9816c887f12ec261843e99df14743064ced829e048c0b54ceb8d6e101a674c24515c5339e1dd816c99cb048c6074ce38b52197a670cc430daa2f9a66fc5f106092efe0938bbe98171a5428084b90976302a66ec3c502dd336e05c816c99b312ec2804cd399a6336c66c8ac499b7091412889f899b3092c4fe4cd39502334c53e4cd7848a094c56d4cd5849a2bb2669c24713e104b6072812c917f33142b885170c19043e003810e90b300f442bc547037110de21b83b1074e219221bc857075222fa1d5c3ab074a0ebc42c43ab87560e841d68870885710dc21584c699a3155c2aa84c6998b14e46624aff968a2bfc18a8a96999f150c13581b8999b1f540bb886298a7314c5ef426384c62fba5b1c3b916c51d2616f82768d9b1b343a4411380e604845b0410d8226002c0864ccb8ab20762664c00900ed331e0488022998b14dc3314cc38c4e19325c9c58b1725330631783a709f132fe045823c997b151c3034cbb8bf22fe263ec3a718f93026604867e8e6b12ec25c83b70e6932e601c81b8996f071c10d4237846e0e2235bc6df0d6d02c60a880b102d132d62d7862717da325433580a7071e05ba659c423098d32c607c8a6a995f13540a04cad8a722d7c655c5170c111cee1b886db8db61cea654c5e90c11329e08f8078994b021c0524ca38c7e1a1a650c1210289327e034811f027d2dbe15b8b6e971f00ec2a284108a8310442a08466816b05c4057c0af016a008a2cecb8f0b39327623780cf0bc1326e30b8bb4852f0ca414b8332993313140a24c97823a051264acbed0dea189c2d78667096211ba649c04d043532461ed816a991f10845ba46ef89ee045430b86ef0e8e199a646c46b1846199a645c4e708d1322601a8076990f18841ed8686990b012403b4c8380ee3206009810898ff18fc3404c7d8b6219aa63dc4630076104263ccbed0dd531de30e82f70be531d626d866698e708d41c44c71899a13f2637c643175531b6018807698d700640844c698a722d7c633c5170c0d304e0088076982314fc2d54bf5889613b2095c4c308f504960958124939f04c44e7472588de308c33546a18d421c925dfc12300452ed631384f8975f05a40a983de975b112423c46118b6611ba305c6110a1e182a5d0c52d16ad2e1e2798bf8970307245c04549808215240dc4b7f8c6619fa5b6c32104120d3a4dfc2f506911cfe26d864e8e6716c41d6866c8e5b071c1a4472b88a213b2394c62717e91c9e018803509511c6602784c6824b0494011471182523042387c12918250cf630b833c8e1b05dc5da470b83222db20cdc53503351c260c78b868e0f063c5df4705831e2e82381c185175d1b8e1558bac8cdf07bc4df4669831a2dfa0dfc185037d0bce0c482f285e3062417841c3830a070a0e0c185038108ae0c3822a880f0ff42034199830606620cfc183033d128624984a089f313dc334416189f20582335c4f70cd5199e27b866689eb13dc337446f89ea11ba235c4f508d511b627a846c833b060c0ce41978306065a36dc6e30db51bbe38686ee8d531c3435440058e4e0012379c72d0e051a6e396869a8dcb1cb437246af8e5a1aba259c72909651ba639986f289bf1cfc26f46df8dbe1ba2378c70b0de11b7638c86dc8da71c6436946a58e321a92284c72b0a11111e39584468a131c3c28447038e22142226fc70709bd1bce38484de89671c0c25946ef8e0a12ca223c6ef088d1bc637984468d3b1bc422340058d3a0012632c54f038b06140e24c6380320c1a253c4cf094d313e08e816a8cdb13dc336407d832201f2041c18701052eae0c78baa971306345c44b558322)) (q (ReplayFast.packedGroup 6 0x12c6237846d096231d2740c11d02dd39fe31f867e9cfb109c20345c586ee171273dc2611bd916562ca823c9cf30d2473bc34d0c46398265eccbd065939860a283f1009a082c0ea48658d2a0fd21cac39510c938260aa8e6080d7135c0354123829e048a5cfc5951c112e7619f82af06ee2e745cf8240993b121c64e4d17892a345a683c01f1a0d22fe45f8cac996b1a2c65a45978896165a73ac0ab01522352739c35f06b22402307c5470c1d39a612a89f089b317e426c44a5894a39a2738c6270c9d39be030889c9cdb126c24c830488d719b4258846a9cd716bc46a433d86ba0cf2734cc1108d1399e26183509ccb113404c4e4d9c9a17f429386011c992e0e24b8b82997b32f41944e6389321832730c2fd1ba537760c88ddc9cbf16a43304e5d893612641844e5b8c5239662cd864e881f103c25440b7899e2ec425340b3816602da72bc3d30b712a6e31083c30d09278e4f18a9b03c22b0272ac4c1023e3062729c22f04e531ce5cb8c7300452d7e2d788348df7368c37d465b89a2327c254840f0045187e30f853716be196a2a2c03f0a89394625b847a993312e464c4b6d843e2db410c4e4f807a06c2726cc770b4a19826ebc0fd1bad0e561cf83949c97079c6ad4e498322063c1c14e478c061982722c09b02b9390e63080228d4316cc3504e41806e042a71fc5150b5538f628985aa9c7714842d54dd782aa375a2a0c54108c92dce25b8b72992332445d48c649c7301bc080813c91af02ac46b4e378a6a067a26cc59b09b10f660e3862107b20d4271ac69918752d163058b449a8b12346a28bac9c67123427f4e31891a301626a84fe881b10346d646a18bc21a8423747ed890e12243f64bb989522ee460247378e421cda717c477098d14161d785048837188c20d4ca38c420f3c65147cd81521f32716c6010bfa149a3e6c0ab0f9938ae2668c049c531a6468745378a6e15c2713c3330a7e36e2712c6010bfa16ea655c5130a4a18225fcc50b19550c4e5438af30626296a39dc73b17f1388e28885230c11376628c85230c4a37626d1c5130a3615c2202ccd10ae1100e28c84030a3e10146d14e218a26146c0c6818b0ae2086a70dc0871c35387e1088df29c3b0abc10d4e1b809202ea70cc3510692187418345738a1a14542b94e17807a06da70ac43b0aed0dd60c3818906e9384e01e8dec9c2306841994d319a620caa707c08701753836286850f0c89382e074830680db324c036822083a7179c304850b0c4907460e881d300ae2f5a704c0970481273e0c5818f04d926be4d789ce9c0f068413646938d2637a2702c221043215645af4de58d2a3792701c1a10e91380616e83f09bff11c42764dfd85be0fea6fdc2db1ae937e6286851d0c1132a62f486450a1a32a26fbc04900e937d6286851d0c0d37ce2a382651b0126be0998137135d37c60998a6494bb17ac6ef49cf939e29726f7c58b047537b62a181b89bd708cc1c44de98c66197a05bc0b70045324e649822096ef12e45bb4de79b2a0684649cc9300ed37961de83f498ff0ef463f4de38416378602680789bbf151c3044cef8a1a33ba6eec18b065123f61e38c2a90d708941b943998e4e04fa1cac399072a23f2432c86510d621c2610c6911841376e5928adb06da2be26ecc403092e131a630c4d101fe31826ebc2f91ba5375625a84c1027d374e08d80ee9ba312d4260814098af12e462b4dcf832206341a74dcd95d22bc424f8a5490d70e544354dcb805e01e26e4c741184a0dc26e3c333065217ac184406b823e01ac09f4cd999b205ba38fc4d30e3d37160b784bb09fd370e1cb83911059357609483d702dd351625b84fe9a5b146c0c6818f0a4216fc160486b87220e5c4354c958d16325266ac39b1ab91cce30b87328247048c0b44c918a5a34b2394c31d1a8910de1228cd4875710dc33283aa8e1b1a2c39446f187fe1bc2223c3ff088d1a761ff869c8ca305e438645458a8a1942096c04b02591c1e0948c908337060c0cd425d84ba1c1a6e0c11d181d36fe26684a89b7b135460f4859864e21626ddc121195d11ae2d7846b0cd536e619983290bd6181a6ccc1531b3136de0a981689b6b1a5c6874db396162cfc18d8a909b631a5461d4daf8802101462542c5877e0b126d6c4cd180136ae20085230a2213442548c01020a18226d4c1750eb1369e32284ec9b4b04e42634da38b8211fa6d0c211036910fe21f8b609a6734cc56b4d9f86f613b26cec9cd04dd366e31c865e99d333a45424d998c7213b26cbc2131b0536560d082df04412bee57d8b0d061a2a4a6c9cb0d066e2ae2382c08b0e091bb60d0832a8bc7120c21486ed0bc536460e383cb06a1194625284108c970b4c6c844d98c9613643284d918b36177a6c7c3f104c7022c13183b9176d363600880a49b170c841c34883815a220a6c4c5970a4d19be0c2866e9b0f013403a476b80721daa6c2c08b0471360e29e8d81807206d26bfc53d042a35f601981b49ae7083c6b94d7b842e0b9a6bcc559179935de21d80789aeb0efc1f84d599ab221f2282c3a911ed0bce28282f29ae7156402681d69ae316bc46b4d6f8abe074a6b6c05303a135ae05588cc9ad300c403c4d67809a07526b2c55903a9358e16f83f09ac30b6c1f84d5f97520a52432c39f07360e5c4324d5d875e0e944364d5b808a353a6acc3a31225) (ReplayFast.packedGroup 6 0x235431783c506ea1a5c264848d0a050dd609787d084570f1411587cf1b7a236a115c8d517ce02161c788d5185a02141e2881c810b12243a0873109de396c3a287210df21d0c6228c250c5e13dc26584930296051c5c383750dd2193c1b985e50bee0ffc2be808504561b0c36287130de210542da8569193a10a2616cc2d078a2362616c3c50792237446a8d0f0d120f041e2838f118a30b43e7811d195e041440e8e9d117930b61e2899b82f6207246ac3bb078a232a40fc111000e39a23e8c81f02f61f42469c10518591bbe61888d289930f241e283850782231446d88d51cd6307c34b899b0992134c377841311a5296e61f8c3c826304c452d8137135504c60998131138d3bce26a81449997086466582209dd307644cf4e9d829618bc6e44c37916630dc4094e87983e12ec6074c37986e36f477b461f8c66187a573c1df15cd31de2fe8c7699070f5c4f1462d815a3ba2315c4e908c51676315862d0b3911ae5f686f50b5e121c23548b1986222c2621c68918763bcc3e448579a12215a558c18d0316086a552cb8b1d0d1b5614f8e1689eb185c3178c430daa13d24e8c4ef1df126ee2f58e9c867b047c0a24115822a0cf21fcc3c507f126860188c828513009c144428f93a226ec14789a083eb2ac40fa8aa49df3132c2504d6f98aa26da15cc2b91add2e0e00e802102b22e0a77bc17b0f913bd66898d230cc53bce0bd88129de31a2461d441f82ca023c20f80c09aaf0a9c6ab46df89a23002351c02f1949101e2138027080d15d6106857480cf1b7c35180669ddf0aac5bf4da1806636826c8c1211b213bb616c826c9dd7120c774c4130e49342e0208d0a990f1c1c2758c869dcf18841a8446f8826121423747258b6e1c925f2c4d517c93b961e88bdc98ef18d463b4ee38b52366a770c15309d91ade35b84089dbf1a5c2814c339866057276ec06f0285337608e8cdc9d5b0e0c75683889db700cc09e4ead82aa350273ec3ef15c129d6239838493c70474756466f8a8e19ba381c4c7085e0512295c191031a0d22144c52b1cf900062a8858105120002283c6b90d82270428387028327064c53a81ef13c5064e0c981fb13c53b665a18ae105122aea23fc3dd01721a1c27384eb08fe130c0b8447d80e62d82166c2cd08f93aee17a83b7137e3aec1c14ed7969a162c5e0823e9dab180c34b8c711b5a116c3314ed3802a006c05f438d8322063c1c64ed18aee085c09e4ecf82420d440a281411ad301346b44ecd823a05a2350c0ad0d413b2e16788ce9d933b1c4314093812602fa763c8870bf2221271fc50b1c7d3b166fa8c109cab24b449585f911d510b6216804f084537fe08d8e5499af05946ff4b3b967617362e68b310b922cca59dcb351676176c59e44379d8a335c21b8ac49d8b2a04548824914f93b0e08d83089d83002c1844ebf87760f041844c5583ee07ac5394b0f961e296a18ac31506220c6c5424315950e0c545794b0f98aa2c3a75ec0e916b20edc1834deb877a30aa5d4c023172e37aa0e2c025038a2ea45ab4db7823a36da72cc4f31cb13aee1958eb984b20fc275bc3b705ea0e0c4df829b07e13ad601881109d6712e42804eb1878a0fc2748c129077e313c1f8816f1d220a9425c83509b930bac6e48be690d718a443541478c52051a5b2c15316c93abe5fa852696cb0f445b24ead89aa3a4e7498e809d5701640ea473b8c521cea754c62905d61cea753cb41152e09345704ea58c362dfa751c0a10146008a750ce490c7e18841c48b81172d362611e83b9047d2e565ca87029abf11842574d4b856215645c44cdb892e126427084e31b1110ae21585769767048426b841a97372e6c0eb8057098d2ebe6af819c87cb2ebc1f24a6d814a28d60448168912f00440048078912b004400480748ecf00b40158a6c8a67179c2f78330863f14cc18f802b0339070e296819c8003070c000822a888f111c5d987c28ecb0f1466d44f9879230aa258cbed0dea16bc258815f08d5111e2238d4b10a5111e08e84d50ece1d9444b84f91d22111c0b788951d420f0444d48a180921a0a44bc11d02d213540a281410092160e6188d6889f330ec08e84d50ece1d944078e9102de05fc44d83ef15ca034451a4447901e05fc0bd817511361f0c4298dbd1816370445188a5112e0e94407844702fe226a223c80f0c2e18a41f48447183a30943a0868b09f1111e08e84d5028203c4097889306d2041436788a109261a2c36084f70c5213cc0a58c9b0e821d143538c250dd21b1c0ae837306e2160c04280c701b2027c1158337088e16dc14c4ea182fe203a653c141194e04f274fc24d0afd3a761928b589d37004c00c80be9d33039c0ac4e978772358274ac221043601340ec4e9382d63a460a28141009200c463e4e8f80663a3629e81b69c2f024411c43a38936125408843998a46003c183811118ae0d320b0c4d102060e620a6c5eb0605045e0a6811707460582337c3271c2d101e295866f080e1b9435d4e8b809201dc734c009017d34ee69d8e689aab07946aa4e898b2608fa57ecafd152a0c3458744b18dea2fb42584a8987820fd253fc6951a1d11f60de8298883f11e423e841f017507a653f8a8903d229c269dce891a76094450a4e8984ae094c4fe4e69952239a469d4e8797ae32ca742c6330d221972741c593047531d608e8baf1d01))) (q (q (ReplayFast.packedGroup 6 0x219277ecd0f02213bee2758ce29df30124773c48f00f13b1e38d85de99bf0e0c66f83889d3f38cc0be4bf78c72397a594c2df088d06de01e8e0b0a1e06da530c3a117ed0c6e5818a8b1d3e0c6c18c8b291762298274fcb0315160c3457a4e9b8d16228a70bce171d361ea270bc1771c2d3a6e0bb817b0ff5385e0ba87988e4b02b43924cf7984a051a428c80b02ea214240fce9b103d29fe26a8c96827f047409f483b810a313a31dc10d17160caa1adc23d0b2a08ec0ab84ec856f0adc024847302fb024405f4173849625920b3c05102cd03ce0be8e1701e629fc08640f386b605f46058e9f1c2e20ec31d8633177203cc76481730fe903ce5dc860b0fea03cc534435b9d3e385c41d835b0c6612742fc80f9021a182c53445bb8c7618f42dd8cf69d3f05f4605883b02ea385c41d87ad82f61eb274ecc110b56150c18a4e6b8e52382c18a4e4b93ba277c32489d8858306340c782c09c47329400386829903001c6404e179b6205f2488ce4b136d0d660e5835082fb20ec0be8e1706b218fe0bd87d286b30d6470b883b02fa18ec319863f1c16388a1acce17122205f41ac8e6a9d1f343c086435986b21f9a735ce17107605f42758e6a9c472ee47118e7381f203cc3f24c6b801231aa735ce570e0e05ec3eb4e5782f605d43d74353954a0d4a70bc83b02fa13ac61d8673189e2a6e0ba887894bf05d44304929815a2902488c17d0c7e243c41d8db10c7e1f7c605817310dd20ee41d89110d2a30ec3d2435986b2385a488c83b181624060bb8806907705f441c483781ee20da1adc35b0c6624043d3817d1076302c0bb8808920330ec319835b02fa1a5441d435b89d60d6c480892902fa18cc496490186b605f40ba86331b6221ea29dc53b0a7230021adc9111cae1a5454d89011cd60d6c3198a7f021a182c52f83591215297e07981731d8e297a488c9011cd605f4319817310f52406735835b02fa302c319863f122218ec2758707060624047398e169cd718cc3fb4e5782f619c40be86331cae30ec3f44e578c6619c40bd8c3b18161ede0ba87b69c47182c72a8a6895e7002c03c435b8c6623ca0bec4eb02fa2bcc1ad8673189d0d6e61d817d86b620941ad817d0fa92bce1ad817f02f21ffa1adc63f1cd20d6c31d84eb0e0e0c0c4188e2310550d6e31f863b09d61c1c1818e5707d20d6c579817d0fbe0bac3ed4e6982fe05e44034e4b9c962ad25dcc4cd177130ce279814b18662e1a72bc11d187619cc0b54e4b83f629ca63dc48d089231ec62e4e2386aa385e1758af29bcf0f4405a4cb1821a32c26e5c2b31c2d36be25f84c10699367e24c84951b3d36a624c84950c0d35de1408d769b3f196430349999c4e1964199499384aa26124b1c9631332127c4c94497831e126424b858b0a86149a6aac6d30d7d09fe13f8d549117086c0f4888a9b2f161429f86590b5525ee4bd849f12ed35de2a881c0929303544a44d61898212d40a24d578502392a6a3c02f009a083c6bb45c38b0a170a675c4b50a01339e21d8dca997713842344c9d85560fbc33c83e49883257c09a894c987b12d42764c2d95da27f41278ac49847142c28685c0803b005c00e80ba88eb12f423a84ec961f024405d4729961e1ca4525831b14d12f8e29c860c97270df46cf4a77841629da5c5c0e90215235e05488d68ddf021c23980530ddd2e0e31f8e56950700b45414a6f857a29ba27ac3a509e92d860908ee68a6314c474f44098a6a1022130c2611725171615a85c48807100c0cf4b2f84ca365a3b5c26b0ed5165604b8594962b36bc0cf4afd85be379a0e7c52b039d01b6003806c8a0b13bc65d439f873e1412204c02d08112b9e3338c2308dd2af602b8b8a955300bc5e84a838a6a33ac0cd4a77809a355a15dc2bb1a8d29c62988b5694df19e453a41f58fee05ec42641e983ea2af40f481e503da2a0a0faca6f03ea07c40fc8aa894df29c453781ff14ed2af60ee81e315cd299e27684c102d5266e0c78009003a02442214795836606c42868009047d1e4e70b823902a205b22dec50f17c511fe2de847e852f068414b44ad86420c8c25744018802003c01081091c4612b23c8c5af0d1a19b23c7c46b18811e0e2d786170ccd148e2b68428833f067c291475f82a6339a193c5b7075a29120cfc327033e1e0c00e80171b6e3b9405f419f91aa067c35bcdbd0a471d340bd8758833f1e4c46a819f0d161e5460583279b521d7a0cfc5231b56148c200800f004236fc084879104860c2c24e88d50f1e100428f85191b7e36b453f83270f2a16fc2d78b2f152600b429a86b7033d1e463c988d50f1e147c28c85110eea16ac2cd8a7f0f2a16fc2d78b3c8a471d6400780210f22148c3a6810b01ea23543c7851f0a3229ac34a87950b7e16bc53345238f1e1e4c46a836b0a3e148c00e801709aa30ec27f869509021e5432285af1706047465a8dd90e360f043258e810eea358405f49298792313a46dc603021123563c587d182fe1d62378cdbf10b236b2377c2bb017d0fce1e383f28d8b2af419b8b14862b0c5457e464f8c5e16bc33545b589a212a22bec2151d1d13261e280be8883138c2634415925216cc46843ff99f232921bac2a5171108ae5b084d70881021604283c50ddd02161e283c911ba02141e2868b11b636f41e2899b0f9d02161e083c5118a23545f3822b010a) (ReplayFast.packedGroup 6 0x31c0ae4149845a052427383b907061ed46728c2c829305fc3eb87e90fa61fac3d784f30c4e0f4462d8ced014e02e43f185050fca17e40a48bde8a0b13cc4f08cfb090217d45ef8c950e5d05265f48782824f049c0a485051c6a24a41ccc12107821c3c6d583988a0b1f540a48d1b0f6a2fcc0a787f90fee13cc3ef87cf11921d043988bdf0a0a17d467d87b2829305245f589288c232fac0bf887882932fac3da4127824e052433e86d70c22135447c88c511921d1437c8c311c6624142db89068c231b5c30888f3116e326c3a286f909aa22f46188e3311de16dc478461189aa338446587330e8a1be430846d7921a0bae47a894709aa13cc35487b30bf224740a582eb0e760e8446e46a989e6247446e814b0c520e8460e8ea90dae1b642fa86f90d5238ac078815d186238cc063893918a624f233ec12707bf39143ed414982fe1f740a4886710da21f46708860829313541ef817f1d02313c0a484e9029e13fc6168a7511a219f42d88b27074e0eb447b467d9182231c33e88ba91a30f7c46888ed1206298448947dd82fe1f743e987d719c21faa093ce73024e3704494c88909aa38cc42e80c111020e142d88928824f39cc09387b4981f32c43d941278776054c3af8c0f19ca337c09384bb1d3d39ce71a8d1b82fe1f9a1acc62306b128ce4e180c5146518c600d8d1a885b002421642298c6208a41b94e4383a22aca6f3cc2318f51e461cd87909b930f5c2958d719d0235c44f1442d889a150202ac4950a2a148428e8625098e01542168e428b4331242d04b8785ae3b2a0e2c1e1038919f63178b868ab7156c33e41b7864206da6cfc53f1b3d36a629c8da894bb0c8c52e4c8f89a2379a614c2ad18510e6601083988e07135c38143cf879e3a82639ce4918e52e1e1d28dc8883f13a420f419380ba064a531ca6302b6284a552cc311c662a92207c623191d0d4e26684951c562ee4207861d0bd604941a9487189e62f7c5c388709c8f152437848d3823a234a722c7df0faa33843fc4e2587ba16e2704ce7510ba02b44404e078c0a1032684c4ed089e36b267cc53b0ae1041e083840e93d303fc70449098b5e27a22ddc12107ae25122dbc5b7121109c667c8d0904e116e62dd85b88b4316847234de78206103a4a1c5b712850e360a983d1071a379a69ac6411d5d2f4e01180ff1ba512ce2c485aa882f1a343448c3b0ff1046607c8bd2800b00143898119082e12ca67bc2af043111ae24385af08d63b1a5d6c48d1759336616c8e0698f3131c5eb8eaa98a716cc2374bf1834208b4776442998f210a248bc3d717e1128662984a08c23232c6188e3309fe245448b8481082602b43084cb38c6634d432f865d0b3e38947524c5d82023b72603c48d18b92f4e07a87d488ff0f7423f8ced033e215a23fc3dd08fe02e4262816e96c728cc6038ac4928702b4166494188a613b249dc013023632ca197c10b065d1bd62cc86f4926b13940b4492b896a0d2a492c485124924662d98909815a11ba39fc7b30e3b05fc49547078d22140a20cc0b908311bd62ef871b0e3a1bd4398873f08d91a8620986a088ef0f6c094862109221c1c643816f09ca13ac23b8bd309f6131a46cc61d069922164cc826e90d733dc3a044e789ce13a45b147f589ce13a41c347b38f661a2461d87f4900b021466c47b390d623643d98dbd11091ece46c886b12123a1c3d98804921323644358885986237944a08943110a24d43138beb181e1d7c48484bb014e185c27f848d1d1a24ea46cc17510950bd675b82f490d721ac48c42f5876e0bd2196c32d04e603c4722473787820fc2325ce590e6e192a435c7f509aa36f46d884ff10d630c4246884b1ce62362770c0851d0139ce0cf8e730e1f0f04295870e8f6705ec3d94e8d8b5e2b9a36dc14b09e61b6a350c2cf0d412bbe1c28aee91b324244a189351276236430b85af15ce029c0558cdd110939ce0ba888491b3250c49d88d9015a0e9c49a8eeb12751fd6425817b0fe9396e01a8468928b33b4057816e90d718bc31489448db7396c36d886a9ae302e40cf493f88ba09da387c4d519421c3c0188dba91bf2ce4547825714250d161a28347154911d623a893f0b66237a23ac5b11ae104fe26a813e8127015425e84ed08ea024a736c18f03220ee41c14da59b7e11746384c2d860a0c0473685f11dc12ede01c8e8c906f078c556479f9ce620dc3cf4af194362d041278ae0952b2a545788251143119f633e8adf8bce1892568c4b709721592141cadd050628ba565c639071517ce0458bb71d12197a299c08b047d0bee31c82fb0bfa14cc2f94ac781163622536c00d003e042c6ee4a5595e228641238ade94a72b9452a830f15c50926616824914a6091c50a4a5395b6092612a824913f1293e24a84ec827704ec1d18da490af02bc221472d89a2215a0e3c1210e5a071c526ce1906a203a462b48e1987a307a45cc02f0d4629b242bc54910ad0c5e45c8a4f15a20c5c56348b99172294c1878aca91730c741888a4c90af215c60048b791c222e41d288b691c30e9c1d688e09e0b006400580a498c7318c11f4f038a8e32e273bc0330361319e2858c6696c30f0c5b047358282046c6e342f58e6a04844df82f51ced3c06082813c9dcf012406080bf02a2313c44a401797ae359a007c9e309aa005c007819f192e3b9c27f4eff8786)) (q (ReplayFast.packedGroup 6 0x176459e48c1805e378245cc1df161516362c685c0916f2b34585824d150d22ce6988302915722ac6b78aac915722ac0f08c55150d22ae4d881df138d229e029817c90fb2a4c1268adc90db014c341428b851621f2148c86d16710a2e1458a29050a28ba145c29105162a8a44cc9b113b209344de430f91322a141878a4a91330c3418c8a5890fb28ec559828715a521264248b3290f721ec54789b104062a1a43dc87b03ee07e44eb487b961207ec4e3487795a62a2c1268b2490eb031c06a89a290c7218c4884873947e27ac12b8a2090e319fc73f8e8290db2a3c1268ad890c726cc0f181ef1361217e46b885e90b728841268a2e90932b5c1268a8c8ff728cc4fe47398e721fea41ecd0f0c19122e24585709077090c11d413f827e08822f4c5e906fa0f7a417c0331b0d20a6092834e8ffb1cbc3fe481b975a12dc27e40bd807201042344051817a01445c6480d896e12e42b28c0882cf0244159816681af035c4ce80c91345035e06780d713d5014602880bc901326244bf849f12bd0a0e360800084fb09f44eb81fd161109f610081ff138d09ee141827d04f62902400c25316711fd60708b3285030a046a747e983362cb21e4c2ad08e630a453a82e507923b9a2c8c2a10b221f7612d8cbe841f083c6a547d7809201e23e0c54304ce3682283c5070d5a066a3ccc79900c220323d7c33918c91e5e2398b6e8ed32d7c41e439b8ed2370c419839b104d1e0e12182e68ed320bc41e83a510510e4e3b48393073a20ca3b4c819072e208236cc6d90b5e16c440d475f8fc2018c3e0473b8e7602a46b5473b90ea02b442d473982ee1e62397c0a90156206a380c5af108d1b6641085b310911b5e6928a968d53092c50d467d877e0fd2328c58b173e2f04120464d82ee1e92325c651100206043cb4611901205dc3d345bb973e2e422c1c129069214ac388805302dd12962528dac8a0b05d43da44a588b62782200cdbb1d8632ba1ffc50f0a3a16aa1efc5930c890d4e5f588fe869b2f9c1d2886a845b112c5a68d890fe905260178c13014904fe0178c92824f05d4444405582f6015208cce77036200f409e40558292046409f817500aa36f43ea80550d2e36f46da8c0e80ab0d3402a84d51c6613fc240812711e6189c72c872f06a62fb40cf811d1b821c3c65a88e717ce238a093c4d509fe12047198c310f6608b444384d51c66067c093422d998608b4265872f10fe24c408e8cb480ab0f7c02a88f287bf01544438dab024f3704387812680ab278424084d51c6601541a9c6270c9616bc440405593c212043138e590e5e047465a8dab0e1e37045f6859b191e13547198243013e192c2d8883b1dc2230c0a8814f194a01540578e3d14290d361a687d50f66182c08680f914d217e43fb434d848613342008d07013e0b4c6188e330f6a0d346fc83df07822fac5f98ca909d2054468b84a506a50f7e67e83df099a0eec637875f07fe27f209fc175027d139e548830d15f1071e0748d10827f052408c8d1b038e090c0bf8879023a139c78288b91a2204fa273c4d51c6605fc04f8243124e16bc1698a1713fa2ef41c282ab1d0113665498a1704962b720e3c4d51c52090c0bf8e3310f20b4c0e382e307322bba0e3cee5038d05260ba88f50232052427387b30ff236f44a38dbd0a0a03e426c87390e0230c44e8893889cf139c0a487f9111236f46d5811d0e1e05842c183c519da2514180818b19560c522c1cdbd0dad139e0a487f91b82222226ecb9304e5132609084d51d2e0edc73c411982ea0462236c06100be22621ccc5b10b5e23321a6ce2b19f631ac6408123099233b2093c90b19c2246a08cc17b0232049a175c3b707e109c616d8eb08233046413882eb02fe36f443c42eb9b7a191c61b817f16ca243c49788eb19c2372447f41c79b7a05fc3c5890f0f1224bc47581c709b909c66de817f10f20bac13884d509fe36f40bf88cf121e0d347198926869b23243a286f902fe12442db892285d7135427f8481187636f40bf863917ba054c6db8beb014e29bc13888cf11fe16c439989870e8a13b466b86f9088a11b449342719b7a05260bf892e8233346c34b8c1f099a1ecc086811914d5049e09381490f9221540bf88af116210947728399078a19f467682dd0602269c2bb8d710ed22bda0a4c12702921f2442a817f115e22c445982710f66132c1758cc3114d0bae0bf88af07320bac4554271914e05fc4578399116609c44568ce1115109c626a86a9115505260bf88af0f92370442a41278292049a0e6c6290c99071e08e81610b7505260a484e71ce609c43da8dbb01e2071c3d98ec9110e21c439c870113a230c443f41c79b76135465083bf038e048407f8e19039a160a138c2db073209c43d9810d0c161fdc3ea85f901f2295c3ef80d9186509c66ae80b9033e0efc676839902520b6c2668d0719f625145aa834d1c3218741588d0304e1139e0a48e970c2105260a484e705b60f7c33ec6d90cfa218c4348ce110dd1b66444867d84f23b841e280b91a5a35c2282c5f9128d08b62fc822c89cf05fc7148e550d322d1226ecce111fd08b62798bde8293052474b8ee502fe2184433887b10fa185c116862709aa05fc3c18e3310e908b631384f309aa05fc3a086a70e622f7c2fa85f910ee38ac07884a710e6122471988750b5e3a342098c8d09ba) (q (ReplayFast.packedGroup 6 0xb6c1f883c50c99045640c884d103a04544274127801e049c0bd8c0b0a09049e605864c81570eb42d88bac801f111c05582f509aa37ec00783c1078607443d98017104213c420a8117871e049c0ba885d073e01541d888c8802f207440c8116801f36ec53484d5024221941f883f5001e0b2434481bb1042049c00b83a9074e217200bcb0312fa005c1a48ab3036e24720ddc831109e20745498807015223242d887450d8e0a640dd83491c6606dc06083ae83a302ac6fd8a6909aa048424a8d0f05fa005c1f781e8801f14ac00740ab888e135405582f5059a0eac08e8c0b1bb20cb41c7808503a223e4485890d09e61a2c02a862f07631d0461d86a7184a1cc41f7814683a30bd405582cd0756047426a8c0b1bb20cb41e281d1010a06f44b58aad0e062ad40ff81f9154e29cc1f782671576176455b43ab90de221c43484f307560e3c1d882db078e2bbc444805511822f9a1d8c3ab1b620f9a1d5c86f10d2135443283f115de222416d83ab069a2c0c4be83371c850cb65f28a7f006204744f183f11d022f6c00a82db017e1c7c03c42cd89aa02ac40387590eaa302c3898819010a045e6188e3310862fb442340ab82ea203c0ba8ef105ea20c441584d5059a0b6c1f883c7109e2f9c3a386ab022e02ac7198846859b36c4166432787e20fec34a83e685eb0dac74b8dc105ea12542688327076e048460a89e9185e0bac650862107ea040c594868913c2250c19680170762015430c43b182ea0ebe427881d076202a4511432d9df203020f4c4d1065a100c0f4432d89a2041441684cf194d0bf64f084d105f90b36427882b103a21341d785b10e1a02a416642fd8b7a15dc70a84310a763c043048c0085eb0c9c17a8a69099236ec17e8eb4864f370474b832710a621a442e88871bca135457788890e661d14363832d1c662202193cdc11d2e0ef46f28c3b09aa0fbc719838501820c9a1decdc107e20fec1de8689186213546048e3302ea20ac426884710861c0439786171465288e51b8a2b03be288a193c1750e5e213c4158847064e2072604c127109d2fb62b68236906730c42bb40f981f226aa3d6c1750f5920b62668106904305d44374819909a1a2c4274817874a205c1d3882c874b0e941d083ad10650e9640c83a510412f8e2de8be297d32bcc6304b6181d23bf249fc3bd0d2a0fda366c45b127d1af60ba839e822b04541d686cd19350ebe1d883af102d19be268840388061af433784a888071af436f401d803a100a310c1210c4231e45b04893912615b44774ba99c922ea2118cbb116aa2bcc0a141af84ee09cc0d7823095e7004c5794bdf820204f45e1c03300620cca5d9c6551dad01ae192806a8a47018c2914bad859a1cca5cfcbdb1aa605ba4d4c9a902792e460c88c3e96030f1442b47038aee16f468687029353050426b8079001600cc6e349358a1a36720e8cd6d126a07424a1c66f0d7a00f468a46078322144c0c585250c0e0caa49dc51718ce34c202fc36100be26a2362c5b1075a1b1458048d99a52332a17bc2f711b123063a086a7184a1cc40a348a786a234c226fc4f309bd08b6226822c872705fc1c9486d84162302417c2b1114d1cd6152886c8d43081c417464389561cb22facbe10e690dce24d893a827700c409d432d875a250a11bc4890d4102be05c819f015d06b60d68333006e09b2111c643046d051e313814b028e2f7c738837305d217d42cc822306590b3661a82cc8c5f16c43174b8d87be13b2389c11d1d2518664188beb100d0016389861900091ba624984ef0dd12dbe734883889bf18a40a584de96bf2d7c3cc80630f412d8e0bf8e5696bf04bc02f879892731a2c49c4a6b9c0a29aa20bc4170fcd2d160bd8af78fee1a2c3fc439f95de221a1cac395073d2bbe345888891f7373c6a888288e4f1334393866a8cdb1c9c267866b95ce01da317c66b0cda189c317861711f52b9e025804f16e92b5e618807a8c9b19344034903920605ec30849038f6e1e9a3dcc1750f712406481817b12012a4e42788310752201a481c5050f49219e426841582ea221a047c08f01ad0e661cc8414873f0e7c6ac8902873f0e7c4334a8d986232b2537c219039633e2535cdad0442086421885590185215e676885690cf33544334a6989aa3282530c5150a2e1912499cc31126529667288e32894313bc2504a5797ae0dd2525ca1b10711fae0bd87ea9467189c5734a2f82fe28860c087a4943705ec3f34a1980be018c3f74a119cde1f0a507cd5506c524f600d893c93fb16145e149b3945e092c51048c79366036c46349ef81d60c024d9ca1101aa27524d8c9f3142626742038a0e928f162c4a38dee934f0044664423b876e0efc11d49a392ca25c41288954928f18e41ad494593de283c24f8a18927b007c0ac417392de05cc4aa4931951e284c1258ad892532a2c569824b141924760ef8a8a84af095c50d45e78bce377a13dc27b16c509f613e8aeb15ca080c4e14209841210ec0198de0922700cc026882f176601e2488c2031615241e0fc8b0a8ff7001c6c640d781ae1fea205c40b01852416045825f169d23de33f85970c3523b63198ce291cf037c59948e3855a11cc711471980961c6246ec243014921d643a89eb019a2672468cab713b223360f58b0a919727cc50081eb1339231e06f899c918b31044ba48c38b9e) (ReplayFast.packedGroup 6 0x19b409dc345043d049e26682eb134229bc110411381561a5404784cd00ee003c16f8a691b760484135810301fe044c1f889e11c42008c08b8207024e2ec42f3834e824f278426684951b5a116c2278e33014209cc04a84ed07be145c30e84230275045e34a808f092a003c16f80a10d9a09b43a48dad0bd21942047c00f05be0fec00782df00ee1cdc6fd8117001e023c0d080ab00ee0b7c1f881271bea36747138d29186231b4702412786660cac31d834306820cfc0188b6c822f1a54047800f034202ac3d984ef00ee0b7c1f881d30436049c08b882083a70fc409084d5068e0cfc1958df51b3a367c5524127801e01dc6dd8113011e03f426a826b02421a5400e86071c663a8c1c280c11c06169c202884f0e0238244ae408f801e0b7c1fd86950d1201dc00782df1bf60fc41c783c1011e182c34a86890f6613545348dbb0242044c03780f1022207a407485f900aa0c54103834f0c26213c5da874110861bf44e840ab815601de0938077001e06840e98017099a125416f882d1c0e08bc4f08c3114d62bf4202804b18d90a6614c822e8187003c41681a1002e36b469884a70a2e030c57e42999c0e133424a81a105be27846188a6b15fa04b4202422f892a06841948dc7099e03ac2028afc802f133400b41d3801e0b7c1fd800f00ee068409382df1276074c1f883c518620b320e9c077024e06b60db800f034224ec16f832707e2074c6948c3118da267c70282af035a18ea0e9c1a1110a0a5c70e41b78c0e003c0d082df09aa38e42fa832704d603f4719819f00463a8c1178cd880ef003c16f807707f501f63ff81770f3901de00782df0d121a5403b827900fa0fc4042808f80aa193203ec0770d2a049c007807d1b56125426a826b05be30c47198c8f1c4206dc07f80231d4608bc2268273094a2fe465481d3084613b409d808e836f278416f8caf1b7e046c22d845d1ca6196a03ec6950d120bd4618800f05be0fc41c786950d1201f407881b680fb30c4093860b00fa2dec3d984d51c66067c00782df1c4209ac657811b13de3a8c52980d9128901f618a807d0e5106de3d980550532213a03bc6950d12049c00782df036e0b3c67e8c3105ea0bf40d281a300ee32b42b885550aae0aea17ec2cd17f20c52175c495099e129c6358df919523a641208bc51b390b3e00782df024e06dc34a8689064e0fc404282cf0a2e0c0c17582f580aa2092167c00f05be049c0db832718620fc4042860b0f660b345bd810d059e3732175c10d059e294a166ce950ae214dc49a41b78d2a13541938c3109fe38cc1358be514fe0474710819f00de0e8c0db80ff00460544166844d0a2a145c6d342cd8846131c0e986250bda34220dbc81f02460442093c1b7059a01b600781a105be30c403684cd105a2bf467c85550ab219ac10c406d801e068416f81271b2a01b409f8c6d1c4e380a093c1a1052e31a4694812718da39045f88cca80e315bc269842f00e218ec0858da915be03942634077892a13341758bf903a601dc5738abd043d01de03b8ee885d7133424a8cfb1c56004c07289a10e46087a174c72919990b3600782df07f61a2449f8055001e0b7c1f883bb036e193215dccfb1c5603945ba41b7801e0b7c26a826b127e370474b801d037606dc1fd82338d1201520f4ce3309fe23d4240862711e222f431688ee837706846eb8e39199601cc710802304663a8c13641b7801e135413582df127e370474b801d036e06ec5588bf90c163a540d281a314ba07a2135c069067907a65cb8b6904662f4a0ddc00f05be06dc558893f1b823a5c00e81e9034630c442782bb023e046c011823304d604f40888ea3037509ae00782df127e370474b801d036e2ac40f481a31862213c15d811f0236008c1198b9709860b3426a813b1c560ba4119826b1c6610b422880c101310ba6751827285770b7c1fd868907e20e3c26a893f195e051407883a300d20aec14cc2990c2e20aa166c2df07f61a241f8838f127e131425f861318ae326423e80f100d20a6415dc7b313c236b407f8ea3094a113c26e4299909e2ed43a0882510861bf42fc89d083d3086c74a82210ac2158c09d81d0836f003c54682df127e370474b801d09aa06dc0c581a3042a04f40a2811f0236008c088823313c236b422e81bb894a09ca0dbc4d5036e0b7c0dd811f199604b40e8c729104906ee26a8caf08fa0514034813b0aae38cc21141b7898a12fc686847d0a1e10120a3cd63001d049e19980e9065502ae00782df05d5005e08285f4801f02ac00b8b29001e0fc41e08e16802f005c05581470d12049c00783f5078205ec0db4147824e02ac00780171bf606ec5f583c102522fcc1f883f502de2f6c27284e9028e12e43098a5706920ba40f4817b0fee1f3c0e887de83d305ec3fc41d1874e21ac66041bb8376005e09380ab001e37ec32683c102522fcc1fa8bdb02de139427481470972005a0a3c3510576014c5c48c79017e107427d8478822b0d8441240ab801e02ac59483fb07e21a2434a811502f60e3c3e287bd0f8e13cc64d87410d4e309439881750f520eec3df8ce1028e1eea08ac80f015702ac16d83f1078a04540ddc00f02f61412055c0ab02f60452055c00f0fb6049c0078af70ff202ac05387cf015a1fc45b98e32836f1ee434587b6815702ac3e741159056003c09387a5022a))))) (q (q (q (ReplayFast.packedGroup 6 0x2aac5428285015206543bc82dd0ec102ee0078005031e062c0c880bb036227fc542824d1bb606de22f8ede836302ec00d818f03220e0c0c5836d063502ee00d818f031606445648a7d061a2b32054c18b032233a200dc0bb0eb606dc00d877701520f1c3bf800f000a14840c7818b0a261df42d5868b086e06b61f78ea68153006c3bb8e6d0ef6003c002818f0316064405440bb80361ddc736877b001e00140c7818b03220214054c7510c6206b404f8d1d13fd006e00d81b10ef60eec26d401b84f2006c00a875b017602a40dd800f000a1484289877d0b56166c51f41bb8eb606de0bb8dbd0e9506c60078005044a06b60078005031e1d44318809f13f106965fb80048347049c0c78cc6833f20540bf88ba8327344c0d88039022d057631c8e82829b34c452d8ec10369051e003811d1b8238e408089a8827720ac4188be7109d049e3e8878b001e147c28881270b562c52093c6b711a9045e12482730009045613a8d2100090276225858908c502060ef8ab4800b045c002881302fe22bc0408c4300a900160938813115204ec08a8147000a22b2040cc0b10a9001661b8629029622c426584930eea1dcc3b7877109e605fc4578c4302f61f2426a817510aa302c3898be5116a0e3c04280f109ee2f9c1a684a10e821d0c3a282ef05da17dc3538c250dd21be40ae8229010216dc04e80050d39051e6a1817f115e370477b413b902605ec3e488d31a85049e409817f115e045c3ba88550e1e3bda08bc1751025045608a817f102104563d988ae81f3243c0bf8830816f1e342d78786811f1d8c0bf874e8043008424a84d10242106a010c517095604540478117024e02dc08a802101f20484268849513d204ec1e582e4827718e43118519175210842634127816e04541738020822f2fa4183408f8c4604842688495011d02de08a86230a2e03e409084d10956049c08b8ca1016e329a093c11509a2188c76741179d7a329a08ac6230a2e048425581cb06b20d3c08a8ebd185d04560108115042229a208ac50b0242045401085a90c462dd4210855d05b2072c1a783590a36146428b85150956045c705830717ca00641f182410c661a4447b41178c4604840e5834f06b2146c28c89e906ee3a8c13a41158c4604840e5834f0a2e134425581151b22382c5f0411585c6008631185170a2a03e409084d109561254010864317ae0d441a78cd1098e222c210811506ee318a08ac51b0a32134424a8cd3086e118436f84a90cae03fc60c40218c46145c09084d1095612542d480210b8e309c705808f97ae0d3a010c0f9092a13440908623098e10845eb8cd10b52146c28c85150956008413b826f0116008c4f489cd024213441a78cb7011d008624a84d10242188c263842117ae146c28c84ab0cde0d3c08a8021022e03fc7514117824212542688623098e108428d85190952115c75180ed09da194c638402181423a8c22e8021095104562688121092a2f5c311834f06b216a4139837717622f82089c19313a903e6090816081ef34ec6c2843681eb34ec5e88436816f35a41a7408f816e08c203ec121149a0d2203bc817074a209a038c56d0852193a032cd2b1b8d0086005802101d220a202fc7bb00c2224200ec7fd0e5e02b4401400f801e36f408a805f00e21a2403e84f9183e12d425c84bb099a134c1fd801d07ea3b7c54482711bfa10ac536807b14320e3c04280770bfa1804047817b10560194421408f8fb61fe43a687ef037a023c2d8856d13ca157c4dc407d801e36f4480407780ee198a02fc0710d12003c08b8dbd02260b7c02f807d003a36d462f87b3021a2f8c03d8a1901ea26b407c889280fb003c038811305b60b7c03e811500be36f434487f90faa1f7c3e785b109ea1f6c544850480bf36f43448825101e1e946da8c5f0f66043403d80f700bd045600780710d123b8a03ec11305be003c6de811700e21a2427c8deb178e1a4c0a68267003a36d4086807d0f5a0c4c1ab83610fb501f63d28115062601f208bc00f00e21a2432e86350e7a36f4331811305be099c1348e6b104a36d462f810d0aee224c531411380e21a241fd407784ce01da061ccc50ae9023e6248d0080ef305c698407180e2003c34b8c5f003a37f403d8a190aee279c2b6884302f61fba038cdbd001d01b62b6893680cb076c1ae8065037a01ec4e489b50e120ae46b6828e803b2ca41fd4017955e2c640f789ca801f003c16f80170e6e01dc0474017801e044c0d082df002e00740388c0b07e20f140368495099a20b44f08c311c6629ac71082cd1926067c4d38bbf19a101c600782df07f6007400b800f022606b426680c3105a181414c406d834224ec1668e95052e01c446c401d802e01b40894017801e044c0d082df07e2005c6e088d3023a0f1449d847d0599005e00781130342007400b81b6803b003c16f811307f61a5426a826b1d2e00740dd4113811e003c16f83fb01571a54119407780ee1052047c84d00ef023c687800f0156068416f80770e6e023c26684950d2a20b47038d63076e0efc00b801d13c230c408b8e211926049420240ab811e343c00782df00ee1cdc6fd8695011e133424a8077001e0b7c00e80ab0226341c0a381d318d6049c0d281a3024a04ea0f4c5bb048104ee6188e331342101409d41d39772145c30e8dbf099a12542678e330816) (ReplayFast.packedGroup 6 0x1aa60168e36847708ec00746a794da006a254c4a9001d09b6669826c87972e4400d42ff9bba006a111c3cb1c920abc1c3822305fe0a5a1e0c1cb12250d361e0834c8d470e74392469d857e197a13bcd3b04ed19be48f80610fc519b6236817f16bd19ae491817f1085196e32d885e8cd32494490465b91ae220a328c845090a2102327cb670f9a1eaa325c05b0045190e190844e8c832d6c2a446318e520c5408680e919f5181e303801a83c7078c648446d88da1d7a1efc38107bd094e4b2898504a625c2126c96f130a09344b2462f82ea20e2316c00f0c4f2d8c3254621842e0b9230ec2cd07150d560bf835510550d7e0bf835f0f49186e4c684c68aa7014c391448b8aa6122c2df4619959e2c741278a0881ff03fc011461389b611a202fc11300bd18262a183ce8c0b150c2fb457f8a5e15fa1e6cacb07120f346a04533925638ca121c3d706b9029612180a48547090c1514301848614ca002c30100090576121815c829b090c0a645f784862e6212bc24304ad064e12181928be7090c68f40f5848603d21cfc39f000904661218118801f003c00245ed84862df20a4c243029117a61218e3e8bcf090c61c45bd848618c22ddc2430ff516e612188708477090c11d45ab848635f22d4c2431b01169e12188e28b4b23b4002422d848608b21ffc24307fd16861218e4e8b2b090c396458984862f222c1c2431c8d15d67088004867b0cf400244b3848612ca2b8c6ed000915be1218bee8ac7090c73b4561848617ca2aec243179d155e12186f08aab090c781454984862d3a1adc24306b514ee1218f048a57090c3c9452784863b5a28fc243180514661218d848a2b090c36a45138486372a288c2431b2d14161218e9c89f3090c71144f784861e5227ac243155113c612186e089df090c6d044dd84861a8a26dc2430a91133e1218bbc89933b8c00244c58486348a261c2431d8912be1218cb88953090c6c444a796ca0012250c2431d1111f61218e8288f3090c2ca44638486304222bc2431bd9113e1218e128897090c6f74443848635fa21bc2431af510c61218d82885b090c68c442b84863292214c2431a25107612188588837090c52d441584862d4a205c2431699100e121866887f3090c5a543e784862daa133c267000906e612181b884bf097c002426584ca0012051c0a30009096e12d80048143028400241a1834200120d9c243036506d612181b485c3090c1704239848608e2171c24305c508fe121823e847b090c11e427784ee0012136c26d00090f3e12185aa85b30b6400243bf9cbe00121dec5a90009049e093800487770bbc0a043b1876e2fea1d7c02f006e26ba175ca430cf228ea052c7fb014a0b340458388828f0bac0a3838c875b047462e814104d603f40578c0d004509164b78971048a259204dc00b075e2a040078005075a026c69d8ae503f2077c69b8d79154d0eb61d8800f000a026c00589a319a634ec5d9800f000a002c04d8cd31a760eb46f743b1801e00146de8e87013e1ce21d7c697001e0014168809b001e00140058cd31a76268c4a383ad87f236f470b43ab98be15da1d4ca19142107ae52a8dcd128a091c528849f15a9005e00b81eb04062b02151c8590a8e35f409e400b8316003c34b8c1f1dbe3bd41fa83fb096a12dc25c84bb08560ea41e283b905560a8c2b2800b0cc6197c31b830280173bd40c58543036a0afc004800b0cba05642c483028753003c17043a786922ddc1908be0874b0edc5fd8eb9137d0a0e35c828286030684194425581da0dfc6e38300835f37344a2825514ca2cb424f8b3e824f049c0d740b3824e02ca1cfc1271d450e360938b0086db049c3894361824e23ea1aec12710ad0d5e093880c869b049c2c14345824e34d21a0c1271c490cf609385a08677049c1c6432d824e320a193c127196502d609380b48637049c2dc430d824e278a181c1271c590bf60938bbe85df049c6ff42ed824e2e0a175c1271d210b9e09383ce85bf049c63942db824e3932092c12702490b3e0938c7c859b049c5cb42c1824e110a15fc12718910aee09387108573049c30d41cf824e073a157c1270c810a6609385a4852f049c2934023824e008a147c9df0b9e275a13acbc30f8218ec713406d80da228a139c7ef0ada1f0a138c619105509be59e82698ba62ce212bc5131c75092612481f9106d092653981ed150d02065848081151d090651e815f164508ce5a48ac303da2c6a118ca8f10022baa117c56d108508a60078ac683ab0abc0ea40f7801e03dc002421f86ee0fc210dc30b00a907be18580aa835b02a400781ad0009074e68184ae82c733c4533816316b906f613282051b0106ee1f7800f000a39f43548a96836f2a5c12b8b408037065400d41b19df6001200dc01b0f1106560bf87548177063c0c589cf19a60012054c26f086e001200dc0a9003614940c585130322182418a40a98152006c0c5819101760fbc18a85250a2620f205dc00f000a063c0c58cd3036e10da054c01b0176063c0c8838318561e14290851b015217043bc81b10b622b72054c18f185606340548d2d057e0b042398ede815302a40c781910706003c002818b031a0b743b08195151629cc19d852b0f0106c60c7819107061e14290818d0a3617043bc85b1164e0a1455c40a9831e06441c1800f000a062c0c68af51592)) (q (ReplayFast.packedGroup 6 0x1e6a0b7c3e906c9044e052854300be0844007894d02562672086c0a500be08444e340a581aa044c08683ef014a04342a18051001e25bc4fb812b80721af2052c0a514060a142038a0508b6037c50340a588be118406f8b17014a2c4a089c10d00be0814556410d822603540864113826e017c0ed83ef07d2117c2308ccf0616044c022811906d21b44372828901be2d1a08cc339141e17c2089cccf0616118422f813700be08140ed83e906d21b44372828901be2afa086c05f040a076c1f789f3026e283402283e9017b0ce42f880b98d7e1b4c1b340a5850a101a040c4110456042a03ac0e70215017e007801705c10146007801708f2062c1f7869718620984170890500be02f42348211180e06a4208823900a2005c060887480bf11e4366861280a32d744cd82fc802f005c24083ef00a201d402f8697090e1224499407581721d940b784e90255017e02883ef0c8e005c24089e10c0e0c346e280b918621224243883f02f61fb2028c0170902122461884ff09aa21fc0bb87ee809715e40bb8272802f005c02f80510096046416e81931862116c03d827900ea111c4eb89c703da26da03ac07b01aa26c200bc05105ba005c56b89d4802f0b7402581190326005c223405f9862003c16e8119009601443b5845f0b76316402f803713aa1a2403a81130f321a544f0899903de043203ac2dd0aed017e007804b08b2117c2158a590096003c215811907de2dc4163851111ba117c02882dd0b7631644ea876b00ea31ac3948c3117fe017a03ac5110b7a0ccc03a84c1097e126427180a5114d01d62c286bd0aba142c33885be80a3003c16e804b00a2046403a88330102111a0c9c00f0d2e17a45e64075801e0b7402580510232092422340518f82168409e404b82320b741f7800f0326062c20a81d70836012c15183a7028e2f7c0da850b0a1a143c03a8051001e046416e819300960a8c0eb841b17be06d429e8075053e08fc1c682a1074a172458643a5801e046416e819300960a8c0eb841b17be06d429e8075053e08fc1c682a103da172455c438d9426031c51e423f847e2ce41c681ed018e28e21c6c0c7145908fe50f8a0b03da27d2028c11907de1a5426a862509fe11a424684e1089a16fc02882c680eb003c0c982dd03ae106c02582a317be06d4286850b082a04641f7890511ba10ac03a4233961607b455b404b83ae0b740c9800b001e062c025859b0466240c1c6803d0066046400781310f4e027c4654233801e0b7420a811907de00e42d4890511ba10ac285850d00eb0b1c2268695189616fa025c11903ae234416e88950326075c20d800f05ba105408c83ef006616ac221807b00ea012c024804f0a1614342878547046610e434a8557091e1ecc69485bf12c60b1c263823f074a189220dc2dd001e17cc2b184f10016026c0f7884d0b361bc2120c4c1097a126c325419383ae003c08c82dd032620cc431824909ea237a0c9c11905ba0fbc0078115116e212443b86970326075c45584dd1c2a05b466e829102be07b40fc88870b3629e20ebc2dd088d064e00788b705ba30c403d8577052209cc09b889882db216c51f411983260a9414d818d05ba0fbc0078697186215dc08c8115052201b42cd8b25147e057c2bc830d05820ebc139411985ba0fbc0c986970d2a1ba46188119001e10542ab8577054a0a6c0eb846909d205b420d859b00da186412089d7026e1ed220dc5770de2385a0ebc2dd001e06f426985bb0a16075a08cc00f027a13dc08c82a30a160c8420d46f1967224444ec46e985360b74618886d1bc200cc08a419385ba1ba43788c3103251bc600786970bd11ba637482a510e91bb64d989ea8dd32eec16e876b0dd230c443646bd91ba02245ad8655096516862a1803d036913de26a81931ac232645348b9a89a70b74005800f082a37cc01c85a90be6143428783a50c8a14ec46e87b31c8220245ad4239892a08e2262c6bd103111f657b817b10310b4623c8b93047311e423e8bc10471094661881ae83ef027c50a41af8bd214da055c6ab1045026e41980ab013606bc37884d300f506be04d8563035e1bf446f41af8156026c2b185e91862224c3c1807b187636c43448193010204320c9c07b009a35a46dd81d6821b015440540ab8136158c41981ae8137064c055809b021a09dc2c5851f035f30c44498d36821b160c13084db098a16840d786ab0f6623a204dc193013610a426285c709ed026e05586ab05a2026c500810d1339026e128809b15ca270c0fb888e85a32a044f882d10136223a086c1f7026e223c6de87ba81571bb40c98783021a1c0c098879d01560fd4384c29d05c11c0e2d08c81115621ec14d8d64821b1e0c37687bb101602ac687810d02611bf661888928ddb064c170829b023229fc45588508327064c3768a69027a046408a86f107fe17a46188b5918761e0c4ff8bcd07de224c3b6838310f62232378cdbd0f05134e2698c1f0f051bb6618857711261bb42d0813114c61e72376cc310aee1ba643d84468dc3162c25446d5805e00dc09e46cd8ade002473d40f7801e112c07b46c782ba197a0c9c19304d91ade4308175104515860078d9b0ac209da0cfc815033e02ac0bd8c3b0f95185e30b87908d5705fc412401780ba005a291c30b1cd5120e24185228be307b43d7422d845a003a1efc5f107bd) (q (ReplayFast.packedGroup 6 0x138c0cf896f03261074330898512ea25fc4c08989035608940dd81bf129a109c203889d040a25aa0dfcc3112ea2cbc4c081bb0422111a0ddc20303da2534436896a835709945978981092a30c45bd897f122a246c2138649129a262c10880170f05067e13280390316096404587050a2a1434277824083272cbc24a8c3116f612fc2608975101225fc4b989810a8e387c0de8dd5129a23141a7896b084e0cdc3ec418989ca138c1c58387053a1f720c3c42904cd05be25e84bf02dd05de4aa899312e105be2b28cda82c725bc4aa824712e104fe3d987e502fe1e8a020cd61035600e4020803d034e04fc0ab816312a203544ac4163892a1ecc0b1897b093e04cc18e895702b61e720b1c94912a5055e24a8e62827f25d40d3803d1ac2310409f835f092a1e7c4af413f8d561f4a096c1bb001e24c409682ab0b9e1362096c0c11c121bb2095cad9048e2baa08cc185030e062455041139426174c50b410d85422f52083c0170476387474a40bd84da003c6858041007a02e60f587b2814b188c7338564803b005c007826d003a01dc32c846108c6161c122855d1b7e130a04ec4b30caa2e9a03bc00f003a005c34b85e9007634e4028cc310a6d00ee01d801704da117c6028567186204fa01dc00f002e09b422f8c0508c236b40c98d390b7614ec01d8e4118b20ccc21e889280770c2c18a8ba50e510076054801780a2011400b83ef0d12003c34b869500ee00742de853b09f2027401d80a500b213542668e411c4e0152052c4f9014a05b201dc08b0fba2dc42c4850d007636fc6dc8054814b13e432d805f0b362dc459283af0daa057c3d8409d808a0fbc34482c119e234f401b8dc700a901de0078077186202362468d4513c2379a03bc5e9170a351202fce0902d900761f78017008a014434b8695003a0e1400784f90db230c40a4805f007600dc6df808d013a02f46788d3d00ee21da04ec6110b3626bc3278a46811b266426186311049017e00e800f1862052436c84f90b7614ec2de838505c223741608089011a18442cd8b3d07fe17a402c845f08c206bc25a84cd187a027410e84c3021619140ec8ebb03a1007600782e10daa135413580590d063a040078b71003a05b202cc45f09fd014600b83ef001e014434b869504ae17a402c84d5061a38cc2e180c100be1b6400e8a4080bf014434b800f020e162c231801705c2016426a826b0bd20fbc0228695186238cc2e180b903b2095c18680c1025e06bc0ed81ef021a02944c083e912d625d44ad805f12f90436195819f11ea1b14472410780b21354028800f0d2e17a46188e3307fe1a5434483ef002e011417085c3017218941b9826b04ae06bc0ec821d00de008c211830d0182399408384e502ae0154263812d0be902e6007825709aa0c3471980c10bd20484730834906a212fc05280b8820f030436c88070e5e27b4512824b146102e626c828b0db205d442e40a58b160f7c1ad405980a230c40078697002e01141f78059014a02e42b789a7175621d205ccbeb07060ec46828631199902961f7801700a21a5c02c800f05c2112c05284a5099a278428884631bf238cc22d81071b7e2ec41a68349018202e4105828d01aa03344f540a580b20144007869704ae1a5400b82e1014a27f40e48d45021a030405f800905750436007801705c202941058874817319340bd87ce814b003c028869707fe01142618523002e112c1f78c3100b206bc170821d16ee09d4719819f1d160a2a02cc051001e1a5c2f483ff0d2a189461881af002e0b8402283ef0d12016410e8727098609d431882f480b317a41ff862504ae076402c8057000e004c0298b7502160b04261833305d1019e63b81ce80a3014427d86950d2e0114033801707de02e400783ef002e011408a80bd0d2e240c2cd80a4817b11e4295899b07ce058a052c00f002e019c59e8695180e029205cc115031e003c170830d04d62c3c60388730cb6166c59e80a583ee1b62033c0170d2a301c1c2405f808e0462028c00f008a005c08a847908cd011602f8211008a271c1f7805100be02941088045002e26f405c800f042208144db854f03b627644e9824f06720a144ce81c100721afc369816f061612bc2aa850f13ba0c7418889ab138a172470580e9060a276c1738c22808b019c1f7805100be029405c8205001e01145858b03155a093c1428a01080e2c1422e85db160d0116052800f00a2019c1f7805f017208140ed8045156e093c4f98039019a10ac5144045826e003c1f48045004e02f426d830b0232349c592845d0bb62c8205ec3e9017a2c7a033c3ef00a2017c05c820503b6003c1f48acd15462b4c09b8045023217c418586bb09b61b941448ad4804f109c144802700cd02e610282110426076c59189d715b20fa45848ab5026e0ce40228285017206fa052c05f0422084c05289d701aa02942a1805f04260144007810d12de04ac4fd410d814a017c109810d199e284a086c0a50a86017c10983ef001e069c0868a1d131a1af2086c05f034e0c2c08680a50a86084c0ed800f07d20a140898a0912f21af2089c045026e0ce41b18d55037d0436052805f040a084c55a40a580be081410880a5136e029402f821100a226f42a7810d014a017c10881db002e0fbc007811313a60ce414281c10d7e1b4c0b7830b089e04f409889ab02b6) (ReplayFast.packedGroup 6 0x3c1698aec8023010c0138011002e003c1f8801d0b161b8469586970986182428283310135007634b801d002e09b42a1800f02c6010c3d9802700b2130c0f584b3017a01d2021c00f0086162c03683cf08c61032036c00f002e0044021822d092a1954527852706f60fc2021c00f003a005c13689e108b6155a013c043003a005c013800f0b2a09b404e80728087009c00e8011002e003c040826d1346162c11686971862182c0d783ff152a34dc02184eb012a0d6c3708e010f66224c2fc806c8087003c02f804309d9027604a81068103003c22b844f1db501ce00e80270022005c007826d134608b427680f30caa0ffc021c12d06fa0fc2013c697003a005c008800f01720414261832b04c2009c128809c804f004400e801707e202e40808105001e130c19582610a8606d43028a550c1215ec2c3807303b603f409780bb0ace044c040843f15d2270c013842700861874076408188b60202039c1db061604bc00b80bb001e0fa4034844300e6081c30e809d16f6046429480ed0ad2044c09585e515c5044e08982470ba62b72095cae907fa1424367836915c903b61c7800f0d12245442189370db605d4042887e8173003c1ff8011197a16d4268845b09fd02760958a1280ef0cc400d401d88be13fc25a800f00ee007401c85430d7901de00b8d8e80a7014c707405998622dea008c05901da00ec00880390322022401185bb001d0166008800f007601dc3218d5f08c2150c3d988090139004634b8059001e00ec05c841503a60c8400b860907fe17a4130858702c6115407683791d7e0c240ac833f002210046188c89133d02e601d81d3095a0c8400780770171074e01d800f00ee115c685844f09b602e600b8261017101de20e85eb0646196430784db03a500ee00b800f007601dc13682770b16196423141078dc20fc203bc01700ee0fc4131801c80ef005c1f880170152022c0078253007608a41bb8b9d0a2617142c9851917620b1412a8bf48077087c00b800f00be1a5c01d8c0508be09b44d183df0e560dfc293403b80ee1a5c10f8017001e18c461881af013600ec69c409b8d2e003c61881af002e0fc42f482630b16041c04d40778666087c00b83f1094a34ac3708076843f005c054821f002e02a413b800f01ee0c0428e8d75116503fe07f84d104d5024e33983dd012508e633a8e2e820700f4320405f8d2a017a07fc10301fd08ae0ed82e484070d7c41c41f786aa20e20f7c71d109507b60e88054804314fc32c831b05723bba00fc5ff0bf6008414b400d8322003400f832e83af13642e7893083a33bc420b817b039320e4346884e8383317c626848d18e22e3a0dfc45f0a0506f64c689910b92263a0c7c18b031e02a20ddc487124d06ae2438489123d067e3488de88327135437f41898cbe18e42504169823a05a41548c4e830f00e42a4842b146904fe14f8114826b21f459e412d88162e3205ac07b08da275202fceb300be2192059ce4b00da275a02fc135078e02d4096850d0166302c0078503091a017a09ac3fb07860f1c096850d016631fc605800f1b620b842a381a904220fe46668e8f02620c5c3e782250fbd02ce63f800f01660fcc41d40b5825a30ec2a1853f0a1e31fc2918c0b1dfe02d2096c00f025a003400f801b05fe30ec09a82571daa042a09ac18b031e003c2de8114825b31fc605800f026a1a4c6108b7f11fa112c62f861f07f63b7c246845f185204b42778874826b0fec007813f026a06240c381bd165e0d5c28041898312317c09a800f007a30ec09f8c0b0d020f1c687850318f630a4704800f0c8219344f5809f001d062633d8864830f317c33f8c8b1a1e2dea09ac0b3001e04fc09a8114827f0f3c2fb863d0cfd04d60598c0b001e21941e38503091a117c02fc0c100bd02d66988ccc816731fc007842d0d0a0f1c2dc40af861e0c4a04cc6ab0c7e02aa02dc3f500b3005c1f840458092008a01ec495008a1ecc618803d00b2084444b8b5080b3358401e8495093639040228d61092a04c409f403d807a067a020c205054e0b9201ec4b500b212fc260826700821684102844f06420d3c01e87c10316138c0c48193013217b4267897d0d0e02d2020c267030e016c02087c1129612546188b7b12ee099c2a18b2f037a25e44b482e304f2101a02dc7c104ce062c270849b097a016c01c845f05c602bc09a80b308f504d60228495186219a40bf8650815f258409a89d480b7099c020c78300821f046ea81a704ce0b8c31382050f82062c271849b09820cec057805a80831f0413385430081061e3e08dd5008a125409f4041830e01040dc405b83260262022c4b5008a06ac272805b0f82375413384e309c2130431381690bda299a022c0450a0106ae02d803d0f82125424d8d61021502d6272849b09820b8c05a8394813313942708098832708141098267097a12fc24b842d0ac9062625f84c104ce113c19085a1040a0d3c109841d09ca138c25e8d8b07162eac24b856504c2327432e405b892a126c02d81890325026604c8240832712546188b7b00b6064c1918808832712546188b7b033e064c404419f892a30c45bd8cba832715541324189807a0c84088405b89c212546188b7b08d2064c132803903161394271849b097a13041c5818904b2022c286802309de10ac02d419384ca2cbc24a8c3116f6)))) (q (q (ReplayFast.packedGroup 6 0x24412d8b0f02ca2854018802900062992018c0910092261401881a301c603a457c833705e20dac0f4400381e204cc0ad80fb0156038c001832903c60cd43854035854a0a7c55b828315b500060168a91161600040f881f903be00ae5768b3916f22ada000c02d11ce276458580c500922a440658a6505fe00ac00085cd008e0c7c0ce8b3f0a6a2cb421a8d3f006a322425181a302360502023c8e713b200b41078ab71522299401580c5166616b435686b30d721a941498b250566107c6f88047008a036c50a404782ce299407180ef01f60ddc0ad8513142a038412d8aec80032a440658a650056239c4ec85ad167602a404f8001042e1ab43c1804681972c2c01688e713b201245488031019e2ce408386ad019602a404f821700f21e0c21a87e88197239c4ec8031005a0314024820f03462adc07180e915f20cdc0878aed1aee1aec06586cb05e5043e04f829f0c41041e0678b3911ce27640168b0b16662a4435c8001041e2adc1498b250566175c576809f0c41000636086b9005a2b6c054809f16f2085c55b87830001033e2e88b3281972a440cc819d0052137450a40c580922a4418584e70632006c532803101d2068c0228114808f2c2c548819b1742065c5968b391b660c6421a8118805b28fc0168aed008e033c4ec407f8d5e03d422e8b2d161614d40ce83190b122992023c02d15da041c03f802f005a2bb451f8a91018a2adc02381dd05021aec35780cb01eb066c07940cb805a03d2062c07f005a16b46a38026805b01fc51f8a91014a276401780c504b62b6c04186c30d621a7c0878b3301962adc6a38de3167210cc585852d165a07e40168b56821f02944ec807f018a096c56d8a3f0106174459c82170d861a7c358802f1522043c2ac8de3086a2cb45e58db30d51043e51f8ab7019722e414a40c58b5a02944ec809f0f06031410b8b3a818b02944ec807f147e2a4404f845d0f062cb40ed820b161600b429a8ab7052a2ebc35d830b0632139c3728a65038e127420440a5947e017406689d880ff28fc50a80cb018a09dc03f82171c2901fe5488b39120e2854062811504ee01fc105829b013e0b9203fc12b165a0ff45488b390a5a2854014807f022a09dc0c185ad156e011c14a8baf0d760c2c357869b1742038c0038783161636cc18c84e714ca35045aa803106fe328c1c08377014a04b4171822305be01a408785ff0d3104b659c88c3168104ae5488b390a5a28540148277161607e409580c5818a2762095cb0b152200d42198de3156e2ebc18c8db30233151453240cb947e2ccc0658a14822708cc59c4109919a2ada083c5d716650406218825e81ef07f458540ed83fe2c2a05dc1e704022adc6a58b38813f0044003830b00be2d0400782d315da027c62f8c3b0292276404a81db05ba02ec59c8213041a2a4455b802501da0e1427c8b3d147e17545d78b330a6a03ce22e8b2c81db317c40d8c23134902ee46185dd070a1234599409f80be003c1698aed1682285404f80bb01aa2764108800b103102ee08a800f142a027c1698aed01760a7c06bc0c7147d02ee08a805f1682003c363881881730b8c2cd88cf044a0b2c562844b15d902761e98e4905d9025e2bc81790c5d005e02e81db04fa1e0c00b80959876317c1d4406d823e1c640a1404b82121b7c0884045805e021c02240378a2e143c15f83be801314fc03a4007800e20940048dbd000e05ec3ea4009800e017c03640078022012c02f800f010200dc04a81b9036613bc003800905ba231c43a8a75103602fa04ac0370022343c025805f001e025c305815719de183404a8edf0c6a317c28b8451091a238445f85bf0136149c1bd805a8137075c36b4097802230ec318403781160254007804b095e004418a8729006e2d8204ac0111a1e012c00d860b0c1a145c34e408b802206fa040c01107f501d62c583ce8097004402f804b0a8e150c331853d001e136c2c1850d0a16313461d85bf0b961ecc03685f903e9012e025853f002230ec318805f0096168c036c8f511e61a2c17a404b8022012c0364073853a016a025ccc50a0212d4025406d8a1601b42a5807308ba140a039c073001d01b6285800f00da01ce0db88df022a09dc02f810d118501b6687850d0a16017c00781c10b7e182c6cd83011d4e230c148404b8022317c61d805f001e15dc02d83fb003a085c0d688b7113204dc57b40438d5623aa01dc02d0385007628684a9012a025c00782d1172613b41e38e0c8023005c1f8801d00da0ad41e2804b001e00ec2218011002e010c34b88668087010c007406d802e0fc400e80110096241400b8073001d012e00b801d002209dc01d808b0bce003a01dc03b0022005c03682770096003c11083f104320ee41db85590b760762025c03b0022005c0368277003a003c28c8cf707e100ee00b804b003a01b401d801104ee022c758800f01ee0f9c679404b803a004400b806d04ee003c1f8822900ea15cc1188c31009501d600782770daa03d2036c01d120a005c0078011003a01b403983f080db005c1f8801d056601b406b407382ee0b42036c9050039016633c83848087166c013c26f15d9007600e800f002e004408b80a913c211742ab401d8022005c0548059022e003c62680390856017c1f8801d078a02141c2827a803b003c34b801d0b36219a00ec011002e) (ReplayFast.packedGroup 6 0xd0c0e7405380920ef408a80a30152011c16c8c3100f2013c09c8c3b09aa15dc01d807d01423a640cf800f1762194c4a084bf06c20f841ca80970c35012661d84d5077a045401d807d08a6028474c81451ac2047c276839f0ca60f2a023c0530c6a18dc1de819f001e0f8c08a80a905ca00ec05180a100fa11740238191176234bc1cf81cf1b5a152c5c08e41042e3262023c3bd022a00ec03e845d00a618dc05480490182028c0238029003604445d1801f009501f64f08c051c8100a61de800f022a02a417280a3014200a42b84053877a0454054803b009203040cf800f07c6028474c80a3077e00cc5d88c05128236bc0234049877a01060cf802e80770ef4054819f005e0ef407380e91596039400981150152003c61880351a92010401d8047877a067c007839507c2074408a80a9070a00b41cc873b148901061de8115015200d40cf800f1862039c0748acb00820f8c31380e501fa3bcc436807c808300d40078c3101ca00ee16c8af31de6189a01ac01302461a0c09182a919d900ce46d810a806302a40078c0500620e141cc8b348063003c16c80b4805f30c424684491a8a38cc04682ad1ca100b6051864702fe30c400782c90cd6009c5178757109e39a43a9848909aa38cc3808847082600b440e839d046e1a8c23585690ad61672016c00f05920b647728243101e0e6c117878e80570e1400a851b1b461a9c76984230c4a13541f28c75098e0e0c1ca81bc8053180c01281210d4e0492012c2e5004a0d3c3118303004f06543c44025831a072c1814003914201240be81148003000c5768031004e000c5768001167a00a42398024805300a401780270006063c0008b3d005628fc0248045114235240a78491057a313c642402b800603445764029804e000c5768001167a285408b80c9056e28fa013c0030fea2bb2012c0d1147d000e04f8002802f0ab453a40038006005c4ec4003800600a200bc017147e000c0008b3d004a0adc1e482110229009600180251429005e016800380022cf42c88adb00062adc0c282c9002e1e0c0ed8027147e034c066828713b210dc017821105c62ce45858a910556153c2968b251382057c1f583390d761afc36e83b3076a089c6ed836f0cca06441ae875d0de6185401586890bbe2f64333402b83a22d02013c01700022cf42d38b3301be13744ec401780062adc0008b3d002e27640138b3301a628fc15680490d062ccc0698a3f005e1c7c6028c84804f09945488001167a164456d8027147e117459688b90a0d009e02482ad08e61a0a00bc2651522000c55b8001167a078406f80cd166628fc07a82ad08e61ad4373845d165a2a0c144842519fe2ce2001c001167a29dc4ec809f00060104052855f0dde1e5c08a400380022cf453b88e713b100060008b33002e306a000c00113b2005c06e8aec8003000400b85ad0076000c02480170066045c2d68ce7004d000e00b803300022bb40018ab7041209a2001ca3f15b6160400180010b5a15440158b9480670004019825f142a005c01a403b842a009a01ac0d915d900ce00080170b5a00ae2218026802f005c4ec8001019a035451f8a15010e2d4200bc001006608440158a1501ae30c43eb400383b6005c0018a3f000200ac016c0c71429005e5858001002e00e4576800303b616b44c281ff03fa079459c89d9156e04043508d730ab237846b382c309ae04842178347098d005e57681db0002062c08b801713b22c2c0ff81e516722adc2be8443009a1a846b9855903aa359c09082f7024d005e07b8aec8007076c000800313b2005c0168aed0176045a016c00313b200b45bc8108805b000c378401781ee2bb4597801704c9000e0ed8001009200cc03c800300562bb40768b39087600040ed800300562bb40768b39020200040198df70316011408d804900f2135c2d689850a7a2edc217843519a203f4263862b19ea374c2cb85ef052d00ae04f878304c9000e50a8003004b036c599400383b60004019804900f210ec59c800301da2bb2001c1db0002261400182a506ea0f046b640038002076c024803300f210ec0894001952200b4000800303b600944ec8049005609dc08a809f053e0b92015c1db19ce241c59c402583f607cc0f0802a8007000c13b80a915da063c000802d130a00ec01a8ab7004a01140184025905e11c4029802519d900d601d8035000609dc016804713b201fc70d4047800609dc57680011522011c6ab407f800600ec016818f15da09dc03f8b25015200044c288a108e2009203fc38f01ba27640228ced1c3500ee01a800304ee02a4000802d15220ac41598ab7164a00ec023c6bb0d5e03d201dcaed0aa209fc5854035805a000c13b8aed09ba00c606e89d8804b02440b28b9303d1000e00189d9004a00a606a8a14804b009400189d9000200b4548802901ea096c3568adb05062adc5bc873500a62ce40188b0b001e27642478a7f026e1f840bf87a08063109c0794029813e0b8a012ca91000627640128001005a09e4152829f156e04546ad808700fe1aea001c09f005a012400080031672085c673813f0c41000e0168b0b018a027c0008a9100061e0c2f682e304162c9414f8ab7022a0a4c35d845d0d5e00ec5964003952214b40168b0b018a027c02481990d5a1acc35c86c90d4a00d4172820b156e0a0c1498adb164a)) (q (ReplayFast.packedGroup 6 0x5b426781350ed216bc3f54025803e2a6c5b7401f9cd2001400980a9049a045400082e30036194c5ad855d0bce04f4517401b8cc2311c2e38635122e34c2009c0051bd2074475340018002007c32f80070026006c002401f800e0014000801f002618e431a81d11d4e1b5c32b8aff0a760c1a000c0010cb2007c0128c050c61000600f80010cc2171c31a85228003001405480070f0600041488217116e093408a8689003e004c329821b0aba080c0c981f68003001401288490bb60002012c689003e001c009821b16de009408a8005049a001c01082e309f6007c0098029023a05a40a084eb0ab900a6344821b040622da012c005000e00843c180130d12007c10d84fb0cb2195422f845b180205cc3958b6f029e18c408e8141022201bc64b402184da117c054401f800e004c0f680aa803707440df86d6802f193c0b6401380be004c054826d08be1c1a009c01b000a067c742859f00420b8a002c0050d22005a002c00f077a045400f8013004a028c002802906ba0ccc39480ab0d56297a014c19100ed009601283bd0152003c172402580260ef46238005003e003c0148627077a045400f80050026028c0508333077a311c00d80248053003c2ba87290d56313c35b4013803e0ef408a80a1015200cc16c802b002613540178c9f017d004e1de80a900660b6400b8653000a004c00f811501460284007802d0c4e00bc67683850b2e00a4194402d803600ac1de80a900660b6400b8689000a045405180a1001e189c016802f18620bf45cf8735035605ac10e803109ca14e427d8404805700ac1de8005022a003c31380a3001e009c160402b877a045405180170ca6007c01a8191005500d619486530146006c01540298bd600a2019c01f05fe003c1de811501520b9400280a306ba007c17f800f002e0ef408a86530146189c015c4d50775005e00785a503a2005a014c30916aa1804033402585fa05aa00bc3bd0cc604540e083bd003e0014595865f09c6198c0d885a50026045405180a10152003c6d28c5f171e33d461d862d004a05c46428017168600ac01483928057003c1cc802985b219b44ef4025801e04a417e839b0a3605fc2c780b7168500161de80050b4a045433181c118be007c6d28b8f001e07440548015001e191c5708b4300521d9c00085310e2a1c5c36086b1010629c40128a428053003c3238a99153e15fc2e48715153a1b04061808314f6289c1418025855208aa00ac2ab07090016009801f077a045405480250052001431983db0652371c72e814f069600d2002c029004a1a24009801f077a0454054800f005e30c4016802b006a06ac018845d09f600cc19a812907ae0b941cc800505fe0ccc19f8343073e194c30080150b2e0b6c66882170a9a26544b3896d132e253c29781c48067045405480351b8d00a6009801f077a003c31384d5033e2f841f040258026007c1de80a9022a00941de800f033e0f8c0078c3105b2028c31384d5194d009600f800f17ca02641de81150152007c0098691005e00d45f280af16aa18c200ac597002a0b6c0b78ad10065004e0098639003e0ef408a800f05fe0ca417c839f004a0e2427281530c4e315c26a806c804b007c00983290c720de429983bd0152045400f81a50992004c17d860106520bfc17c839f004a00ac01484c90d120ef40078627033e129c0168399130d00ce21084c700ae1592015c2ab00b100a6009801f06520de431c83bd022a250461883bd015213243448115001e067c01681ab006100961bc82ff023e37440a0813d00d60d14034804d0dc63b4456840138c72007c1de81150146006c01280130c3a03ac6578639004a05541de811509360d2c054800f006a189a012c1a5001e009431383bd022a006c1cf801f09aa047c0a040258c72054c1e6401f803e00941de8115015200ec00d80a307462e8c08880a1077a003c0cf8043180a30ec0e8802f08ba114c0258d9917620c3407f86e315f600b402a8768804b007c01d83bd022a02a4012839f0142028c17e80290066042c0d2832b006e381c19e840f116500a61de819f001e07441cf84d514fe3014082830d04d630c4017805d008a12041c78db7005a074433580f903de226c493892f099601c2012c3bd033e007c01d8115014602a400780150322148429283cb0066180c08e8a7f186200bc03c82d9005200aa00fc03b077a04540518047034a00cc00f845d1809007e1de8c4d022a028c01d8047034a00cc26a819f0152003c618807d0902007c688832515961394024839f031a368c01286fb10c6023a012c3bd022a00ec1cf851b0846148419285fd014600cc054800f027201e426382d9004a1892024c4d509921a2400783bd033e09ac016804f00fd007e1de8115007601f42298481189a028c02381a5006613243448639001e02a42558043149e006c166804900d22b9c029801f0b2e16b403fcc31001e0ef40cf82c9005a025c43c85e11a9a05d438d84b11069014e1de8115008e069426486890c72067c054800f1d5a26ec2ad802d15f6013e43c81750ed101261de8115014600ec02381a5006618e4255801b05de3bca023c03b077a0454051807d08ba011c0198dad0215011e1de8115007601f422e80a9008e0b6461885770146028426a8049027201e400a804f00a6012c1df832b0a9600dc31b84411166) (q (ReplayFast.packedGroup 6 0x1be43a2800302fe201c002881d092200240e4884f1192185c1384003800220e40bd87e709aa3144000883902f61f9c26a817510f200144678c311c66001c001800d125e16dc37c874511921ccc1a980f8800b0004002800b001e21e46188002801f0004317800b800a39a46188008800b0004007817f15360004007817f1436000400280f903a2003c0bf892f002623fc5f38743188a0044005802709aa301425583ad03de111c618848d000e0034265848280270004007817f004e0cb450d4011800207b2007c001004e20e416b800f002228bc009832d0002111c002884f03a204ec3a287211862000441c82d7045e17842d68d450e01004e00084d51072001407c884f072e074401383ad0d56372409d81f707d900462438489001a1064003400f80022dba006c001108e05fc493400b8002002c41c8e351435002e000817f030238d43d24005800200140bf8a9b000205fc1e88bdd1435001600088391cd23b9451740038002002441c80010012003449680010012286c7788001000e001439f84cb0016073426a849309e6002401388eb0006111c2bb856d130638cc493806305aa120c11b89d70bc61bac46785990b36137c23f84450146396a001c001004e047426a836b075a38e453f80b9170e233c0348be50342122407e802302a202c476689270006029c2d986f4800b00040058629029600240038495099a004408e8005187605843448e33124e009c47f847f119e24642d980ad07421bdc0078c250472154c6c98370802300240bd80010fcd00161ed81290009003e1758a40801b00043488c3b0012292a005c001001603e2002c4d51876313c0028e808017002400083d5149500260bf8009108e38c45174009800205fc0138009000e1a3c005881d0b6602b411b822f088e28bc26a811d18760c345f28a7f04d619e433b806f130e290426382cf0125002e0008009001a03e40bf868f004e0f74005847710560e440c08b2b0f4a13ec1b6400b80121a3c0bf8007090a2cdc0058391105604a41ec84470aee08bc598400d87aa28ba005cb2107ba19e440e85b3166900260bf884d0d2230ec5104007800219aa002cc8709ca08e2000c011000e001400780091b7a197c6cd8637000205740c48561080609e416e829f112a22ac4028e168003002400280008013001c0028009001e3a9c02f850109aa11f2004c00900b6003c67582d0801301cc0404007800a003c04580071876002c00680130b16002403a823d066610346954013801e17a402f8c5f000a004c2c285370135004e2f4851f0b82026a006c0050116002c006800f0bd2017c62f8c3b05ba2ff400986d71262026c2ee85850b7e1234699401398be17a45fe807b021a0a6c40d8863114a0ea444f8e9b1211003600783f7134609b400e8074801730ec003808b000a003c76a859f0002002c1fb89a304761b841688019046a0192005c0050002003c02d8c1f04ba0ee425a82d0800b004c006800f000a105400580070aae00542a181b507fe130c05e82e1002219f4007805b0772053200ac013001a00440078af1000a017c00584c500260034008800f15e2045c02f8007000a002c0c582e11032051c5a24013801e001402d8709010100360088c3b0022001400785a90a8e10c43b5800b012a317c03d80b2800b020400381a9000a016c00b808b040a084c01e803900be004c008818b001e10ac2a48089005e14040818015096e12e425d8565030e0abc006401780b60204108821300be004400381a7000a30ec62f8017002a006c57b801f00c20a3c4ed401f927224da00dc05b0102003c0088211040a017c01e801305a2001c0d38c5f002e005461d89df16223b6409b87ce800b001c0d4805b040a084c02f80110316307c76f8005091a0054568401789fa123422484cd0a81003602f800f09660034530858d1036196c23a8a3d14921764523401385ba0202006c00f0b36027a002c2bf000a17f432e4005857e0a6432f4001802600340088001000a006c6de8ed518be022c29d81490152366c0178e411132025416e8dc7026213e454480168037017c0064013801a017c002800d002209b46de8edf091a016c00a84d901360eac16e86d9002602142d985b102f61fca009c0c10dda05ec327400d8026168c0008005001a006c00f826d0dae05cc171802103a218cc04e8327127a1caa010c00d0a05007e00681bf0025006e0068503001a004c2d180050042117c17186d703a2009c1a0400d8026168c2cf8001000a1964348801f001a008422f845b09f612343c182e31b5a006c53f8021004a13645178a1b0ed10096153848b0439006e5e183cb06660eb431d400d802619640008029001a2f0c195801b09fd003601480250026007c32c800d09d2053c232803f14fe1294085400d8026195400f8005004a09b4171802b1a6605cc348865900020d2c006801507ae13642e889311a62145c028400d8d22004c32c8005004a05cc000865508aa36b41a5801f04da0b8c01587831a66167c4948c4f001a00b4094835905b500b61cd817f037500ae0a983d1071100a6009865906660002012c00500261964000853b00fa0cca00fcb6f1cd22a6a00dc4d5099a2e2a009c0a90082007c01280051862067c009824d01520454000878305c616f40d5801b1092194c27d8b5b075a179c44c866f019a) (ReplayFast.packedGroup 1 0x8a2f000500060008e31001900060018179000a000c0bf881d0b6600040018c05145d0006001817f000a207400080ad08de124400340018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20122 : (runProg 6 (evenMask 217) (s20122,get4 s20122 0) p20122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h30 h56 h60 h78 h92 h94 h102 h112 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u80 := (R u16 Z777 16)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20122 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5063 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1008,(R (R (R Z6992 u30 30) u92 92) u94 94),Z1008,Z1008⟩,(R u113 (R u65 Z1714 65) 113),Z2990⟩,⟨⟨(R u1 Z201 1),(R (R Z5295 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1155,(R (R Z7425 u30 30) u94 94),Z1155,Z1155⟩,Z2049,(R Z3260 u111 111)⟩,⟨⟨Z499,Z5670,Z499,Z499⟩,⟨Z1301,Z7709,Z1301,Z1301⟩,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z3713⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z6582 u30 30) u94 94),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,Z1510,(R u49 Z2694 49),Z4470⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5114 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u92 92),(R (R Z7073 u30 30) u94 94),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u107 Z1830 107),(R u107 Z3044 107)⟩,⟨⟨(R u102 Z283 102),(R (R Z5405 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1178,Z7490,Z1178,Z1178⟩,Z2178,Z3337⟩,⟨⟨(R u107 Z548 107),Z5755,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1341,(R (R Z7770 u30 30) u94 94),Z1341,Z1341⟩,(R u113 Z2517 113),Z3829⟩,⟨⟨Z920,(R Z6738 u92 92),Z920,Z920⟩,Z1583,Z2769,(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5159 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1094,(R (R Z7142 u30 30) u94 94),Z1094,Z1094⟩,Z1888,(R u109 Z3150 109)⟩,⟨⟨(R Z350 u72 72),Z5522,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1196,Z7552,Z1196,Z1196⟩,(R u107 Z2234 107),Z3517⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5860 u60 60) u124 124),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1398,(R (R Z7793 u30 30) u94 94),Z1398,Z1398⟩,(R u113 Z2554 113),Z3882⟩,⟨⟨Z958,Z6815,Z958,Z958⟩,Z1604,(R Z2835 u120 120),Z4942⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5237,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1128,(R (R Z7257 u30 30) u94 94),Z1128,Z1128⟩,(R u102 Z1988 102),(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5587,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7604 u30 30) u94 94),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u109 Z2322 109),Z3614⟩,⟨⟨Z750,Z6210,Z750,Z750⟩,Z1427,(R u113 Z2616 113),Z4270⟩,⟨⟨Z992,Z6860,Z992,Z992⟩,Z1621,(R u56 Z2865 56),Z5012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5071 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,(R Z6996 u92 92),Z1019,Z1019⟩,(R Z1756 u38 38),(R Z2994 u124 124)⟩,⟨⟨(R u65 Z225 65),(R (R Z5311 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1161,(R Z7448 u92 92),Z1161,Z1161⟩,(R u56 (R u8 Z2068 8) 56),Z3264⟩,⟨⟨(R Z506 u78 78),(R (R Z5695 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1306,(R (R (R Z7736 u30 30) u92 92) u94 94),Z1306,Z1306⟩,(R u49 Z2505 49),Z3735⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6594 u30 30) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1516 u94 94),(R u113 Z2713 113),(R (R Z4578 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5128 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1057,(R (R Z7086 u30 30) u94 94),Z1057,Z1057⟩,Z1862,(R u45 Z3115 45)⟩,⟨⟨(R u8 Z308 8),(R (R Z5451 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1182,Z7507,Z1182,Z1182⟩,(R Z2203 u110 110),Z3456⟩,⟨⟨(R u107 Z557 107),Z5773,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z7774 u30 30) u94 94),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u49 Z2524 49),Z3861⟩,⟨⟨Z924,(R Z6754 u92 92),Z924,Z924⟩,Z1588,(R u102 Z2780 102),Z4921⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5177 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,Z7171,Z1099,Z1099⟩,(R u109 (R u102 Z1918 102) 109),Z3169⟩,⟨⟨(R u8 Z356 8),Z5535,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1201,(R (R Z7579 u30 30) u94 94),Z1201,Z1201⟩,Z2242,Z3553⟩,⟨⟨Z618,Z5962,Z618,Z618⟩,⟨(R Z1407 u92 92),Z7833,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2558 113),Z3886⟩,⟨⟨Z970,(R Z6840 u92 92),Z970,Z970⟩,Z1608,(R u56 Z2841 56),(R (R Z4963 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z5255 u60 60) u124 124),Z175,Z175⟩,⟨Z1137,(R (R Z7263 u30 30) u94 94),Z1137,Z1137⟩,(R (R u102 Z1994 102) u110 110),Z3234⟩,⟨⟨(R u65 Z440 65),Z5611,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R (R Z7653 u30 30) u94 94),Z1254,Z1254⟩,(R u109 Z2326 109),Z3641⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6362 u92 92),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R Z1439 u60 60),(R u56 Z2634 56),Z4318⟩,⟨⟨Z996,Z6882,Z996,Z996⟩,Z1625,(R u113 Z2924 113),Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5096 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R (R Z7003 u30 30) u94 94),Z1027,Z1027⟩,Z1781,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z232 65),Z5343,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1165,(R (R Z7457 u30 30) u94 94),Z1165,Z1165⟩,(R u112 (R u102 Z2086 102) 112),(R u112 Z3293 112)⟩,⟨⟨(R Z510 u78 78),Z5715,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1311,(R (R (R Z7740 u30 30) u92 92) u94 94),Z1311,Z1311⟩,(R u113 Z2509 113),Z3767⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6618,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1573,(R u113 Z2720 113),(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,Z7104,Z1072,Z1072⟩,Z1875,(R u45 Z3125 45)⟩,⟨⟨Z341,(R (R Z5478 u60 60) u124 124),Z341,Z341⟩,⟨Z1186,(R Z7526 u92 92),Z1186,Z1186⟩,(R u43 Z2222 43),Z3491⟩,⟨⟨(R u16 Z576 16),(R (R Z5799 u60 60) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1358 u94 94),(R (R Z7782 u30 30) u94 94),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u49 Z2529 49),Z3874⟩,⟨⟨Z930,(R (R Z6784 u30 30) u94 94),Z930,Z930⟩,Z1592,(R u56 Z2796 56),Z4930⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5195,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,(R (R Z7218 u30 30) u94 94),Z1107,Z1107⟩,(R u102 Z1972 102),(R Z3184 u30 30)⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5550,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u56 Z1214 56),(R Z7595 u92 92),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u107 Z2272 107),Z3582⟩,⟨⟨(R u109 Z659 109),Z6022,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1411 u92 92),Z7849,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2588 49),(R Z4138 u78 78)⟩,⟨⟨Z983,(R Z6845 u92 92),Z983,Z983⟩,Z1612,(R u56 Z2846 56),Z4977⟩⟩,⟨⟨⟨Z183,Z5267,Z183,Z183⟩,⟨Z1144,(R Z7401 u92 92),Z1144,Z1144⟩,Z2026,Z3239⟩,⟨⟨Z459,(R (R Z5635 u60 60) u124 124),Z459,Z459⟩,⟨Z1275,(R (R Z7658 u30 30) u94 94),Z1275,Z1275⟩,(R u45 Z2336 45),Z3665⟩,⟨⟨(R Z776 u111 111),(R (R Z6458 u30 30) u94 94),(R Z776 u111 111),(R Z776 u111 111)⟩,(R Z1489 u30 30),(R (R Z2675 u120 120) u124 124),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨Z1000,(R (R Z6937 u30 30) u94 94),Z1000,Z1000⟩,(R (R (R Z1672 u80 80) u92 92) u94 94),(R u113 Z2937 113),(R (R Z5039 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5104 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1036 u92 92),(R (R Z7007 u30 30) u94 94),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u107 Z1815 107),(R u43 Z3019 43)⟩,⟨⟨Z244,Z5373,Z244,Z244⟩,⟨Z1173,Z7473,Z1173,Z1173⟩,(R u109 (R u107 Z2140 107) 109),(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u43 Z532 43),(R (R Z5740 u60 60) u124 124),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1321,(R Z7754 u92 92),Z1321,Z1321⟩,(R u113 Z2513 113),Z3823⟩,⟨⟨Z905,Z6694,Z905,Z905⟩,Z1578,Z2734,(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1089,(R Z7133 u92 92),Z1089,Z1089⟩,Z1881,(R u109 Z3141 109)⟩,⟨⟨Z346,Z5510,Z346,Z346⟩,⟨Z1192,(R (R Z7536 u30 30) u94 94),Z1192,Z1192⟩,(R u107 Z2229 107),Z3498⟩,⟨⟨Z593,(R (R Z5815 u60 60) u124 124),Z593,Z593⟩,⟨Z1365,(R (R Z7787 u30 30) u94 94),Z1365,Z1365⟩,(R u113 Z2550 113),Z3878⟩,⟨⟨Z934,Z6801,Z934,Z934⟩,Z1600,Z2828,Z4936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5224,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,(R (R Z7239 u30 30) u94 94),Z1122,Z1122⟩,(R u102 Z1979 102),Z3195⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z5574 u60 60) u124 124),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1228,(R (R Z7600 u30 30) u94 94),Z1228,Z1228⟩,(R u45 Z2300 45),Z3595⟩,⟨⟨(R Z665 u78 78),Z6094,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1416,(R u113 Z2605 113),(R (R (R Z4180 u60 60) u78 78) u124 124)⟩,⟨⟨Z988,(R (R Z6852 u30 30) u94 94),Z988,Z988⟩,Z1616,(R u56 Z2851 56),Z4993⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z5274 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1148,Z7407,Z1148,Z1148⟩,(R Z2043 u111 111),Z3246⟩,⟨⟨Z478,(R (R Z5660 u60 60) u124 124),Z478,Z478⟩,⟨Z1286,(R (R Z7701 u30 30) u94 94),Z1286,Z1286⟩,(R u45 (R u43 Z2395 43) 45),Z3684⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z6550 u92 92),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,Z1504,(R (R Z2680 u120 120) u124 124),Z4378⟩,⟨⟨Z1004,(R (R Z6962 u30 30) u94 94),Z1004,Z1004⟩,(R (R Z1676 u80 80) u92 92),Z2965,(R (R Z5055 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5066 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1009,(R Z6993 u92 92),Z1009,Z1009⟩,(R u113 (R u65 Z1720 65) 113),Z2991⟩,⟨⟨(R u1 Z206 1),Z5296,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1158,Z7429,Z1158,Z1158⟩,(R u56 Z2055 56),(R Z3261 u111 111)⟩,⟨⟨Z500,Z5671,Z500,Z500⟩,⟨Z1302,(R (R (R Z7733 u30 30) u92 92) u94 94),Z1302,Z1302⟩,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6583 u30 30) u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1513 u94 94),(R u49 Z2700 49),(R (R Z4544 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5117 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,Z7074,Z1042,Z1042⟩,Z1833,(R u107 Z3045 107)⟩,⟨⟨(R u102 Z292 102),(R (R Z5415 u60 60) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1179,(R (R Z7492 u30 30) u94 94),Z1179,Z1179⟩,Z2195,Z3359⟩,⟨⟨(R u107 Z551 107),(R (R Z5758 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1342,(R (R Z7771 u30 30) u94 94),Z1342,Z1342⟩,(R u113 Z2518 113),Z3830⟩,⟨⟨Z921,(R (R Z6739 u30 30) u94 94),Z921,Z921⟩,Z1584,(R u102 Z2777 102),(R Z4915 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5162 u60 60) u78 78) u124 124),Z88,Z88⟩,⟨Z1095,(R (R Z7144 u30 30) u94 94),Z1095,Z1095⟩,Z1889,(R u109 Z3151 109)⟩,⟨⟨(R Z351 u72 72),Z5525,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1198,Z7553,Z1198,Z1198⟩,(R u107 Z2239 107),Z3521⟩,⟨⟨(R Z615 u92 92),(R (R Z5861 u60 60) u124 124),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1399,(R (R Z7795 u30 30) u94 94),Z1399,Z1399⟩,(R u113 Z2555 113),Z3883⟩,⟨⟨Z959,(R (R Z6820 u30 30) u94 94),Z959,Z959⟩,Z1605,(R Z2836 u120 120),(R (R Z4949 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5244 u60 60) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1131,(R (R Z7260 u30 30) u94 94),Z1131,Z1131⟩,(R (R u102 Z1990 102) u110 110),(R (R Z3210 u94 94) u110 110)⟩,⟨⟨Z406,Z5591,Z406,Z406⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7634 u30 30) u94 94),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u109 Z2323 109),Z3620⟩,⟨⟨Z761,Z6218,Z761,Z761⟩,Z1434,(R u113 Z2617 113),Z4274⟩,⟨⟨Z993,Z6869,Z993,Z993⟩,Z1622,(R u56 Z2866 56),Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5075 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,(R Z6997 u92 92),Z1021,Z1021⟩,(R u102 Z1768 102),(R Z2995 u124 124)⟩,⟨⟨(R u65 Z226 65),(R (R Z5324 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1162,(R (R Z7453 u30 30) u94 94),Z1162,Z1162⟩,(R u102 Z2076 102),(R u56 Z3266 56)⟩,⟨⟨(R Z507 u78 78),(R (R Z5705 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1307,(R (R (R Z7737 u30 30) u92 92) u94 94),Z1307,Z1307⟩,(R u113 Z2506 113),Z3756⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6598 u30 30) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1517 u94 94),(R u113 Z2714 113),(R (R Z4580 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,Z7087,Z1065,Z1065⟩,Z1869,(R u45 Z3117 45)⟩,⟨⟨(R u8 Z309 8),Z5453,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1183,(R (R Z7513 u30 30) u94 94),Z1183,Z1183⟩,(R Z2204 u110 110),Z3465⟩,⟨⟨(R u107 Z558 107),(R (R Z5776 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z7775 u30 30) u94 94),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u49 Z2525 49),Z3866⟩,⟨⟨Z925,(R (R Z6755 u30 30) u94 94),Z925,Z925⟩,Z1589,(R Z2782 u120 120),Z4923⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1101,(R (R Z7193 u30 30) u94 94),Z1101,Z1101⟩,(R u109 (R u102 Z1924 102) 109),(R Z3180 u30 30)⟩,⟨⟨(R u8 Z357 8),(R (R Z5539 u60 60) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u56 Z1205 56),Z7586,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u43 Z2244 43),Z3555⟩,⟨⟨(R u45 Z628 45),(R Z5990 u92 92),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1408 u92 92),Z7844,(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2574,Z4070⟩,⟨⟨Z971,(R Z6842 u92 92),Z971,Z971⟩,Z1609,(R u56 Z2842 56),Z4966⟩⟩,⟨⟨⟨Z176,Z5257,Z176,Z176⟩,⟨Z1140,(R (R Z7264 u30 30) u94 94),Z1140,Z1140⟩,Z2017,Z3235⟩,⟨⟨(R u65 Z446 65),(R (R Z5614 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1255,(R (R Z7655 u30 30) u94 94),Z1255,Z1255⟩,(R u109 Z2327 109),Z3652⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z6366 u30 30) u94 94),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1466,(R u56 Z2640 56),Z4322⟩,⟨⟨Z997,(R (R Z6892 u30 30) u94 94),Z997,Z997⟩,(R u16 Z1631 16),(R u113 Z2928 113),Z5020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5099 u60 60) u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,(R (R Z7004 u30 30) u94 94),Z1028,Z1028⟩,(R u43 Z1789 43),Z2999⟩,⟨⟨(R u65 Z233 65),(R (R Z5349 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1166,(R (R Z7458 u30 30) u94 94),Z1166,Z1166⟩,(R u45 (R u43 Z2103 43) 45),Z3294⟩,⟨⟨(R Z511 u78 78),Z5716,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1315,(R Z7742 u92 92),Z1315,Z1315⟩,(R u113 Z2510 113),Z3769⟩,⟨⟨Z883,Z6638,Z883,Z883⟩,Z1574,(R u113 Z2725 113),(R (R Z4724 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5147 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z7109 u30 30) u94 94),Z1076,Z1076⟩,Z1876,(R u109 Z3134 109)⟩,⟨⟨Z342,(R (R Z5506 u60 60) u124 124),Z342,Z342⟩,⟨Z1188,(R (R Z7531 u30 30) u94 94),Z1188,Z1188⟩,(R u43 Z2225 43),Z3493⟩,⟨⟨(R u16 Z577 16),Z5800,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z7783 u30 30) u94 94),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u49 Z2531 49),Z3875⟩,⟨⟨Z931,Z6788,Z931,Z931⟩,Z1593,(R u56 Z2797 56),Z4931⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5205 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,Z7225,Z1108,Z1108⟩,(R u102 Z1973 102),Z3185⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z5556 u60 60) u124 124),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z7597 u30 30) u94 94),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,(R u112 (R u107 Z2273 107) 112),Z3585⟩,⟨⟨(R u109 Z660 109),Z6034,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1412,Z7851,Z1412,Z1412⟩,(R u113 Z2602 113),(R (R (R Z4177 u60 60) u78 78) u124 124)⟩,⟨⟨Z984,(R (R Z6848 u30 30) u94 94),Z984,Z984⟩,Z1613,(R u56 Z2847 56),Z4981⟩⟩,⟨⟨⟨Z187,Z5268,Z187,Z187⟩,⟨(R Z1145 u94 94),(R (R Z7402 u30 30) u94 94),(R Z1145 u94 94),(R Z1145 u94 94)⟩,Z2032,Z3241⟩,⟨⟨Z471,(R (R Z5650 u60 60) u124 124),Z471,Z471⟩,⟨Z1278,(R (R (R Z7688 u30 30) u92 92) u94 94),Z1278,Z1278⟩,(R u45 Z2339 45),Z3668⟩,⟨⟨(R u16 Z778 16),(R (R Z6498 u30 30) u94 94),(R u16 Z778 16),(R u16 Z778 16)⟩,(R Z1490 u30 30),(R (R Z2676 u120 120) u124 124),(R (R Z4359 u60 60) u124 124)⟩,⟨⟨Z1001,(R (R Z6950 u30 30) u94 94),Z1001,Z1001⟩,(R (R Z1673 u92 92) u94 94),Z2942,Z5041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5108 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1037 u92 92),(R (R Z7008 u30 30) u94 94),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u107 Z1818 107),(R u107 Z3037 107)⟩,⟨⟨Z247,(R (R Z5379 u60 60) u124 124),Z247,Z247⟩,⟨Z1175,Z7474,Z1175,Z1175⟩,(R u109 (R u107 Z2141 107) 109),Z3319⟩,⟨⟨(R u107 Z542 107),(R (R Z5750 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1322,(R Z7755 u92 92),Z1322,Z1322⟩,(R u113 Z2514 113),Z3826⟩,⟨⟨Z906,Z6705,Z906,Z906⟩,Z1579,(R u56 Z2749 56),(R Z4907 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5155 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1090,(R (R Z7137 u30 30) u94 94),Z1090,Z1090⟩,Z1882,(R u109 Z3143 109)⟩,⟨⟨(R Z347 u72 72),Z5511,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1193,(R (R Z7538 u30 30) u94 94),Z1193,Z1193⟩,(R u107 Z2230 107),Z3500⟩,⟨⟨Z606,(R (R Z5840 u60 60) u124 124),Z606,Z606⟩,⟨Z1371,(R (R Z7788 u30 30) u94 94),Z1371,Z1371⟩,(R u113 Z2551 113),Z3879⟩,⟨⟨Z936,(R Z6808 u92 92),Z936,Z936⟩,Z1601,Z2831,Z4939⟩⟩,⟨⟨⟨Z139,Z5225,Z139,Z139⟩,⟨Z1124,(R (R (R Z7248 u30 30) u92 92) u94 94),Z1124,Z1124⟩,(R u102 Z1981 102),(R Z3205 u110 110)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R (R Z5584 u60 60) u124 124),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1229,(R (R Z7601 u30 30) u94 94),Z1229,Z1229⟩,(R u45 Z2309 45),Z3596⟩,⟨⟨(R u16 Z682 16),(R (R Z6134 u30 30) u94 94),(R u16 Z682 16),(R u16 Z682 16)⟩,Z1419,(R u113 Z2612 113),Z4202⟩,⟨⟨Z989,(R (R Z6853 u30 30) u94 94),Z989,Z989⟩,Z1617,(R u56 Z2852 56),(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5275,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1151,Z7410,Z1151,Z1151⟩,(R Z2044 u111 111),Z3252⟩,⟨⟨Z480,Z5661,Z480,Z480⟩,⟨Z1287,(R (R Z7702 u30 30) u94 94),Z1287,Z1287⟩,(R u112 Z2478 112),Z3686⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z6562 u92 92),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,Z1506,Z2681,Z4426⟩,⟨⟨Z1005,Z6966,Z1005,Z1005⟩,(R (R (R Z1677 u80 80) u92 92) u94 94),Z2978,(R Z5057 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5067 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1016,(R Z6994 u92 92),Z1016,Z1016⟩,(R u113 (R u65 Z1723 65) 113),Z2992⟩,⟨⟨(R u1 Z213 1),(R (R Z5300 u60 60) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1159,(R (R Z7435 u30 30) u94 94),Z1159,Z1159⟩,(R u8 Z2056 8),(R Z3262 u111 111)⟩,⟨⟨Z501,(R (R Z5677 u60 60) u124 124),Z501,Z501⟩,⟨Z1304,(R (R (R Z7734 u30 30) u92 92) u94 94),Z1304,Z1304⟩,(R u49 Z2492 49),Z3722⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6586 u30 30) u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1514 u94 94),(R u113 Z2708 113),Z4550⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,Z7079,Z1044,Z1044⟩,Z1837,(R Z3047 u124 124)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5416 u60 60) u124 124),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1180,(R Z7502 u92 92),Z1180,Z1180⟩,Z2201,Z3417⟩,⟨⟨(R u107 Z554 107),Z5768,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1343,(R (R Z7772 u30 30) u94 94),Z1343,Z1343⟩,(R u113 Z2519 113),Z3831⟩,⟨⟨Z922,Z6740,Z922,Z922⟩,Z1585,Z2778,(R (R (R Z4918 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5172 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,Z7149,Z1096,Z1096⟩,Z1890,Z3153⟩,⟨⟨(R u8 Z354 8),(R (R Z5529 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1199,(R (R Z7569 u30 30) u94 94),Z1199,Z1199⟩,(R u107 Z2240 107),Z3524⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5862,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1403,(R (R Z7796 u30 30) u94 94),Z1403,Z1403⟩,(R u113 Z2556 113),Z3884⟩,⟨⟨Z960,(R (R Z6830 u30 30) u94 94),Z960,Z960⟩,Z1606,(R Z2837 u120 120),Z4950⟩⟩,⟨⟨⟨Z161,Z5247,Z161,Z161⟩,⟨Z1133,(R (R Z7261 u30 30) u94 94),Z1133,Z1133⟩,(R (R u102 Z1991 102) u110 110),Z3211⟩,⟨⟨(R u65 Z434 65),(R (R Z5595 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z7643 u30 30) u92 92) u94 94),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u109 Z2324 109),Z3633⟩,⟨⟨Z764,(R (R Z6314 u30 30) u94 94),Z764,Z764⟩,(R Z1435 u60 60),Z2626,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z994,Z6875,Z994,Z994⟩,Z1623,(R u49 Z2902 49),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5079 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,(R (R Z7001 u30 30) u94 94),Z1022,Z1022⟩,(R u102 Z1774 102),(R Z2996 u124 124)⟩,⟨⟨(R u65 Z227 65),Z5341,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1163,(R (R Z7455 u30 30) u94 94),Z1163,Z1163⟩,(R u112 (R u102 Z2077 102) 112),(R u56 Z3273 56)⟩,⟨⟨(R Z508 u78 78),(R (R Z5706 u60 60) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1309,(R (R (R Z7738 u30 30) u92 92) u94 94),Z1309,Z1309⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6610,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1518,(R u113 Z2718 113),Z4586⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5137 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,Z7091,Z1070,Z1070⟩,Z1870,(R u45 Z3119 45)⟩,⟨⟨(R u8 Z310 8),(R (R Z5461 u60 60) u124 124),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1184,(R (R (R Z7522 u30 30) u92 92) u94 94),Z1184,Z1184⟩,Z2205,Z3488⟩,⟨⟨Z559,(R (R Z5786 u60 60) u124 124),Z559,Z559⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z7778 u30 30) u94 94),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u49 Z2526 49),Z3868⟩,⟨⟨Z926,Z6759,Z926,Z926⟩,Z1590,Z2787,Z4924⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,Z7216,Z1102,Z1102⟩,(R u109 (R u102 Z1925 102) 109),(R Z3181 u30 30)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5544,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u8 Z1207 8),(R (R (R Z7588 u30 30) u92 92) u94 94),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u112 (R u107 Z2269 107) 112),Z3579⟩,⟨⟨(R u45 Z634 45),(R (R Z5994 u30 30) u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1409 u92 92),Z7846,(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2575,(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z979,(R Z6843 u92 92),Z979,Z979⟩,Z1610,(R u56 Z2843 56),Z4972⟩⟩,⟨⟨⟨Z177,Z5258,Z177,Z177⟩,⟨(R Z1142 u94 94),Z7277,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z2020,Z3236⟩,⟨⟨(R u65 Z449 65),Z5616,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1266,(R (R Z7656 u30 30) u94 94),Z1266,Z1266⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3654⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6390,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1477,(R u56 Z2647 56),Z4326⟩,⟨⟨Z998,Z6898,Z998,Z998⟩,(R Z1647 u30 30),(R u113 Z2930 113),Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5102 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R (R Z7005 u30 30) u94 94),Z1031,Z1031⟩,(R u43 Z1792 43),(R u43 Z3011 43)⟩,⟨⟨(R u65 Z237 65),(R (R Z5360 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R (R Z7459 u30 30) u94 94),Z1167,Z1167⟩,(R u109 (R u107 Z2129 107) 109),(R u112 Z3300 112)⟩,⟨⟨(R u43 Z522 43),(R (R Z5722 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1316,(R Z7745 u92 92),Z1316,Z1316⟩,(R u113 Z2511 113),Z3810⟩,⟨⟨Z894,Z6642,Z894,Z894⟩,Z1575,(R u113 Z2726 113),(R (R Z4728 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5150 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R (R (R Z7128 u30 30) u92 92) u94 94),Z1082,Z1082⟩,Z1879,(R u109 Z3137 109)⟩,⟨⟨Z343,(R (R Z5507 u60 60) u124 124),Z343,Z343⟩,⟨Z1189,(R (R Z7534 u30 30) u94 94),Z1189,Z1189⟩,(R u107 Z2226 107),Z3495⟩,⟨⟨Z579,(R (R Z5804 u60 60) u124 124),Z579,Z579⟩,⟨Z1360,(R (R Z7784 u30 30) u94 94),Z1360,Z1360⟩,(R u49 Z2532 49),Z3876⟩,⟨⟨Z932,(R Z6796 u92 92),Z932,Z932⟩,Z1597,Z2804,(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5219 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R (R Z7229 u30 30) u94 94),Z1111,Z1111⟩,(R u102 Z1975 102),Z3186⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z5569 u60 60) u124 124),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R Z7598 u30 30) u94 94),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,(R u112 (R u107 Z2275 107) 112),Z3591⟩,⟨⟨(R u109 Z663 109),(R (R Z6066 u30 30) u94 94),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1414,Z7852,Z1414,Z1414⟩,(R u113 Z2603 113),(R (R (R Z4178 u60 60) u78 78) u124 124)⟩,⟨⟨Z985,(R (R Z6850 u30 30) u94 94),Z985,Z985⟩,Z1614,(R u56 Z2848 56),(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5270,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1146 u94 94),Z7405,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2035,Z3242⟩,⟨⟨Z472,(R (R Z5651 u60 60) u124 124),Z472,Z472⟩,⟨Z1281,(R (R Z7697 u30 30) u94 94),Z1281,Z1281⟩,(R u45 (R u43 Z2393 43) 45),Z3680⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R (R Z6534 u30 30) u92 92) u94 94),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,Z1492,(R Z2677 u120 120),(R (R Z4360 u60 60) u124 124)⟩,⟨⟨Z1002,Z6955,Z1002,Z1002⟩,(R (R (R Z1674 u80 80) u92 92) u94 94),Z2946,(R (R Z5044 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5112 u60 60) u78 78) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1039 u92 92),Z7011,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u107 Z1827 107),(R u107 Z3041 107)⟩,⟨⟨(R u8 Z258 8),(R (R Z5387 u60 60) u124 124),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1176,Z7482,Z1176,Z1176⟩,Z2155,Z3321⟩,⟨⟨(R u107 Z545 107),(R (R Z5751 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1323,(R Z7759 u92 92),Z1323,Z1323⟩,(R u113 Z2515 113),Z3827⟩,⟨⟨Z907,(R (R Z6722 u30 30) u94 94),Z907,Z907⟩,Z1581,(R Z2759 u38 38),(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5156 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1091,(R (R Z7140 u30 30) u94 94),Z1091,Z1091⟩,Z1886,(R u109 Z3145 109)⟩,⟨⟨(R Z348 u72 72),(R (R Z5518 u60 60) u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1194,Z7543,Z1194,Z1194⟩,(R u107 Z2232 107),Z3501⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5851 u60 60) u124 124),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1385,(R (R Z7791 u30 30) u94 94),Z1385,Z1385⟩,(R u113 Z2552 113),Z3880⟩,⟨⟨Z941,(R (R Z6809 u30 30) u94 94),Z941,Z941⟩,Z1602,Z2833,Z4940⟩⟩,⟨⟨⟨Z141,(R (R Z5232 u60 60) u124 124),Z141,Z141⟩,⟨Z1125,(R Z7253 u92 92),Z1125,Z1125⟩,(R u102 Z1982 102),(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z5585 u60 60) u124 124),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1232,(R (R Z7602 u30 30) u94 94),Z1232,Z1232⟩,(R u45 Z2310 45),Z3610⟩,⟨⟨(R Z696 u30 30),Z6158,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1421,(R u113 Z2613 113),Z4215⟩,⟨⟨Z990,(R (R Z6854 u30 30) u94 94),Z990,Z990⟩,Z1618,(R u56 Z2857 56),Z5002⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5276,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1152,(R (R Z7414 u30 30) u94 94),Z1152,Z1152⟩,(R Z2046 u111 111),Z3255⟩,⟨⟨Z488,Z5662,Z488,Z488⟩,⟨Z1292,(R (R Z7703 u30 30) u94 94),Z1292,Z1292⟩,(R u112 (R (R Z2482 u110 110) u111 111) 112),Z3708⟩,⟨⟨(R u16 Z789 16),(R (R Z6570 u30 30) u94 94),(R u16 Z789 16),(R u16 Z789 16)⟩,Z1507,(R u49 Z2687 49),Z4462⟩,⟨⟨Z1006,(R (R Z6973 u30 30) u94 94),Z1006,Z1006⟩,(R u49 (R u1 Z1688 1) 49),Z2979,(R Z5059 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R Z6995 u92 92),Z1018,Z1018⟩,(R Z1754 u38 38),(R Z2993 u124 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z5310 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,(R (R (R Z7444 u30 30) u92 92) u94 94),Z1160,Z1160⟩,(R u56 (R u8 Z2059 8) 56),(R Z3263 u111 111)⟩,⟨⟨Z505,(R (R Z5690 u60 60) u124 124),Z505,Z505⟩,⟨Z1305,(R (R (R Z7735 u30 30) u92 92) u94 94),Z1305,Z1305⟩,(R u49 Z2495 49),Z3733⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6590 u30 30) u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1515 u94 94),(R u113 Z2712 113),Z4562⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5127 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,Z7081,Z1051,Z1051⟩,Z1853,(R u45 Z3108 45)⟩,⟨⟨Z300,(R (R Z5440 u60 60) u124 124),Z300,Z300⟩,⟨Z1181,(R (R Z7503 u30 30) u94 94),Z1181,Z1181⟩,(R Z2202 u110 110),Z3452⟩,⟨⟨(R u107 Z556 107),(R (R Z5771 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1353,(R (R Z7773 u30 30) u94 94),Z1353,Z1353⟩,(R u113 Z2521 113),Z3854⟩,⟨⟨Z923,Z6745,Z923,Z923⟩,Z1587,(R u102 Z2779 102),(R Z4919 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,Z7167,Z1098,Z1098⟩,(R Z1913 u38 38),Z3158⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z5532,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1200,(R Z7578 u92 92),Z1200,Z1200⟩,(R (R u107 Z2241 107) u111 111),Z3540⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5872 u60 60) u124 124),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1404,Z7797,Z1404,Z1404⟩,(R u113 Z2557 113),Z3885⟩,⟨⟨Z967,(R (R (R Z6839 u30 30) u92 92) u94 94),Z967,Z967⟩,Z1607,(R Z2838 u120 120),Z4951⟩⟩,⟨⟨⟨Z165,Z5248,Z165,Z165⟩,⟨Z1134,(R (R Z7262 u30 30) u94 94),Z1134,Z1134⟩,(R (R u102 Z1993 102) u110 110),Z3232⟩,⟨⟨(R u65 Z437 65),Z5601,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z7647 u92 92),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u109 Z2325 109),Z3639⟩,⟨⟨Z767,Z6338,Z767,Z767⟩,(R Z1438 u60 60),Z2628,(R (R Z4304 u60 60) u124 124)⟩,⟨⟨Z995,Z6877,Z995,Z995⟩,Z1624,(R u113 Z2921 113),(R (R Z5018 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z7002 u30 30) u94 94),Z1025,Z1025⟩,(R u102 Z1775 102),Z2997⟩,⟨⟨(R u65 Z231 65),Z5342,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1164,(R (R Z7456 u30 30) u94 94),Z1164,Z1164⟩,(R u112 Z2080 112),(R u56 Z3279 56)⟩,⟨⟨Z509,(R (R Z5714 u60 60) u124 124),Z509,Z509⟩,⟨Z1310,(R (R (R Z7739 u30 30) u92 92) u94 94),Z1310,Z1310⟩,(R u113 Z2508 113),Z3765⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6614,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1572,(R u113 Z2719 113),(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5138 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1071,(R (R Z7098 u30 30) u94 94),Z1071,Z1071⟩,Z1873,(R u45 Z3121 45)⟩,⟨⟨Z340,(R (R Z5470 u60 60) u124 124),Z340,Z340⟩,⟨Z1185,(R Z7525 u92 92),Z1185,Z1185⟩,(R Z2206 u110 110),Z3489⟩,⟨⟨Z565,(R (R Z5787 u60 60) u124 124),Z565,Z565⟩,⟨(R Z1357 u92 92),(R (R Z7779 u30 30) u94 94),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u49 Z2528 49),Z3873⟩,⟨⟨Z927,Z6760,Z927,Z927⟩,Z1591,(R u56 Z2795 56),Z4927⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R Z7217 u92 92),Z1105,Z1105⟩,(R u102 Z1970 102),(R Z3182 u30 30)⟩,⟨⟨(R u8 Z359 8),(R (R Z5548 u60 60) u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z7592 u92 92),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,(R u107 Z2270 107),Z3581⟩,⟨⟨(R u109 Z657 109),Z6018,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1410 u92 92),Z7848,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2579 49),(R Z4126 u78 78)⟩,⟨⟨Z982,(R Z6844 u92 92),Z982,Z982⟩,Z1611,(R u56 Z2845 56),(R (R Z4976 u60 60) u124 124)⟩⟩,⟨⟨⟨Z181,(R (R Z5265 u60 60) u124 124),Z181,Z181⟩,⟨(R Z1143 u94 94),Z7399,(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2021,Z3237⟩,⟨⟨Z455,(R (R Z5622 u60 60) u124 124),Z455,Z455⟩,⟨Z1267,(R (R Z7657 u30 30) u94 94),Z1267,Z1267⟩,(R u45 Z2335 45),Z3661⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z6414 u30 30) u94 94),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1481,Z2664,(R (R Z4357 u60 60) u124 124)⟩,⟨⟨Z999,(R (R Z6908 u30 30) u94 94),Z999,Z999⟩,Z1660,(R u113 Z2934 113),(R (R Z5026 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5103 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,(R (R Z7006 u30 30) u94 94),Z1034,Z1034⟩,(R u43 Z1804 43),(R u43 Z3018 43)⟩,⟨⟨(R u65 Z239 65),(R (R Z5370 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R (R Z7460 u30 30) u94 94),Z1168,Z1168⟩,(R u109 (R u107 Z2139 107) 109),(R u112 Z3306 112)⟩,⟨⟨(R u43 Z531 43),(R (R Z5735 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1317,(R Z7748 u92 92),Z1317,Z1317⟩,(R u113 Z2512 113),Z3813⟩,⟨⟨Z904,Z6690,Z904,Z904⟩,Z1576,Z2731,(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5151 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,(R Z7129 u92 92),Z1083,Z1083⟩,Z1880,(R u109 Z3139 109)⟩,⟨⟨Z345,Z5509,Z345,Z345⟩,⟨Z1190,(R (R Z7535 u30 30) u94 94),Z1190,Z1190⟩,(R u107 Z2228 107),Z3496⟩,⟨⟨(R u16 Z582 16),(R (R Z5814 u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1362,(R (R Z7786 u30 30) u94 94),Z1362,Z1362⟩,(R u113 Z2549 113),Z3877⟩,⟨⟨Z933,(R (R Z6797 u30 30) u94 94),Z933,Z933⟩,Z1599,Z2807,Z4935⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5223,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,Z7236,Z1114,Z1114⟩,(R u102 Z1976 102),Z3189⟩,⟨⟨(R u8 Z365 8),Z5570,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z7599 u30 30) u94 94),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,(R u107 Z2277 107),Z3594⟩,⟨⟨(R u109 Z664 109),Z6074,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1415,(R u113 Z2604 113),(R (R (R Z4179 u60 60) u78 78) u124 124)⟩,⟨⟨Z986,(R (R Z6851 u30 30) u94 94),Z986,Z986⟩,Z1615,(R u56 Z2850 56),Z4992⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5271,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1147 u94 94),Z7406,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2041,Z3244⟩,⟨⟨Z475,Z5653,Z475,Z475⟩,⟨Z1284,(R (R Z7700 u30 30) u94 94),Z1284,Z1284⟩,(R u45 (R u43 Z2394 43) 45),Z3682⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z6542 u92 92),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,Z1503,(R (R Z2679 u120 120) u124 124),Z4370⟩,⟨⟨Z1003,(R Z6961 u92 92),Z1003,Z1003⟩,(R (R Z1675 u80 80) u94 94),Z2963,(R (R Z5054 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5113 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u92 92),Z7027,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u107 Z1828 107),(R u107 Z3042 107)⟩,⟨⟨(R u8 Z261 8),(R (R Z5400 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1177,Z7485,Z1177,Z1177⟩,Z2175,Z3322⟩,⟨⟨(R u107 Z547 107),Z5754,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1327,(R (R Z7769 u30 30) u94 94),Z1327,Z1327⟩,(R u113 Z2516 113),Z3828⟩,⟨⟨Z908,Z6735,Z908,Z908⟩,Z1582,(R u102 Z2768 102),(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5158 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R (R Z7141 u30 30) u94 94),Z1093,Z1093⟩,Z1887,(R u109 Z3147 109)⟩,⟨⟨(R Z349 u72 72),Z5521,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1195,Z7546,Z1195,Z1195⟩,(R u107 Z2233 107),Z3503⟩,⟨⟨(R Z613 u80 80),Z5852,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1397,(R (R Z7792 u30 30) u94 94),Z1397,Z1397⟩,(R u113 Z2553 113),Z3881⟩,⟨⟨Z957,Z6810,Z957,Z957⟩,Z1603,(R Z2834 u120 120),Z4941⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5233,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1127,(R Z7255 u92 92),Z1127,Z1127⟩,(R u102 Z1985 102),(R (R Z3208 u94 94) u110 110)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z5586,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1238,(R (R Z7603 u30 30) u94 94),Z1238,Z1238⟩,(R u45 Z2312 45),Z3613⟩,⟨⟨(R u16 Z732 16),(R (R Z6198 u30 30) u94 94),(R u16 Z732 16),(R u16 Z732 16)⟩,Z1425,(R u113 Z2614 113),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z991,(R (R Z6855 u30 30) u94 94),Z991,Z991⟩,Z1620,(R u56 Z2864 56),(R (R Z5009 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5282 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1153,(R Z7424 u92 92),Z1153,Z1153⟩,(R Z2048 u111 111),(R Z3258 u111 111)⟩,⟨⟨Z489,(R (R Z5669 u60 60) u124 124),Z489,Z489⟩,⟨Z1293,(R (R Z7704 u30 30) u94 94),Z1293,Z1293⟩,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z3710⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z6574 u30 30) u94 94),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,Z1509,(R u49 Z2688 49),Z4466⟩,⟨⟨Z1007,(R (R Z6983 u30 30) u94 94),Z1007,Z1007⟩,(R u49 (R u1 Z1697 1) 49),Z2989,(R Z5060 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20122 ok20122)
