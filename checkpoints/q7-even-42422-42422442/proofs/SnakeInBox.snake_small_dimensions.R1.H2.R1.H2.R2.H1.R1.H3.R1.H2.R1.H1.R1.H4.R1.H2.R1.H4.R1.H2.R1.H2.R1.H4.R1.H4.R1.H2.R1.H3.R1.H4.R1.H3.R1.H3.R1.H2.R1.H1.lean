import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s38923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023792239) (lf 8560145008904202862600) (lf 57349)) (node (lf 1384489) (lf 138551552508028) (lf 1071984262045827132) (lf 1384489)) (node (lf 70922862583865) (lf 1117015862554853472) (lf 70922862583865) (lf 70922862583865)) (node (lf 942181) (lf 9150539918246993887276) (lf 942181) (lf 942181))) (node (node (lf 84122371432581) (lf 3293461) (lf 130849266171916) (lf 84122371432581)) (node (lf 34637770743847) (lf 1135001675037114412) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769480) (lf 927825091357048856) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 9372062982216054931510) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10134659219) (lf 3293509) (lf 801730897652367396) (lf 10134659219)) (node (lf 134152768077988) (lf 1135017070347386952) (lf 134152768077988) (lf 134152768077988)) (node (lf 123709085573265) (lf 7822257243650597011486) (lf 123709085573265) (lf 123709085573265)) (node (lf 9372022478413690945710) (lf 9371873843126332932172) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671579283) (lf 3482023) (lf 8707691958588081111082) (lf 10671579283)) (node (lf 32439015923739) (lf 1008898685172187176) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 7527172394363048755240) (lf 14564368585) (lf 14564368585)) (node (lf 17114783975) (lf 738665108095467528) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597575) (lf 70927023841377) (lf 9445795890026731372552) (lf 1597575)) (node (lf 11342766217) (lf 927848735823216664) (lf 9445795923012080205892) (lf 11342766217)) (node (lf 97926681079912863791333380) (lf 6346436649659320827928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 927837185984954414) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3162407) (lf 1153055653616320524) (lf 2885787659)) (node (lf 16040452267) (lf 1135014320159031342) (lf 16040452267) (lf 16040452267)) (node (lf 59928820162629) (lf 9150503878454858579992) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 9371954898024021098554) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876933) (lf 3211601) (lf 1098968476816998436) (lf 10268876933)) (node (lf 105015777091735) (lf 1008922877850550356) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 9298059819944828796958) (lf 1990867) (lf 1990867)) (node (lf 1908945) (lf 9372063005305799114848) (lf 1908945) (lf 1908945))) (node (node (lf 105014031999119) (lf 3391869) (lf 8707908131370195288106) (lf 105014031999119)) (node (lf 68723570860077) (lf 1008901983707070510) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827037) (lf 9298275998224501112872) (lf 1827037) (lf 1827037)) (node (lf 141303956300009) (lf 6272631650169745866760) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 4630814725) (lf 17249050873) (lf 1062939679260966924) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 900827138461597726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217785703672605851654) (lf 9150359763266782461976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 8265096203806836424750) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794823) (lf 3457327) (lf 882783596854083598) (lf 43432789794823)) (node (lf 1433773) (lf 900827140340645946) (lf 1433773) (lf 1433773)) (node (lf 1062970472298815684) (lf 9372080980121890029592) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906726061) (lf 1008919572671742016) (lf 15906726061) (lf 15906726061))) (node (node (lf 10268893319) (lf 3490139) (lf 765703200144965670) (lf 10268893319)) (node (lf 35737953558569) (lf 83572547911704) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 6715389554328785485864) (lf 729159) (lf 729159)) (node (lf 66528306045013) (lf 950352990869733412) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1400995) (lf 123158389325859) (lf 1062950674377441336) (lf 1400995)) (node (lf 69823350956079) (lf 1008908580776837178) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389402717) (lf 8264961094718503436332) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 7674593206973476683784) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 97860561813516) (lf 13355786375)) (node (lf 24741897609229) (lf 1008913530189774888) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 7600878297068635340824) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1135007169977516086) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198697607) (lf 3195197) (lf 747687702123823140) (lf 113811198697607)) (node (lf 12282388627) (lf 123151745310784) (lf 12282388627) (lf 12282388627)) (node (lf 44535523156041) (lf 9371720695450234617886) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 9150503904843137646664) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 101715094446217) (lf 3211625) (lf 7231979452087373643814) (lf 101715094446217)) (node (lf 16711622839) (lf 918821195066474526) (lf 16711622839) (lf 16711622839)) (node (lf 2023623) (lf 9371729708147047514152) (lf 2023623) (lf 2023623)) (node (lf 16980549845) (lf 1153022668267216952) (lf 16980549845) (lf 16980549845))) (node (node (lf 88858040197222780681601030) (lf 13087408192) (lf 1044939574134423612) (lf 88858040197222780681601030)) (node (lf 105015911243935) (lf 1135017066924834888) (lf 105015911243935) (lf 105015911243935)) (node (lf 1040479) (lf 7527172396562072010796) (lf 1040479) (lf 1040479)) (node (lf 70926889492541) (lf 828737102253850632) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 155655) (lf 115457138711704186097745982) (lf 8707745983091911983112) (lf 155655)) (node (lf 31338833174537) (lf 878288798956634136) (lf 1099008059235991612) (lf 31338833174537)) (node (lf 8657575993) (lf 1144050654458658936) (lf 8657575993) (lf 8657575993)) (node (lf 942147) (lf 9371954890327439704108) (lf 942147) (lf 942147))) (node (node (lf 110511187435657) (lf 3424537) (lf 936856480001851404) (lf 110511187435657)) (node (lf 61027123585067) (lf 95668450885678) (lf 61027123585067) (lf 61027123585067)) (node (lf 7181279307) (lf 1134990677303099416) (lf 7181279307) (lf 7181279307)) (node (lf 16712016073) (lf 927843783054721082) (lf 16712016073) (lf 16712016073))) (node (node (lf 7748434236364146507923) (lf 3408201) (lf 7674674287159932289060) (lf 7748434236364146507923)) (node (lf 1499191) (lf 954875284275494988) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 9371783745845017919518) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248936169) (lf 9371900864724097204300) (lf 17248936169) (lf 17248936169))) (node (node (lf 12550627467) (lf 3277173) (lf 936842186350624810) (lf 12550627467)) (node (lf 105015911276699) (lf 783720902826508332) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 9298059825442386935848) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 936823494652559368) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 70927023611969) (lf 828740400519954444) (lf 1597587)) (node (lf 11342749833) (lf 1116999920173121560) (lf 9003074085033454960744) (lf 11342749833)) (node (lf 112713432342661) (lf 7527028270378879615000) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1135002771931004974) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3309863) (lf 738668408241160206) (lf 13624270987)) (node (lf 12819226767) (lf 100066497396790) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947140) (lf 8265069170114444247064) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 954873077803057216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 3391829) (lf 8560172045895129923620) (lf 117108257235077)) (node (lf 105015642841255) (lf 1117015865977405536) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 9150503881753393463326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 122604673794056) (lf 7852679219) (lf 7852679219))) (node (node (lf 999903581552427150) (lf 3539325) (lf 9445831937515448074282) (lf 999903581552427150)) (node (lf 1423205656265465914) (lf 100065222328374) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810587) (lf 6862972516317008347180) (lf 1810587) (lf 1810587)) (node (lf 136905641238745) (lf 7010501413119470108680) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11074183301) (lf 1157564759124410592) (lf 765703198936973324) (lf 11074183301)) (node (lf 96218878664843) (lf 1008895937332641822) (lf 96218878664843) (lf 96218878664843)) (node (lf 15503843527) (lf 783709902341521432) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 9298276001523035996206) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 3227955) (lf 1071934784022216718) (lf 87420906365067)) (node (lf 1417385) (lf 1008913531397734458) (lf 1417385) (lf 1417385)) (node (lf 61028197556295) (lf 8264898036627138740254) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676909) (lf 1117009263874179136) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546503) (lf 3408225) (lf 828753594928267302) (lf 10671546503)) (node (lf 66524279136297) (lf 954846693550620696) (lf 66524279136297) (lf 66524279136297)) (node (lf 974871) (lf 7527046293573482151976) (lf 974871) (lf 974871)) (node (lf 13724936101522781798484) (lf 122606552842276) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10773096719422698307588) (lf 86871082819614) (lf 8707718987882426777656) (lf 10773096719422698307588)) (node (lf 69823216705591) (lf 112159850332224) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 837764092986343468) (lf 15101305045) (lf 15101305045)) (node (lf 16980599027) (lf 9445480638052814864392) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7305658333200028598407) (lf 3195149) (lf 882806686598234124) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 94568939257900) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 9297978751853001097240) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 8265042165009354391606) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842263877932630150) (lf 3350935) (lf 8707610890496253411364) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 138549404860480) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1513254010252525640) (lf 7379481342685233922078) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 13503584176538449985582) (lf 8265069196502723313736) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 972861642219094152) (lf 3342697) (lf 8560226090190170095654) (lf 972861642219094152)) (node (lf 12416524441) (lf 1116979578671136798) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 9150404808059149271080) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 114354779979836) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120685952352403462) (lf 112163273441356) (lf 936856480001851452) (lf 88859811120685952352403462)) (node (lf 140200551833775) (lf 1008918476381487180) (lf 140200551833775) (lf 140200551833775)) (node (lf 2089183) (lf 9298059827641410191404) (lf 2089183) (lf 2089183)) (node (lf 114852675792889672658288700) (lf 8707691939896383438856) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204578824383) (lf 8781587002582412951560) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 819744752580083736) (lf 7674728344649111994430) (lf 57728185999397)) (node (lf 581699) (lf 6715326495137909162008) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 6863008546213539004462) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 3359007) (lf 1153035862406725644) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 918841538044854318) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 7822320290746845429784) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 1144016568389730362) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1243006692703223812) (lf 3375437) (lf 9002839860469435924516) (lf 1243006692703223812)) (node (lf 34638307680295) (lf 1144026466477916236) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101206729) (lf 954849988058808350) (lf 15101206729) (lf 15101206729)) (node (lf 2105583) (lf 9372062994310682837068) (lf 2105583) (lf 2105583))) (node (node (lf 1802394) (lf 3408249) (lf 1098971775351881770) (lf 1802394)) (node (lf 138001260109995) (lf 918828891647868972) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711884953) (lf 9150503887250951602216) (lf 16711884953) (lf 16711884953)) (node (lf 66528306077753) (lf 6124958618387998687240) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409359877) (lf 70926620958785) (lf 81367887151116) (lf 1409359877)) (node (lf 15637881001) (lf 878296495940796446) (lf 15637881001) (lf 15637881001)) (node (lf 7822338331541218279556) (lf 6715389545532692463640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 8265042160611307880494) (lf 7047258149) (lf 7047258149))) (node (node (lf 1206988890263601156) (lf 3162411) (lf 765690006005432334) (lf 1206988890263601156)) (node (lf 96218744414351) (lf 927848737836482614) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301381) (lf 9150539907251877609496) (lf 121510062301381) (lf 121510062301381)) (node (lf 68726792429645) (lf 1144024264971190336) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1745045) (lf 3539285) (lf 9445669804630327558180) (lf 1745045)) (node (lf 135802505322663) (lf 1144050657881211000) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 8265096195010743402526) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315699) (lf 122606552645644) (lf 16846315699) (lf 16846315699))) (node (node (lf 6510092319) (lf 3441023) (lf 1071954575231516722) (lf 6510092319)) (node (lf 35738356244535) (lf 1116992772810670134) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728667) (lf 7600842279266732589100) (lf 1728667) (lf 1728667)) (node (lf 136904835801273) (lf 8707601867903835865096) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1071947978161569804) (lf 1006706695)) (node (lf 129205167022219) (lf 1135014319085289502) (lf 129205167022219) (lf 129205167022219)) (node (lf 1646665) (lf 8264925054926368129048) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 8264979114614571089974) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113809185431687) (lf 3522871) (lf 9445498659048394145812) (lf 113809185431687)) (node (lf 1466419) (lf 1144021520219095098) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 6862963501421172195358) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 1135030259721961536) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253401) (lf 3514795) (lf 9445561719338782097446) (lf 1253401)) (node (lf 66524816023577) (lf 1143997877900525592) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777863) (lf 9150359772062875484200) (lf 1777863) (lf 1777863)) (node (lf 16980549875) (lf 1071972720797663268) (lf 16980549875) (lf 16980549875))) (node (node (lf 10773348923200854310916) (lf 95667175841838) (lf 9445615772429915291704) (lf 10773348923200854310916)) (node (lf 34638307647519) (lf 136349106503744) (lf 34638307647519) (lf 34638307647519)) (node (lf 14832804045) (lf 900814488306450476) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 7231889363602151653384) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740205152082650513412) (lf 3162383) (lf 1071957873766367244) (lf 9740205152082650513412)) (node (lf 59927477723149) (lf 954857689941966892) (lf 59927477723149) (lf 59927477723149)) (node (lf 119310502109321) (lf 7527109335172172431384) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 9150503894947532996662) (lf 1908841) (lf 1908841))) (node (node (lf 9731956873) (lf 3473729) (lf 765702100633337892) (lf 9731956873)) (node (lf 12013838485) (lf 918844280247222307) (lf 12013838485) (lf 12013838485)) (node (lf 114912858317001) (lf 6863008537417445982238) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040943791) (lf 8265096218100487585864) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684850651272) (lf 3309933) (lf 8707908129171172032550) (lf 972878684850651272)) (node (lf 1116994424628641944) (lf 783718703803252776) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 5973385241) (lf 900812289283194920) (lf 5973385241) (lf 5973385241)) (node (lf 8523800679) (lf 140746078969916) (lf 8523800679) (lf 8523800679))) (node (node (lf 127005875314855) (lf 116561319952468) (lf 1098986069003108412) (lf 127005875314855)) (node (lf 1144019321196298414) (lf 1008919575893114958) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 106390194929471084095537232) (lf 8265060173910305767468) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139104664527069) (lf 936823494652952584) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1597573) (lf 9445881518900173848766) (lf 8781695088973470040072) (lf 1597573)) (node (lf 11342766245) (lf 107212584779800) (lf 9445795919713545322558) (lf 11342766245)) (node (lf 1663171) (lf 7822131139562495524888) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 8264979110216524578862) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399556) (lf 3227941) (lf 1071986461069115404) (lf 7379454317793767399556)) (node (lf 11142328850567594819598) (lf 1008913530592428078) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679437) (lf 9371846792941266337816) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 9371864826031473524794) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876947) (lf 3359055) (lf 936838887815741476) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 1117005970372755534) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8265082710607389065360) (lf 1144001175226941470) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105581) (lf 9298167936022699835476) (lf 2105581) (lf 2105581))) (node (node (lf 4228112411) (lf 3506553) (lf 9445588743135569625130) (lf 4228112411)) (node (lf 1126004372998013082) (lf 1144008873016803372) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 680011) (lf 9371873823335123632168) (lf 680011) (lf 680011)) (node (lf 113643749955258445950812216) (lf 8559928836122088685576) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2483134469) (lf 141304359002337) (lf 90163980304396) (lf 2483134469)) (node (lf 58827831877675) (lf 878304192522305566) (lf 58827831877675) (lf 58827831877675)) (node (lf 1630279) (lf 7527046284777389129752) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 7822338317239982850094) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797121270128132100) (lf 3309867) (lf 8560117990604973473806) (lf 9887797121270128132100)) (node (lf 131404458746023) (lf 1135014320695902262) (lf 131404458746023) (lf 131404458746023)) (node (lf 990906280989769924) (lf 9298167903037351002136) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13429720636300764741676) (lf 1117004865827602496) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080563219) (lf 3490135) (lf 9445777891021384646692) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 774702708455473176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 9298167906335885885470) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306159701) (lf 129756532932620) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 352291) (lf 3178881) (lf 855785088431390776) (lf 352291)) (node (lf 35738356211759) (lf 900822189719748666) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956932425629850) (lf 9297942734051098345516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9187586568371679461560) (lf 6272640657369000624136) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 79187223900077411688054791) (lf 3318163) (lf 936842186350477324) (lf 79187223900077411688054791)) (node (lf 8633913990596238000266) (lf 783718705078321192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 6863008534118911098904) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 927841584031465526) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 3359035) (lf 1062930883168141332) (lf 96217938911371)) (node (lf 11289920815357227327522) (lf 113262784528448) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092566125297806) (lf 7822194193255813709854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 1144052852273938496) (lf 1957999) (lf 1957999))) (node (node (lf 3825410057) (lf 3228003) (lf 1044926379994873894) (lf 3825410057)) (node (lf 11511308765289750265880) (lf 819742003264143390) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2023635) (lf 7600842277067709333544) (lf 2023635) (lf 2023635)) (node (lf 16980582645) (lf 1062965521945559082) (lf 16980582645) (lf 16980582645))) (node (node (lf 15369281669) (lf 107214867136570) (lf 9445777902016500924472) (lf 15369281669)) (node (lf 96114251527134608856891438) (lf 927851484065415240) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1810637) (lf 1008900880973955116) (lf 1810637) (lf 1810637)) (node (lf 9372081034555501134010) (lf 8781415865796572561416) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 92918464454791) (lf 3178773) (lf 107756703416332) (lf 92918464454791)) (node (lf 130303739125925) (lf 1008900880973979692) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 9297996766251510611992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 8265096208204882935862) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114358941237384) (lf 3178821) (lf 8560054952304818077732) (lf 114358941237384)) (node (lf 16443187365) (lf 954873085252239432) (lf 16443187365) (lf 16443187365)) (node (lf 123709085573321) (lf 9371765731446508404766) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718415) (lf 9372062992111659581512) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302683) (lf 3244399) (lf 8707664936990316838954) (lf 1302683)) (node (lf 33539064487979) (lf 900812294115098664) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 1008898681950699560) (lf 8120901705) (lf 8120901705)) (node (lf 16712130791) (lf 1062953972912513086) (lf 16712130791) (lf 16712130791))) (node (node (lf 8486322024707362447522) (lf 123158389719136) (lf 1071971067906097212) (lf 8486322024707362447522)) (node (lf 35738356260921) (lf 1008922874427998292) (lf 35738356260921) (lf 35738356260921)) (node (lf 1153045214564942032) (lf 7822347323339725979692) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1153060609606910172) (lf 1098953083654209544) (lf 1153060609606910172) (lf 1153060609606910172)))))) (node (node (node (node (node (lf 90117) (lf 70927023726655) (lf 8707718961494147710984) (lf 90117)) (node (lf 31338833174565) (lf 139648916652158) (lf 1099005860212703292) (lf 31338833174565)) (node (lf 4362575929) (lf 1135030261064368224) (lf 4362575929) (lf 4362575929)) (node (lf 876647) (lf 9298113870836938735660) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3326229) (lf 134148203708428) (lf 92919001325701)) (node (lf 25841409253391) (lf 1135014320024813612) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443753096) (lf 954846689523925016) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016101) (lf 9372080996614564446262) (lf 16712016101) (lf 16712016101))) (node (node (lf 10403094675) (lf 3342661) (lf 828752495416639524) (lf 10403094675)) (node (lf 134152768077972) (lf 1144024269602144328) (lf 134152768077972) (lf 134152768077972)) (node (lf 14027448465) (lf 8264979101420431556638) (lf 14027448465) (lf 14027448465)) (node (lf 16040960233) (lf 8265096220299510841420) (lf 16040960233) (lf 16040960233))) (node (node (lf 10671579275) (lf 3178869) (lf 9445561721537805353002) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 1116985076229275688) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 7600959370658021179432) (lf 16711885013) (lf 16711885013)) (node (lf 17114783927) (lf 828737101985054728) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1204363) (lf 70927023841345) (lf 9445831918823750402056) (lf 1204363)) (node (lf 15637749927) (lf 954870333587488792) (lf 9445831951809099235396) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 6420223625954293252120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 954858784151830574) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3211559) (lf 6125057700878335901710) (lf 2885804043)) (node (lf 12819226791) (lf 1144009973803499566) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 9298077831044803428376) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 9372080998813587701818) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253525) (lf 3244369) (lf 1153011673150750756) (lf 1253525)) (node (lf 135802505339063) (lf 1135023667417153620) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 9371846796239801221150) (lf 1728659) (lf 1728659)) (node (lf 2105553) (lf 9372081019704308629600) (lf 2105553) (lf 2105553))) (node (node (lf 999886538786652302) (lf 3416479) (lf 9445777894319919530026) (lf 999886538786652302)) (node (lf 68723839311917) (lf 1116988374764159022) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810643) (lf 9372062974519473537064) (lf 1810643) (lf 1810643)) (node (lf 141303956299961) (lf 6567779555349635563528) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 10000343173) (lf 141304224751841) (lf 1071946878649925644) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 918841536971112478) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893181639) (lf 9297933715856727310360) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 9150593962542034059310) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3506479) (lf 936826793187835918) (lf 43433863667727)) (node (lf 1433769) (lf 918841538850160698) (lf 1433769) (lf 1433769)) (node (lf 1695823) (lf 6346436652957855711262) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 1135020364117164096) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282175639) (lf 3539291) (lf 7231889380094826070054) (lf 12282175639)) (node (lf 35737953558553) (lf 900803498022076440) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 6862963506918730334248) (lf 974937) (lf 974937)) (node (lf 68727329300565) (lf 950360687451242532) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1466531) (lf 89620399390744) (lf 1071957873766400056) (lf 1466531)) (node (lf 69823350956063) (lf 1135009370343440442) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 9150404810258172526636) (lf 6241820749) (lf 6241820749)) (node (lf 8389615675) (lf 8560036922513145774088) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208351879) (lf 3293449) (lf 936846584397053964) (lf 11208351879)) (node (lf 59926403964965) (lf 1116985077504344104) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877768) (lf 7822239225953552613400) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 1144014369366474806) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198828687) (lf 3244349) (lf 7010510435711887654948) (lf 113811198828687)) (node (lf 16308953267) (lf 123158389325888) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 6715398556030482104350) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584176538450182222) (lf 9298077857433082495048) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 119307280490633) (lf 3228009) (lf 8560145025396877279270) (lf 119307280490633)) (node (lf 101717107875993) (lf 927828394321231902) (lf 101717107875993) (lf 101717107875993)) (node (lf 1630359) (lf 819747495453573160) (lf 1630359) (lf 1630359)) (node (lf 16443547861) (lf 1153037515432656952) (lf 16443547861) (lf 16443547861))) (node (node (lf 88859811120685952419553314) (lf 109960827043907) (lf 1062953972912341052) (lf 88859811120685952419553314)) (node (lf 140200551866543) (lf 1144024266179592264) (lf 140200551866543) (lf 140200551866543)) (node (lf 778271) (lf 7822320301741961707564) (lf 778271) (lf 778271)) (node (lf 68727329366077) (lf 7010591485112017682440) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 155659) (lf 115457138711701987074490430) (lf 9445615746041636225032) (lf 155659)) (node (lf 57728185999399) (lf 774708756306296856) (lf 1153051255569743932) (lf 57728185999399)) (node (lf 11806492703664705601592) (lf 1144052853481914492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 9298276000423524368428) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 3473689) (lf 1044942872669356044) (lf 110512261177481)) (node (lf 61026049810447) (lf 107214061174830) (lf 61026049810447) (lf 61026049810447)) (node (lf 5167996939) (lf 1143997876692058136) (lf 5167996939) (lf 5167996939)) (node (lf 16712016041) (lf 954865381221597242) (lf 16712016041) (lf 16712016041))) (node (node (lf 1220629) (lf 3424585) (lf 8560118002699601379364) (lf 1220629)) (node (lf 34638441930803) (lf 1008918479804039244) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101206733) (lf 900806791725056030) (lf 15101206733) (lf 15101206733)) (node (lf 16040927441) (lf 9150593979034708475980) (lf 16040927441) (lf 16040927441))) (node (node (lf 1261716) (lf 3309941) (lf 1044928579018129450) (lf 1261716)) (node (lf 105015911211163) (lf 837764098355052588) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 9371846801737359360040) (lf 15101272217) (lf 15101272217)) (node (lf 70926621139049) (lf 1062924286097981448) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 7158066364012550996100) (lf 70926889590881) (lf 78069352218636) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1134996726496591896) (lf 9445795942803289505896) (lf 15637749925)) (node (lf 117111478853765) (lf 8264898033328603856920) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 1144009971319963694) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 3326247) (lf 8707601871202370748430) (lf 11476885643)) (node (lf 16040583343) (lf 107214598045750) (lf 16040583343) (lf 16040583343)) (node (lf 100344237589254090412032012) (lf 9150512885654113337368) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1008916274136809536) (lf 1941613) (lf 1941613))) (node (node (lf 14295441557) (lf 3424597) (lf 8560226089090658467876) (lf 14295441557)) (node (lf 105015642841239) (lf 1135030264486920288) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762089264516544363790356) (lf 9298077834343338311710) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 950373879711924232) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140077751713934) (lf 3359103) (lf 7674674294856513683506) (lf 8191210140077751713934)) (node (lf 1423205656064114732) (lf 918834389206007862) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2056415) (lf 783720897457799212) (lf 2056415) (lf 2056415)) (node (lf 136905641238713) (lf 7231862342004387381256) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13221666949) (lf 3162371) (lf 828753594659684364) (lf 13221666949)) (node (lf 102815948431499) (lf 1008913529518686238) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893165191) (lf 7379481339386699038744) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 9372062977818008420398) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431691) (lf 3277107) (lf 1152999578522845198) (lf 113809185431691)) (node (lf 1417361) (lf 1116999922454822970) (lf 1417361) (lf 1417361)) (node (lf 100949364644900102929465414) (lf 9150341752166807830558) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 1135023662652096576) (lf 16980484301) (lf 16980484301))) (node (node (lf 12282224791) (lf 3440993) (lf 7674674288259443916838) (lf 12282224791)) (node (lf 66524279136281) (lf 1008889889079164952) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038938879508502) (lf 7600833269868454576168) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724936103172250566740) (lf 950373881590972452) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10773348923201055662114) (lf 107212988088350) (lf 9445588750832151019576) (lf 10773348923201055662114)) (node (lf 34638576082975) (lf 113259361976384) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305037) (lf 8264979109117012951084) (lf 15101305037) (lf 15101305037)) (node (lf 16980599019) (lf 6789167505832317108232) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1122313) (lf 3244301) (lf 936849882931986444) (lf 1122313)) (node (lf 33538124849165) (lf 107213926957100) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035269) (lf 9371765728147973521432) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 9150485880549023481910) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574581174410) (lf 3375425) (lf 8781397866791225835556) (lf 7600842271574581174410)) (node (lf 12416606373) (lf 138546787147840) (lf 12416606373) (lf 12416606373)) (node (lf 1513262256791076940) (lf 7527055295275178770462) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 13503584176538181550126) (lf 9150512912042392404040) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 972878684850667668) (lf 3178861) (lf 8707800042780114944038) (lf 972878684850667668)) (node (lf 16711622825) (lf 1134993977180651550) (lf 16711622825) (lf 16711622825)) (node (lf 6510288981) (lf 9297978760649094119464) (lf 6510288981) (lf 6510288981)) (node (lf 8121147447) (lf 127557509644348) (lf 8121147447) (lf 8121147447))) (node (node (lf 100617059377319) (lf 113259361976387) (lf 1044942872669356092) (lf 100617059377319)) (node (lf 140200551833759) (lf 1135019265948090444) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 9371846803936382615596) (lf 1826975) (lf 1826975)) (node (lf 114852675792889672121417788) (lf 9445561702846107680776) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1106053) (lf 9445881521099734106334) (lf 9002947931467330224136) (lf 1106053)) (node (lf 57727112224777) (lf 878301993096364056) (lf 8560172060188781084734) (lf 57727112224777)) (node (lf 614467) (lf 6862900447727854010392) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 819750793988456494) (lf 1876163) (lf 1876163))) (node (node (lf 7379454313395251101828) (lf 3490079) (lf 1062977062656868364) (lf 7379454313395251101828)) (node (lf 61027123585039) (lf 927848737299611694) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772278987) (lf 8265042148516679974936) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 7600959380553625829434) (lf 1925227) (lf 1925227))) (node (node (lf 10182981044251920580612) (lf 3391821) (lf 9445561718239270469668) (lf 10182981044251920580612)) (node (lf 93694038668630720082395158) (lf 1144026468625399884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085524113) (lf 1008893184392560670) (lf 123709085524113) (lf 123709085524113)) (node (lf 1958097) (lf 9372081008709192351820) (lf 1958097) (lf 1958097))) (node (node (lf 14765211796) (lf 3424633) (lf 1153014971685634090) (lf 14765211796)) (node (lf 855786745484361882) (lf 1008900884195442732) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9150593986187708924056) (lf 9298077839840896450600) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 70926621024313) (lf 6272532570977943535624) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 2483101701) (lf 14167680481138641207360) (lf 747687700647411724) (lf 2483101701)) (node (lf 15637749897) (lf 878297595452440606) (lf 15637749897) (lf 15637749897)) (node (lf 8412634141899923931268) (lf 6862963498122637312024) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 9150485876150976970798) (lf 7852630117) (lf 7852630117))) (node (node (lf 1207006482449645572) (lf 3195179) (lf 8560054940210190172174) (lf 1207006482449645572)) (node (lf 131403384971431) (lf 954870335600754742) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 9298113859841822457880) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 927853678659469376) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 3359063) (lf 8707908128071660404772) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1144052856904466556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 9150539910550412492830) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 116010825220108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6510092313) (lf 3473791) (lf 1153019369732145202) (lf 6510092313)) (node (lf 35738356244527) (lf 1135007171320184886) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056395) (lf 7822203208151649861676) (lf 2056395) (lf 2056395)) (node (lf 9445854497302812360920) (lf 8781388844198808289288) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 828755793682972684) (lf 2617319431)) (node (lf 6862972516324592599178) (lf 1144021518340046878) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120453641) (lf 9150368770466037219352) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 9371783759039157452854) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3178809) (lf 828743699323617300) (lf 96217938927759)) (node (lf 32439284424723) (lf 109962102112320) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644899552838074382) (lf 774706001621647390) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 1144037459110920256) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677893641) (lf 3539297) (lf 855775192826740774) (lf 1677893641)) (node (lf 66524279021593) (lf 756691608480841758) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023641) (lf 9297933724652820332584) (lf 2023641) (lf 2023641)) (node (lf 16443662549) (lf 1098994318561935396) (lf 16443662549) (lf 16443662549))) (node (node (lf 11611218085) (lf 107214061830190) (lf 8707800052675719594040) (lf 11611218085)) (node (lf 69823216672815) (lf 138548129792064) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353237) (lf 918828887084367916) (lf 16980353237) (lf 16980353237)) (node (lf 17114816699) (lf 7674611221371986198536) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 9740205152083657170950) (lf 3211535) (lf 1098979471933243404) (lf 9740205152083657170950)) (node (lf 11068532865973856010252) (lf 954870334929666092) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595131529) (lf 7822257240352062128152) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 9298077847537477845046) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114908697059465) (lf 3506497) (lf 7010528450110397169700) (lf 114908697059465)) (node (lf 16443138213) (lf 918844288233209928) (lf 16443138213) (lf 16443138213)) (node (lf 123709085573325) (lf 819741997895434270) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 9150593976835685220424) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 3342701) (lf 8781695105466144456742) (lf 1269787)) (node (lf 1531963) (lf 819747500822282280) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 918826688061112360) (lf 6510288969) (lf 6510288969)) (node (lf 8523800631) (lf 140751649374268) (lf 8523800631) (lf 8523800631))) (node (node (lf 100617059360903) (lf 123154966773795) (lf 1153029265336860732) (lf 100617059360903)) (node (lf 1144019321196298398) (lf 1117005966950203470) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9445746397716005191888) (lf 9150503889449974857772) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445872513900345131228) (lf 1044909887320457224) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138823) (lf 9408965512754617893054) (lf 9445777875628221857800) (lf 1138823)) (node (lf 101716168335525) (lf 900809545872900120) (lf 9002947964452679057476) (lf 101716168335525)) (node (lf 1613893) (lf 8264852997332330070040) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 9371783754641110941742) (lf 1892547) (lf 1892547))) (node (node (lf 1138699) (lf 3260709) (lf 1099008059235991564) (lf 1138699)) (node (lf 11745452199) (lf 1116988376039227438) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162635) (lf 7600977376260437671960) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846266603) (lf 9298086856935755857978) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876947) (lf 3408207) (lf 1044925280483246116) (lf 10268876947)) (node (lf 105015777091763) (lf 1135020364117164099) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 7600959365160463040542) (lf 696403) (lf 696403)) (node (lf 1941713) (lf 9371954912317672259668) (lf 1941713) (lf 1941713))) (node (node (lf 4228112399) (lf 3187075) (lf 8560172049193664806954) (lf 4228112399)) (node (lf 1126002723126591642) (lf 837765197866680366) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007699) (lf 9150593959243499175976) (lf 1007699) (lf 1007699)) (node (lf 113643491687329514818043960) (lf 666607515668217864) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4630618117) (lf 17249067257) (lf 855774093314916364) (lf 4630618117)) (node (lf 32438747488267) (lf 89620801388574) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302198343) (lf 7600833261072361553944) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 8265060175009817395246) (lf 7852564517) (lf 7852564517))) (node (node (lf 1207006484530044932) (lf 3326251) (lf 8707691943194918322190) (lf 1207006484530044932)) (node (lf 131403384938639) (lf 1144021519950659638) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027697860) (lf 9371954879332323426328) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110016824868412175078228012) (lf 1135019264605519936) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3691241495) (lf 3359067) (lf 8781713118765142343716) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 783709907710230552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 9371954882630858309662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415253) (lf 129757338238988) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 417827) (lf 3211649) (lf 882806686598266936) (lf 417827)) (node (lf 35738356211743) (lf 918836588229263418) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 9371729710346070769708) (lf 1810525) (lf 1810525)) (node (lf 9445854497302006923448) (lf 6789149491433807593480) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1044928579017981964) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 92369916002344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729259970569) (lf 819738699360550936) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 954863182198341686) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955787) (lf 3391803) (lf 1153002877057728532) (lf 113810124955787)) (node (lf 11289920813158002606098) (lf 116561319460928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092566125265038) (lf 8264916051025648255006) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324303) (lf 7600977402648716738632) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84628054252196339615170568) (lf 3309923) (lf 1062940778772791334) (lf 84628054252196339615170568)) (node (lf 11511308769138242289688) (lf 837756401773658142) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1728663) (lf 8264925063722461151272) (lf 1728663) (lf 1728663)) (node (lf 16712114405) (lf 122607895019576) (lf 16712114405) (lf 16712114405))) (node (node (lf 8412490009117514285188) (lf 9664200739) (lf 9445795916415010439224) (lf 8412490009117514285188)) (node (lf 105015911309487) (lf 954873081829687368) (lf 105015911309487) (lf 105015911309487)) (node (lf 2072797) (lf 1116987273641459756) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 9445498652451324379144) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110510650499207) (lf 3195157) (lf 114354578489356) (lf 110510650499207)) (node (lf 15906218149) (lf 1008913530458210348) (lf 15906218149) (lf 15906218149)) (node (lf 7969930299079227113608) (lf 9371783742546483036184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 9150593966940080570422) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 3195205) (lf 8707628904894762926116) (lf 1204243)) (node (lf 16443187349) (lf 1008916278633300040) (lf 16443187349) (lf 16443187349)) (node (lf 14027448521) (lf 837756396404949022) (lf 14027448521) (lf 14027448521)) (node (lf 17114718383) (lf 9372081006510169096264) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269907) (lf 3285391) (lf 828755793951522858) (lf 1269907)) (node (lf 33539064487963) (lf 918826692624613416) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 1116985074618204200) (lf 5973286937) (lf 5973286937)) (node (lf 16712130743) (lf 1153025966802100286) (lf 16712130743) (lf 16712130743))) (node (node (lf 8486285992611741450374) (lf 136349106503747) (lf 1098992666072973372) (lf 8486285992611741450374)) (node (lf 4362592317) (lf 1117009265485086804) (lf 4362592317) (lf 4362592317)) (node (lf 1153045214564909264) (lf 8265069181109560524844) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1139548161054703836) (lf 1152996279987961864) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 155653) (lf 115457138711704186634747998) (lf 7674728314962298044424) (lf 155653)) (node (lf 22542605918217) (lf 139647641436227) (lf 1153049056546455612) (lf 22542605918217)) (node (lf 70922862567481) (lf 1144037460319125600) (lf 70922862567481) (lf 70922862567481)) (node (lf 942183) (lf 9150593961442522431532) (lf 942183) (lf 942183))) (node (node (lf 110511187370117) (lf 3375385) (lf 140746078781452) (lf 110511187370117)) (node (lf 61026049810471) (lf 878301994572759086) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 1008889885857677336) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 900822184887844922) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 3293511) (lf 7010591500505180471332) (lf 12013707411)) (node (lf 134152365310100) (lf 927853686511222860) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085556937) (lf 9150422816960100646942) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960209) (lf 9150539935839179931724) (lf 16040960209) (lf 16040960209))) (node (node (lf 12550660251) (lf 3195253) (lf 855777391849996330) (lf 12550660251)) (node (lf 94905178124558541550600218) (lf 1134999474738790440) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 8265042157312772997160) (lf 14564368537) (lf 14564368537)) (node (lf 16577781943) (lf 74770817318920) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 70927023808609) (lf 738668406630367244) (lf 1335435)) (node (lf 128105521160359) (lf 1008895936929988632) (lf 9445777915210640457808) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 6715371531134182948888) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 1008901980485582894) (lf 1597603) (lf 1597603))) (node (node (lf 10403045515) (lf 3227943) (lf 6272631653468280750094) (lf 10403045515)) (node (lf 11745419407) (lf 1144021519413788718) (lf 11745419407) (lf 11745419407)) (node (lf 59928820162573) (lf 9371864807339775852568) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 918844280247222336) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 3293521) (lf 8560145024297365651492) (lf 14295441557)) (node (lf 101717107859607) (lf 1144030864524427348) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 7822338308443889827870) (lf 1744981) (lf 1744981)) (node (lf 1153052362330144976) (lf 9372081032898448162936) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 999903581552459926) (lf 3441021) (lf 9003074050948594499626) (lf 999903581552459926)) (node (lf 1423172670715281452) (lf 1135002773273673774) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810635) (lf 9372080988917983051816) (lf 1810635) (lf 1810635)) (node (lf 136905775456441) (lf 6789140484234552836104) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11074084997) (lf 17249050849) (lf 1098968476816801804) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 927848736225869854) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503794375) (lf 9371720692151699734552) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 9298167915131978907694) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879698046982) (lf 3162419) (lf 1044913185855340558) (lf 9961448981879698046982)) (node (lf 1433745) (lf 927848738104918074) (lf 1433745) (lf 1433745)) (node (lf 44535523106831) (lf 6420223629252828135454) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 1144027563506122816) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671546515) (lf 3318163) (lf 8560054953404329705510) (lf 10671546515)) (node (lf 66524816023607) (lf 918817896531591192) (lf 66524816023607) (lf 66524816023607)) (node (lf 974919) (lf 774711499179786280) (lf 974919) (lf 974919)) (node (lf 13724936103172250681444) (lf 1004403882979688484) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1351717) (lf 83572547936280) (lf 1098979471933276216) (lf 1351717)) (node (lf 34638576148527) (lf 1144016569598197818) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369941) (lf 9297978762848117375020) (lf 8389369941) (lf 8389369941)) (node (lf 8523833403) (lf 8707610875103090622472) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 101159096745996) (lf 11208417415)) (node (lf 33538124898317) (lf 837764099630121004) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485861384) (lf 8264961083723387158552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 7527172402059630149686) (lf 15638257831) (lf 15638257831))) (node (node (lf 6420178585566483398790) (lf 3277117) (lf 7674593222366639472676) (lf 6420178585566483398790)) (node (lf 12550824083) (lf 136352529055808) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412361) (lf 6862972508620426952734) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538450182190) (lf 9371864833728054919240) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 119309428007049) (lf 3260777) (lf 8707718977986822127654) (lf 119309428007049)) (node (lf 136901614297257) (lf 954849992085504030) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023575) (lf 7600878305864728363048) (lf 2023575) (lf 2023575)) (node (lf 9298276040563618513108) (lf 1153044112502423608) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88859811084653856798556166) (lf 109964250185800) (lf 1071961172301299772) (lf 88859811084653856798556166)) (node (lf 140200551866527) (lf 927853683088670796) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843423) (lf 8265042159511796252716) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419804) (lf 7674674271766769500168) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 548875) (lf 115457101795695841518534718) (lf 8560226073697495678984) (lf 548875)) (node (lf 57727112241161) (lf 878296495538143256) (lf 1153052355081388092) (lf 57727112241161)) (node (lf 1597507) (lf 6346391613663047041048) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 9372062976718496792620) (lf 1892581) (lf 1892581))) (node (node (lf 110512261243017) (lf 3490073) (lf 1062963868517138444) (lf 110512261243017)) (node (lf 34637770711055) (lf 900815593925050414) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893214411) (lf 7527172385566955733016) (lf 13893214411) (lf 13893214411)) (node (lf 15638012073) (lf 1008908577555349562) (lf 15638012073) (lf 15638012073))) (node (node (lf 46730922074131) (lf 3457353) (lf 8707691955289546227748) (lf 46730922074131)) (node (lf 31339772796967) (lf 1117004870861127756) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556881) (lf 918821190502973470) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958121) (lf 9298167931624653324364) (lf 1958121) (lf 1958121))) (node (node (lf 14765211796) (lf 3252619) (lf 1062942977796046890) (lf 14765211796)) (node (lf 138001528610987) (lf 94567664189484) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 7822338313941447966760) (lf 16711885001) (lf 16711885001)) (node (lf 70926621122665) (lf 1152996279987568648) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1089541) (lf 70926889590849) (lf 1062927584632881164) (lf 1089541)) (node (lf 128104447385737) (lf 1135014318682636312) (lf 9445831973799331790956) (lf 128104447385737)) (node (lf 117111747289221) (lf 9150341748868272947224) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 7527172397661583638574) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3424553) (lf 747675607495917582) (lf 13624500363)) (node (lf 16040452239) (lf 900827140072210486) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082885) (lf 9298086838244058185752) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478797) (lf 1117002666804314176) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1220741) (lf 3473749) (lf 8707800041680603316260) (lf 1220741)) (node (lf 100617327796375) (lf 1144037463741677664) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 9371864810638310735902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 1004417075240370184) (lf 16846332147) (lf 16846332147))) (node (node (lf 4362330137) (lf 3383707) (lf 936846584397135922) (lf 4362330137)) (node (lf 1423205656265465900) (lf 954863186225037366) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1826971) (lf 7379481350381815316524) (lf 1826971) (lf 1826971)) (node (lf 136905641107641) (lf 7674584199774221926408) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 91263491948556) (lf 13221798021)) (node (lf 129204227498123) (lf 1116999920575774750) (lf 129204227498123) (lf 129204227498123)) (node (lf 15503777927) (lf 7527055291976643887128) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 9372080992216517935150) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3359031) (lf 8560145012202737745934) (lf 87420906365063)) (node (lf 1384593) (lf 1135009371618508858) (lf 1384593) (lf 1384593)) (node (lf 100948774286038799349235726) (lf 6420241643651337650206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484269) (lf 1144030862041055296) (lf 16980484269) (lf 16980484269))) (node (node (lf 12282159239) (lf 3473761) (lf 8560118003799113007142) (lf 12282159239)) (node (lf 35737953443865) (lf 1116976280136253464) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777875) (lf 7822194198753371848744) (lf 1777875) (lf 1777875)) (node (lf 139104933028083) (lf 1062965521542905892) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88255274378863047984037892) (lf 92369916657704) (lf 7674728341350577111096) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 116557896908864) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980386013) (lf 9297996777246626889772) (lf 16980386013) (lf 16980386013)) (node (lf 16980598971) (lf 765686707470549000) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 1044936275599491084) (lf 40134926082057)) (node (lf 59927477723173) (lf 918828887084204067) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455598217) (lf 837753097870065688) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 7822338321638029361206) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574581174406) (lf 3408193) (lf 9445480653445977653284) (lf 7600842271574581174406)) (node (lf 12416606357) (lf 138551552344128) (lf 12416606357) (lf 12416606357)) (node (lf 1513262256791076936) (lf 8264925058224903012382) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114718443) (lf 9298086864632337252424) (lf 17114718443) (lf 17114718443))) (node (node (lf 7969822186296669536392) (lf 3195245) (lf 9002947947960004640806) (lf 7969822186296669536392)) (node (lf 16711622809) (lf 1144001176435408926) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 9371765736944066543656) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 129756532932668) (lf 8523800691) (lf 8523800691))) (node (node (lf 127005338443943) (lf 113262785069134) (lf 1062957271447273532) (lf 127005338443943)) (node (lf 140200551768223) (lf 1144026465202847820) (lf 140200551768223) (lf 140200551768223)) (node (lf 1843297) (lf 7600977387255553949740) (lf 1843297) (lf 1843297)) (node (lf 114852675792886373586534460) (lf 855758700152324104) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1138821) (lf 9445881521099733975230) (lf 9445669789237164769288) (lf 1138821)) (node (lf 57728185999369) (lf 878304192119652376) (lf 9445615775728450175038) (lf 57728185999369)) (node (lf 1614019) (lf 7379409281792660979736) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 8264961095818015064110) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793297612932) (lf 3178789) (lf 1099005860212703244) (lf 7379454317793297612932)) (node (lf 11142112669538808283150) (lf 954870335063883822) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893197963) (lf 9150485864056349065240) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 8265042167208377647162) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243039678052057092) (lf 3440973) (lf 855774093315112996) (lf 1243039678052057092)) (node (lf 93696104730989123407855654) (lf 954876383787122766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027399313) (lf 1116979577060065310) (lf 14027399313) (lf 14027399313)) (node (lf 1941737) (lf 9298167932724164952142) (lf 1941737) (lf 1941737))) (node (node (lf 1802388) (lf 3449251) (lf 8560145027595900534826) (lf 1802388)) (node (lf 1126004372998078634) (lf 1116987275252531244) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761931) (lf 9371864816135868874792) (lf 761931) (lf 761931)) (node (lf 113643749955258445950943320) (lf 639585917903945736) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4630585349) (lf 141304359002361) (lf 765702099425329164) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 819744752982736926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670170696942895236) (lf 774702703086764056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 9371846805035894243374) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121270128132100) (lf 3244331) (lf 8707628892800135020558) (lf 9887797121270128132100)) (node (lf 131403384971407) (lf 1008906383028650038) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 9371900836136794882072) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590604) (lf 954875276826345536) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2080579607) (lf 3408215) (lf 8781695104366632828964) (lf 2080579607)) (node (lf 9076653869361651925158) (lf 711652313672171544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 9298113863140357341214) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 14160461836) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 3506559) (lf 8707718984583891894322) (lf 303139)) (node (lf 35738356244511) (lf 1144014370574942262) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 8264925065921484406828) (lf 1663131) (lf 1663131)) (node (lf 9445854497302812360888) (lf 9002749773083725561864) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 93462515236876) (lf 2617368583)) (node (lf 8633913991695816810658) (lf 774711505823563816) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729259986953) (lf 9297942723055982067736) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 900819985864589366) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124972175) (lf 3211577) (lf 882786895388966932) (lf 113810124972175)) (node (lf 63225878470707) (lf 109964249595968) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092566125297862) (lf 7379472335485979164702) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127393965) (lf 1135043453861691456) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825410069) (lf 3162467) (lf 882796790993616934) (lf 3825410069)) (node (lf 11511056563710617518104) (lf 774706006990356510) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777815) (lf 9371720700947792756776) (lf 1777815) (lf 1777815)) (node (lf 139104933028069) (lf 122606955495466) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15369314469) (lf 100065222352950) (lf 9445669815625443835960) (lf 15369314469)) (node (lf 69823216672799) (lf 139647641436224) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810645) (lf 927836086473326636) (lf 1810645) (lf 1810645)) (node (lf 16846315707) (lf 8560054936911655288840) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9740205152083657170948) (lf 3293455) (lf 1153022668266995724) (lf 9740205152083657170948)) (node (lf 11611234469) (lf 1008900880973791267) (lf 11611234469) (lf 11611234469)) (node (lf 119311039013001) (lf 8264979098121896673304) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757368004680) (lf 9371864823832450269238) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14026940559) (lf 3522881) (lf 7231889378995314442276) (lf 14026940559)) (node (lf 16443138197) (lf 927851485340483656) (lf 16443138197) (lf 16443138197)) (node (lf 14027448525) (lf 7527091324072197799966) (lf 14027448525) (lf 14027448525)) (node (lf 16040911055) (lf 9298167929425630068808) (lf 16040911055) (lf 16040911055))) (node (node (lf 3959676955) (lf 3162479) (lf 8781713119864653971494) (lf 3959676955)) (node (lf 34638710399027) (lf 837761899331797032) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120967257) (lf 927833887450071080) (lf 8120967257) (lf 8120967257)) (node (lf 16712130803) (lf 140746079068220) (lf 16712130803) (lf 16712130803))) (node (node (lf 127005338427527) (lf 123156242235488) (lf 1044949469739221052) (lf 127005338427527)) (node (lf 1144019321196232862) (lf 1135020365459718222) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1013431976714764496) (lf 9298077842039919706156) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1153060609606975724) (lf 1062924286098374664) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1204359) (lf 2105473) (lf 8781713103371979554824) (lf 1204359)) (node (lf 92919941079177) (lf 900827138058944536) (lf 9445669822222513602628) (lf 92919941079177)) (node (lf 46734412161093) (lf 9150296712871999160344) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 900815587818078254) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3309861) (lf 1153051255569743884) (lf 1006739467)) (node (lf 12819226795) (lf 1116999921649516590) (lf 12819226795) (lf 12819226795)) (node (lf 59928551710789) (lf 7822338305145354944536) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 8265096210403906191418) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220755) (lf 3440975) (lf 1062939679261163556) (lf 1220755)) (node (lf 101717107957927) (lf 1135020368882270286) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 8265042151815214858270) (lf 1745107) (lf 1745107)) (node (lf 17248886993) (lf 9372081013107238862932) (lf 17248886993) (lf 17248886993))) (node (node (lf 86441664369572064459407374) (lf 3219847) (lf 9445615764733333897258) (lf 86441664369572064459407374)) (node (lf 35738222026797) (lf 95667175817262) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007691) (lf 9298167911833444024360) (lf 1007691) (lf 1007691)) (node (lf 113643749955258445145505848) (lf 7674512142180183867400) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 2483200005) (lf 141304358969569) (lf 936838887815544844) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 107212987432990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6912811079) (lf 7822194189957278826520) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 9298077843139431333934) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3457325) (lf 9445561706144642564110) (lf 1171471)) (node (lf 131404458745999) (lf 102265520652346) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472298815690) (lf 9298275989428408090648) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16980484331) (lf 1144026463994478656) (lf 16980484331) (lf 16980484331))) (node (node (lf 10268893331) (lf 3391835) (lf 9445795905419894161444) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 819738704729260056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 9298275992726942973982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867109) (lf 140751649374220) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1351843) (lf 10939924547) (lf 936849882932019256) (lf 1351843)) (node (lf 69823350956087) (lf 927843787484020794) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 819749694476828716) (lf 6510321749) (lf 6510321749)) (node (lf 9445854496202495295672) (lf 747672308961034248) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 10134560903) (lf 3358983) (lf 1062942977795899404) (lf 10134560903)) (node (lf 1417261) (lf 107213658521640) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 7379517368183718068248) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1008906378532094006) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 3522875) (lf 6272640672762163413028) (lf 96217938911367)) (node (lf 11289920815357025861650) (lf 123151745286179) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092016033906830) (lf 9150359766565317345310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 61030076637231) (lf 7822338331533634011208) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 84122774184073) (lf 3342691) (lf 1071947978161750054) (lf 84122774184073)) (node (lf 12416639145) (lf 86871082795038) (lf 12416639145) (lf 12416639145)) (node (lf 2023647) (lf 9150368779262130241576) (lf 2023647) (lf 2023647)) (node (lf 16712114389) (lf 1004407182856798264) (lf 16712114389) (lf 16712114389))) (node (node (lf 1368103) (lf 10939924544) (lf 9445804923614265196600) (lf 1368103)) (node (lf 105015911309471) (lf 1008916277358231624) (lf 105015911309471) (lf 105015911309471)) (node (lf 794719) (lf 1135001672419377196) (lf 794719) (lf 794719)) (node (lf 70926889558125) (lf 801715504489578504) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 92919001325703) (lf 3227925) (lf 127550328635404) (lf 92919001325703)) (node (lf 129753983303844) (lf 1116987276527599660) (lf 129753983303844) (lf 129753983303844)) (node (lf 8560226109437932765320) (lf 900803493190172696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712016103) (lf 9298167919530025418806) (lf 16712016103) (lf 16712016103))) (node (node (lf 3422724115) (lf 3227973) (lf 8781415881189735350308) (lf 3422724115)) (node (lf 16443023509) (lf 1008916280780783688) (lf 16443023509) (lf 16443023509)) (node (lf 114912858284177) (lf 7379535385880762466334) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040714415) (lf 7822347340931912024140) (lf 16040714415) (lf 16040714415))) (node (node (lf 1269899) (lf 3309935) (lf 7010591503803715354666) (lf 1269899)) (node (lf 67624059232307) (lf 927833891879370792) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901657) (lf 1134999473396121640) (lf 8120901657) (lf 8120901657)) (node (lf 17114783987) (lf 1153044112905076798) (lf 17114783987) (lf 17114783987))) (node (node (lf 8486322021408760414342) (lf 136352529252472) (lf 1153035862406725692) (lf 8486322021408760414342)) (node (lf 70922862583869) (lf 1135023663994601556) (lf 70922862583869) (lf 70922862583869)) (node (lf 843877) (lf 9298086849239174463532) (lf 843877) (lf 843877)) (node (lf 1153060609204256988) (lf 7231979435594699227144) (lf 1153060609204256988) (lf 1153060609204256988)))))) (node (node (node (node (node (lf 90119) (lf 115457138711704186634616894) (lf 8560172030501967134728) (lf 90119)) (node (lf 57727112241189) (lf 139651064135806) (lf 1071986461069115452) (lf 57727112241189)) (node (lf 8657575997) (lf 1135043455203901560) (lf 8657575997) (lf 8657575997)) (node (lf 942187) (lf 9298167914032467279916) (lf 942187) (lf 942187))) (node (node (lf 92919001391241) (lf 3408153) (lf 1062953972912341004) (lf 92919001391241)) (node (lf 34637770743823) (lf 878304193596047406) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302231115) (lf 1116976278525181976) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 918836583665762362) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013756563) (lf 3375433) (lf 7231952429390097743908) (lf 12013756563)) (node (lf 134152767963284) (lf 954875282128011340) (lf 134152767963284) (lf 134152767963284)) (node (lf 14027432137) (lf 9297996769550045495326) (lf 14027432137) (lf 14027432137)) (node (lf 1958125) (lf 9298113888429124780108) (lf 1958125) (lf 1958125))) (node (node (lf 12550627475) (lf 3228021) (lf 882798990016872490) (lf 12550627475)) (node (lf 105015911276715) (lf 1144006673993547816) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 9150485872852442087464) (lf 15101272265) (lf 15101272265)) (node (lf 9372063017957968363702) (lf 882780298318807048) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1597579) (lf 70927023808577) (lf 765690004797243404) (lf 1597579)) (node (lf 12416524453) (lf 1008913529116033048) (lf 9445831958406169002064) (lf 12416524453)) (node (lf 117111747322053) (lf 756688304577249304) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1116988373153087534) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3260711) (lf 6789140487533087719438) (lf 11476787339)) (node (lf 16040452263) (lf 878304194132918326) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 7822347312344609701912) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 927851479636181056) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876933) (lf 3375445) (lf 8707718976887310499876) (lf 10268876933)) (node (lf 135802102669479) (lf 1144030866671910996) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 8265060166213724373022) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 116007604027400) (lf 1990771) (lf 1990771))) (node (node (lf 999903581552459918) (lf 3506557) (lf 9445795908718429044778) (lf 999903581552459918)) (node (lf 11658900736126696767532) (lf 1144009972528431150) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056413) (lf 6715398563727063498796) (lf 2056413) (lf 2056413)) (node (lf 141303956283577) (lf 738665109706276872) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 13221568645) (lf 17249018081) (lf 1153011673150554124) (lf 13221568645)) (node (lf 102816082665643) (lf 954870333990141982) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512007) (lf 6715398552731947221016) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 9371954891426951331886) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593105863866925062) (lf 3195187) (lf 1062927584633257998) (lf 9961593105863866925062)) (node (lf 11611218065) (lf 954870335869190202) (lf 11611218065) (lf 11611218065)) (node (lf 61028331806735) (lf 7600815249972386922526) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676941) (lf 1008922871206674496) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282159251) (lf 3375457) (lf 8707628905994274553894) (lf 12282159251)) (node (lf 31339772715033) (lf 927825095786348568) (lf 31339772715033) (lf 31339772715033)) (node (lf 581655) (lf 7379472340983537303592) (lf 581655) (lf 581655)) (node (lf 13724918087124272316500) (lf 116009483075620) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 55528088969221) (lf 107212585435160) (lf 1153022668267028536) (lf 55528088969221)) (node (lf 34638576148511) (lf 109960827043904) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369933) (lf 9371765739143089799212) (lf 8389369933) (lf 8389369933)) (node (lf 17114833147) (lf 8781397851398063046664) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13356032135) (lf 3178765) (lf 855785088431357964) (lf 13356032135)) (node (lf 59927477723179) (lf 878304193461829676) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147973) (lf 9150404799263056248856) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 7600959378354602573878) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600770206283894702214) (lf 3244351) (lf 8560036937906308562980) (lf 7600770206283894702214)) (node (lf 16308986035) (lf 138546787123235) (lf 16308986035) (lf 16308986035)) (node (lf 53331750395977) (lf 783713200876404766) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503516619794991923246) (lf 7822347338732888768584) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 828746454143238280) (lf 3309929) (lf 8560172046994641551398) (lf 828746454143238280)) (node (lf 136901614297241) (lf 1008893187614048286) (lf 136901614297241) (lf 136901614297241)) (node (lf 9076798002143725928598) (lf 8264961092519480180776) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 122608297689148) (lf 2023543) (lf 2023543))) (node (node (lf 88859811120682653817520134) (lf 112159850332227) (lf 1153025966801928252) (lf 88859811120682653817520134)) (node (lf 105015642808479) (lf 954875280852942924) (lf 105015642808479) (lf 105015642808479)) (node (lf 1827023) (lf 9150485875051465343020) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 8560117987306438590472) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 548883) (lf 140204578889919) (lf 8707800026287440527368) (lf 548883)) (node (lf 31338833158153) (lf 878297595049787416) (lf 1153055653616320572) (lf 31338833158153)) (node (lf 565315) (lf 6420178589958019465240) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 9372080991117006307372) (lf 1925349) (lf 1925349))) (node (node (lf 6198790635083801870468) (lf 3293467) (lf 1098992666072973324) (lf 6198790635083801870468)) (node (lf 61027123585063) (lf 900827139535339566) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772262603) (lf 7600959361861928157208) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 1135009369000771642) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46730922074117) (lf 3490121) (lf 8781478931584518651940) (lf 46730922074117)) (node (lf 34638441930791) (lf 1135019269370642508) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432081) (lf 927828389891932190) (lf 14027432081) (lf 14027432081)) (node (lf 17248936145) (lf 9371954907919625748556) (lf 17248936145) (lf 17248936145))) (node (node (lf 14765211796) (lf 3375481) (lf 1071950177185005610) (lf 14765211796)) (node (lf 102816351084699) (lf 900814493138354220) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 8265060171711282511912) (lf 14564270233) (lf 14564270233)) (node (lf 70926621122617) (lf 6051171642093026263048) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 872488965) (lf 70926889394241) (lf 1152999578522468364) (lf 872488965)) (node (lf 12416524425) (lf 1144021517937393688) (lf 9445831974898843418734) (lf 12416524425)) (node (lf 8412670172896167502018) (lf 6420241640352802766872) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 7600959373956556062766) (lf 7047258181) (lf 7047258181))) (node (node (lf 909820593553129611) (lf 3457321) (lf 8707610878401625505806) (lf 909820593553129611)) (node (lf 105015105904807) (lf 918841538581725238) (lf 105015105904807) (lf 105015105904807)) (node (lf 130305886871749) (lf 8265096191712208519192) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478765) (lf 1135017065582231616) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14295408773) (lf 3490133) (lf 9002947946860493013028) (lf 14295408773)) (node (lf 105015642742935) (lf 1135043458626453624) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 9150512888952648220702) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 116009482878988) (lf 16443662515) (lf 16443662515))) (node (node (lf 6509813785) (lf 3408255) (lf 1062947375842558002) (lf 6509813785)) (node (lf 1564735) (lf 1008906381753581622) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 7527055302971760164908) (lf 2056403) (lf 2056403)) (node (lf 141303956054201) (lf 8560027915313891016712) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1105927) (lf 3195139) (lf 1062940778772611084) (lf 1105927)) (node (lf 129205167055019) (lf 1134996726899245086) (lf 129205167055019) (lf 129205167055019)) (node (lf 8486430125394151096454) (lf 7822203197156533583896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 837769590544482358) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 3424567) (lf 765693304540315668) (lf 96216999387271)) (node (lf 95669055717520) (lf 1135014320964337722) (lf 95669055717520) (lf 95669055717520)) (node (lf 100949364644900102929465358) (lf 6715389548831227346974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 1117015860944044096) (lf 15906480301) (lf 15906480301))) (node (node (lf 6715326495144419672198) (lf 3490145) (lf 8707691956389057855526) (lf 6715326495144419672198)) (node (lf 66524816023593) (lf 1134990678645768216) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827033) (lf 8264916056523206393896) (lf 1827033) (lf 1827033)) (node (lf 16712114419) (lf 1062972118612672548) (lf 16712114419) (lf 16712114419))) (node (node (lf 10773348921001831055364) (lf 107213927612460) (lf 8707746009480191049784) (lf 10773348921001831055364)) (node (lf 69823216705567) (lf 123154966773824) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843421) (lf 9371783753541599313964) (lf 1843421) (lf 1843421)) (node (lf 17114816755) (lf 7010528434717234380808) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 9740061028098481635332) (lf 3326221) (lf 1062950674377408524) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 918828892922937388) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 7379535382582227583000) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 8265060179407863906358) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842271574514024582) (lf 3440961) (lf 6789167521225479897124) (lf 7600842271574514024582)) (node (lf 16443187379) (lf 139651063988288) (lf 16443187379) (lf 16443187379)) (node (lf 1513262256791060552) (lf 9371729702649489375262) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040943823) (lf 9371873840927309676616) (lf 16040943823) (lf 16040943823))) (node (node (lf 972878684850667656) (lf 3244397) (lf 9445669805729839185958) (lf 972878684850667656)) (node (lf 136901614182553) (lf 774711504548495400) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901717) (lf 8264979106917989695528) (lf 8120901717) (lf 8120901717)) (node (lf 7986896951) (lf 129757338239036) (lf 7986896951) (lf 7986896951))) (node (node (lf 100616656707719) (lf 116559172468820) (lf 1071964470836232252) (lf 100616656707719)) (node (lf 860289795624386718) (lf 954876380364570702) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8657838161) (lf 7822338316140471222316) (lf 8657838161) (lf 8657838161)) (node (lf 139105067245805) (lf 882780298319200264) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1204357) (lf 9445881521099197104318) (lf 8707908112678497615880) (lf 1204357)) (node (lf 10920724715757726105608) (lf 89620398735384) (lf 8560226103384309628990) (lf 10920724715757726105608)) (node (lf 1630403) (lf 7526983234382605828120) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 837765192497971246) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399558) (lf 3195173) (lf 1153049056546455564) (lf 7379454317793767399558)) (node (lf 11142328850567594852366) (lf 1008901984982138926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8634004080183119200394) (lf 9298059816646293913624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 7822338323837052616762) (lf 7315742763) (lf 7315742763))) (node (node (lf 1243039678253408260) (lf 3457357) (lf 882795691481989156) (lf 1243039678253408260)) (node (lf 93696104730989123407855638) (lf 1008919579315667022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206673) (lf 1134993975837982750) (lf 15101206673) (lf 15101206673)) (node (lf 17248919761) (lf 9150593983432754987092) (lf 17248919761) (lf 17248919761))) (node (node (lf 1302559) (lf 3473785) (lf 8707718980185845383210) (lf 1302559)) (node (lf 1126004372998078618) (lf 1135001673762045996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007709) (lf 9150512894450206359592) (lf 1007709) (lf 1007709)) (node (lf 113643749955258445950943288) (lf 7674485120582419595272) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409392645) (lf 17249067261) (lf 828752495148040204) (lf 1409392645)) (node (lf 32438747504683) (lf 878301993499017246) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670172895966150788) (lf 7379472332187444281368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 7600977388355065577518) (lf 7315693605) (lf 7315693605))) (node (node (lf 1207006484530044938) (lf 3260715) (lf 828740400788733966) (lf 1207006484530044938)) (node (lf 105015105872015) (lf 1008913531129298998) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 9150593950447406153752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429788191944845590572) (lf 1008918473160097856) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3691192343) (lf 3424599) (lf 9003056033251550101540) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 756688309945958424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 9150593953745941037086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867123) (lf 14965768204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 319523) (lf 3539327) (lf 8707800049377184710706) (lf 319523)) (node (lf 69823350956091) (lf 102264245583930) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 9150368781461153497132) (lf 2056347) (lf 2056347)) (node (lf 9445854497302812229816) (lf 9445471630853560107016) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 4765048839) (lf 3293443) (lf 855777391849848844) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 878296496611885096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 9371729699350954491928) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 918834384642506806) (lf 7047274535) (lf 7047274535))) (node (node (lf 113811198713999) (lf 3277113) (lf 936830091722719252) (lf 113811198713999)) (node (lf 11289668611578869858322) (lf 112163272884288) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191291231262545068174) (lf 7527046288075924013086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298226494919463764140) (lf 1144050653250650176) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759285257) (lf 3195235) (lf 936839987327369254) (lf 31337759285257)) (node (lf 11511308769138242404392) (lf 783713206245113886) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1728711) (lf 783718698434543656) (lf 1728711) (lf 1728711)) (node (lf 139104933028053) (lf 855777393259298858) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11611185285) (lf 102264245608506) (lf 8707908139066776682552) (lf 11611185285)) (node (lf 69823216607263) (lf 918844284810657864) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353229) (lf 954857684640202796) (lf 16980353229) (lf 16980353229)) (node (lf 16846250171) (lf 8707628889501600137224) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 84122371432583) (lf 3326223) (lf 104457765879820) (lf 84122371432583)) (node (lf 15906218155) (lf 1008900885470511148) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035209) (lf 9150422813661565763608) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757368004648) (lf 8265069186607118663734) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 14026940553) (lf 3547567) (lf 7674611236765148987428) (lf 14026940553)) (node (lf 12416491669) (lf 927851487487967304) (lf 12416491669) (lf 12416491669)) (node (lf 114912858316945) (lf 8264961087021922041886) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911023) (lf 9371954905720602493000) (lf 16040911023) (lf 16040911023))) (node (node (lf 10404224882845061103626) (lf 3211631) (lf 9445795906519405789222) (lf 10404224882845061103626)) (node (lf 34638710399019) (lf 92368640933928) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 954855485616947240) (lf 6510288921) (lf 6510288921)) (node (lf 17114800375) (lf 140752454680636) (lf 17114800375) (lf 17114800375))) (node (node (lf 6715398561535624495238) (lf 123154966773827) (lf 1062963868517138492) (lf 6715398561535624495238)) (node (lf 1144019320927797406) (lf 1144027564714475598) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1153045214564942040) (lf 9371864818334892130348) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1153060609606975708) (lf 1071931485487333384) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1335431) (lf 70927023841401) (lf 9003074032256896827400) (lf 1335431)) (node (lf 12416524455) (lf 918841536568459288) (lf 9445777908613570691140) (lf 12416524455)) (node (lf 55531042054213) (lf 9297870665461944008728) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925315) (lf 918829986595995694) (lf 1925315) (lf 1925315))) (node (node (lf 1812045835) (lf 3326245) (lf 1153052355081388044) (lf 1812045835)) (node (lf 11745452175) (lf 1135002774548742190) (lf 11745452175) (lf 11745452175)) (node (lf 59928551710733) (lf 8265060162915189489688) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846282987) (lf 9298167921729048674362) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408787) (lf 3457359) (lf 1071946878650122276) (lf 14295408787)) (node (lf 105015777091751) (lf 1144027568137027662) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 9150485867354883948574) (lf 1728707) (lf 1728707)) (node (lf 2105577) (lf 9298276029010826690656) (lf 2105577) (lf 2105577))) (node (node (lf 105014032031887) (lf 3375485) (lf 8707800044979138199594) (lf 105014032031887)) (node (lf 68723839311931) (lf 954858788178526254) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608356753915930) (lf 9371954888128416448552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113643749955257345633878072) (lf 6125057697579801018376) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 4630683653) (lf 17249067233) (lf 1044925280483049484) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 900809546275553310) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4899528711) (lf 8264916047727113371672) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 8265069182209072152622) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794827) (lf 3359023) (lf 855761998687207438) (lf 43432789794827)) (node (lf 11745468585) (lf 107214866481210) (lf 11745468585) (lf 11745468585)) (node (lf 1062970472097464516) (lf 9372062965723380514840) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726093) (lf 954876376337989696) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671562903) (lf 3440987) (lf 9445831934216913190948) (lf 10671562903)) (node (lf 1515577) (lf 837753103238774808) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 6420241649148895789096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 950349690858405902) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368227) (lf 107212584542232) (lf 1044936275599523896) (lf 1368227)) (node (lf 35738356146207) (lf 954865385248292922) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321741) (lf 7527091331768779194412) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 7010510420318724866056) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 1153014971685486604) (lf 11208302727)) (node (lf 33538124898341) (lf 1008898686447255592) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877828) (lf 7527091320773662916632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1116992771199598646) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955783) (lf 3178813) (lf 6789149506826970382372) (lf 113810124955783)) (node (lf 12550856883) (lf 123156241842240) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 9297933719155262193694) (lf 1712209) (lf 1712209)) (node (lf 61029808201775) (lf 8265060189303468556360) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 101715094462601) (lf 3178857) (lf 1153012772662378534) (lf 101715094462601)) (node (lf 12416639129) (lf 900806796556959774) (lf 12416639129) (lf 12416639129)) (node (lf 1826967) (lf 9297942731852075089960) (lf 1826967) (lf 1826967)) (node (lf 16980549861) (lf 936849883133509688) (lf 16980549861) (lf 16980549861))) (node (node (lf 30239724216359) (lf 9664225344) (lf 882809985133166652) (lf 30239724216359)) (node (lf 140200551866551) (lf 1117002668415320136) (lf 140200551866551) (lf 140200551866551)) (node (lf 778319) (lf 1144008871808335916) (lf 778319) (lf 778319)) (node (lf 70926889558077) (lf 7674647250169005228040) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 110511187370119) (lf 3277077) (lf 129749620326412) (lf 110511187370119)) (node (lf 1433647) (lf 1116999921515298860) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 918817891968090136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 9371954895824997842998) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812127763) (lf 3260741) (lf 9445498667844487168036) (lf 1812127763)) (node (lf 101167016476820) (lf 1117002671837872200) (lf 101167016476820) (lf 101167016476820)) (node (lf 15101206735) (lf 7527109338470707314718) (lf 15101206735) (lf 15101206735)) (node (lf 140203773255855) (lf 9298086866831360507980) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1532059) (lf 3342703) (lf 8560118005998136262698) (lf 1532059)) (node (lf 34638576115755) (lf 954855489643642920) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 1144006672785080360) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 1153044113307729988) (lf 16577880247) (lf 16577880247))) (node (node (lf 8486322024707295297670) (lf 138548129792067) (lf 1062977062656868412) (lf 8486322024707295297670)) (node (lf 4362592313) (lf 1144030863249358932) (lf 4362592313) (lf 4362592313)) (node (lf 876645) (lf 8265096202707324796972) (lf 876645) (lf 876645)) (node (lf 2089087) (lf 7674701293364533772296) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p38923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4186837905ae0d5c462899b11a50d661798fde82273f040ea8f9d03ae1cd40898ff106b240341158cd7200a149c38a8dee91034a5443343599fe20d6443dc7e30fbe21666f9900e86b3075c6f68fe50f2218b40ea8f9d0416195c1ac867b08a221543a5898b10b2220443d48d7882a0134327843290f7075c6f681d51f3a3e2401b9235022d21562928527200a18ce20a804d0c9e10d21acc1d71bda3f943c8862d0c663f7c0ea8f9d037a258442888e112da26143a587450a4a149c3038727200a1054026864f086e12647f88359201e1aec1388f8886b33fc41848f8906b20ea41d6837304ca0ba47e980230d3a09621acc71924d9044e7e081d51f3a075c6f68fe502260804115900d0c5a1e4432b887b0a4a149c8028415009a193c21a84510cf6259442a88d706b121ee7e081130456403432b81d71bda3f943c8862d040207547ce8677036e257c4b0884d10a2228443d84830002002408a435986b23f92089c1d51f3a075c6f68fe519ae401431c803f0a4e37d480687910cae082c0899297914221344af867682273f941058657036e3e7424180090cee2584428887b246a044a6fac1d51f3a075c66b90050a4e37d26f7cf89200a3cac80784bb094e09c46f785d50a7d4a564cd88b09beb3fc47c490050e6a1c5438f900f09761f8c25382711bea37bc2ea87fc8c6706dc0ea8f9d03ae37b47f280fd0e520c3416d88c5109a260c3198cd7200a18e429387470f221e3c806871f202918ce0eb8ded1fca0c340db872903aa3e7407e82db118a21344698201045640343c88359a46a0d620eac1d7037a01240ea900f0c92076c11582f105fa40347f88fdf202618b431992878fbe37ce38c90149b7f228c6a4c99d118d07560ea8f888c671ca40dd81d71bda35247f241d5a50e3f4c02481d71bda3f9417882fd1fe23f7c80982710fc606ec394863303aa335c6a4c201043208ac7e0900d061a1e443a28983109a2284462848300120b6a0ead0131fbe1aac0eb8ded1fca06f480284bb094e07540ed821904563f04806830d0f2236fc6f9877b067215543dc41d583ae37b47f281bd0c1a183c32181d5201a35241058fc105364a3e0fd92898036095a943c0a104d24a1c7f844c18aaa0cea25dc4c10b4a12ea942d2510325075e94290050c9e09ec8078ff11f1209d47e981d701421a5c12e92871f3a4a247ef82f3202618cc80987e31f3a00dc050869704ba3cac94786bb252702e4948c97110db2514436528f882a12642198437251b1604945c5d50a754a2601b8415014206e41bc80fd048622c4426886710f202e408a84990a4a10da943c69703720bdc17882fd1fca3f7c80983790c661f8c3948243116222d4426885311be260c46483a70e8a0d1416c52859f1209d47e980a104f6403c34b81b91fe2097431a84a700764a147ef8379048649e693c88b0a50b00ec20782f105e63e74809852701721094941c86b11fb263447e5279909a49e26f6c227037a335c8028ded002a00b40248f9d05d60be47ef90131fe206ec07e87290a4e045443c884d118a0b741b9837906ea3f4c7ff829d04a54a060508269017137b61138cd7200a06f40ed82f705d60be430786290c923e747ef90131fe2403c07e852703761ca43f187491306213446282dd06e60de41ba8fd31ffe0a7412a4cd7837a013432781da94df02847c44a6d9b5e29bc14282911fa63e5c53680a704a529b635190110d3a403c35386a50d263cac796824f1b5e37b47e0828f1ffe0e1c1c58fdf0b7229b466b8dbe94db29b418681df1fca35241138fad0c6e1ae40e5927f92de37de4c6889899af0f746e98cd70362173c6f84ded8d461a9c1278daf1bda0944808869d201e1a4c30b8a6f00c607fc0fd8df71ffe08641118fad201a18dc32a86b912d60b3442680e91ba625d426183c10dc537de18f8ff11fca100c6e94deda0223cb47cb84d9052637b47ff86e1018637dc1f28cd6a4fb18dc01e81d0a4f71a9c0568258a4f3219c05c52779f2e404405386a304ad49d635c88b1133625aa939c5c90afe17d2448c1b900aa0a0c0f240ed935a2242075c0eb003603b2912d217244a0ff48fa5271869e0d141a88c24a4df0d241a98c5aa4db3fc480a84051fc949ae029865703c949a60d68b5ea4cf153c2a6817d24cb02b42dc490d93022432931c5e50b0e144c2fa5261819a492a92fc5e524bb162492dc8470bed49662f284f3091a135a925c179034511be2f3924a88cf11bc2338566a4af0e1c174861d04b5495635282568faf1f5c3ea86268da31b440d59253830600aa241c65703cd11f6241855108f91a8620a85350c9610da34fc6a10d3e16e2928c17b02fa00aa927c58f02dd49364a48f3d934624a279ac183015d12ae24384aa9e673ccc79a84051e79203e2f48567101e16e2925c44309b549263e98816a48f123425b52458d46096a921c5db032949061b3859102dd24864498951136905c6129825702fe1a9435385b882cf05c42aa816689df116421084ef072b23ec4ce892087270e542db8392a47f1a5c35b523d8caa1a6437346d1828a06040d546c38d861b44313523b830a069291cc57d06961e6268acbd1180206c45b44c1d983a345476781af190d307660e8d37035a32da91bc179034930760d981b1183948d67ce81551fc948ce0dc828906ee08fa918c1b50399) (ReplayFast.packedGroup 6 0x2847e9869d254100361768f9d10f6044c7d681b505de404c31d803d03a2226c4bd887f113226344358897133a258444a899b12aa070c1008231043e0d748068fc105d2195c00b802901f604542928527200a4b543078693086e10d424c8451017219ec00687390c154b5629390050a4a195c0898fad036a18ec01e81d1113226344358897133a258444a899b11424b5405c849908624b662288678a5af4a6480a52d582263eb40da809b000e02840f28fd304fe096a94cc1131f5a18ec94c487b85da3e747f882ef202621ec0898fad036a18ec01e81d1113226344b792cf201a1e3480a92998e221c6494c52d3888e00aa43dc72702263eb40da863b007a074444d897b131221ec3a252d1814202e2967c1131f5a18ec38687152531108e207852708454b3645a898d11320742965c699259308fc963c8b5131a22640e552c58386185c30e81ff003a0ba2961d0111ffe48ce34c9232a583006c01181ff0c320ba295fc1131f5a4af601c8f88a57706d431d81caa5334a64807901125731a5435b52b7813a02c295ac8b1114208fc11e8603000e0792957c899131a238c1d248538142044c7d68039036a225442982410bfe0742429c89502263eb401c8fff036a22d442988c9255e3f040e881c90c0218ec10190131fca3fc41bb82ef1fbe0c4416c52b18b02159a957c89502263eb401c8fff255e40349588fdf256719940df81131f5a06d40e886290c6e18ec31e900f2026401439784150d831b0431352b1a55e403433281bf112a044c7d68039036a0dfc0e881c90c0218dc31d863d04020b6416e900f2026401418480fd03fa3e7400986cf0d414abe44a81131f5a4ab601c92ab836a18c40e852a980ce07f2953c04b0d411ed63da85530f79258e4c68962a54b06240c3802aa54706e445088b103ca001c1204869933a21a2950d00f0fc61aea94fc8b50c12224294ec69920214a6e91a8354a5331f8c807528f8562018c12b861703fd4a1e0db830d05b1213e4278010a4f3176c3fd44b584fe06dc18781e303c2196c02a9011056a3e5a212c40f0c72149c21244af896a12bc2dc48c59336231293bc377074949d62d984bc9be712646f952558d2a195435b860b12d6266c4aa47f58fea169c3fe4df5806e02c26f9c5250a4e37be21b90049bdb105421b498b80ce159a4c1c8ff12e725ec4c448a58d2e06e405084a71149257603181fa91cf07dc0fc801b0c2e096a469c6652019229693a824090b749e4120485590b625ca425c99b11411d2e0f280551f2d182642988a48753182c42d895c83af1a5c11f41d591462674459411383ae06f40898219130e3f4c1d48fff054618240ed801303ee0ca47ef81d507b30de47f841d583ae044c4c38fd304320ea47ff82a3037a18240ed801303f619a4808869903ee0ca47ef8f8901420c244c181d51f3a0f644648ff110a6099445a82428753044c4c188e7075118260ea8f9d0c9a404c0eb81130432335c321847d10aa37b47f2900d0f2218a430689871fa6260c802803f081e06f40fc81fb009e018c7cb80a30e96234c7ff83291fbe03f439480110e8e1824425474b861207547ce864d2026075c089821919ae190c23e88551bda3f9480687910c52260c1d48fff06521d2a4c3c219037a0a6c4b281db0c1a183c94749838432075c0de81b903763f4c7ef829b12ca076c306860f03f20b7c42c4965802600540fd861704ad239e10c81d7037a0dcc4698fd305362164129860f002a076a469c3771fe1216614d82548e973f7c39483d90e8e2314304c99b13050ea60ea8f9d03ae044c10c8cd7200a182480985270c7237b47f28ff107f237bc94383a911c6214c4c3874b0f22213638a900c8c13044c10c81d51f3a075c6f68fe5037a19340ed801505e63e247ef8ff101fa0dd418583f905ae231442688df074a09c4132900f1fa61a7414d82568227044c7f843d981fa0b5a1acc28113163f4a089c6091ffe044c80983d906ea0d621ecc1bd03ae3f043048fff11a63f4c4c58ded1fca0fe41878113202606dc7c489651be60a8414f90111f2e196c02a81e911422294426885311be239c1d283d904e2200c42c49659f82075c6f68fe50c123ffc1878113202619340db81d51f3a06f400a80a703b63e5c100822b05e601548068fdf090603f44b24df3837a094c92a82f314db05fc1cb498b84fe0a3c146927691a7075c6f68fe50c123ffc1fc8fc1036e0a041bb88d31f1125966df82d691a7028413283a5047a4a5446f46098226404c4698ff1201e18247e982670d2e3f040db81d51f3a075c6f68fe505e63f7c07e830d06f20b5c4648853116a214653782428c13044c80988d31fe219347e081b703aa3e740eb8ded1fca06f414e896503b6080411582f3201a3f7c07e830d1316026c0538f971f12015401b84831146214442788c70022182416d498b9f3a3f7c07e8657036e3cac796825704a6187c35386a306e60e2c80882d7118e214445181e309060a440278f97005604242b181a109aa03ba4b2d00f037a005402682571f12401425d86a3094e09c4536901091a7234c7f848e1a46a0442469c113202619347e081d71bda3f940de8f2b1e5a1c5438c900d202a49b4105879311a63f4c34e829d04aa095c1c5838d015a16e43f885d90dad234e08990131f8206dc0ea8f9d03ae37b47f282f31fbe)) (q (ReplayFast.packedGroup 6 0x2572469c00b1fca070c0898fad0402084446981fa90a70cac7e0824d1fa63e5c429828705163ffc8088669059210da429c24d1fa6028c12e81131f5a06d442983a7112a266c45892d4874f044c7d681b5074d214e0058fe502263eb47f8832b1f8209347e9825d036a0804108900d0cca10dc7ff823d86ee08f4458899b10a63e22195c24d1fa609740058fe502263eb410188e106563e5c2fec055050606d447281e50bfa180c0e592ed0e9523960da88a11146266c4ce88951166072c2ff874a91c3044c7d6820304ba06d47ff830f1fe200344cd8895074f4afc0e4432b80163f940898fad04060e9c1268fd306564044388901504ba002c7f281131f5a49b447087458e1a4032195c00b1fca044c7d6820304ba06d434c82850cb61a4c0f1899b114622544ce88b30482000c19543a785520e9c3a2871120211d160058fe502263eb4101824d1fa6097434c82850d26266c44a87451892100c7f847458016044c7d681b5246a072c17a92e6874f4054184800b1fca044c7d6820304ba10246f7834b246a1c9c1b98ff113124aec3ef889b074e25ec4724727820a070c0898fad05d21c9c39790131fe218ec95d87df113625cc3a24def9fca10240898fad04060b2461343898712067c1f7435780163f941ab83550f1e48d44c4c2f5202523860da86310f26072c1ab8897133a23523a5c0a305060902349c2850d251aee07d81050a5d1a4e32d92a28a5f044c7d68f9d007a238221bc1c305460ca40fc432b84ba002c7f281131f5a06d40e881c90c62080c80692b31f81093612e800b1fca070c0898fad036a09dc7f8900f1f1218dc01c81d1112a226444d899b131a25ec450896f10fe4bcc97b86bb1f3a093400482e90046005c01480fb04b6045430786930a4a1ae424c84a71bdd09360898fad036a18dc01c81d1113625ec4c48899131a21ac0e186110c3a188c393872f04b6404c00a809b0fc61d246f980b880130c247c481131f5a06d412e8277201e18dc01c800b1fca074444c898d10d622544cd88a103863cac7968009002a009c04d824d01720c1c24c84a7200a192c21b84330c4e14bc3298785088a12042b386650cbe0cac7e0901125f23ffa004c3091f123fc40058fe502263eb40da825d04ee403c31b803903a222544cd88a125ee226c4bd887f112e267446a81c304b6491434990110e961f8480a80091ffe0fe494d821125af1c7c806529b80164a6c7f2400986123e740898fad0072002c7f281b506523f04101865b03ce0024470474b82263eb40da86370072074444c898d12de1ada35dc00b1fca044c7d681b504ba09dc80786371f1200e47f881d1112a266c45092f725e6226c4bd8989113226344b781c3020a0bd480987e325ea4bec7ff92571f82080c96b830905c61aec12d92450c3e4044015865b009e079a35dc00b1fca044c7d68203036a097413b900f0c6e3e2401c81d1113226344b78895133622840e18027049a1d2c32986030cae189c35d900d094e190480252d7820a002c7f281c305d21c9c3a2878f25ad495e0e1832905d2495c30c801b03fd4bee3f181131f5a06d431b803900163f940e88899131a238c1fc83aca5f306d4101828f03c54bde0898fad05360a747e08fff040612d297ac1131f5a18dc00a804b200a129c35d86930d2a096c1509010a5e7044c7d681b50c6e00e40058fe503a222644c688e306e60e1c7ff83f907494b8605392e0a5e3176c3fb400d914222c4006523382263eb412f81b5246608f480880a3055a3e5a977c0f9059d4b3630181e88017044c7d692cd201e002c1d5c26d1fe1002e7f881131f5a3e2401c92cd201e0bbc809863b00160dcc0da87e307554bb694a88949203251448052eb82263eb41358ff0a5c30a7c12b52cd80160dcc96692e0a5cf18ec80952cd84ee3f4c7c480a102263eb401c825d25994b8600581c302263eb479692e1070e1a747f88fff25ce095c0538f891f2e09ac38c8707202a40449248293100636ea973c00b1fe20e1c14d82a125ce3f02974c84b11294b9e8088fff02263eb479687150e320b0c80690152492081c1fe88031afd4b960da81d0a5c702bc2d28190a5c33f4c7c4800b06e64b821d5c1d11132263447183aaa5c302840898fad00723fc412f92cd836a1c1c80892e10d324b3412152e182263eb4318884ca5bf081c7e052dd90063b6296dc8030dc94b3e08992cf1f59002e0898fad1fe2002c967c26b1f1121ee02a81e8801b0a041bb823f047a180c00381e8801721ec0898fad036a0bbc809863b05da3e7401e81d1113226344b78895133622c47f88f89001a4b6c7e0800b040e4b3a96dc1c3063a0ba400e81f7054e0a8c14d90111ffe48cc7e9400b85da3e747f8887b02263eb40da82ef202618ec01e81d111322634435896f112a266c450800b25b61d2c32b92cfa59e40323a5c1c302263eb40da874b04b6008c05382e91f2e0c2402a81e68e97044c7d681b504fe0a7c3a552db9f123f4c05080b0a5ab090433dc6970d32403c383901080173e241768f9d1fe221ec0898fad036a0bbc809863b007a074444d897b10fe22644c6886b12de22544cd88a10cf6126400580b0a5431f8c35b400b8c3e183c0898fad007a070c0da80070016028408a8fd30a4a149c3519005202210dc32d801703ce0c24174467b8d26044c7d6863b0172) (q (ReplayFast.packedGroup 6 0x6d415082a7055a3f4c7e08f9703ae0c4402a88b50c1207a20e3c1e1201e002c7ff827f00123f7c0898fad038e267444b88b3118e075c7e9823d047f0dd47f8423d82263eb41d580091fbe002c7ff829b1f820c440898fad036a0b5c00281d083af06d41bf826303ad071e0058fff04fe25dc0e392db2029071e96b88a303c2403c0898fad047a3f947f881c7007a0bec7ce423d80163ffc13f80091fbe044c7d681b525ee08447e9837f04c64b1c0eb41e1a57e1c5480681c71fe1073e0da81ce838f002c7ff80091fbe044c7d681b5038e097c7e9829f05363e5c7e080550622081c24192e9039d071e0048fdf02263eb40058fff06ea09fc0da81d1112a266c45088b1047e0d647e98fc1053e0c4443d8f9681f707a400382448017044c7d6829d1fa62144005898d116a0eb2006c1131f5a06d407d400b8016226400640fb85f649f47ce400d82263eb40da86ba801723240048fdf02263eb40da860100163e7407e83d905b9002e0898fad0c76404c31e90050016071c2ff827f036a012c35084991f12028442d400b80160a8c7e0400b80160a747e981131f5a0e9c2fe88951f2e266c15e832b2021002e14e8fd3022621447d6400982263eb47c48039047a00340da800906e60e1c9758fd30392028444a899b116219ec1214009847a002c7f892cf074e225444b899b133a228446a80091fa60e2480a926d01f60c241ab40fb847a070c7f892cf074e22544cd88a100123f4c1c49015113625ec43f800b1fca07843c790130e5e0bd417480fb0a5d07867f892cf047a0e9c44a899b112e267445080091fa60e2480a88d500161c9c1ad4009847a003400481c302263eb40da829d04a6095401180a70c3a1a8c17492571f2e40441848fc1052201540f04389801a08f47f892cf074e22644c6896f112a266c45881131f5a06d41d692990e22404c80882f50d321a4c1aa8fc11f2e0ca41c4818a90a702ac2dc47a1853a1a7412a435b9fca48d4204835a875b0aac94e83ac8da3070c96043ad82263eb40da827f055209040518f96847b00340058fe502263eb410182111f8208f4806400d91a600321acc27f053648cc7e9400d9ffe00240058fe50386044c7d68f2b1e5a0d640068ff107f236f46a28347061e0d241088c351f82376c80685910cca07e40fe82a700ce019480885670f421ddc80a88031bbd003616f800c86b300341b98fff0012070c0898fad036a08041d68fd30da23f041ac885325691b4610083ad1fa600341b981131f5a06d4111900d0c621b4413f82a725964042368c1131f5a403431883ad1fa6003400482df06e63ffc0e181131f5a06d436881ff0cd2404434c828925911b467ff800b1fca018c7cb82871b560fe47f843ad801a3ffc004800b1fca070c79683911fe20fe41d3889505be266c6de88a1061e4bdc7e08dab07a6377c126901110360a4c33583ac849b19a4351928903fd00367ff800900163f940e181131e5a0934100800d046a3fc41fc92cf074e22544cd88a11b9229ac1bb8fd325ee21641298dab258a006c00a80a707960cb43688cd290a309847c444b58d3a2162006c20104463f047f881c300120d640058fe5061e044c7d681b5259e0e9c44a899b114200340f18fd30cb612d480886a304a909367ff885100163f940898fad042240341268715201d23962ec84b890a33ffc00488511fa63fc496783771a8521467ff885111a74b3c7f848518012002c7f281c310a24bdc4508853933622541d348519a7e094c12a83590036185c0fd8fc0875b3e5c03181fe849b044c7d686370012002c7f281c3036a08041018fc10cca23847cb824d075a3f4c34b80a3050e090445a898d11321aee95e81d0875b0a6c129801b03f5093608983ab1f5908f60e183290cca088c15181f8801309740898fad036a3fc411e8fd304ee403c7c486370072074444c898d12de0eb4808869500124a8480940098e5e044c7d681b504ba002c7f28ff1047a3f4c13b900f0c6e3e2401c81d1113625ec43f824d02a2070c42886bb07f23ffc1c3800890a31cbc0898fad036a097411e8fd304ee403c31b8f890072074444d897b10fe09340a881c306e6002617a8f9d0012044407d82e88d7708f47e981131f5a06d412e8ff104ee403c31b8f8900724abc0e843ad847a3f4c12e8ff104ee403c7c4885102263eb40da800b1fca18dc01c81d11132263447184050fc20eb2195c6990d2508f612e8ff100163f940898fad047a3f0410183a7112e267446a824d02a20cac14290110d76214638890148d7710141ad87930e890cae12e8fe502263eb410183a7112a266c45881b50cf629bc120423d80163f940898fad1fe209740e181b505920cac108900d0cca238421b8f971ffe028c143823c865709340a8825d074e225444b899b133a22c446a832b0d760a8c15392c28d77070c0898fad036a23940fc801d00c6186433482e91f2e40441b980a30d320a2c12243558d320a2c05182408657002c7f2830906520d541fc8ffe849b070c1958fc110a6018c15288d3049a3f4c12e800b1fca3fc41d38899131a238c35d81ff06523ffc1fc92768d77018c47288d300160e9c44d897b10fe22544cd88b10c3207c433490110d321aec0e181131f5a06d4174837310a1239646983a7112a266c45881c303f607dc33483292585238615286650446) (ReplayFast.packedGroup 6 0xf4c930530b8f663f7c1ad53098bd24c220f0c51d03c14c2641b86fb102d4c1e2aa85650f6d4c163bc867d0f650af61f285e905794aee3fa92bb0f6d4c0e2f582bca47717ac91d52cba2b612948264df38a3a174c6f952bb8d8a1af492b52898e061eca930c1df0631405627d846e9183260446050138f320cd619a89a09bdf350c3cc4d55823a04b40154d538ba61fea6a8c307063a0c126a7c51d0baa04c4965433593462642199c3330aca0cd26a6c125028616140b54d458a361cfc2964cc38ec214ea213c5eb084d071e1ef81c69843050c1af928896df0b7c1af8302919716a42d088ca92e72dbc6618973184206b46a2497392e64aea6a1cf3d13213506040807700552dbe6a08def1aa217ac0bc814b034a351493083af07d6350c6aa85e10ed2209c3e28807135626b44c790151a9e173c8098c210afa0d445b787990a2e090c2fc8d531a994c063b482d8a51b147494648db9346236a97fc51b083a14a297ec5cf03214bee3e08726a5f326b446647458baa1d1297bc2fb031d23264648166a5eb048c979c17f25794bb62ed88b6a5d7047401552e782f2213296dc799100e4b5e446898ea5ab10ec499c9ad1266152a967c77d0f02189a966c5cf116d4a2e28e928aa597161429d52c98bca14442c385f291eb23dc47a52c78216063a961c123257b176c0c74d419a8a350466181ad0362308495dcb6f1a9e352e2c585e50b9e145c2fa4d41a57a40546a792bb1a822dba6a3c9b3123f260448f4d418b9e17ac6f78d511a821dac9318d470af2145c12185f51a9a15542c5851b2496308406a81371a96177c21d854b126626b44c792391aa71cfc6a952bba02a353c2e785eb25754b062ec86cb257f143c25e52bd9bde35446a2881d1062353c2f285cf257717e428b8b6ea56b1d842e987f6a567145c2fc4d53908a354a957c5eb07ca48ea954c8390b9a17da951c5210b714a869288190a53b0364015529b8bb60642944c12302d5295e33e92890f921fda349c5e50b121a4a52ac50309b525ce6a28a5514ae06c40d98cc312e6308294cc5cb0a1617ca944c6830c4e1af43e587f2a4ef016c049526d8b9614342fa526187ba48ea467c995119d49764a5925b932a222292bc7790eea189a91ac5db0f9a1fda6f7cd451bde330c0d681b11842353c919c5910bca173c92d4def9a8a37bc9199015108e353a919c5eb202a1a4c6a750159a8a404c0d98c20a027295452b897396de05e42f5813f034622cc4b95011891a403e37c84d49fff1f443e786269fbf14843e787329fa717a43e983e510353f0606a84d69f3b147429d4f978bb213dc7c4c48d097114de28e85369e5b25444a74f2b8bb61fca6f9c1250a7537be2c88589184206cc6a740998bd20fb437d8818812f025c00980989b7f17343fb435b8d060d6a46ac74f0eb6189a3aac83b0eee17a43a687550f8e235269fc74f0eb6234a537c2df072526263e1839f0fd125ce06486bb031525662ed87f892570b7c1cb48d59026234e37686f30c4d23462c8816a9197052c0d248c980ee020492848c78b220d6245bc179032122ce0a492609163060c06481a2914f173c0c748a191ee234244dc58d0d121eea1d6c3ad1251226634e82569127251c446c9ad135521ee16f833690bf175c36587f890b71dec0a5885985be0d8419b48518bc21dcc1de8806909b048c0c74745824a063a393c5e10ee60f5440346bb8242046401546a18bca173c92e430b8bca0c2a349c5cf0bed19ee22184808cbf268c4d0460792561fa44ca89a48c0311942fec9290a5f268c4844483932a24aa213c3dd029648ea16cc5e10f82208c16c880707b326841d6c9a3135d0eae49489a3110d0c2e2c4830a874f04fc0b543898cbe204a1adc7770bd219f431387d10dda204a1acc14302d50d5e3a687550c4d0cae4a888928617173442185f685bb253c4a8899885b3208c16bc7c10fd10af609f923a84871794939423f8eee1d742c187b6839b01040e6423d8b02175429c41e18ba2109c29c41d780e222844cd885e83a319b43358566838f1f4c07dc7831029003e316878d0ced00360df866d2551002e310861700be07ea004c951111900160058fff00123f7c11f80091fbe0034809872902263eb431d827f036a075c7e980fb1f820a9c15281c720223e5c0518245116a263444c88c912b20b74002800f03a2182c131865503c103ee0eb8fd300123f7c00690130e52044c7d6800b1ffe09fc0da831105b2232c4bd88a7116e08f47cb82ad20221a6432d80fa847b028c02a92cd0489075e0048fdf001a404c39481131f5a002c7ff827f036a0a7c14d82a11f2e3f04808831100aa196c16c8dbf03d100360898fad03ae003431b863103c3213480741d78c06078480881d70e0e403a0f0c0091fbe002c7ff823f04fe044c7d681b5038e3f0430180091fbe002c7ff83110d323f4c14f8f9700aa07a4451899d118e181c16c41c785360a9c94e8fd2801b002c7ff827f00123f7c0898fad036a071c0f0831106163f047f2829b054e0a947e990111f2e0dfc32a80a3201a091445a8715131a403c44c8263001907860f09011054e3f0432b874483c318140058fff04fe00247ef81131f5a06d432d8fc105360a947e98f9706fe028c12288b5131a232416c41c783c2403c0eb81c72021075e0058fff04fe00247ef81131f5a)))) (q (q (ReplayFast.packedGroup 6 0x139c6e988cd8bb222da444c973186a0cfc9898ddd0b8205e49c68dd700da15dc2ee85f1128e252c4d68995121622249c89011119a19c43d5846508c6489c2a3852702b54e46281850f1baa374c21d841d08c14e1e6e9815b02163d82295cdd9186a2e340d78cd326261a2428a852b20224e1c45b501182f2241c9898ddd0b8230d42bb85dd12e617c44a3894b135a265444488cd06c205e42f5833f186a25cc5348a6b1b7a04dc0ad810b22de169c69f8ddf0f82069a69fc7770f6634fc40948cd9bba0cfc41d8ddf0f82069c1b08dbc834f26ac46685eb026e1dcc403930d075e069c6d5452b8a3630d40d78cd302f22e346ee85c10aee1774035815308fa106c2958929134625242f88fc9a70e06427b0c5d90319069e06981a68a771d7429d4907a626377461a89730a9e15442c68dd100da3f244108ddf202216346e885831bae1ebc2aa85530a9e15dc2ee8a6914d606bc6698b8d02f2068c05e80d51baa3d8421d85a70bb2204c6e986d9083a13444838460a2df05e40c6501189be139c2728dd3202237527e4cc350b1a37443d785550a9e0d844b9806d14d236f40d78cd3171a05e40d188b301a603546d581f71baa077c272916f01e63f2234fc69f0e494e3e5348a6b06354e2e2c6884126ff1a243d952db916200aa7c4c0d3030a0f844a7c5eb034d0c6e42085db0eb24c143fb87fd0f95047e6ec8c3512e629a45358ddb06a6047c1b8938b1bba253c6e886731f1206bc6eb8cd3171a147409885eb02f2052c91b88b311624ddc18d81090055253e1a9894f26fe20ac2bb85dd035e334c2f5814b246e109c9c283af1b92377c3e1876925b54e0696b8798a6ff1cfc6eb851d26fd253e2c08dd70e7e146c2a7882b0b820d4c2bb85dd129e377c0d793810ed2334c5c693870f320b742f853858bd24e127b0c1790aaa153c459818f1162355208fc973186a376c6ec811f1ec220749c58ddd1092253c6eb81af19a64e360bc9374929f17a42e083530aee177428d873f035e4e046698b8d270e17c44a7895113321e643b58dbd11970fac465538b9bb24c4e9b78c349ec3376c9b78ddd12e60d4c4158f61262606bc6698b8d02f214548ea938727024dd46eb53898b821f043b4934ca70f16942ec8fc11ba6138c6ea53818e7e06bc6698179105617042bb93811bbe4e0c4d189910f321dac6de938582960fac91b538392524b1c29653818e7e20ac2e087690f3226440c789a3021624a4296537f8baa1cd4098853aa6fb04dc18c43898f020e229bdc1df22954de66ef87c70fed4dce3e385db0f371ff49b887f88ea31d44469411f92e630d46ed83531bb23744339806d26e6375c08f8ddd105606bc6698b8d0bd605e44599377012a1e6c7f5411f986a25cc6e8806d1bb619cc1a9811f035e334c5c685eb02f222cc9bb80950f371c7c7f3411f8baa30d44b98ddb06a629a453593130f3615940d78cd3171a05e445988b126ee00ac08f818c8f3725cc61a8ddb06a64c4c2ea851d1ba201b42bb81af19a62e340bc88b326ee02543cd8feaa6ef1754097818c8f37376c98989731ba219cc2ee8a69104a17bc6ef87c710264cec07d85b90de636ac0fd8dbd090a1dac0ef879b0e1645329bac5d50321330e2ea851d0262330a9b9cc3512e637446ed867306a64dcc7c4c5bd0a3615dc2ee882b0e7e1e7c4c8899313462654494894b0a5217c420d841d09be13946e98dd50bb23e229b9cc3526de37729b8c6bd259d1ff6362875f0ff94dbe2ed81af116e334a989c5e926263d929b6c56502d54dae2f384430acd4da640e87c10fd21a2439a87b8a6cf05ac0b3856500d61ee43388464a6cb083487048b18bd622c29b1c67108f114162f28504a6b317942c6884726b14d8649789a6a533179494c452f8a5e244a9afc1df22bd4d763bb836d26b71edc3dd874f06b54d6628885fa819b0324066802a8a0b172c28285f4a6af1454044816926ab158c240534d8aea20ac9a6535386921dac3cc5351866a1fa2279c5cb09e612da9a7c4b71ba54d3680987e89a9b0d7c6a6534b821605aa9a4c8f508151f2e3e587c90c4d4d1e2db87faa68b265448553438c4e0d5c3ba87b2a67f1b1499f52bb8eb24aea987c5cd261d4d062e692b2a67f1af4313533d827e02240b4533b8f8e0fb498445f78bca173442285f6a6731da43e283b7266f1e744c79335935a17844d58806a6671a2439253318f8a17841e48773100d4cbe3bd83670f754ace2f292b2a65b17a437c8813102e15843c183ef01ae29527e0c5eb088613f47e0532b869237ce3b5879c923316146f940fb8bd60fac07d479b8f8e4ca46ea8dd10876376c4b9867326561b642658919135a263c3cd87350e0e1fca995cddb12e6374433987c70bd629a440988170f061e041f68dbd1b5607e40ef91690d221b143af87f2a65317ac37c80d51026158452a4907a622241a993c48d09794c9628d852aa64717942fb53218876118a95dc36d25754c7e0de8300a63b1eec3318566a63720d43bb87b6a577210495d53159ba610746eb485786024c5418140118022251442b4df38ec237ca0e3c5e9038d4c6610a8fb6a62f146c085852ca62b01240ed47678ece1dac2b381431b794c4e4128ddea01f110c807492f92a224ba7e3c5e50b1617da7d9d0191f66081c7e35311935a246244cc1c111314c3e42292c8a61b) (q (ReplayFast.packedGroup 6 0x3cf44a485f0a72324dc4da452f88be14bc2545387828a00aa9c1c76926ef1f04403536f834606141f853678aaa3f7a170c2e102114d764a08676a6b7192c21953578b9e06526a1cd430a514d3e24684d4a69b16249a0c5cf0be94cf624384cca65f18c4918532d82fe063a994c5bd10561cfc2f8924d0a594c560bc93138baa0632986c14502114c260bc811d1ec1047e166811e86fb0df449a4011802224f295cc83925714b86415873f24714ae63c192a98f8e2052947c7c7102549f624384caa4f70b7c1995273809610ca937c641085d49b644e886d017549ae2218478a01f010c023853894ab05344d6c0610acd268e32286470f66158423c499d8b9217ca4cdc1470055265625484cb262224424c9c59126cd263641d935a89df103c277469f90821a7a4c2c59126b926062e0934c92ff4ca49964171838205c24bdc58f26ad25d63b9930c86b720ec1ad48a584d222924b6c4fb201d25a62f38a54839b18f40e644b5837e12d2473c1c111cd25960e0928e92b718ac95c47a183821e823a5c1b70e9509360e0824c92af0d3c9374951841a49aa47bc1c112c90b6e0da927c837706ec16d41e5836e07920f4c1b703d1078e0db81e2848306e4120424583720912210c40f0841072e0da81ca899b177c266452d8a3614b2294c51b0a5117c62ee85f0900f1784403419d8bc60672404c5e1101120162f08804901b178440644d38bbe134a268c5df09a1132e2ef84ca899f177c26741c9836a072246ec8f711b924de4a88936911f2544447490f92a2243a43ec98d10f924ee4ce893a909f26744274955933a261247dc99d11f5225e4ce8896928b26744b649179302245a45ec981117922be4c088ae8a9726542a548ad932a22b24a1c995132524164d189049227268c4894935935a24d202cc9ad00b123664d688d8917f26b445f48e991d225fa4a0c8e912d1240e4748902888325142204177928a05da492c945124921d64a2887490c72514431487f92f621fa305c99b0c1524fe4cd897490e3266c438460b92aa182a49ec95b0c1524ee4ab860a8b3f250c2cf4939927e167a49bc9410b3d24d649d859e920b24f42cf454b926e152a447c9390a95217649a854a888324142204177911e05da02cc85d00b1492e32b81e7836e079a924c179027e0692405c5e1101548e63b59238871317a41c452458bca49b2920c591265d48de4229340a2db163c99e51518f8e4c22463c367118d08f628e823ca29717a49544425807e10921aac1b906a940460e092e092bb06fc4ae48b38bd622ca7efc5eb24953f262f492489f770704922442f882a10ba21ac41508691cce29087328213148c08441db837a076a0fec1bf03f907fe0df81fe84a7070412945f98bca17e22fac5e50be917ce2f285f283f706fc0fd41f9837e07e20fbc1bf03ed14fe28e853e8a73147429c453d8a3a14f224bc419092d10c620a84308867105421944d78bce135a2fdc5e50bf5113e20b844e84b7070412d42558382095212cc1c104b1095e0e0825689b3179c26c44d58bce135226dc5e709b513762f384dc903717a440d48138bd2204a40bc5e9102d3eb60898fac85d3070c1744dab828649020d4c5eb0351068e2f581a2834b17ac0d248158bd2205240cc5e9103114162c38504986b1df47ef48e1837e23824c3c1c124f514ae13a8986823f047c295881d171a26ae2e792b29343173c9644929903a1a4a295cc3512e61a846ed852b171915762e785e50b0e14442fa452b8afa0d4c2e785e524c6145c6e892730bf219cc6eb8845107e146c6ee8ddf0e7e17143e0879f1322268c49489a1270614a43f285b508361074355934e834f011c047411f986a25cc6ec811f0a5606bc6698b8d034e17bc4d58dbd068e15724d5c81d14d229ac9c28ddf10421a7c6ee455d92e615746e8806d0bd622cc5348dbd1356155492580d31b5607dc0ef914b01e63eea4d5c9ab271e37724d5c81d14d229ac4108ddf0eee4d6a0d3cc351bb206bc66985eb171a15dc2ee8973034e0d1c0aa8dbd26de14ec3bd9385029637746eb8ddf246e492c2e087c10a360ebc1f380d51b5637543708809135626b449389470a5a17c439a84e51ba234fe2c686890f71069e2f588b302f230d44b981a71f92226c6e8806d1a7d3f262f588b312e629a42b2877b0ef2492c6de81fd01a645440ef8daa834f05e42f58dd90aee1774420883b1bba377c2e087c1034e36f40a5923724960ebc1f380d51b5637543708809135626b44a385f109ca3f246e841a79076377c4208ddd0f8237642e081790aee177409b81a7135a22144a385f12022374403684e7270d40460bc8fc91bb134fe7f580950086011c9bb8f61262a474252bc7d10f9e1bcc1ad88d50f69241e0bc87bd82960f9c0d5c5eb03551a7e2ed875914ae1ed22aec81d14d229ac2c686890a2a1eec3de85590aba15843bb87790eea11e42408ddf0c96011c03d88210c4e49446ee86bd0bb61a7a385c3af0e0717ac91b453b8b06175428e81310a7514ae08f8dd9186a25cc5348a6b26263774483852b103a20846ef85e90eee06bc2f78cd3171a05e404c88b3270a36ac0fb8dbd03be34fc3d5867d0d063ffc40987030e16455c8b587e322d934fe3bb85e90f6634fc17d890b8b4e063a444c4450acd14ae6ec811f186a06bc6698b8d271a375c2958dd11112) (ReplayFast.packedGroup 6 0x5140d254758ee60c5a9fdd3fb08414c360c0930ca8e71e6419a87eca8e3176c8b7546f8cf201c4a36c86312cd51ae24384cea8d31b343fc5467848e0e4a9c3c149270d5196069894ea8c3172ca3054638ade15e4648499993321e7296ac5df25a950e62e594388a27161c28985faa8c314342fc545f8ed650f2a2ec3c5046e4662a2dcdf710d5516635987eaa8af1a3428a847c829f04040a754518aea5142a2ac04b1bd9514e4058893912617c2a28c56f0afa32ba331c5c30a59198633186610acd513e2b585710ada324a99ad3350be151363b4876b1769512e20e9324a8934d8416b54478f824e0440354458f320b7616e85f0a88713fc2fc5441848e0e62a1fc5d90321228645089b6a87b15bca1dc73f0b8a4f82a1cc50b0bf150de2db818e921716dc4855435888613ec240442b82fe500a11ec42b025e08f2a0dd41b08f11d7e3af87f4a8671bec40c52758b9a142c365927510bd4cd699a8946896f175c36584b6a8631cfc3cc542f8b1a1a2423c4a578eee205452b8818a85b029c0154965814e2592a15c7590f6950a607184dca84f182c47c54258d460acc12b54238b4a17caa10c7c5079a201aa0ed41d0fe9507e37e84f509b1507638a87b4a837011c6f65419883216e2a0bc64d0ec9505637d8fc8a82714a420d84b8a8231be426a540f883a47a2a06c5650355502e7ff8812925705fc3e6892aa81305fca025407927a2404210539b802a4e6aa02c2df28071f4c1cb54018d1e1eea9ffc5d90b714fee481889ea7cb162c9b853978d161ed29bcc64708654dce2278566a6e3173c991407da7ca01f29abc99f0fc94c9e2e184ab272e14a203ed35700f94a263e189349e57162c6efc5cb0a1617d24ccc88f133137763b9854b1361376e325842e9bb323744d4411f86d2059a03ec07d023e375e09285d5032937563e9881a9ba715842404dd1888613525c6c14102d129ae044816680fb4f9403e4a698d8a4dc23b3c487126901f603e87671bb2377440e8dd11bae16f42b5811f14d229ac9938dd309ce10745c6938f1bb620946ef87c71baa14a449393111e564dcc4094dd58bb61cd43fb4b8d9bae37449938dd3083a139c2ed932d103a16f42b5897326f214a4496890d2512376c41286731bbe117c5c687c7087625fc6ea53798bb6207439a92891bb620949bc5393886219429c7c59106de4db46de5327903a4a246ed88251bbe1f1c42f5289823e16449c752478b6a12f26eec07d103a376408f8a6914d6377441588211bb626146ef4f2b8db21be46ea8dc9887649f26dec5910d160dbc3dd407da7ca01f2669c5bd0ad6139c20e93928fe7034401547558bb23e5c2468465886a191c25e44638356037606c80dd005501f63b38dd11bb2375c2de856b023e334c03e8dd309ce10742f8894912963cf44a193450a521cd42318ddb27fe059c03584650ce61e444b98083086247348e887170bb65002231cdd70ece374403e8dd3083a37642de856b09ce17c44a48f3d0a521cd44a3888d19a6047c2c88841118e36f42ed932d1b924cc46ef87c70eee204c9448f2a80fb334c3b38dd11bb21b2c2eb807d09be13949938dd480fb334c2eb86cb0ece37446ec8dd70b7a15ac08f85f1128e25244a5888d1e7a250c9a294030a52106c9238dd508761d546ed93fb02ce01ac231867312e6020c03e85d714d229ac94247558bae047c5348a6b118e1fcc6de87551bbe4cc49968dc8a807334c2eb86cb0e6a50069a392bca7ff047c1b4835f12e636f497dc67326551fce2eb86cb023e210446387f31b7a1f343e38dc92662377a669c7671ba237646eb85bd0ad6377497d8dd309ce10742f889471292223479e8cd30a514bee2ec819499a7047c5348a6b0e7e376c2c888c706da05ac6de898d027e377c97d8cd2a7fb1f343fd524789ea491a9fdc11f067e1e7c3cc86730ed625cc1b18dbca7f320ec3bb87ba931b1ddc4c653f7810e059a9fac13f116222cc35d53f3906a1f1c9f8c77710254fbe2ec916ea7db15442b1816ca7d71dcc9bb46878d0e189a9f4c64f1bd94f9e09f8fde8ecf047c6ec876701122e324a6c91f1299350e09f816e8ecf047c0919243023e375c6ee81230ece14545c64767823e163c0b485630b7a15ac24086891bb620ac39f811f0b1e059c0b4833f0ab6157c2b1876708f61e6420d8d42a7cb048c08f53e387d60692661c57f1985180620e85c30c024c929f0cdef0a59047e08f8b8ca7bf04c40c653dd82aa1e629edc1310a714f669b087e4a7af037c7ef53d592964d1423253d38eee226a9e8c56503494f3e27d93aaa79b173c2c385f4a797052c7ef53c98b6612fa9e3c04701214f163c183eb10354f0e05e81aaa783016c04853bf87ca4ef63e98814a77726c409b854aa62f1cd498b53b98ac21eea3bfc04709750b8e3bf82e30e654ede2ce8804933b15fc4ce53b589261bbc26a53b38d2a18ac33c86b9128a25829d8c7c10ed22012393c72725ae48e29d7c185035517f630c876485c317f42944147828e0b829d6c7c50ed220944034df3869637ca9d5c44309ad4ea698287cb0fed4e9e24884b8a74b10ec26653a38cee24ec4b053a1808e10c2931c5cf24c5266e0a6899aa73f162442385f29087162442185f2a73b1f043f2524da49a14a29cdc5d925094e666a384caa72f245c496539589a2351c4045393a64a))) (q (ReplayFast.packedGroup 6 0x1fd2adac5770ae22c82ad9c5db253956c630d86132b2a1a42ad7c4150832176428784b8ab5b15ac2e2873f1056181c29655aba3e248242539082ab53048c46355a7935e197c3f24fc38baa3f0a279c415083213ca875c3cf2705406620a85c98afe17249ed4fb3a0323ecc106821321d5569620a8fc2ab471f642dc55a18e7e2142acfc415083212faacec5090971566e6108ab6ab3308a40ed55978d9a44d28b9c5b70ff144d6abb87f8a03340648b982052269565628a9586a94f105420b858f08fd46dea5391b6ab27143c25b5591838a43ec136905cab1f0e2c2dc55718f0655c2ac6c5db0832147cac5c17f0f9a16e2582c4df285e12dc57bcb0509c6139c57b4b05960a139457944b7882a106425b4fc38b0a3f0aac4c7c70bd2106428f85db02f216e2ac3c415082e02242c7847aab0b140cac04b31ab0a20c44148b30ab0b2b944128aeeab07105420c85d70d9612faa07c4e1281d560620c8417282155fe00c8021012a55f628a808ea85f105420b942eaaf708ac42b55798bb61fdcabbc5b7032155d62c185d50a7155ce2c8851f082e1decab8c1430acd55be0d78a28aadb06bc51e556b835a292a98dc7590b220db498d5569a3860c348ae556795ae107456d556596262c0c20e8b26aac7074c18054d18196125426b53d990764fc2935c56b0be121462e293d90a591fb627d926a8a6b14d421a468790462142340c6810d0d1f9e3f385970fd94ca62ba93288def029c35194d08de31bdc3788626aac3131c72c555faa6628f279bc2611e6d2a7e54f8aa10c4d55767128e2b104a389aaadc6650432190c0ed801303f5553e17883969a2f3b4468b81af19113d3e1298255002a553a79dc1af184d3cc67a78f371e6209b479d5559838607041cd4951836e25426c4c3a31b11555e16f83f6aaab017c04755538c2e095aa9ec5ad0b5617a42f5839707360c7ca9e5551a90219daaa7c60f03b554eea9d81ceaa9b06c4632554b83663032aa4c1ad19b5551e0d681b1187d551618f83f6aa8719940fc55419c0e20a4707553f94c2297c6a049158af22452116c643045954f615783f6845b08b47bec04503b53d3e7a7826f04d63dba7b3c93f12bd3d961e183b719fd3d7644e886300dd3d6e7ad8f671efa10147ae4f5b9eca0ff42008f5a9ecb3ddc1fc8f64aa77218c44e4f4f9e9209c47a75539898e2f2aa9bc88106a954d6a8592e4aa6706bc50c41f58c3607d40154d119a2210746855531aa0a3462a97c3cf1c9d54b66fb82da914b18d4452552b8d2e0902a94c66903f1549e03181f6aa4b0f5c74855238d2a1ae2a90c3c307aa384aa8fc4c72479547641788231c8d546e71288211c5554660218092aa2f017c0fd551580be07daa89c66503f55446028806e86fb4ba4a7c437b86f60df2a87c5731d5154361e183bd076e33c2a85d45b016154261ea83c919f5541e02994f2aa0b0f1c74855038cd207eaa80c28701460902a7fc05303cd3c8e418882d1e4553f622e8678a9f7195433c54f980aa0a44a7954f782b201baa7ac35f02dd53ce32d81e4a9e336146c184e31b0153be0538fbaa9db1eec3db867d11a935d66bc8d7509c635caa75c1e529d319e44a088aaa9cf048c0c545a18cd225722a4c5ad0b42064218ac5910f750c4e18a8549062505762c685910129053e0ae814ea9cb029c1588256a9c700ec2109283016553860199230a9bf019c03184d6a9bb1a7413b9010a9b718dca6a94d9a4fe1ae2a6bc6550c62520ca6ac0392461534e23688d6a9a30ad412b54cf92062192a66c58b2489532e3708808a99310ec27284cca98f06bc0d88c82a98b160c2e987570a6d530e37a844909a94e0e40f9382a98311cc3208047086952fe31f86450f6552f62b984e50be1040e08180a5005552ee2b985c10be149563159254a97326cc4da891f1e5a132c2a085f0a50f1ca49435493808e19042398432a1cf1da4a494fe78542095a7e1c1250a713ebe7e1910b21ce08247d74fc39fce080c1078fc29fcf3f9c102914ca96f191c32587f4922b139c48a54b580860252a53d4a72232098483d54a784ca097c81e51b7a312416413590f6a35b0c1c08282e8a1f743ec8d6905504c640e28d6c269294d43ee83f911d04c2463282ed05d04ca09ac87d505da0ba097c82041cb840e072a831d1ad20c609c48db54b384d247daa58c7c712b152bea5794b1232e099484354b184ce09c482b54afa3c646141349076a2fb45f48dc826520cd52b68c2826120ed52ae8328793210952a684282612325529e13790f08f3b0a84a5242dd85ba1e72a52c6a304a9528e2e4857f26455286841878d20f9527e40b88190f023ffaa1ac68d286952762df85f0a937037c98ac0db00554a760bf8190825f51dc98a870302f2253c0978149253952662d385a90731525e28a868d0901525640f87c129271e6496b8804a923158c0a484d7291f1254015548d89b613642b185b5035507862c081e0832b17540978194a7331b8421d848727322032066d4770199522e9289374819b0334929d4770352253c0a49252a9134b3c40c418b831616a40ca54878f861fa2a42c1cf290719e4a40c941113d245620e843b0b7a4c9c255891512264d144a4845f0f1a17c2a3fc7c5266950de2ed94370fed51f60c2894ea8f715542b1847ea8f3112c06884d6a8af022ca2b54778302) (q (ReplayFast.packedGroup 6 0x4c4b265643890a121c76080d72c855a7e74681752cfe38946ec969d80fa5a6e1658bce9bb31f0c2e38dd8ad3359ecb2e8ec6ad2f0efc1dd8e14ad2b1f1c41b9468a7231f149c895caad270fa48a8569183d630aab47c99b03de01e4068968d889601a2b45c17d0b715a2648f892cad0f5a1474683c31d415a161da83cf1da5590e37c9642ac9b1becb264e9d9d8e0ed474e56839d1a06b463a5681990a0ed463a567facfe0efc1da8e18acff3a341e58e24acfb186c31187872c09568e311861f0832568a9f0c56f27c159ee2f181750f861d229f4c04d27d159e628d85c32cf11c163828812acf3121c9c895c6acef52dc217410d8f8a0f3cae389af13623cf408656758ed21f141e79336ace705f494d567185fa1fea8d6d1ad060159be0fb81f900ca0742b36c17d04b159ae2be813502b559a6056825aaccf1a7412c56658aa6155419c56638ade3512b30c5cf2539597e0bf87d307315976098818aacb7016c04755a78f82569ab2cc60f0c3a1d92b2bc7692bb51d062ea82f90e8159563c18818a6af1f0c1b19356aca71f0c3e08ea0ab4f569c9c156518a9e16e2b27d64f18ca0d24615564f86960d4c6b3564d8f06242c40d43638bc60d8ab25c56f0af23bc2b24c48709c61b84a5c880aac231a7412a493989c65272471d4511a8a32ba46fc659124e0664b0846598aea16fc32c47f3ac0e1e62358c0cb0fe5196628d93291a8a568424d848312710e963e087690b8e04d42be85e30a361cfc6a2943d2b42249c79e848306a61ac435986ad111a24cc4c889a52706201432c879505ae0f5c1d288e311be258c49f867908761b9ab23c4852755565e2ed9596ac8b59141e783d71c31591675083cb1c8d1d463a88812ac87140c26c56418baa1d069468740ac7f19143b2563d8f8e1fe2b1dc5d50b7158e611b8c50ac6f4b5c9c156358baa14fab19c4e7168558c611b9192abc313ecaf0562f888a19ba6ecd625074208dc6ec562d879a4cd2b12c7c32c4913062a984c0ac5705ec0a356298e6a4932b13c73f249946968d291a09bb337641c253dd8e7e4f746a2562587425162b11c4e317dd4e7639f86b32739588637c87c70f36204ab0fd3f522d9587606a8fde887b10f4669561b8f824cd2b0cc64728a91ce63b48738ac2f0884b0ac05f01251d2632f8f3d0b8e15bc39f85290e920b82926c4e7083a49342f85613abc650f2b08c88d2705583e2f487d324ca0e623f3c6b30fcd1d2624e87e48e83235c29f473989ce4cd2245c1bd05fd1226928929a887f1d2421ec10b2485043eaf19324821b4c94087810d05c2152c2948489091610fc21e87410e720042a3fc3cf28fd58360929601201e05a2b05c3792509582619a8796aba30de42184e5387760ed4729550daa1a5744684467b8b0e13e433d527b87b649ea95cc3e925714aa641c92a8ac0f0cd43f251b589fe1bf42fa855109b545e61f187d306fd42d609195ec86ff05fca204379825a062a1bbd0c72156097c85a437586ea465c8da837923c50dd61bb918d06ea45e21bbc37f06ee46ba8d2d1810f224692b02c4170a3e159ab01c17d032158067e1858526b657aaaffc29d05360cea084c2e5021157f659081b1148d04f630786170d21042609e8108a6db154c9b6521f883a19cc90f55fb838606fc19c55778bb655daad8c44700d1529e04495b1294d57461da95d0abf3120423d86411bd957de1f186fb1ba957d63e386fb106e204aaf9cb6529eb06c45fc42e18a36170c48240758af2171c20e873f05c2117a039c073000201d23cfc14329e91e5e3cb85430f3d4a2644695ca86c705d4944416f8286021c1b1816eab4315bcad055f186d24fda397c30705fe1cbc1744a35946a28dc0154a4f949e2944015407f828201fc0b455ef82fe2132af6c08d023d57ae092928aabd30edc1cf95deabcf0f8491d55e58ed20f0c16c53818e7e15bc3b483c32bbe4e0c2019380abc7042c0c553df8baa05fc9ef53ab89fa4eaaaf0c6fd08dd577e3b485c30e7e0b62aeec58709f217d2aedc5c7083a37ba495c3db1255576639a8f9d8b9e3e72aebc5c70e7e10744c493610a513e762bf81311f3957560a583e70e051d263a4820d02b5255628085f50aa2155426b85b503451d26316865702b6254445188ab12aa25043a486792ba7170ca2541018292040401555d187620edc67c55cf966a06c45a553478bb64a6c3669346a9b709bca6d54958ed2525293ac84524e918062b68600934718fc4d14985907626120fac1bf03e954261de9508aa430f5ca9055cd828a068a0e5c631039550161ef94049be715f46f952bf8bb24afa220c4110881572e41395caab7717a4add526b8b7a49aa29ac64b0a691a1e3e08686829f01740a74fe78d463f9aa31c57d28c550262ec93a6a7c70f7ca04496d82964f8a0e6c5e912d906d60da81cc896b09dc25a47a184ee1e82126c2b30499210e2e68842ab971f141db95c6ab930b9c61a55c78ed2201aa47c4db09b2112ca4755c58f021df47ff88d3102d4ac628e92b09bdf1cfc6f785288997139421d84caa0271da480982d6932b121c4ca55c3860e0bfc3978764ab8306142f587cd0bae16e2adfc18503454f6e20a85d527b556f624394c8965f2cbc417882b15c92cbe5768831165d56ee28f84170b221ddc2b355b9a382419425391baa8cb05e4a3255b78eb2) (ReplayFast.packedGroup 6 0x37666aa818a98af518c64c95d719693126a318c490d6630dc61995d7187931262e38c4918e631ec809873f2b4d31262e38175076a0e7c3e187eb133e2234ae58c451bb2315a453c5c711e20434a2e8b5107864e0c4d7865f1f3a229c39a8989167d23c608682bf1681229e0bf88a6857f04349318c7d0af232242e39265191651743b48c83083a1cfc29489271e7a120c4468991134a4e0c3ca939d07ae19cc03e8c49057e309a45ec8bd11e150561f19414aaaf151493e52d3882e4b4aa34c84528d11f9e1d187e6821b598408641eb86ba07ac93d48a78262229aa0dc83f294519ee41f81c6821b06b408642c789f2110c2c3941b0cf5043608682c7246e2edaa3cc6470c7e11e2a19c6d91ba10436163810d24ca20e43e385cf0ff227844ee892a821b0b1c2e78cc3246e04340ba85e317aa57745e687c5079e59e45e5410d97aa2f1c4ef89db021a2f329abc86910c10b1e0d682c6a36b1e0c1f4881aa1131e0c1f49432a0270f0c1df8e1a95d7035c8da4ae7907e50ca163c2c71d1e2bac5738bd324c63abca2e8ecb021a499476c410d883a170c28d8175026a15f42f18769021935de41f9442893b3ac49e78ec489371e0c40942c78afa173cb2e901306a60b1c5db8bcd16ee1cfc9ab82c900f90b1e0aa835324ca498c2e385cf0bc612649a3947900fa57440c88173058e146cad09663124e24d424e849f0936145c84442c7858e35daa3cd3470d6656847668e8b079e3d5c1ec95c6a02759742e7901324ca2edc5e6873f2cf626443cb9239175256c45e68499178e574420e867316ee20fc1ae91d0a6af146c2e386b31eae4d5c4d38487125e2f2c29495dd083a2f1a875c50128f1404eb2e934720262edc5ea95571799404eb2e857d24c643ac80982cb00f943ae7458e912cae3a12809cf570742267c4d3888d125e404c39f90eb1d99404e2e390131d9a4bfc75855b1907e4b22aabd67b079e26bcae3545d8a2e090a9a3c7c10f863a42932c83f13552366932817080f3236403c93472b6632e29a3c07911b24f7c6578c852702062c65d810b27c631943b5834528793de63b583450f31236646c80791ef24d1c65c94218bb65a529a3c07918ea32142e3839f0f86062c303c10b026232bc471873f0c0d23667bc807918ea5a045128a27190a30fc46c925b19714a365138a2524b71f1c56e48d9873a05d43e18dd91eae31444cf89a911b223d41c182d1251a0fa492d833f069e5a44199525b873a102a7bcc07918ea05d4b408c851976496c61f8f79197232140cb9347069e30ac16395cea68f321463a8cbb2b9626c44a18cbb0ed2062c09894510f321cd49a34f79ab9626bc32f88db0f8a12642e3839f131257a41c18735195e0b447bc528d98ca0d14205525b80f231d46428cbb2b9626bc0ba88db0f8a5a041ce8385046e31440cb82c52b9d466624382e09ef74d244db4f578b8e589274ec3c3077639fa570c95100a6075a56ec5db106e1fe4495ca690ea101e60d680788ec704c43b1479b860e1914ae141f38e7e1fa2076c3c3077e391a03cc0ed06a60d2c6bc8e5d03e601e45e7892b1d1a490c098812d023a3b1cb49817515c62b7c2f196851da61da43e288072ce626bc170879b090e3b0203cc1f32b6607cc076834b1cba2b8c56f8ae100f11e6eb47802a80f33a340ba967f1c4a0d2c72e83531af22b8c56f81351da61da4a1089b5179e0cacb39819d017a030c760818b025a0474015899b00f207bcb4641f381da0d2c72e83531af20cfc76881f305be4f8c769879b075e0f5c19981eb1c491e6e24c8f7b0b8e4e0cad389af0d663cf403e93df03a63b1c17f810b2cc507ce0768ed10f363a343e1834b1cba05540f9807d2d321acc4d795a11d8e04c456e83e92c992b76b4293831da51e6e74681752cfe38946ec807d03e70d4c6bc82c7179d03b607695b303e51cf61cd9557073107ce56e80ed0bb62b8c56f81f3087f1f1c41b879b2be907ce2be873d1d1a05d409a8ed30ed21f14b3a95c7135e26c44da8f3d1286496c467832b0f32067405e81f31cba0c6418b82d504fe1f6c21f41f3ace6062c5718adf0afa042c098812d023a59ac763899b005601ac2e1944b03e656c47554add95ba39740cb83ef1c4a03b474685db179e59cc74e8f572d2a01f27abc25d04a620dca2e4e9d9cba389474681351da64cc44d888cf12ea37ce1668d7895bb03b439e8ae315be2b74570c7830ea31f1c2ed88370ffa1d449784add979e38947468175026a15f42f181971da60fd43b487c52b8e26c44da894306561e640ce8735017a030c7608add268e01f256ed6731c4a3a3412e823704a63d5c8cc854b08721c444b4473d875e59fc8a8968681db3b4474e8e5d01da1cf474647638ec64a2a39ec76b27be584c76340ed8ed6171c5708add026a15f40ba87c3078e5a6c03e83a10d665894a39899f134a1cd439f873d0e6e03b497c88d912863b1c0ce8319070a37cc098865704724a341d48eab115619cc4484e9d9da2171c2be84991d3a0b7c9f18ed30ed21f047bd87990fe6263c359888d00fa4e0c1d783d70726091c7124f7b8e6a1cfc7638f79826259041824e9d9da25a7cb4e8ed11d1a2f3cb4c89af0f8605d42e385e30d6658944d38e9d2b8e3b4c1f49643126e3dec38c8f789d3b3b4474687c302ea171c2f183af2d0e590c49b851b1d3a))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c1e782c51c2d13262e2851b2a5e061c9a38e91196a042c6a28f9d2b410e9692285512a5e145c1218ecd1d161da40ba83cf100e26d4195819d017a496475f82c50186388a0ccc1af0cb2145c121818726a61cfc0cc92651be61f043938e2a8333061c0d786590a2e090c9a9873f0afa04d42f18c6d06e619ec6f987c10ed24f749c1880503320f5c264879906a605546b983a51c3d132636c85c50a36263c4c88933126a1d2421c84850992135475953dd8b8a15f49ee4c6d830e06bc32c851704864d4c2e2857d02a231b43e192651be61da41e7880727bb26bc4d88f3d12864f729a9c0791d694bee40a88130df60fba715c0791cad35ce03c81eb1ae537ce0868ebc98db0afc7434c55879638aa627c1af18fd23264648f6091bf139477e4659a9ce1962428c76b28890eb69c183ad2cad1fce2da81908cc73cb4a5e4659830e214432c95d718fe01e432c93df28a221443f981870cc6255c1668c268cc7061c9ef8c830e7e178c9f1818b1916042c3e088df0cc521463f98353030e06bc6f947f3830e214432c95d718fe1964428818700f2171c9ef945119061cfc9268c7d0fe64f8c64588a78ed21f0462a4659830e214432c88a691b750fc2da92fa914f31b46428c7f0f8615d42ec965d1906313c45383a1031601f408586d309be4ca2453d5e32b59196632c8851830e229c46d8187035e597442852fb8d9e4afa428c57d1d1a3adc76387c30a36171439f818b0216595c4288f9d924e1aac1b18485257d3a262718e888fe71cfc2e38c5b0ed650f46f7944502161284271932d0fe632042d287c1039a322a63cc76b2c2531566f7944509421fca627cc6d18fe320c3e185d90a121cfc0c5810b10a21aac471d247287d1966b2e818700f2178c6368c8302ea1f0caf18658914f575c45388db835e01e2453c1af1d6d061e0d881ad017e229c0c38b4f0b16173c03c85f50a162faa0c3d4e7114e498c0d880790b9e02fc0d68187194631e42868175076a1b4c621839d11c633043e295cb135e236c1c28237058a3152471d265114f02fc0d681b129ce32e205fd4e7036201e462788e3017e229c4d889430ed206b45a28f9d0a0a590ca318b490f32171420195e498e715bca184c4f817e238ca2e88a7135e3cf446d87c1078606b40d885cf24c6352ca31818b02164becaeb850d0da6595c6398c3d02ea0e7c1c28237058a313a97dc0792d0a32742e2852c996b51847b085b50e324afa471c0bf114e26bc79e81ad0362062c0858123026232bc2e288e298f715e4aed48f18af24bea05fd4e7017d181e2b7873f26a502fe30381ad017e23c430385cf035a5a54aeb850d248a090c2b49265196a504c63d56958c0e06b49328ca48c0f06b40d88079193e575c30356938e7e3de2478c8f116a13e7639a873f1f3a2d22b42c7350e7e3e74b42460798ea0e7c3e1818b0262181c2e28cae91e354bc5a246d383160de40c881310b6a12f425c86d30869119601981ce830f23c4aeb8ca28213061c084412788ca12e2041c083024e059ab48c50d04855a3e39f8988ad1b4a4435c56898bb257ba708c3bf1c210d661af8358ad0f173caf7568580f23272a09c73f28255a062e7932cacf70f6ca335679821650f2b35c06301c94e0620e93811b9135de6bb86f909fe16942d384d50ac2204a6e4c4e11b91501616f94050726070495256638216595e2e29662ac9b06c40d68c9eac87142c12154138b8a146c4c4899f134e0d8c497848528252e363a28585024a3f0c0be817b085a00ac6a08b8cabbf1dacaef56258a1e12eab00c5c5131157e60928168abbf04ec4cc55dd8c4e1afc247824f0d51575e0bf943eab871b3c25e55a78b8251162ba9444a36b1bec8da552f907e50e2a39c517107e17ea123c24729312ef62718bbca67b138c99e54599f865804092804702cd512e1ea952ea7035a249c05435883a4e02a0dc83f27c94e4672a83491ae14e062b785c30a5139e620e8e7896df0234a1a488982462dba3c2c785111143ae3c183df1ba908f6323842e80ff163c092823d00fe3f0c20a90eaa6af1daca3944fd888613f4afc50eba4a21d12809c5c70746516203cd4e700f13da62e38988994f05fc3a24c57890a241248bd5b318d901e603c88f1021a329c62b891715bb1f1c4e389c315b9245e0868f6918ae23c45a88917261e2d0a661c60910d5245e5a384e10af2121c2e7884519862d2428d85c3083a404c59f87cd246a1cd429487f9125a1aac48b84a8a027178c0ba93909ed323c4659c5cf108a510a653c079021a2d0462bd23711e3043405f88f1169d312637e84d894571e0c1f48ae691e302fc08688f128ba32ccb308c790b86146c9328cc124c6325c2bc8a2b145a173c2f181752b964e444d78485090e3cf4656944b21d6042cb0544978d4e125a05fc55d017d229e1e19382818347a4253907a817f171c478810d1892229ca318c5716922d0c5a3841d0e7e121c21d84e1264e14a403a8927125a19cc988890d122e133423084a9017e030401786b301624d5c0374c57a4ca145cb3090130b8e178c0ba83b5073e1f0c62b95df2b96324465389af090e13847b48904914f506c4534c498b8e23c408685cf1aee229ca318c4916922d445a1841d0e7e0f0c9c04c49acc231229c0d383075a14a2624c5cf15d635dc08682cb1891404e639938118f5) (ReplayFast.packedGroup 6 0x13442678545276d4c4e0e3878304b61a94409495581aa25542d285a909ae36c62b181a29b5f202c6a384d29b5b1f4c40942b7863e0ada6d4c02f0c56129c6d3c45b08410ade15b821b03ed2e365c48daf0a2e090c6d992371b721cfc6d38dbb107e51cc2fc89a10aa2154c2d285a71b5a2e344098db10db24e026d3d237048636cc03e8db9103e1cfc2b780bf2bd233346d484272626369a9a9c51726994cde2c4883d264548ee3bb883b1b79387e1d783b7247636a2353c6a704ad0c0e70f8302a6273de4962d2d70d0d4b062c4883d26e13c760a1877b06ce57ea766c84111353b2e7658829105e3c72765cecb10423b3277dcefb104220bc758514b8036096a76bced7105e452a284c5092a19268e2c689a29c2315ac70852b58aea592a954c56d2ba506060c095cc8da31a9cb3442af86520abc1c386d1258a096a043c0872a7d4a8e2709398832b0654a45528d828a524252bc83b14ad13be01a84ee8d53123c35452618aa24ee28b4c6cf097d3bee75788291df5452e76a88291e4937561f18dd4a2571bec9ec47eb8f821faa806c759246932264108c889daf3b5c4108ed492eb0d1c4ba4f9d913616349b4493d8e761d0c49e4f638d061ed279dc4e32aad3ace096819298530d441a78c289d23474422d91d89ca71a14729433d8aaa0cf2727c1d305fd0f2e1e58e4e9d1f0f5c9c14e8b86fe01f2729c67f0c4d38ae28f94189c4717043f54e1fa82e0bfa38bc4e517951c1638b87048917070c245448d891a1362708c5bd0a5137ce24684f5097935ce3468478885b10b429c4d53a38e476c13391829a971234a0f4d4581862fd265ac6790842258647d8960995f0474b1544f1891a13c46e846c38b6612f428385b70b661b0c0c94ca98c4e1f5c9514c6d891a13d4a084b8d8a065042535c44912d1285e09892b50b6e4c4a4cdc94d29792666806912b040a45a2041c36901052486490819c92ff16fcb244125824a059a48bc94d0be1241661a88d291931f14226485f923a4d14230407fa9ce01fa428c7c7106e217a403c3d71c491ff6ae288148f3f191c6f64505835e31f203fc2cd00fd13de41b87c70bb656144bf962101a305fcaac407f80ee48dc03b807f0a0a033ca2884f7100e06bca638a19142e322c63f851b0b7a0afc06889168e93512ca828e628bc7498c3a440d18ed2178c0ba83cf0f8a4cd4ae384e718fa138c4d78c81120a0344b234505819e1e7c464878906e2141403b87c70bd2214441b8f630bb60de4acb87fd0ff201f40ed86bd2226097c8c182c512f7236405582569193255c613834b1ac521463c4837110a220dc8e3485192ae3cecb27480780f23ada3cfc50500ee033c3c1879f035e2b8c56f87508f3f286450b87508ec30d141a88c648eab107465747498a1a50fc36ac5b5024d1b0e25f8535809614d21ddc3bb1c21033e16680ce8cb323a4455460180f2363a27bcc6d258111363b49336819f539c03b9237089a033c2bc8077035a06c465d8c2b2b6619cc1a7967518e9113603b92370c02033c2bc845100ee178c0d681b100f230ac5138a250bb601fc1bc964d0ce60d3c15f9673195e13dca1f851b031632a42d8843b089a577c632444d8f8e17a43c1899b0ace019c226865905ea0bec19c465985c61b0c3fd44f789ee1d52300c0770f12033c228807f0b25042608d81088a130f0c72940cfa9ce033c282d23700ed122616f967a81af452c2a992a8819f01dcad980cf0362035c0d6807700f2327c28485db18a231d4b3f8197287e16d425e86d52c2230fc1ce8237251a0fd48c240cf8362035c03b81ad144a289c03c82bf193e01ec067850901f10afe1bc84888333070c0e08392830f1d846a940d7836202060d68c9280ff04c49214077830e141403b8e6100fe3b2c2b7851b033232240408eaf01ae35f40b7c1232be1035e3b5813b0bc623c41a48673131e266497c843908760afc7618e290197035c37e8968810306640c38505191201dc730876b00fe3b2c2b78123216a29ac4bd8d7d067e19c4995898f058a4be415f8e2880ef14140c3807f033232240cb86590b1605bc6be8ecb299a3aec0a18ae915da145ca3985f50b4a1d24757867306be1e7c1ac806b010201dc085811b0056180406584e11d851d26044879e8cb306640c38505191201fc7658ed10cb23abc2de856f15d22bb4091835f2be223240b38d7d1d7601ac33984e7083a4f542f846598112163c3cf407f8332061c2828c8900fe17b4a6680791d7501fe0cc81870a0a3224768858515d22bb42ea8b8d2bd601fcb068ebb0e6a3abca2c81430b7e139c19f88511cc1141628288070e9214140cc81870cb249946458cb50f82042cad086ab19074afc636c5b5287d1d262828749100f533432c47498a0a06640c38c832d221962282c199030e19642828d4b18fd118621d84e108c1032ea6880cb1892530c2b081fb06720cec16f83f48a0b19642f6807889930f8c7e443df9026572446942bf82760f449304199830e06bc0cc8ed1057e518441f8199030e06bc76882bf248a15fc765851b0a0a3abc2a8857d026a3b641ef95d71d1d0f7e3b485e302ea0f3c3e295c7136226d42a5832b0876067476180bd24b10afe0c38199035e3b440a882bf1d750e961ef940483330e94aeb8198874b19640cc952f0afa04d40c39347074a13243b493dd100e)) (q (ReplayFast.packedGroup 6 0xec41dc8ce4a5074a0c05c4e1f88b6538a6ddc5e92ae128ee0bc8a3d147649426dac141135936ce103837c87770ed41dd4ccd83fa057c0e8463b813a18ea617c4a729c518ee13786372a69119631d84649843385c67383c71c252ffe0a1813f07dd2e265c48db4971b05fc1c688d890b70f7442d4b89971a172c5c48c2f1bbe50e4a97925f0aaa15fc40e884500fa36ec6db8db31b7202fc1a88769199a31cc70f9636971b2e343508db69713162c2e785f50a2e2e225fec1c727aa52944094bfba38e448c101915e97f31c345d64bef84ca097c81f4be7802e0ba25edc2f103152f365e687930f1e480a5e6d20f0f2248125dfc20f041243825cfcfa71f9a09847c2475f8d8a1d7a377c6ef1ba12d960b08b6496ff00cca7f92e924612d96021822f01e2596a5a4c63704de53524f8c13f2b7d0afe45982be93df4c44446927d0a8a2012080c185034a501409681010322029ca4c48ef8446544a041c08317991b0e2a9932281071b0c5fc80832bca57ca460c6e1090e52e4a6548ad8b224aea08cc6cd108256da041cbfd0d8623045df88ad17f22f9c5ff85c1105e06c45b2814b073e23bc5cf83c113e227bc0d98b491fbe04645fd95cb136a26dc79688f5195e048c1af8c2102ce163c02d840b17b60d3ca5e8b7f17de020c98a411997fa1b0c4608bbf115a2fe45f38bff0b8220bc0d88b6502963f7c0d98b49073e23bc5cf83c10f8227c44f7877b06ce231c6d581210232016c01580db17de532c4d789b50cbe3cb47ce94bd17b523065f38bff0d862fe4af981b3084e23045a448ef8d8657cc5f386c317f22ff441781b3169204fcaea95e711de2efa7bdc0fb0b6e25b25f3cbe716ca2ff43618bf902f225b44568bbf057a57aa5f3d4f50d871b0c40e92cd2c1a2d92361d2cd16ca17b47bd8bfd06162fec361807917cd3dee3ed94331ef62ffaa19d433259a2d943ff88ef2c862fec2c481ad18422d22b21c7db259a02fc5b25433977e4b345b281ad2d0e2d227bdcbfd259a2d9496080bf17f521663bd885898db019c0fd4bad86b61f3c9ec48ef97fe0e7c5d683b111de2fec1a28f7b27d523be35088ad915a2fe42e0882f175a0ec41cf87c306e657cc0d98b49027e4924091816b28663f7c2a885690b1e2fec5ed834511de0fc420588f31e5a17c4a5e84e717de31b45f348ef87da038c5ff8bef09ca4e02456cbf90f860e7c19f8bad03662d241b68bfb0ed6260439a836916fe57cc41783b1081604fc0919249076223ac47792f9111a250c456933111e22ffc5ed83ed0b1e2e7c0b481df00d60c4c10b82d1038a0c12b09c58b268123062f6961317fa57cc4609623827e50ce09188d186da2342460cbf92be606cc5a4813f1fbe02f49248bad077a20a49f589b3118217043e087ff17f615d49c084df05522e7c1f896892bde2f9c2d296232866139c5ed5433a16a2dfc0ef9433053158ae2678946ac430f74924561397f257ac0d8895516c9577e0a587028d871b2c2ed927517f21b0c3fd85b72bbe2f32361c6cb0bb6064436185b50ff21c8c25e51358bb644d2b06d3e5035a2d22af5c1b3169157960bc95df83664b0c5a4540da81a206aaedc6c70c4d18fe3ad863f0f6952760a581a491930f34464476789c652743b38946a80f103ca03529fa53e1d2aae9c7771031573e5a48b7f00da2f6aae6c6410869540634b9500ab93128422c84209307162c2fd47478a4e108c4c18746ab8b131c27455ad8aaa0c94ad347858286163c3c255a7801a07f40328566a5cb49fc9725597965e39265718b2b105a2ca2713ce491c4e390c4168e249c4f20bc4158e269c93392472288311c510df61be81cea6df4dbc1fb52459056569a16ec83105b902fe41680bea1f7006c00a8092a0bb131c5f25035803600540474da382c2062a6cbd0fb20ba09c413390349b0f17bc5e74d5d81460d546a3c0c710ea22e2665c631039d06ee18681ba800f079400382408da716dc0d544d38df24b3ca0544859706565c6cd94e7185a35ec9318d87035a332c2808d97090a364427084870876173c91b89ab0a2e20fc6d0881d0bea368c2aa87c11fbe1c0c05e80d3075e13343698d5c890b565c6cd94e7185a35ec0d68ccb0a02365c9318d8708764914a308555103a3f7c38180bd01a60ebc6ae88452a5e1c646d08da3257e1b843e0848509a61b4e6a394ca8a1b143493185cf0da5178e28685e3287e062c2da95a1809612e22f1d6910bc5565ea738c2d036635eaaaccf3d298d25560bc92c28a0314044aa555797922d840d88be896ab2ce40d68b54822303f4088553f80fa06cc5c9550dab9e2d02a82cffb08b647caa7ec4a729b50b762ba82dc918b029c12d460587ca06149de8fc90aca1bdc0d541bb90962314a7f8605037553360538252a98f4b1c95454918f8e20dc07d548b80a251c60178070a8c718ac32b94fc91f718bc4a8842111f6228aa2ec6a504b151663ac941ca8a317ac0bc8e2aa863470418691aea83f4fd4a3844cfa622223426747998afa0d443cc4f638ef21dd431383571ec53cee44693110dc23cec40254198b1217eaa0bc4d509b2112c0725413803607eaa08c5910f6d50160bc894ea6e707449b953dd8f8e173441c87f686331dcc18c53d58d4a09529dcc5db0f9a1fe29ccc90b0ff11d9e2ef85bf0ecd4e063b9882926694da63c1881a899f) (q (ReplayFast.packedGroup 6 0xa6414a86d90dbe1b7411d93f10cde3ffc314801102b6042c48540118a36077c442888711164be402c89331e7a22bc189876f042e0b4c0088041007a4c92b48d4332d215a562f495292cde16bc9f855f58362337a2ceca7d257220742ce943300fa20bc53e836d25ef06cc621459d94ee29ecafa93f10b3a169c2db92f6abeb29ec53b87770dda1bcc46a870d0f6552de15c9528a86729f441a92b8a7bb0c7ca9453a9809610c295cc81d25721a4c53e52b980fa550495c93a9105231144aa81b119c14ea695c8a7d06da30fa95cc07d2a824acc53b8a7b2572336c15f8b92a5730544aa352b3836601f26e8d52703ee05247ef4757a98a1d5c2e994b7275129f653e96a6973307e4a948781251d29fe27d8dd094fb03ec06b881d0ea34f941b840fb81f601f441388310ea2035c40e8a7d13565a6c95c82ce94fb5aa436140fb8ea2207403e8a7d18824f943618e050f8e03ecb4f4a7d8ea201f453f8a7d035a2e5415f8cdc8ea31d4403e43ab8756056a3a8c7512d465a823a8c81d0ea22e641f596af1c1b4f945aa4b9981ae20743a88783102a169c84492b3059d1d463a88823104e382a4e7c1ad00f91d46706882d1c1d0dbe25294da81af035c49496aa81af5aac40e80d706de01f441689ab172d035eb55881d00fa035c1b7882713562e621b7d6b12d55035eb5580d706d60dbcb55836906ba1d42382c7050bf11d4603e96b1105a09fc3a883ef07ee273cb4a8c42939f173cafa93dc8ea3209c416827f103a173c9b881790aa615540d189ab288650cc5cc89cf0ea22e5ab58cb952d5f20744d556ad8b9e17e2b55c36b2d4f01f4b5196a10d865a9cb54ca7b14ee496ab53c6c32d465a84b52c83114fa29fc92d56a3905e20b470256a19c0e20c4705569d8366381aaa0d541105e208c704436f86d60dba6dbc1b318890dbe1b78b891b6e20c403e436f86de5a72b4fc1b119b95a761b4807d0d860fb460e88312a9230fa361c6c31c1a20c470446c3904e20a4702436f86de1b0c91b8b948d8701f440e88270d865a6e91b8b98abeb0bec99646c38b9a1b0cafa5699835a31021b7d6912d320dbc03e969b105e208c4168e0d28363812b4dc81d1c1620c49f28e06ad332074b4d807d2d3a310cb4c8e0f10521a4c7035699ad3201f2b4ec81d105e208c3498e09187e0fb4aa4569bad3601f4411882d188238341f681ad19b95a6e6218e0b00fa209c707969987da5a560d68cdead2336e45c49689905e01f2b43c0c510ea22a20cfc62f08ae10844b08674814b067c0529417a82e03aa6afcd5f1aae20bc6ad568589ae1c026a3c0a30516131c6a38244ac830a9ca8155998caa19e44af884b050a254243bc877018d53ae32d84c7018e1b9c43bc8e910ed14de2c28536a9d3083432b845b0c6a53a44a84423807e108a0ddc0fd03754f860298657041a079a0afc05d02be023a963c2070cae0154a754f0190ca250433c4e998cae4a5a73ac0452b31365602393789a5b20bc5f44ca582625902588c4a317ad187630e86d6874f1e5c69683a71e2606c4787923717d91e5e5f683a71e262c4c58882be874f1f6c41687971e1202fc6968ca51b2a0e9c7874d95994a1f6c3cb8f09017e34b409f8fdf0b8a1cfc4168b1316222fb4b0f80d51dca3c04a5e89490cbe58046ca8e98994b1f6c05f8d2d02f232941a881b31e1e173c96387db0f2e3c2405f8d2d0b8a1cfc41693e12cae1dac2418e75134a109cb008e988f2f1e5c78782430a2e2fb2a1dc1790e891e5e0d994e719490e9e2c581232d0e1e5c1d34d959d7a539c652857d06a220b49ef84271e1239d43b5943b02165a04b4247978f2e3c3c0d981b1194a34b45f6924927ce034c1af83f08f2f3c4c74c833f2d123c442b7873f2c02197c4c88f790f2e39d41ae8d950ce61574772568986da32940d692cd1a595a160d98f0eacff0a94b3544f98b0e13e4a118dd0a80316343bd8365280159ee2c080969b6b36d4a8c5669acd24aa2b3cc96d0b6e4f12b15c0d3120d571e9c3856687130e2434853958dc24e52a64d62b24d54c2e3bb930a8b3b1ddc41d8bad0f651656412857509ca1654a649311123e251c4d985f10b2e571a2cac5750ed216742ca9334842f077c10b56759fbe17ac01080272cfa575407445f78b1617daa23c73f0ed2511a9dbc5cf22dd132ea5e86e1128e4c4444693b7099559a649393111b914ef63bb93bc8d1f1a3cb23564f8b220db40b649378f86146c39f8937134e5802b26c41d08c14bc641483c112fd20d63ac87c7106a4bc2945c13125154dae2c6936a918316fc27188c0ac971764b24c179031b4fd40c656478b1a1202b21c5d90fe612fa9ccc5db2731369e3178da6ac6f06143e983e50731001e32d8699050a001ab06d18b22b20a0c86250e5ac1a43941068998ac1b07141098998a52f4a5c0f255f3904e1da440555eb975a1c92af2d20d23260a148af557187da038c40d85b30b6e13742b181aaa603171439f9300aa6b1f6c05f524f979e20845ea408d811a493a9ebc063056207da0a0c14127ad264e20e856d0b8617c4669894b02164d144c954ff930e1a744298258a9eb1d64a4cc36b272d50ce00f802501d14c563b5967897672ecc05f8b58a5d329fc54180bf14614aee1f6924899e32d7403c8bc8823f048c08f4ce38c3a0ba21ddc3bb257633c41d98ce2a577) (ReplayFast.packedGroup 6 0x211c94c49818c4626a41b9861f13021f6c3ec94510b9e2b142e489a90c460dcc30f89810fb61f64a2885d50b9e56d42ec87c3076e06cc5908b0b0a362d5455b814b1c1a163457e843b09c22c5c7ef80bd27292d562ef8ad908762bf458fc9f916331454a17498193520dcc30f8623035a2c6452887d928a2173c4c04b1d899a052c9e14b19835a4bb4522c30b14892c5e0d98a992baa2ada56cc1371bba4cc2562c1b316592ac620a8b2b298a2c824d4c1ad135206cc9608a4a948b06cc52549ed836655aa4d4c9a9258206cc4f64a218eee28824f6d385156d26a69608343076227b40d989f913520b2c53d49a9873e56bc5858f57269226a2510c83b013127b69609589130306cc59545c993da2c7c58b85c925822c622e4c9ed163e2c5c7b0898114422b6420a83511c1629145aa8ac52b122c749c28ab10ed617247034b5593da2c7c58b87d3162b17942e7817f1c5527b64c08a2115b227b458a8b1d16aa2c5a8b9c7cd1db1382e4c08a21035a2b6258acb171ec226045108ad924fe2c5495c899f134a22344a1868722e62ac458c877b0b12382a95ccad9162e4ae41cf966115894ae693f8b150b8a3d8416b873f16321a8458b500b883a402a93fc4150b922c5a705ce0b13d92c5e4c08a21162e2b628b9c3510ed231ca85cc5830ef65812807c7e309513d864c08a2115b23d8458bc1b3162d3d8656c85cf1ec22c7c413925f16313d864c08a2115b24b0458c882d163a56244f6c1ad148926064c08b172c26145c4f64f2382fe0fca703cb1518e61cfc4c8865f2c01260656c8f611302255458e49819c0e2c6479184151f862c542b58ad90e7e54d45229249075e260458f944708064c024c0cad92a6a29141f29385158a2ac41cf87c30ed60d144c04e0795b2381c58f95bb027e3d82703ce07163a164456c900f15621dec7058f60a01f1f0420a8fc3162a16f42b58ad908320ef49c084df13da23947014e07882a3f0c58a85bd0ad62b6458285db201e2c7c7038a450bd64924a289573075e1efc9c08ab0a01f2b64ac48f6183622912791cad9103a20a4418882f163e2c6458e85e90eee56243e395732b1a4bea29cc5850a713b662f581851c55383e2f2958c914f1cfc2e0882b0aea229a53ec58514f938363bd8e0b8bd6052cb024e07835e539c5104e0389be561c57b45ab8b5e16ac2b34dfd8d2a18dc35b927f29c137ee81b905304c641ba375c5a922e51ba672383b31d41180e37486030dd537c66f88ed71e4137c67918ed910563b4a364d0730f264252360c6c90d8137ae152895c9bd317342f94de791d222ea6f2c69529d5373625390849b9709d473a4dc58092076a6dcc2f90f651d5e3ab841529891d5e2c1875690af4c7c42b4db782aa0eb26d3c81f288d0ea60db865b07512a4e54784e5152535de6bb90d302b23e6a6bbc15502a63f8266fc045012933560d98c3298870f4c4bf4c37a5da14025cbc9b3123e3722541c50116aa2a0a5c7c343068a31025aac5cd116d2a0e28092370a0217dc5aa807c8853120423e842925a529d652a900f011d23263bd868b06ca1eea280d4e7188614049598e068a0329d4705890f0af214046e28a8319be109c6e694e718860024aea938500fa36e47078351172e232433982cd12e52a0ea7389cf18851406a738c430a02273c66f4a81907e35da280d4e7188604dc5408e0714ea382c3b58b9714ea382c48785790a0237f42ef843b271a380c28d888f136a01f453a8e0b24ca598470795cb1b992a06a7392b3188529f6095853c932716f42b984e72c52264a53cc77325e129d69a98b96921f1574487498b81a60fc24bac13f2bcd243e48796130a2e2e3a487c55d121e49945c7490f8aba30dc03e80091bd606b466a8b8f0b9e4d4c28b92371bce090c2fa8de906a215f46f185550e16511a461c3ed28c91dbe2b7873f26ad0026004881d13561dba443c3eb2ca91dbe03e88870ede2e544168b96915f24cc493943491174ea49d08166910f1ea403e4885a29a42e4141917e8f53002440e89ab25da002440e8e0c8edf24a400446df93164dca361c29f29990026a7380088d3f1de433e87ba81af04dc4ba40098012035caa0807c80131b7c03e80d714f629dc36180090d3d1b7e03e80d7105236da36ed57b06010b4e0d78c3c81af01f416980d72d4a20d406bc0d700fa5a8436e881d00122a045418bf90f691b7606b807d2d4200245408a830dba1ea44c646dd81ae0b4c03e96a1103a1ddc004831525ed16760d98c40862700d46d342d381ae5aa470340d781ae5a8c03e40d7ad12002440e80d70f6a29ec53b8bf881af035c40e86f3052b4fc411dc5b7042f169c0c840d794f629dc40e875b1ffe4fc437688d480b32efc7de40118eee2eb418a4009903a29f495c877728660024008807d013201644178cdb06da551a02cc777013257d47034011925229f2004ca7d25724b04a198a7d00120d9c03e80112d3a50cc53e800906ce01f4008881d257220bc7bd9548801350cc53e859d0b2201f40048011988620bc61f400981ae25cc2ce9691103a29f495c943300fa160c2c687b10ad215542a88777067e5a744178dc11bca37fc1dc813700da17140d6953f19b64efc0bc8fdf01aa372c05e95271bf600444618009121e056c0858f612c9a37c2008c43b0bbe01b409b81df14ea29e453d8a770eee)))) (q (q (ReplayFast.packedGroup 6 0x19cc0678a4b08be372436c807526722cb203acb2914c219cc2708579087601d4b3c8b21156e23c44cb890d264201ac0368a270b0a04fcafc445f965219cc27085790876247448f8943268a26cc995932108be572c55b806d083a2cb44658a272b4a2c8203ac673082a487c03a8837165503be0b782e101de1db441888271c92562459640ef82de0b84442816f01de20c416689f881df1ea40b782e101de221659480fb83622932077c7a905c2184c30d869102de20c44fc8afd14c219cc1a782c502de292c1da82e106e6172430f80270c36008412d8a9903f603bc061888521664334165823701f60fba3d4c2e10c26186c348816f06e6187c01380210eda20c441389f91c922bf45308b2d26765244339825b153207ec55b81df228a08dc16587a88edb1db4594416f82de27823b6cb312b122cba206c08f08f505be0b782e1081a2b8c3b6883f14ba2b9420a80190c36184c0108a3b0a265184a518a1915aa1a4404a95670ce601b4803476d85c22b942068ae312320dcc30f8623246e1db248cca3d122b5abc03f440d85c22b942e48915166210344c589bf12311036271840c937f16fc4668ad692332b9457787690f8a2cc42ba933507920f34522491585c205bc2e48ae50c36184c48c8a3d137e2b54348955f122a2cbc03f491594ba19cc1b984150032187c01386132b262b5ca108fc300fa09640ed8adb2ace44a448a8261233526fe48c8a3d294e54ca48cca5d15ca186c010891915aa529c28a8a1906a626fcac9949126762b5c55581fd06e22a2c271937a937f2b545728b2f137e2b6c4e0c58127b526fead7938515ae2aac27189be9233297457284e512322bb459794bb1296250c478938515552466309861b08a21a4452e8ae50ce61054010959329224cec55581fd1516077c1a49167229a559c48c837082df27844e0816f14312916555962b151528ee28b89829383278417085c9082a515c56a89c115c6103428b8ae5082a188c309849909c248dc576824315b6559c3b2873f24352706ad78ad72ada16fc20a945715aa2b942be965d15b64bb45768b2f2c4d26fe935894b12864b845769589131701fc51e49098bb2105420c916890bb105420b85870a2235ca36dc14b03510e0e2b5924c85c31b6c17089e115de56bc1c182e115c6539c50c956d05c2172458c8ad50eee539c50c83730c3e009c30d8021270a05e441d80991516096c0ff8ad7082a14ec5aa8ada907b1764ace46dba9ce0e0c17085c90f8a2b8c50c89e10aee1b6c51e883d155604dc3b983c915c6172400c8021147650fc56b8b1915aa2bdc2df841510ba4cd44a488211e7a2bb4a6285db298e2b6a42ec5df082a24e44108aed298a176c56d851b16322b5421d955910b92376381898b1fbd20f62f5814b1c1a42e42c68adb15aa58ac54586e12b5e217c56b46dba9ce0b8450c8383035e2b8a349c5c70b862ac22cfd5911b2d12ae8ba916b098e42ba20fc41515f25314580440dab5e2b5a1c1c2e126a62782170c2e10d260e0c9a989c6870748cc170c83d0db6107c34985c9082a147c20b8a270b2226fc24382e1165a36ec55b931b165627e4aca883b24762bf453084e106820e0c1b18fc316410d8e2e3851b083a15b41b18911124e12a41c2c7dd0a510e0e20a8fc3164210741b691d085c3121c2c889c102ea0ed42ef8415081a1f144fc8fc31642146c2e182e1126a167c484891b135e244449388dd148a2cac55c840707060e14aca8afd08761074270856d1b9214a425484ab08be1ca41349254957310549988ab710825654ab98afd083a3dfa522c6872b3526fe20f8929961656bc4fc483d883e1a4c1b99623144e1dc62c485eb0a3e173c0bc9371061620f4ad1476d8fb2173ca2846db883e292c34992331411107ea73841f0d2606c4504441f8d261724494841f13021b6cac48a2c8db717044c0877706e6105430f80270a76288c36d8947262220ec04c8b05141e096c50e89c72b5e287c6e495bd083a0a2c8ce46dba97a49ac50e84df285d107e494869306e6172430f8623083e1f6c3e185c10fb2588c51783b702f251442ea85d91446287c2b584e3090e230449c9381266a283c4a38a130a8a0f9c9888b1c883f24a42f58693083e2ccc516957315724cc44da8f2d148a10549358fc31645107e49486930b92105420694c52c4626fc5178a230f8a0edc2b585bd148a49ac9c09335128e284c3b8876d111a383440494cb0b1a1b6c5078a1d10820f9c90a841d083e287c30586cb12d61ad490c4929905e1a4c4949589145a260609f95ba925320a42f5869306e628bcab9813f24923f7c1f880d3140d1a4e0d9898112521a4c29d8b208d2726042e48693125205e42ef851b0ae2381c59595890bb62cb458f8afd087627e4ad78b0b10be556440086e110ba04dc58b4e2b8296009c01095d51c1703a47ef4e079302187c30d85c90d2624a40bc881d06e61054013802110462cb43bb809904b64e1454c81ff13f256bc5858b551bbb2c6457e4b55890e10ec270841d10be1b649ec85a72ab2246c266828b0522450a42fc41d0ae259a46e4815310bd2c1620a84170b1a1a24a17889b08fe0dacabf4a458b92139426f8b05285e2c02349c981103a291441781ad0d26292a522c1ad148a2942562c1ad1396294491b8a4a930326040d681b313964d4c52549a98b12) (q (ReplayFast.packedGroup 6 0x25fc26583af07a651f405e84cf2992251c20f89390b1a15dc70693031425150e27185bf0a8615142f8894d24f9150603a85c91586264c2138f89155e24245488b130dc20f4c3b98a230b2e202c4d989b5123e3cb42f885410aee134450f80bd13e1288e4148ad693272c6457b45978bda16ec2cb85c122e605ba49bc1b31411244e2268997099a01d42e48b1915ee244c49b8a43147227944c98a5293df1f0480949939632290400c8029004e00844c98a35147a1dcc2b985bf082a06cc41483bd141252f499a8fc302fe25243e08a4714a2176caac49939632290420a8a3d036620a450483671f86264c52349378b9201d42668997089a244c49b81af13de06bc4f28a3b0dc206c41628a8a926f2c6451189e5126e10540d781b115aa2b5c50c817f0ae637247e1891b26222b6c4a395591272176c4944a3ba9ce28ba49bcb191486290452985bf1b924c444a394bd105228f2489cb1900ea172436c8a231226290c52085bf1b924c444a394bd147a24dc4148a53145317a4ac64913922606c456b4913963216fc2e484870db22bdc20a81af03622b5450c85731b9205fc7e1891b26222b6cab389131e7a251ca6384a91c2217c42ed87dd15d9288e51c81af13df539c50a49e58eee20ec6d648058b7e121ca5c89ef100a251c2a185f093b32a444e0c41d151d26fe2c6847e889b27844428075089a27624cbd5af132e22144f04997932e56bc226c0270042113408f89e0932f56bc4a9c07513b124de528882f147924a64948829105e2cca494caed10422bba484c77710764efa478c7d30bd2106428f817f27fd21760d88ae4899b539c03a8acb2cc22ca451481b315c911364f8897501d110363b485750f8a2094b16437b85ee062a170cb270e7e2cca0b7cb2b161e2304599411f8366271a077c089023e529a03ac4cd00ea05bc2e480ef05c20dec715888486f756542ba8831036606c44788a0912724e144a39289145d0b8607784cd00ea05bc170840d144e0decad78b0b035a292c2f58179270a2cb4976844c86f70b8403a840d13f10b8642e807481df133403a816f05c20dec077885d8aba56544fc4599804e00842f5813f24923f7c2cc967c81df0dcc2068ab7144e1d843b583b113f256bc28a8b0b10ba03bc59585c70af2270459045798af25a3a226cb2b06e6147c3ff95e92b46175459040ef835a292c2be8415082e176c0779451165a23743df844d0aaa4d8a42ec8271c9203bc596440da4c610321bdc4cd00ea05bc17085c910ba0dec0d98a1286f70ec41a2857510620dcc014862305d2177c20a81b3138e515c28a88f106e2121c2df84e3127246ac7af894712a60dec9a4485d80ea05bc17080270042163caca888502f204fc92481a32cea16661f680e8881b105400c84170042161c42e8511081915e619a8c72899b0b840b784cd165201d4494959513f91336170807524c627f2077c1ad2b12292a03ac16f05c201d40778997099a15e4a0d89c70af706b44e54579907e009c01093710aa6155404c8e0a899b0b84266881d108a40642bc89fd0b9e188c1b9861f0fb251442f680190052009c010857b161e01e4527457b8b9e188c1b9861f0fb2514405f8a4314a657a452345798b9e188c1b9861f0fb2514480c850b1212584c9748579145a28a405f8a088af30e744fe81ad14a2294c2bc8a46899b50e42e785e505c20dcc2e485df0a3e1664266857b13fa1f6c41690192b4606b452381731486170c24389368b334f944e3457b8bda2b14266c5cf05c2172471593710bf2155426f8fdf017a27f42bd843b0bbe26fc2668599090e2c4c557882715b126fe48f89b32b96281a4cbd2650a2e17941b9851f132e173c4d592372c26568c40e824302f226fc51481ad149926fe0678a4714a257a4529499786e6179428f85cf135656bc91b95a3103a2c340678179148523c6ad78a1e8af30edc98040ef85c22bfc03a816f13ca145c93295af246e090c5818af3160257a457c407582de0b842e480ef00ea2bfc57e85750af229044788b032b9626d4796893912332bccad789e491e30b8457f84152b122c042e081b3270a28744f28aad1f8656bc3b5834515f2380c39f94448af3033c4f2407580ea15e42e480ef0ae624e44a393112b7a02f40b782e111e2246407d93e7125306cc51449198ae624e44a3888d2b964c44ade80bd1292197c2df89191fbe4f9c2aa892927b6262c3e1839f0fd21cfc0d98a22931706cc5164929ab1224760d98a2e923315cc49c8947262256f405e85bf036606c45048919249a334c39f810b2486294248cc4151f864f9c0678a4691e301d42bc85c901de05bc17085731272252432f85bf11e228043e1839f0fd227f439a8a01082a1cfc22f808291e315cc49c8947111a27f4ae588852b12281a2bcc5c900ea03bc0b782e10af227a42e482e102de03bc03a857911e2009c01080e902de0dcc0d98885280a271c0bc8bff034523c62e482e102de03bc03a85792b0623c40d988852576271a478c3730c3e176431187d928a222160d889ca8f53034c9f3457989ca10542bc95af161a2c3c3d4894724d606cc5848fc3143d1ea644695cb074e56243b6c1b1148515e63e1839f0b8252ec4a4865f0fd256bc39a8415161a1cfc584845f826258d203ac92905c21724077816f13f22ca42bc861b0c260b343488a61069e) (ReplayFast.packedGroup 6 0x133418b80ef083e01d405f8b2a80eb0c5c03a80ef083e2c543e9844d00ee02fc50044cd883e1e2418b8b2f01de01fc0d889e088571b349dc4317ab6601d20d2c5cd0f9a51a203ac075103a03bc20f807f12a501d603a81a501de2b2455f93e50999069603a8abf036203be267807501de06949668ac8834b150407784cf0bd65634595841f034a289c2be878915c639241a88595156e1dac09b85990a7e2c8439f8c73131e264497c888d0cbe1a1c59683e5085623c41688b0b062e1f9c1dc8a7b22f22a6229fc5eb2b1a2cac20a85d50a7e3b6439a87d31ef24b145964599944e2adc3b58ae306a21e247248b2b021650f40988b208b2b109c26745698e7e52522a0c4cf030a4bf2268c71909971c6c2fd444d905a209c59941a5899e17ac20f8789027e069422684cb0b161c2a265c44d099e069409f80ef0bd6107c3c485c90832147c5718b2d0ed2209c213897526062adcb3e8a99075e0d142b485850b1e1c3c3708b2115fa26cca23891f165637242a0444d899e0af40d2c4cf01de01d4564941b0b9e186c20f8789027e17ac2c596050c461e1c2fa8179027e17ac2c59605004e00840d281a307ce0c8c07480f31a850dfe19f934a82df1dac09b893281df133c03a816f157e113403a84cf02de2afc3b8841f0aea172420a813f02f23f0c9248fdf158e0ebc05e85bd01de2b04a5e859512962b444a1958912da2b3cb498aa681df133c20f87890b1e03bc20f87891c5616620b7c771083e1724268816f06fe2bbc3b485d315da17049ed85550b022b5426595e715151c2e213967c8ba7174c8b9437f82de10547e1837f07c2519408f437f82de4f6c2c0855509a2175420a8fc3123a51443df85eb2b1a1dc420f85750b921da44c585c106fe2a4c385933486ff132c978891882df13443b8841f0bda1e242e4861f0c46186c309837f22e63b6442487bf0f2e229c4058889153e0f040b795af1401202e20f87690c461e2430991730eca1724405891311122a52489d2f1161256bc041480b8ee2107c39f880b0366244caf78a0e92270f84a328975138d229e20f879706fe188c3c4861322e61d942f684d110921dc456d8aed0e7e202c54583e128ca27823cbc37f09a22bbc593841f114e1e5cad78a06914f45cc599841f0b92138c994870982164cb21bfc4d10bb21c242f5958d083e17243b488a706fe2bb4978888915410dfe3b885c9083e15d44538939128e22341bf85550e164e0a453c623083e1e2430985eb2b1a1d942f684d1109217643b88b0f15ae2c2439f880b152222261f094652492047a405c5c90c3e186c13f86e10e0248ba387c6e10782202a1bfc4d10bb20dfc384caef16261dc42e4841f0aea24e44a589430bd656341708f79084e2aea1bfc5d90b76169c2688771083e15d42f585c90ed256341bf8ad715b62bb427189390f82251c4a493351e76197c1d78a8b273a3a2a1bfc5eb2b1a107c3b485bb0b4e1dc42ba85c90e122c8c58487c109c624e4978933512922a541d7865f06fe404c5394709883e17acac684270bd61e24b3e813f036628b45098a1f068a229a268c1850ee2105420b83e50fa63b642dd92af129e15542b280bd277e3f4c36c870f0e1211e4478841f0aea134457b89168a8b15147e944d18b922bdca3584d108762bca3b8c41f0f1201d440e8831157e2cc42cbd3bf0a8b159495744cf883e133c5258545106228f22a2c88914a601d451c8545145229422a2c5c9099e292c2cb89130052006401080270ee228d420f85750b8217c44a58943147a1dac20a83451ef231cc39a8544922713944e595951481222620f8029003200840138771146a133c03a8a39147a22243f48a5091130ef41a28a4b104a15d4a2393df2bf91dc62cb80751472107c44487710fd31524ac647718f12188c3098d4d0ec9165e26785968b3724dc51e45979412292c0d98a3c8a8b29f452344cf80ea28e42678e0f14a1133e80c841f147a01d451c85c9148e1cfc2e2856f0fb6188c3c486130eca20b400c8029004e008458a87bf0fa6294c3b484cf18e6439ca2389910dc20ef432f8a33146a1fa41d184891461133e00c8029004e00841a28351146a222450444cd835a285220fc4cd0d42107c571841f099e292c0d694e7144d133e20f84cf13f21a842664541ab822c2a267c41f099a133c9a98ae2899f13349a985c900ea133420f84cf0a8217ac56484271f122adc54c8773077a563459587c1254637722a0d3532b5e2c2a267c41f099a01d426785410ee22b222a0c9090999133e20f84cd26a62cb220fc4cd1226107c2678541121206ccb118a2e8a83133c4848aee899f01d45688abf130211360d98a14883f17242668997089a244c2a08075083e151426786e1150e034c0d993e71429133e26784e30b7e121ca5c854310164bc41de8a872c562a9a2a2c075157d133e4148abe883f13344cb844d122615042e4841f0ffe17acac68928883f165c3b98545083e138c2df85df12fe15dc09b85f1266a251c2cd893308763e24267497f8a8a107c4bf85730876138c2df85df0be24cd44a3894b0b364c44ade854b017a04cc4f893af07c2283a4bfc94d12ea2c6450e494d941e56545474597883e109c7c48a848a8b0ebc20f84e30b7e3e24a3e9303141e02f42bb85f1128e4c44ade84cf96322a3a20fc4e30b7e1b8440287c10a86))) (q (ReplayFast.packedGroup 6 0x2c2458385c10366327409f8dc32c3e58744048edd1dfa198c4da4dc3875e0edc9818e968dbf1b7c6e1911b04e240fa6e1c26d04de41f236fd093226609ac8ff4331865e0cc436f4db1864e0c9436f4a6b8dea29aa6ccd3651f4d365e10391489ae740c486c8269219d35a67fd9123042648126b2d085241609a48c94d5da2f60a0c85b4c2d808603e2613c485184e30b2645d529001a25a2644cc8b191232126a6cecb1d8d351e25289169a8b35fc4108d7899d333a441888291c9533a672388271c85334e37c8cc695c32b848c08dfb04c24432663c0d50a0613644b485b51b6130b66bd8d79104a35fa613c831104e367a610c5a907352ffe22d8bfd80a6195ca374b8f8f9a0e6a58bc419162d02be2d285a9015d2dfe20b841909aa01d25aad45d0ff12cce37b86fd0d4e135a597ca2908f125fe2e1897e963f58449ea87f8963b1a646a34b17882e2c3c03a4b158dfa01d43784b0d961a591467683cd1a752c4e2ef9198962316cca6187ca961f140c26b4b0dac8a340a582c0dd24a51a4612994cd0156068a19dc77b260e0cea330c6610d2117f630685fc96030744a8b4aff8eee205257cc60d0c2e5222408c5b31022137257bc2e70e65248626a84d70db202f4490880c95e71cfc1c148af877a4e022ccc5c50f82208c1a887690e7e4d4463943cb84de16621ddc3bb115e0f2c1e283d119f50f2e1e58cf295df2bbc57990f304d240ea579c26f04c6415a577d087224e09848cb4ad9957249c456c4a3194622e3c6e14ae19bf609a413790ee95b30d341a08c6695a316343bb883b26fd2b3e2ed93fc9597052c1f38462958b13fc9a648d1827e2342561d50d158606cc0d68b6695872f3c0d78b5c8a530f942944abf8c6a00ec2104abb814e03a255ccab9184e49c46164ab99572358c1a58d7a95730d0c9388d6895631c343898480955f2abc1e083c319d12abe71a83bf1a45206e40d871110292a9e318821324612a9634c828504812a86106828515392a7e7528edf10523b923a6c74d0e652a760178ae095331aec0c54a958d76059a549c5830acd2a4617e818a951f3fe47fd87dd1fe9234e3e787d111a65222545c6570c624a5a528ca511f79262e20b80750f2e262c37c84dc950f005c0494a858c561a5433b8f670dc929863268ffe94a329448ac4a5d85060a2c8ae4a5184264382522c81d00fd28ee31b92e50d7128d6b4680ba946735946cc83d5198d28c61a88b8f1861086e10d86ee945f14742ab854d0f3e08f40238480945b240c43780ba9453011c3cf4a238c62081c50fc6570cf1287644b8cca9303058404b494d9302253476b8ece942b17bc6bc48a788b6229a509c1591111283e2d885a30321281e5038f4d04ce3d02503c26d04be3d624ecc54d2ca10e56210839509d1274e2ec84bc90b3128442c49cb8cb653e432c86e69383131c4d9d4f9115221d4063468d88b2128c5bd868d17ad265e17e859e8dff1954019821308ba1bfa4c9c9371d79263e28e963a93031e244c0498b8042009c07249819be22534412881f1da125fe2b692fe92a71764093494f88b22c424a6cdf11052209c4118f1e926f0e9c7884923814e039248fcc071046302248bd06b122e41ba48ecf0d105a3ada48cc3ef09360fd248bc4a120d1245632d8b7e83ab1a6414281d492271dec3bb83f683ab541c0ea824091270e34ac747e580aa1f922d0c2210b4121663f3845911fa248cae247e5852202746f24795a102447c13792068a530614a0144b79a8a2e92163c075058e140c4e942c78a521efc55282c715322a2c4148075082e106426a86d90c3e188c30d86130f2a2a7c25b8a910b7e1f9454e85750be2251c44681b12be6572c51983bd150e109c54247e58c46184c30f861b0f2a2a7c25b8a910f7e2a941638a99151620a420a94c5108250bc54a89c124391e563df8aa5058e2a64545882900ea105c20c84d50db21f0424b8a9d285e2a3ca5d8947111a06c4343880914662a141d783b70296216454344978b8215d444984968a53274c1638a9900ea106420b84d701aa28cc20a81af129a3e5c2738a9089e71cfca1a42c780ea105c20c84ff09aa1b645408aa50c264d346598243153a2a8454a8769103e1f0424b856f0e7e17144d789b11e7a197c4a185290fca1e54355867109e60b1c4ec48fb8aca56b2478c28b1ab922be1dd8c208c7700e431d48a7806a23ea3a3c841283917262e28746808301042e44889805e54423abc8410ead202e3c18bfc8fcf18d4ae443838b7e0e0a012c0270049119610784648d2716fc34946ef85724f72249c4930ddd108e31c8422892f207c9d840ad815a125a353c0ad0d4d1efeac080748f2f561403a44f389e601d23b8c2b112ba185ca7243df8fa60f7a3a3c56f1bdd147e28f95a28e830624b074025804a4e6a045c08b292d1c3e1e1944a8e1704c43a043158ef2199418a46ffa90607222e9c5d90baa37b22e4c63d27f606d22d0c05f2c810aee15d85a08b331654a2d8b488b2b00e425280b48a83444c885878d222110b62e8842c81a7034ca66453f8c721d1a0c1d4cd04a6060c4a744cfac662d2a266c63729c102162c7808502d111365c38b8110422e1215ac2b529dd107e37f9570862f1f1c41b881681df162ca3940bf8ade146c2ef843b115d01de03c8b0a80eb03bc20f84cd00ea2b8c48a89e080eb) (q (ReplayFast.packedGroup 6 0xd9c46382f519f9340e5248d03225708ec8954d039a0648745b382cb19da486c66d4a4994922c3494c91ab058a345294cca49161a344c69d8d371a060edcae589b711ea0b0c205834f1991292652491ab252f539c60e4a4996ce0b145b38d271a0633b41668d131a6e0ecc5248a4b1992439492d88ed1a72197c1658f5719b54a262528707241518063008484a4ff2f740368b809da33b446984f179e163c5c20e8ef28e930fcc3a491e6a33306b48cc4ec9a4fe3b245e8527f80f201fc5e44e0b9a52382c6994c6d98da340293ecb61010610745af5199a4e201fc8cc5271969a01e45a252559da23b1a926c07f183948cea549122a45f0984842521f8b42457a90ec3bb07de479a90dc80b2c6146ae03c807f17d137366e6920aa3371cfcb0451998a26528c9b895d10b1247cc64a8ca1083a32c28bcd20b047a47ca764c51329464dc4ae8858923e63ab475c841d1d9145d61db8b5a9d173a2c5a04b0d87ea2c348f347d98d4a1f62688cd111a1945ce832910304c245ea8b6d06522d7440c13791c0920f0a7c483461d8c2218728b4c3d327d5459e88f908104c2463a745cb7700da2f1a728c3cd07a639426d7c6e11b5d386670c83b31ca103b60768e8b1a75453603a914381aa2c5a894c0bd267919660f286590dc938661d883b91c314446a9481f92a4e1e040d185b7102542e600a90b8a1cf0f041db8ce491570ea445550e5869e102a866c76b0af142e62488126a1671dac1a28578900b138c40245798b8a15e26f2c2911bc93dfe41d8f7e8a7f00fc29f50af8fd2496a81fcb7f291d37be3bd8deea03318aca914859806a21621e5c09d0795125e41584968b2b09bc2ca4f678b8a3d9a6d3c56f1b4d23ee2ad88fa962b0834a314af7882e2c52553c033154d2afe2538abe8eeb1f5457b474d8eea1d323f3c0350fcd0ade03182b6804b006c01241298b0a04a2249c4fb0925401e37986ed0df201d43134101833204022bcc82d0af1379602a8de48edf17143b74f97841a5662008c83b00213dfe5bf95ea9ec720ec9854e1190823d8a0b7c57d02dd165604e85948dd338443744f67905a5a3a0ddc20903753d8631892c69ebf0a2ca8f4f5990825162052c5b501493d0603590e49e7719549d94f1f969e32a6a9a8b348de31f5c37895dc9397131c14889ca831306242488ca89e370b94986499b93363b662438ed8962b184c3118b14925724ac38d87be82d3105c20c81689e33470c8bd828b216d3c46a5180829e1301d42818b7e9db313849d2498b9db2262a216c3f30a12479a094c12908593b2e46a94989ce739cc76588231e313c1e159870094eb147453a4f05908253d2781c6f927b12e5e3708b972995150e370854325e139ce7658f1a9c7b013423e4d939c7a39cc0ef8d929dfb167c0044ee59c7639bc0ef8d8e9dbb135c03a4ed986860d346b34ed78aaa068a64ec5cb19393b4620e91f29d6b0edc1e18d0496df163c5b74e97a4ae53b23dbc77b0b12211c3db4e8b87820f0c6764e83877a0f0c67b4e6d87820ef470a4e4b877a0edc7284b15962a1064a1480749c9339fc6cf81df1c8d38e68fa9119040e455a71ac6890b1a1fb2715c365272d38461e083b71c31383e7078823105239f2707ce83105e39fa67fccc1105e32ea4f8c0d513e133f62d5833898db33f420e8cfe83a7074cab1931705fd16ae2b381d118d90f9e0c283e128810e6e1f3949c82134a940a182df02120ce40159517049619b42d5839a9c1b5124296487b8ef60f6c0a1836710f5382e20e8d1e9c0f2e648af4b0584ae00540ed441f87da107ca3b80751609107e1f6841f01c615940d44dfb9bf63f4a701c3e51f911b4e40c88170aca1b4a6fdc3e50aca4eba6f8c973001235a20cfc655033d262e6f88c6486b710644c542e386c220ec3da867d0d060d6c7ff82e2823f047c4fc4df1868230aa6eecfff27e1370e07b84ba9b1b11745fe4d258b664fc20d2c7db034a2a0a64ec50b2b8513f62c7808909f9310e59284d4964f1dcc6214b258b6616d41cb49218b4a16cc3fb48d382ea1f141e789208ffb234c3fe4b09a7aa4fc2583c3670ef6504246fc5a70b6612e2331cb27164a00aa16ec6bf2bb50636321864d0f7105a626e807481df3ad46ee8d2502d23c245848b0701de370c78385db1bf63274b24808281df3ad46ee8d2502d23c240778f03105239b43b9818d1e0e17040d98c9d010649241d7813f02d23c2416e8e970f8a03bc7818b09160e37c4b0f961d11be4cd20c6c18d25da349216eceb5010603bc7818ddd1a4a05a47848b09160e3e2471c86631e0e507c0d98c9c82d305a4692818d81de3c0c0d794e7193905a66fd8c9d027e3ad40b48f0501de3c0c92483eb1cda1dac1a2818d1e0e170409180832be245b4b0e8d8d1dba3bf433984e505b906366fd8c9d02f22c2458385db031a020a0b4ceb501de3c0c5848b0703663274041813f27ce16449fa80f102d137ee0778f0303663ad2077c0ef259a3492077c0ef1d6937c65848b070ae615dc76e961f1939237e46f8edc9bdf050c1b395fe9bbb03bc0d88f0281df03bc3508f0481df37747848083035a03bc64e4ddd904e01fc0414dc39bba370c71c4ddd810658ac69281b12a6a3c0c9a98f049b87370c692953503623c143508f029b87020c331c6630db21b846638efc8cc74b3478188230f82) (ReplayFast.packedGroup 6 0x115420588eb02de2d2a067c08b048a0b1406742ef8ec232dc1a18e7a81db539c68840cf848a03b417780cf06ca244c2169401119238ac6de85831bb61b4a216c17f085a3dcc7bb82cb06c2471c44d844f0a7e15742ea8583171a1eec38695e5065e16aa300c4a5094645e22aec1ad1ca114fe6ad834d18a1113e44d85910286490478e88c71b564c742b38a5519fa1c843868105024203c481f844e885b35e41b0889b1d5610b4642806d1ff614ec9d092ae885b1d1444592ae86cb033c1778245059a18042ae8365238e0d341a794e7196d0d961af924c819f03b412283f70f2e1f4c06880cf13ca1bb43798ecb13ca52dc8af88111dc9033e07683f705de0914166855d1ee63ddc0678e43100e457ca94842c85df03b41228d2719da344c177853f1a6e0d946648361238e0d34ad48c1a8a7f14fc1668cc88a7f071c69d8769075e0d3c87291c711d60c7c446915f26ee57cc1428d390522464c9dc835ba9ba432a177c0ed048a0b3429f42999cde39e4734424582fe3dcc7bb835b282a2b0c177824523ce066414c81430fae37bc3bd83670b224904ab9876e8faf15741e18b0c848b0b0413f837305520aac14e82a3219648348c9915f01461a6432d8245117623a437384c717d22e4c8fe871b24164ee43598c028edf0e6498e86830fad0bbe1ad8d13282a34ec1618cc905de0f6c8f38ac307fe0d7c8e342ef82fe33dc741834123ce471c205829d11d622343438d39246a0bbc5c747499e7a25fa1adc0ed075e2b0c0bf874506b64f8c3a48d152356344c69d8d3126024a6c69c435b958605fc3a280ed07ee0d6c3e980d124b622fc164923b1a2a46ac6938cdb1a2633dc6988d39068a1acc3b748bf81da0fdc29f8be9235634544f288118e261c1c8fe8a992415201e24281df14911d5625184a523e6586490546d3a3e61d540d68eb71d8e1074755453f999233b47b98f7707ee33dc0ef915f296e10b6b3785531b590a6674e8ed307aa3972076d1e7053210b40e380ed100e3b4a216d6972a4215749de8ed2853333b468980ed0772071c67b429787da1bec36940d38a4e573a045c42d02f24bf414b82c5085a0a5c04594e702963f7c38182cb059a03c40698ffb210a062c8c98299238e05646288d0318e90a6618f82f722be448c130820512e5022e2168297011605e4723829929ce0b3407a8d112a4e47f484281910eee457c2d3881325123b9214cc8b31fbe432c9f382cd0aaa1e5c688898b03ee471c8af83790a760a64512809508623fec8f981531c76436c14182ed05f6464c0e08f628533158c2aa85150d122b4423c875b1bd9022e045814b1ef658747ef8e251da63a3476086e1241a0ad48c982cb2531022e04582cd2545022e4598fdf0aaa158c7128e4b1cba022c95c8d78852f10b414c95d505320a5c29f842c90130de4047453f8a7e0aa48f383b1179d14fe16082c304fe432c9f38bcf076234444c591e7238e0a8c8af853f0c3f2d2c04b927f1ff514fe3c484510d1248147b0912319ae0be417b82eb23e6483c86d91b30e5214fa14cc42d052e391c0bc8f7717420a645e786e923ce2fa45e08c050c3e2d2c40491930da21e844629199210a062c905860f131e129ca2a91f290131f148f382372a7e0b245c0834d238e102c18f88eb22be223414288088c3f05e47b98f770e8a36d40418c0126024b0c6014299885a0a5c9e58e46852f10b414b908907d63c848f34297885a0a5c51092bb05320b0c68842999442321472e8ecf0696471c1618370852f10b430f9255179e204405e845129ce2e8470c8ab117822ebc1a191c7081623ac45f82970db20a641648a9485332ebca93935f17010a5e14b8299046e077c8958b80956331d455882c9299a58c461f4ab198ca549c9af8c2a953312948424a95a99a087caf2461f979e204437c80db01be2ac430f8ba116962f0496282c92a7e5334b18461f82f204fc3a295d123e638ec30f95e5037e44440ff8221043e186c54a461f8382231430f8a989c7738ec718841d1c812ac693e8ba090234f9c7ef9405174215542b1856502922ac440892558a3247f45f48bf109c22f72408c6f91022204a558d0cb175e2d2c1a191c7258a087c117915f15624952962cbaf17024ae60fb935ea5473974712952726be35e293ec6f901be07342d986d1102657943c081fea4ab0a44906521daa0a48126e6cdcd23e5466635288c49d4309240574a25944e28940ca8e51aba21d548f94e4b9d6e2b7c5718eab032a574492a43b19c963a841d88e7e9c8f0fc48f386e91c8e3944712512b840208c41178227043e48147fd912322be18c4a70948114453c865e78bc107662e82723cea11cfe0f147234ed1840a457a5dccbb900da2dd2764cb5d173a030c5e54d1195b20dc48e34755993e1d546494d03846e30fa1b2d40106ca23249cb8d1d0b06376c7684b0d9e1e01e47904a499cde01e473d455d9d6e01e4767442d885a173c4d5855d2946497cae891f314923b246884a49a94657448f993e5233249f2216ca491a062c3421682c50e933dcc7bb8db5158510b621687491a2536d62c8877b2482231c6d588c90d1236d2681ca492256340a90dc1231585340e6818a491ee63ddc90e921b15865a0c16592a2a55f3adc92a8eaaa547202c8c99299035a58e4aa352999c4a08dc03e521b8eee48ec2c88b070286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48140bb8a290baa011c20a8631210a00e41ad80b110d637dc918820722be06fc02f92a0837712042238754822f01048f981bb27d201348428ffb005e05dc323827b03b6329410c8227022d06ee0bb808b210a3fec22881bb22463fec130870723264834a6e8715219648146b486310caa0916780948a837742141ad9123005e02c44358df7154e1c549024177808247cc0458451210a482c0dd847108da011ca498245240a18ac0bb93e90c9e372c73a919304ba04c4206c0a10d2e436c35c8037252505de902920b23fa4214891840d22be3dcc7bb8177219603c411082a51bd6549cb2d814303a110361038a2329022d220bbc26f007218ac1e58177040e487c90641bba416022c02091f3210a10349f485810c9e01347fd802f08aa09740ed8219044e4a2c08bc131022e457c8e382f321b621e40dd91b288ab01048f9908501161034327804d0ba64fa40de8ffb082a11447b98f770da647f423592050c5611548658713241a1c2c8c98f9722be018c3aac13125091c2e13a829f014e05c222ac04123e64fa4842802f08aa4ada369c04123e64214045840d27d23fec01784a501761156435887d022f14943858131238e045c86d440da24609bc228840d23fa11ac9028d690e26535c906440da24609bc31b8ffb005e12940bb80bb241a21ac6fb92310e1a35a2020c40d00821154905863d8c9211d613d8e7488ab1034020822901161144842824508aa47f423b8475240a18f412e82691cea464c32687630a56483c077915f0a4e436c17b91c70f6a082c5e68d908c7b2afc480897120321806389920c88ab115412e82691cea08b48c9860f240a4044865855d813a0ee222acabf120225c431a853f2a46028404e920d2326432c13a86f6881b4214045804108aa482c1ad8715240a0ee4206453f80764a0c2104455a24600ec2288245157e09bc51640418116010438d841b0e2a11f2020c0411ff6421401d808b08a2482c31a84a7157e2404481896710de02ec12e8269232614ac8af8455240a127e1068a1e88ab190c115844f83b610b6024818a808342140458451224618f4020920b06b60d961b2840d8e3647f21b2c4a329c501068918ffb0076129c55f826f0082240c6b4820510de457c95b88e1219503ce0798092819f0bdc3da409f8c76432a045d085013e022c38a871b06b648148fe8d95077247ca045c09f210a022c2f6920b06ca47f407b87210e261464902920d0d2a10b4891826f081a47cc02394e726b6025c9e093c7059208bc067807d238e4e5c518442d84520114049806100b61374215c5a50fe5103684294fd042208048e383699b46025a1b2d20b09be0da41b282cb01e2432c04e840d240a1c942d0915f077247cc46b9123040e0f2a1dcc457077110363869493045a48348f99123007618d4137817686cb0da49058365240a2f5c22b91f311ae539c891809704de0b245c8436586d21c34a49920d23e600ec31a817704ba09bc116912282ef02ec9489522813f42147b98f771ff6027c90587150e360d6c90291fd08ba0d9416582cd058a0ee48f988d7047a4de48918df10baa005413081768773128c31794e286cb3fec38d91fd0e2a481422e8707241a3dcc7bb8bd7094618048f985d511ae4de48918d69002a535c5bc825d04c20b0c0bbc1712325027e7fd808b0bda0ee48fe87210e264814906809f0986146416582cd01ea432c04e80ff23e6235c1b240ff8c56129c70f409f8d2a481432a862b1ff6022c7b88f75085647cc46b91231ad209bc26694db1bfa535c44a889d113e16fc24f94bb0ae6115449f8941128e252c37186e70cee22343b487c1081a3a3c2a5893501fe027c0bb442b8d2a1954315802f094e116c6d48af111f22404a03893f12e2259c37186b50cf219d43b485c1042a1cdca2243b9894a0ee45eb82cb059a0b146f08d811c5a09bc13491232326235c29591f322be18d4106820903be538c90291c71cca026c1b0813d04ad0ee6252802f08ba116490291f30e1a235c90691230d2a09bc31b8a3486b7028404e835b23250da625284a3241636548f94365a24609bc6f84245894a129c8fe846d23e507be4c180968397081c902414d8f4a569a08bc157022d02368c982692109022e0459661011903b632092730325033e1848201009e05340f7844b22be01a41198229240a448c92588a3112e072a046c08b019e023445984271f1203b40fb915f048a0bbe72e8e2503be35e2122cf89084e22cc0fb915f1dca05fc122874527ce03d4842818b0eaa47f2122c4271f12165c45981f722be39244c582ef201a0912057c0c9015d091673682cb081623ac476888d0cbe09146e089ef1cf903b6166808d819e022c21380cf011603b404642ef9a220dc472e8c851af20d1c8e3429988a21462076cbcf07c2479ca0a8c05077a2eba046cbcf019e022c046890901da0b3c215962305310916343824485333dcc7bb861f13161634b37915f1c9239b420588eb111a0a62122c2451c890a665d08baf048b077c3438d9c81db2424b11836b238e4e5c39a900d07fe2ebc1a18cbb193e32e43b985c705b10236067808b01da05fc12291c705de04fc3a2808d111647cc14c83451e2d09161b4833f04023dc47ba822f044e08c410f8ffb224648148af8053006618c432b8ccb112a227c42589412496254433b86790772) (ReplayFast.packedGroup 6 0x202c126489781d64efc15a442391fa108a43ecbd510fa2f4a445c2b50d461b44b4242e987221cc417448818d4619a47834761808a55523aac7610ea921f640f8bd090f30d946bc83651afa20ac6bd465996622cb45718827165102ee32d8658816f02dc00180ba90d7233407548118bb21fd49cc87f90a6a4f223e8c5590b5e204a0f6c7d30fa23ffca4481f103da0fba403c6430d721f5c1c496430fe7013429d843487130e244a647d78bb216cc48584bf009204c421a47b1a7e2242c17e87b487d30fa4b2a47a58aa2154c337940a8223029c08847639df63aaa3b0c7611e1e208c7864761905e20a478944b18962149cad547559d763af44108eb68963436481884a721a9027e04f894c88d712c4235473796fa2d1c0368bd88e173e147fa84a71fdd1b4e3dd85510cdd1ae637587f505fa4af235ac695139518d62a887b28a271df4409436586ca366c4178da089e34a5400344b18962301c4188c02896320b44178c0088d72f4c5e8882b179d10967fa87dd1ff11036a8d8e28829b19943d8814c86cb20b44188d9c86b72eb422643138a264e8216dc6b31815090635d808e8437195432d9158836b17640b841618c6e53642664111856259aa05cc1570221027e3e58958811b06d48f64041811a1c1c04680410932482c04f92050c5642140b080b90402086c7fd85a122be082c8e382410976193c66b8dcb05ee09742069192843702e4100816100820234905809f240a421424c802f041a08548af91c7057614ac10d90cb2326479c13492811102540205cc16100820234905809f240a18ac24c80b91ff61684114804522be195c38984bb0c9e335c6e5825d23261a5c94f86b9219625bc078805b12c64b6404940b9a416027c90290850c5600bc05c915f048236348fe42418e26023205cc041011a482c04f9205210a00bc0b0862b0932086405c82bb0a5609748659193256e1a5cb464161813e4814046912302c235a4103921e82c301049059085007209bc24c926d169102e603582a70cd208640fd8cd7009e47cca828313006a240c4328070813f1c34046c04109324834046809f0c7a3fec0b092050172457c106908506b600bc12090cb29ba57943aa9506848300bc3b040b982c24814046809f0c7a09ec10c8cd7210a47cca82835b0c5e0d9204fc08d224602e404f90cb29ba52a204fd12302c2481404f915f040e02349068041093253e44518869210a0d6c01c80b2813f448c05c94a9013e0234020829b036f2264055943e822f014406340b9a246010424c8161240a18c405c9193022e457c103908509e2516ca6a4117811a06dc7fd920d0d32027c0208499044225cc10891c7210a0d6c2788867252a0d5412090cb04fe0a2408b9526836f010424c8aa7036e227205cd12302c24814318809f011a4834a6e90cb0172457c10394f91146225ca6a90848173448c902804109320a6c44c9085013600e405c886b1bee4aaa0dbc86d0c69058638a808c813f02343678040811b4834020920b013e0584046825d24161a5424c8425045208b473a852b19ae481430786290c9a457c8f986552022483c0db840f21960154148846b0416471c17b82eb05b6436a235c1b70caa1a54a798e991146251449d87370d69058604f825d241a482c235808d1ff6482c02084990a56457c25892050c5608340b09085005e1c2c36987628e1700bc10685d10c6611445fe46d39ee63ddc38544b1808208ac66b8721097511ae04f8425a416448c0e8c26f210905867fd846b23e5027e906920b0082126404f9205203225ac4b7929511fa05842588ffb03a2457c2129193154a028484244258452372c13a864d0c9e25cc90791f3041610948e382f721b5074602282291ee63ddc295805f23260d5486580f11bd60a94b2d80932a2a050c2c781d0896305849068041093240644b8886d12de23f44b1896b10963dcc7bb831323e61b4c8af820d162a2544a7c91fd04fe579414790cb095a12c413a91e711265332369c041093214ac8c99085014200bc05c416182c2483231ad08509e300e496841618082126480c896f1bee448c9569084813f482c90680410932027c321822b210a05847fd822d1b96464c05084f122be1b4c55244f18cca0b04a8b4161a10a48340208499005e058411586430d2a14ac13a915f03b625cc66b81b70cb6012410491f321b6471c207863505f20bac90782dba36610943949426813f482c90680410932448c8428039013e05868c980a10172219c94a83552a56432c47095e4813f448c020920d2416027c7fd9085007208cc24c876f22be13c4865809d0fca02e48fe886b01ee11dc6fb809716922fec0b082db21b513c611980f100b60a7c55d84f101261c843bf476f8466199414d9516813f448c31b90850ede027c8af476f8066010424c820524da538204fd12311c2027a369c6d311711d8e865809d0ec353e43aaccc301651b4e43680b681e7016c079447582c252d2235d50506262584a7d44558066542c553429989860a62223d53b00e105dea3694fa822f0c7c8f3408b864e159a020c04123e605dc323811708ea01048f98117292648140458177145217540238647082a11448428f731eee448c223825d04c21c1c8c9920d0d3a537436b90cb08aa457c1488f6088ab070402f829b096a49443e688d8888f01048f981172926)) (q (ReplayFast.packedGroup 6 0x902258c94d19ae39d4326853b0f6a0bdc25888559ce63532335d1ed0c7741e413491868a331c84116868901821c2c8fb907f129e47b2219c9bf0e1608348ff84a720f9109640b80ab042d03b616280ed27e2288490d890a81db0104162959701da0a5c16dd4e7158509068a0915b209a22948aa40ed837a0aa440b890b0092048c08e80dd158503963bb93f10f6a49843378a6080cb01040728725123a0b6c076825d05960b2414a894d048210cc0329515248223b404b4065808210343aa894d089a01948ff911b218a18ec83e40658f1219ac45f8425042608447948f270e163f8418f81f703f20034b37801300ca1de4549858d086110967a48f47223a447c8548fa7013a085401780b1220621bc18f88552cde14643d68424917f22fc1098ff71f2a0a4c7f648bfa23e42a414991148cd7420481c8aaf1f0910ce3aa894d27ae018c4ae92411576183429d84fb012e10bc3858ba7089909064a68789081a1d54120843322b2456c826915d21c2129c32a8c2b22aa3ef423694e7012d10ce33584328483247405388bf0382062c5c6805b008609025c6c79508990a56165829508d52abe32a8c2a88672bc45c7843314a3195c3188677290253523cacb8d14a119ae5c782070867480414890c481db00243ca891d01ca0b6c35387250cd625342068aaf059a10cc10f8221272e03b4661829319760abc93084dd254e0bfa661d0c7205609bc85440ed859a1b0c076811088672abc07282db0cd6103445f8009123a070457c8b31014e062c219804300b64baa219c433129932ee88a91e3196f09bc83b4aaf81ca0b6c335840d0eaa2534004891d03821c9416780f701ea14540c58b3115f223dc63a92410a764ea4557831f2b72102447c8c8902b23fba557d3a9081a22fc3aa80cd196e23f45578762996f1d549d4887711fa430414991ee98eb07dc0fc801b2aa52cc65788b8f04de2cc2335c00901ca1b7c48e82db0e4a182433582cd08d52cc69038291218d2c264098dad27a91b967e493d5102d19ae48e880b00120b3c07b887918ea2be447381f90cd636b2304c9e516110b6e48e827f053e0a7414d82c105860b1400486df15f2195c5988207223a447c85491150d2a015440186e512f218240f483090622440465b82db0ea932de342881700460ba2598c8792ba6113257ccb3122b50fa61f482a315f207f2652d11b04c6462a5c6cb8d18eb081c1068fa695333bec54c88231ded31468548263216130ae31882132aa22a9a60dcfcd06aa3e525ebc36d0d3d2e9e481806d1df62f725c9cd9d1b4a20a46be4b919f9a3fdc1458f94881b1034a8e8e45105239325c6d11b1fe608148ac44258fba1094890821324052a4e28e8a92937f47ac7f7820d22a91ade4df86b722ba0a048c749bfa30a4794142915292cb1f442f496551032154cb37495ba2b2438410891488d6f0a3c14491408a331a5435b895b0c6e446a26ec4dd137e146243bc8f9083a39ca342d41528ba205a219c36b046903b642d896481cb1c845bf80e505960b341628009123a3cc40e086a701da3db490391f720fe1a1486388770d061a245d68755094647b421784330baa00540b84877929a389c40582912a86456a342d11d20fe0024798891d11c203c480886c322b63fd430786a502fe062c102898f0bde51546c7813d894647b2076c91d038203941658009058a0b343908b7f171a03b45988685027a1d545d6880b10f2389c1ad8d9303be20ac73846858e420b2c00480ed058a247435381c11e622dfc80886c30c1e1a940bf818b131e17bca2a80c10eaa2eb41ad40e58e4224740e080e504fe0a7c14e829b05820024342920723ee41fc86391e322b602742638055100621dc301468596fe1a1407640e581ca24725c7d11f052242a2598d04d04de4382578d081052240aa48ec27d1df9039607282cf0d1611aa269d1f701db4464137907a81cb07043908b7f059203948fb907f08d61a0c3448bad0eaa128c8f6853b085d03960e08721171a03b448e81c10e422dfc072801309a62cc248ecb7f0d0b04f43aa84d3975a11aa1adc91d1e1504f606084a52926420481c8f852056413434a8af081db1c845c681c116fe44648ab80ed123e039402d8ff1040a0d6c43c40ed96fe389c6af8bad040a1d547f89493018103960e08b7f1576029c07280ed0d121a1433f849309a62532076c17903822dfc0768bad1c0604f446240ed929a1d5434180c101da17542174b8daa86544c009801b26262cc64a687550d061a2421980c1818212942509078961b17bc7724af1840a272a52eca5d22ba450414590ac957f47e48c4828b050a430c470915694bb2afc52e828521912afe8c7829121612ac68c482632231247e8fc8291218521f643e891f105a209c60540ff813a03fa54ccefb1de9027e32c809e952b3b7c770882b1dc5295600d801501292926253904c946b092c9c34a2d99d25572512c98f0869095612e8254943f36e43dd49efac861fce32787f2931705e45614961974e2e944108ba092b31ddc56882f9113525160c582fd019d24d663f8c9f105e328a494cb4f105e2d2a481cb51169e20845a549018a764fa247ed1df23c6129c83b48f98ec610746a648ed8ef60d8444d48e98bd6571a46cd3871fbd22fe4948b2d1656208c45f48c9a49e2f4a45fc92915c522ee00d8256849b) (q (ReplayFast.packedGroup 6 0x2532140c04b0c820a041c4453f8082247403282c3058a0a8414e853f0e4a141c40886670cd71e541b483b88ccf0a1cae988788a7f176439088e288ff4984347447b95321d8a072c1bd01c90ee64ad847b237e080c88d43b1883e2b0a141ca2115850a0629d95cc849b47bc8aa829121810906218842f002618340fd41e7923e455a0ddc8bf2402431414991e081ff306c7fb40cfa31609a483e40c189620902032c24d0082019489a870d0e26033c2d08219057606ec06091f5022647dc83d90c301fe47a2060c47d0182079c3ce8241a3d611747f741e788fa0902067c24d0082019489a870d0e26033c1008229044e0b241668009050247d408991f722ae46f4029862b0cae1e4c33b895f1096079c235830d272e0bcc831428185860b341648227045206f489a870d0e260a043518257004e11ac930868f1d96235c37980c10ea90a06004846b24c21a3c46b866b04830304258879c819f09340208065226a1c3438980cf04ba09d416582c10482011414091f523ee46248ab8283152247ea141c6570d2e18ac3c687dd247e25ac4b7929512c61d2c33a90c308a249da140c1bd05020a0c060864f27d22404238894d25161d4c80342838eaa256423540c1818247b4060847e8503011404b809300b64f9c2358591143e1ddc489840d05020a0a120c1bb08fa090414386f9076247d408991f7231241ec8f4862f08b60304050853e8763199c8f591ed20f245547f7862b152506ee0de84150c9e013446b93e90ba616040dd4241876226fa067c24d0082019489a870d0e26335c12080cf0d462c1412b86290c9a006c04d86ef03160bdc09187b5296a21e422887bf077247dc617907a8f7f47ac8aa820b23750ee63df83b9209a082c83247bfa3fe30bc83e46ef8f7e47a48f5907922aa3fbc4df8a92819f090466b8009226a1c34389866b0dde1efc73a864d019e062a3dfc47d07620a1c37c866723ea044c8ab907b0c5e00bc5ff4667896253c21d8c47d0762199c3cecea51dbe20bc77146ef8012335c33582cf10f2389c3ce80f10316583417b86ef04161e4c204915725963ae23cec47d07622a54333c4b10cce47d2258c45708b23fca120ccd7001244d4386827f05421bec3358755050e12c412046ef9aba4522333c113041a455a126c04100ca44d448e82a10d46199c33486ef0f3a0934164952903f6071c8a5479d8cd21a8c150870d0e26253414387010592087c9308b328ddf19a42d086a305421c3438982010a2a54a40fd86ef063a006c7dd93e3164a537c380466780ca010448e86a3054244d43868713112e1e7410082c9059a08bc00486f704ae1b7c57c8cc30036005447e865700aa24d4146846b19761e2493086771666257c425924b0612199c91d87770f7d199e38083f70cce4f9c3dfc89b01211e760208065123a1a8c15081c1226a1c343898aa310f20a1c37987bf12ba0b2c3ce8257253a4ef41c380150baa2354524495d8f12010448e82a1059e09744ae91f52232455c528907a92bb25740204aa3923a0a8489a870d0e2638e45518755155e0b2c004880b161a2be2557cbeb1a5a2f22551caa32596251410384a522392a8e8ff84a520f9298686282072151251681c820720f9225e89a870d112e0b3411a836b08d5225e3868795123a1a8c150913510f20a1c3bb86f9128a40441658896928b1c4c3c4870d0542251412e92ee94932b449c98904928b1e54530894523ea4464524915694c340ac85690c514a242a24a2c795128a23f4530903921c23e9c549c02f1b192986524915b07964132524ca510cae30ac7c2495d8bde2e024a2d1ff22360f2c83e49359c4e1e2474c48fd8c5618c488e48f9994a47fa437c5ef174121561b08514850f2e4c6a2882f1046367a140c287215a0a048584287851a0a1c8a042639f4e3fd41318fcc850742fc8a98283230911ee23d895a8f632ac48fb470b85260a1c8c74661a3160a248f045158a2a446c7d382152205145628a820f04223fca2c9cd571ac220a46ad451995462a5c4148a888a2b46fc1098fe089bb48048c5828b2189019689a806488f7082c103910288672bc48264399a1024154145902a827b07e40fb860d0026076a032c065008204f41158227059a11ac54887b4827b0e640328041027a09d414a894d0eaa103448084330e42030426e91ec886725144a643b1937e10cc524915a86b708ec24d433182624fa209ec0650082335c198894d0eaa251439080c123ee04f483f4331808201941cc833119ae17a43e886091612154c2b2856106b61c84321822d08f619821adc04107320194198860910f23d3c701852b19ae0b3c39280f701ea0ec40c5835b024624d40d781b31a190cc666b80090cd60cc44a68755081a1374390894489bb1c940608abf08ff128c83f4331859e17a43e8847f2ab6259439285030a2a062c02482f7024604c40ed87b10c1a164c19881f888ff11fc321844e88ff0b3c39280f514ba062c71382f70f610e66032804105820b0c162800919ae03b44a687550a321c9422683990a560a7c14e88fd076212c48f691ef0d66200c60543b1937e1c2c219915922b6413407f90ac873300243aa844d19ae09fc33584b10e16090415282a3295e0e645618ba728f606a21ccc755129a49047e18591001a215426e847f083a16cc2da88f91df60e641d842418866) (ReplayFast.packedGroup 6 0xb0c304846a86b7019404f8277036e0704167871512561f2c1ad443380aa2a2a126c2f905ee50da0f3c4bf1326209c4148f0a836f027c03281b704f2192434e81e7058a0b3458241e780ca1c6c5bf809f036e1924052869d0382079c11380e524ae1b4c76541e780ca1c6c5bf809f036e09e432480a50d3a076c00a80492cce03943a686d70bb24cb20dbc06503ce1b3c04f824d058a06da126c065013e079c367824d058606da126c06503ce1b2c36780a5050e1f2c16741e7895a019404f869d0e3609dca6e86d70c8e14fc1618755081a10cc12681e68a7f019404f869d095a09dc36b864729ba1c6c052894d134621ac1628755050e103471c853f049b128c126486b80ca027c13b80a510d643ec44c87cb050d21ae0528b8c901f176cac547f396ee2e1c4148b80895b0194256809e8f97027c03294dd0fe621aa256c6cd0f95039625680e5104e20c460247cb8d3a12c694d95b32cd9039660488291801029638a8064813f203c052806504f618f407287cb11021c5438d82cd058a335c143840d08fa26fc04f84b108f52206052880f1176220403280a5101e09ec324889691770194052827b101e1924115889783b61d64024943681cb19240de87770e2a1c6c5bf87a51b7203923e5c0a500ca18f440787cb0456089c3da82fd112e1c6c161840d013e35dc6c3938f1251225e40780a50f9608ac440c22728551f2e05280650c7a09ec4078649038a1c540ed8cd70e36006423e874d08f60a1c4df84b11f5a116c8fa474d8c9206f435e8f590eb2495c17587b30aa219bc99f87cb0e9921be81890790a4e420a407c065014a203c13d8649059a113a407c065101e0b0c28c888114b9203e03280a504f6192422746b79d5613847604365973a2e844178ba4814b0d9416680a48c6b18d433740a586ca0194161871b101e220435b95d327b2029410b46b7901e0d94164800900ca1c6c8db82c310de1adc05285ef1b0e3014411929b180521be032836505860b24004871b10de46da440c71b0a321adc052929b08d5203e1b282c90012019438d91b7058629744374519945a389c28c892a900f29a494747d7a23641f4130918a8d1f52b488a45938b261f5c52d4593984e4b3c3474519952e2a244188a9a86cb0194403880f0a32164c143836504764f622c9c59327e624ac3ebca5f1062298a2c9c5930d6e56cc94d817907e9146603287150fae1462407c0650e361c54403880f013e38e46ab480f8a32201c03287150e36203c1658d86901f002416780f1236e1e5450a48078a320194162880700ca1c543ebc79507722d940c5451994ba203c03285190b26357c52c892a8a33019438d87150fae38e428c84c710d72984856451980ca1c5438d8e390a3217bc54b8e3f125613646928e268a331c5438d8e390f2a146420685db031606442f7804302f640fc71f480f858200244078811a16242a4130902a901f0b1403287f3100f2ddc4e68b81105e20a45c2892b170d1fce16280650e361c5471c87d7098e0ee43ca85ef17e2062c80a89808faf45749008207223d1efe0a886968377145418f81ba8cd319a4a0994248f3b183430788bb03f51e16022805f0ec21e140494781843239d430695168efb084c6158789184e1a3c43c8783173103fe07f8ff08ec72534b23847a81ff3e547e68ff301fe3fdc6f38f5e8cc3145418f8661042643c4144911481770a4434a80ba8d53204c35492ce8e974624a59907a8e671334a408b148ddf218c50946d18812361a34bc0331eba133202ec05d13591a3e43c928f184d19fe3f290b68cd7014ca3846679cea08b432687b48a7f251482645138b52491a25fcebd1d6e209475c44ad97a22f544128bce891f08147fd435b859e0a743334315854e0a8cae94295862a1eec2c68096836b190c3da40ed9f9a3fd41348f84813f455c8c4828523f1016604f80592291027e04f8205177e440a04fcfa704063f82032c48f036a086435c8065008203b404f87130a0e27bc4a6835b03f218343c087d710250a0618f8514836b123c020891d053601942ec82810a261c4c2838811052a0b2410f80090d4e3cc425f80250a6a1ed44a687d116121b940da85530aca1584055880e804b17640c980250b6205c214ac0650bb237cc2478041123a0a6c14085130a1e147428388110e260b3c14a8287081a590c256853f008e585229fc51503760c7c157954511ce07dc0fc953d02f20e34009860d144914760318aba8a270a6c6f984bd0e4a1a9c368866911020b240e381f8891f144c247827500ca176402080ed013e1a9c28384bf0c66152428e8131004a06d2247c0410a2603b435c80650bb237cc04f87130a1e14fc7138507091e4fc43f993c88a7f21ac52e448f93de253204fc09f0d7206f42ec959f097a12ec39285b50c9e064c17e82f705e21ed4482894c813f06f42ec959f0e42190c11584bd100e16cc2da848f0cfe1a240c98e5305fa027c178877d0e6503b635c80650bb2010416082c319ae12fc25d85b50e261c840c980ed05fa0bdc3da894c8a2701942ec85130a0e238a289c04100ca247429f82810bb220441c487130a1e144c164800915f219ac20686091c4d19ae598929d0d85144e02082cf052a19ac14343898bb2238a140c1c10bb2567c390870d097a12ec2d985b5091e1a9c3fc819305920a043448e530a26)))) (q (q (ReplayFast.packedGroup 6 0xd0420546e5983e01e4651434782a2255c1a38e5e8da7162c6a141f3a33607ca1e7c3cf079a339a368ccf117a11b361ec87ea8cc31984a988e628d832f5423fc47f16b9198638786608d371bdca3e4661aa1233ca329c76b26f9164e3b585790a7f4dd40414519878645d226ecf1f169912d66209535181912c60a583f0895b06b45b6447f879e2eda227c5e10ee64eec343444da5ae1e62204c5c701dd0fa60d68b6a873315bc39f85c51c190e5e4ab8ab886cb576468043578b9e1c0c2aa85f4864b2dac0d68b4e83e717140f942958b9e4d9c2fa4281969a09ee0d68b68849b093426d42619f323e441038f8e849b13642a885a50be907f65ef806d169906ee9388b3482d3014458e41278e4603e207fc2430105027e43194f680cb2de480a8b7c80830104012c065013e009403188e1054a049c07882210b42545ca8a866d059e1c6c36680ff0152221c4a640a9854a03acb3f80a909a9049e04f8025054a2384032816903fa1c1c38d8b7f037637aca93860d0c2e049c2c9824d1299049e04f8025037637ac03282a52a4e1c6c38381fd02d22384130812727b2221c16585b3298603aa130c855050d06ee1648009059a027c10f80650e3605a401294dd03750936140896483fb05a4012806529ba027c15288e1037e1c1c38d86cd12561af43628b7f001207f46f595270cda2e7c3eb9167236e11742f7824d2c8e164c3308a2c849b12b43308e3083fb0b3404f821f00ca1c6c3668169004a537400481bba2e61b448db4169813e0194324827b0432113a052c0c10dc9009604f806503760294012805f03fa08842d0863d2a2e002ca8a951302d2183433682cf0e3609dc07f85931c4e253447184dd12ca084418f8f1881ff490404b853f011d00960dd81fd08d6027c032886b037602940fe802501fe279425a93f10f9e1c540b481bf059e0d9412e827b0d822e4447184dd0ca61df20f6c60d11cd03fe38a871b089a2584167825d04ee09ec07f84dd0426238a012c1fd037611ac4358169013e087c11181bf00ca18fc01293f127f216dc76b81ec847f3acc4a94025813e088c10f926103fa019438d8763014a103423f82c9001221ac0b48219004a1a745c884dd08ba46da012c1bb11920b2400480650e36027c10f82230c7e086405281bf0dae495c6de87bb1206153c11f81f11c1e0d0c8b98025096908fe04f81bf1d9507f60fe81bb013e06fc032892b01c907f678280650d9a02940dd82ce814b027c15381bf04c208840b4805f07d208fc4a680a5037607f4404423f813e06fc03281bb049a0194130863d013e08841538169053602940dd81bf0e360b0436286cb0d7a1d5c004823f145222fc50788bb012e163423c866d2685098604f82a705360a8c05281bb037e019438d82c30582002412683150fe60a5466b847d04c2232423d80c1244a1b4c08942958fae46dc5cf868f22ce084c22e880321522f8c263901517ed0986362844e849b0394126846a81170c94045424d8df605a440341fd80be49042c88bd703f9090631f9257113508fe0df863f06ae495c14a41f990ee11ea0ddc2cd013e06fc032886b02d20b2c38a871b058a002412681bb100e049c28c887904c21e7423a412792ca1f442f493f10eee169c2d9869b03f20c7c194863f113608fc36b81272b420bfa0fcc00d03f254540fb966f0c1a591c0098583024e1b5a0ddc2cd10d60b2c162824d0012019438a809f04822534206828704c231d444c9241037623b452a42618fae0e64471878104c2084c8588b910e16545418f868e84830b3443582cb058a093400480650e361c5404f86cb08120e5c3eb91b70482146461381e70732238c2518213112e2e4450b8a28872f12d463a88990f9a0c7c18e80ab072d0906435816900ca1af404f81bf0d8a495c3ab84090d960b3416582c5049a002438d8715236e283c45f8241064a16ac3d6957884830034a8a8c8b2c8e09040608a9f09620e642518896896338c42718e2e8813019435e82cd10d60b2c16280090e2a027c2048519184e12c43c0440980ca1af436582cd10d60b2c162824d00121c6c38a8169013e06fc70883570f6a1eec7668a6b0fe21fbc2a6854f12f646dc8b985ef081223f635b8eb6849b019438d8169013e06fc09e8cd7049a201c24d88df11f90936032809f027a14ac0048715049a2534206828706c21e02126c065013e093429580090e2a3d6428c8781184d23f6324813d0dae1a6c24d48e78c2e1b5a45dd2411175238e471911e8f03137478c821504222e443c0916711c742a414590f0917f3d2479b8f549177017c2c88ccc84f31a7413c86491609225e8f790c10516461a35bc6b709ce138c75348819d622094756435786ae1ed2435c70700c91f2e3ac89208f43461c867852723211d360e0925326de28d41f846e5a3ea3fc4369c45b23d114fe2c68531808e11e225fc06108f1027e0328707013d12b66b88d8b105236120c4c2fd25e5009612b80150d4e07042ec80252812254c0c485350a624c121adc1791e4506de20b84191db9027e0db8065013e11d4324835a88eb53740b4869d03824b3ca4f8dad0f410d6e1ad8065013e070434e81b704ee53740b487150e3624ac16282cd113258443048b090dca006c1c388790aa6158496783b90f2a1914a3c847506090d6e1ad809f00ca09dc0db81c11256) (q (ReplayFast.packedGroup 6 0x9f40ff83f716422c2c09d880d0a3610742b689b522c2484444781df08a6021c7fe4501823e45344f644c58f821f1459587e91591046608c8008823f047ca7389c6823f047c2e79337023e173c03a85e7098a05e4185929d0a3d13162bd89e0877f115c800411fa9ce047c4f043b5910a27e2169c407004909f655b8773165907ce13e859f0011059e0b38ce51c360f0c70b416782ce0efca9241679a120f0467d407d876a0ecc6774009a9ce131400494e703e6059c03e81b3036228345058c41181a153c9c2938d057e30cc5188c3105a643342804167a9ce059c41a81f28013539c0f98167001220d69598c44801307cc00488350a0201f40d981b1141a282c59c8c0d11860de40bc854f287e30cc61c839f1076334c3048c3b09c647f407a842b1e6a2362340c41b021d16763ad818d060d0cae344964682cf266c0c5812d02ce0cac21394e702fe01f40f9856b001206cc5068a0b18622ce41de8773116630dc6aa943f13de22c40648c3909be138c0db8c3a8657539c195807d2a9607ca25ad3010806369a0b3d4e7065601f40f9954b186e01f40b383b7096a07cc1cf93010b39131603e81f303662ce20b3c07d03e633545c5832b19a21ffc0b344b5865601f43ff81f3036612d46688a6714ca30cc5c588bb27ea231a25ac7c529ce07cc03e81b3065615ac2de87ff141a282c6068b3902f20de450a943f1862237461c88af0ac64e1c27184df29a230ea195c07d036207ca0cec7c50ee612d20bac32b027605d40ce84c5111d12d609d817518ae234a0f9c07d0d0207cc25a890f172a145cb099698921f1a8434044b58d0207cc2e788b7096913cea3b80dd280912d62e7925f19b907ce0f984b506a213cc4878dcf035a05fc340899b03e6173c541800919c2109c0c793151b8d243e27984b50d02266c0f985cf150606b47b38ce1134e05e44979663031d13ce25a83510d022a0c4cd859907f6369a25ac4b52cc21a0225ac6811506266c39f878903e6002425a890f1332162c6ef8973126e373c27993611ed125ce2e7897325ce33424b9c973150526660f98681150631146198973876e0e7c4df44b593321a020f9c681107e1a042e788b7096a01f43408a830012273c50f8cdd13360d440f98ccf0ed6517c2bc810b2d0233420f9ca83133600240e38cd1073e1f0c0f991c706ba25cc339890e943f4b0434049cf939e12d603e8681143e506c2e78a83266e12d250fd41b0b9e2a0c2a78f7b186630c4a51933705a6310451890cc8d03539c61f807d2a8e1a0466d4a1586f222cc0a58caf25b51a06a9f817900fa29dc53d8009135a0afc1bc8a15287e0b4c28080cd0aaa15940a59387034210246e0818b08563cd41a1810b053a517c5c48e05143e38241f88687114209444d789730d023cf439a8920943f0a741f28608942b22cc4588dd89427210436595b68d030dac34049ef8b82586a4f2c6f9109126fe5419301133526b64598194933759741694999aa6a2a0a169c07d05a637fc54185cf13323364a9a925f1c01266616992cd1bfd0b4e16992b318790b4e04182d319b24f9c05e8a7314e20024b0f964b01aa378c0778935133637e2169d4e705a5178e2e785e288d311a42388566932b45c4102901691fb3d044cc92df1f591c5e38b88fc930340e488e84a5223125be106903292d7099c852496392c6409413890aa92c709b4135902c92c31a9c1c789d892bb21a42ca45378ba214da4adcea12c0525660bd872e92af36dc6d34105860e04141804945a2724764107901a8b7f16fca2249358b7e16f4077415b8b8215dc0ad4653804a48121e2c3c50ca524ce3f0901e8ad315bc2b4492980f2313240fc769103e50f2490c5710a59247e3b487c1103e1cfcb038c729143035c1e988a127d524765ac80791755110e2218c42922b007454349038ac23f4a38bc717178d070e0e1931e8607042c18149019f1a41d410a9096900f07345e548059042398a2a7c3e50a9d1a6e83a879121411a465e691c68c0b1b84402454f8a8a1a6cb1b454d8a9e153228cc6050d2111fe28c847e844b20dc403414d844a053247dc655150906de0db928c8f5b13843d646538696194a1a3c34d068d0e6640f83988cd300bc95b451d8c5653ea159c2b30cd10ac6158851c8ec308743b0455f8abe23ea312c62515ed0426244810891db08345fe47b9841a2a723bac20512291a063ba86810f710376071807501b9009640e802491cf139c5e348978dfa331a18bc8370f8e246418b4167827e048c45d835f195e059c9b695fb112d238e0d68d26917f0ebca3248bb827e237244bc143112d0f3e1db83ce89633f7c258940491372d3c0d98bd2912f22c48a68d4090ef15aca8742e390760d843c182e3260e57ea304c83b294a18222c1c75d0b061eca0adc15b24ba17c2435c1b3183d215639f808290132cf41a285928fe715e40414691a94a1a442b28b0881330fb49e880988a9b15340b893d524cd1fc641680788fd745dc10290208f5b10742e187ac8953121c21d84e11266244425440b9806202e23e8c1ad16c11f3e7e38b408f5b10ec4ca4363890e13841b143398ef6050c1b383388f331e6465f882d19811e66413882319790cd639f85c518e60cd4a4346618a121982204c5c508111e0609880828dcb1b9465e477d95d60fd23b1c1ad19411c3e1e190e68e17) (ReplayFast.packedGroup 6 0x97440549ad84ba51724cdc25d27a9266612e94cc8d4f09743534247848e0022244c4890011263612e9610845b0974116498784ba3d3a4c2c25d29491bde12e86f690af097442b497d84ba40424b9c25d19ad252e12e898691ef097447b427584ea002213bc27700110926124800883b709740ed42cf84ba0b3a129c25d04a50b2e165800885930b2400442c185820022367c6cf00111b5e12e86d684b3097412c425784ba095a0b8c25d02e1092e125800883a7074c0044945804a471a0a9c15321b124de1099194926b00948c9490f877a51d23fdc5cd0ff5241684d90930f1a4272474c2df060123967fd8fdb04ca3e3246cd66716a907f60fe8b828e5f47043c891fe86b30ccc26082f106b113c642584f0820f041c1c7872e91ab0824a8348d3804a482a00cc0191429231e00c89ac91770064a4d42e380320b8a120c0190481089600c82248e9b00643a646a980321aa2456c0191aa91e9600c87a4911f006447448858032236243ac0191bb9217600c8e968de3006437841098032042242ac019120920d600c8b1085bb006416e480d8032495a3fec0191595118e00c84628fd300643fe479780324cfa008c01900211ac600c86b08edb00649c3473980323d8a35dc01917f11a4e00c88ac8cc700645d642bf80320afa080c0190201196600c961e874b00641d243df80320f7a21fc019087d189e00c925a8c4b0064b0541038032040a311c0192549065600c8194819b0064066461b8032494a097c019025d184e00c8a568bcf00644c2431b80320c6a2f0c0191319166e00c88d48af7006435d457380324b3a28fc0192509140600c925089fb0064313402b803200aa27bc3d12326417c13590fe89eb09c488690e904123ec2276c26d09da3fa41018fc489db083c102914e831b06346e244eb89d609b47c5820f20dd13ae7c09033041240da269c4d32266097c8d044d384da099c87c44c5841640ca24bc211040e412a229c4530422365a229d0e10416440a170c4d305c209b4138903c887b03dc6e184bd0ba2530220cc945083208441098fea88334c6488941ff83e60a6c0ff441784da09c481b44159fce07ca203c94d07690f3e1e78c551a31045e8d490d10a4e4672051c2cb014643bc81b800904ca440a051d0370596002405184152219028e38d871929ba442488990a70bde20740518417221e131c26f80bd058a0b2c35384d92206101c4d58ec081470b2c00490ef01460a2c08b910e8147106488784c7014510661658009022f1c1c57040a38832444c2f790ef0146443c21e8715221648f44be8875124a045c27584ed1f4a126422884571b2a441a21ec2cb15c2002220cc2cb00121c64570441785960024383910d206e1056138910287a30f4412f922e87a3448c1329046876b0744891904704e244f20e8c3b503a2482a1dac26d04d64272170d12d04d64232163c7770ef60fc213ed421001108de11b839d232504860d98a10823f1f4c06840fb8e3607ca043c7cd01a101de00c81c1285901d63e693d4805309ac87c402780324bf40c5812124a100868d6885717ce076a00cd65d00ea006427f96ad003201d427f871116fd006608f808700ea1064acb807704fa00645768ae515b62b5c39f838315aa073453f88490db2105200cc019058e01dc03a8417019618944424019810e047cacb801901f628041e88b16803303ec13e8075003254d4521914313d1006603b80fb0aea0ed4043811f2b2e01d420c843d16fe3c2453f84df0be2251c446845300322154043811f2b2e01dc1da857516fe137c2f8894b1286252432f8f691ef200841c18ac721d62aca010cac121d62ab200cc077010e047cacb80190052009c010866305c20e0c581445387824e0a21ec0fb023e021c03a86d913ca1be4a9a84150e7e291c8a68082882b09f403b8087023e565c31186130eca01d420a9223087a489c24b84fb2ac910f620a8087023e565c31186130eca488c25190a087a301d400c8029004e008406a807f149d03ee03b808713fa021c03a8b1701aa03ea1dac11f0b7a17045914077810e047cacb89f92b5e453403b427d80ea105420c84f511c9047e08f8cb300e9047e08f89e1023e4bb41da411fab5e1fa42ed92ed023e01d400c83d109fa10f47e38077098a24d4976827d023e021c5268a3d1472294c5218a41256a1f141db8738887b1c4478443d1ab5e4bb408f80751966114c03b427d87a2047c03a80192b1209f4ad78077098a28f45238a430366282427e843d14811316043807f10b909f6ac483d104f9114e229807f0b35114e043956f149901de0438b2900ee292a1e8ca8100e9047e40e80750bb6510c08f9589023e01d427b827d876a278208fc659010f01d4562827d010e047c8a6956d15c509f60438ae304fa021c20b8075023e032c1638797229a140c2f384152b5e114cab98fc307ee2aac56b956709ce48441e88a3c88a7021c50c427d810e047c58c8ad4810f047c8a68b19010e2bf40d88a40810f047c3cb914d010e2cb40d88a52810f140420b8075023e032c16383c1010e09f48a695af0ed909f6280841700ea047c06582c70782021c41485731e121b648a685e70d26139c0d8945314121dccab98a36810f178420b8075023e032c1638f090db21e5c8a685030bce105401480270c3600845138a4b2ae63f0cad784c5156e))) (q (ReplayFast.packedGroup 6 0x8fe41180790b9e4b244d592cd27ca03fc2f6876903760d440d68b6116be31ec78841eb97e62da40618ba281974b341404079acc24b341bf8845108e207407f83970a2e498c121807907860edc75a8c131a0e31b4680876906a2172203cc39706fe07ac422881d0bda032c03c8303047e304a181c5ed103a07ac03c85170486498c42295cb135e3cf41818d211a6a0d96af192a88607572c4d7865f0f8a20740f590130595032e1cb85172682154407f824324c657440f58845108e1ffc1818d051a7a347c6998e0b073e477ca0783f5019634ba181c0ff06fe2114423881d0bda0c0c3ff884703d60dfc1cb851724c6090c07f95d106ca173c1cf81ad19623254a07841d19561df48ef4365835a31da11fc3510bda01e4683823f1b4e0d921cbc37f08fe21142f6881d03d6211c140807916d60e5cb2e835108064c0460c439783d62114423881d0bda0a0403c965d16d6369c041437f8e46584a1abc5a7184109ee1d7837e847f1da4226938283d7539c96680ff2cba03bc42288470ffe07ac6948d2b182e0d442cc8da707460f041de8f65047e122467a41eb81fe59740778845108e20742f6827b06ae07ac18183c3035a4c041cf8c7086af0f0c18181ad1b4e0d1462f41eb878617b416f81eb060706b437241eb83d6369c980810b067e30a41d189e884f703fc4238762847f17b437a81ad19d507ae1d6839907f2207a07fd2750a1626a4a97827b0bc62f4c5e88bd501fe4edc1ab824302160ebc1d6808281ff178c28580ff04f6178ca9789a917a249d45e9839702a208fc18181eb05910c0e5ea86c112ad07ae1cb8151047e178c13d952f17aa26a45e8927510fa2f4c3e08b5d0e7e1c9c5d4835d0a4a05fc16f81eb0ad22e7439e83d70faa0c0c1d6427b8bc64b344d4848304f60e5a241c483072e49d44f0850b259a14340d68b6b0b3203fa286c3a307d1120ea9789a924ea21f44f083970a1630246058351074614349db82430216020c39f9657287a120ca2689a5084e24ca286d52f095a0e5e2e5850d1e560e5c4d49275169e2d349668ca88b973cac2f189a924ea54bc1cb850b16a22d3c5a683a309ba4edc121810b0732020a1cbcf2b0bc62d021a3c39715b20d1c55c459f840e3efa1a3c347190d15fe38c81f2847f142c6ef85870afe08fc319859f0d9e12ea2cfc50b0b9612e411fd2cd047e172c94e423fa4ea26a42f189e50582377c2c38929047e025c2e5850b097a1c6438a885d10fa35a225ec4bd1296167a11fcddf13ca161c2bf85530b96142c37d883f102616cc2db823e93cb178c16789e18856279225cc973097612e450585b51d651f661c887d89267020c16b9601178924a64948bd3073a2f0a494c3a307422eda3ccc09723763f848e280d321a50f6e1ed8a6e8beb3d4c7a687e31e8d15a635385cb0a1612f444c8ddf0b0e15fc85c44d7951e135c499902289af1f7c3f19020856b09b4822429588de245481f41a5885613fc0d282952cc20ad214aca5109a9069607084ff034a1a9c26b84d90aa2173c38885f2834b06942a884ff2681069627f84d70b4a17d427f84db0f3220742c5857f09ae16949cf86d924b2069414a8a81059615a2445c10d181115a62f68281037606b41a885688f3313fc52984d68deb303c6298799125115a60418b6d0ad22daa0d2c0e109fe2a044228de9149e154437a888b13c2069214ac4ff052a4edc06f8a5686ff369c1bf83ac8dfb2f4448f8bd481c313fc37e80e1049929767d7845314ba13b4106821521bd29762768faf1f4a082c7cf485d96ee2cdc0d68b528c4b0db442e40e181c2173c3124a57823a04b403b462583820de452b862494b3459489382052005295e08e807694a71694a214a518aa24d02527c4db09b21544a114a4d9aae308c0d981ad1ab60a54662433d8aa60cf2317c2df06be0bfa1cac457007618bc1ca419f8946067a1cac4a30729292e0418bc7083a2f22524c5731b59291e22d84571fc9201673088051cb9290e68988211a31290641d87e889cb06cc5208c8d09ca326a520c4e709c6323a1e6cbb717aa0f345ce43cf879e059a51ec0432afa52d251ccfa121fe43e487a845b08f528de06e888491cf239c5e74a35853e0a74a024a31989e3ada516ccf703663042514c7192225289e04480f88f5b20ec57f42d78b8a0b5a3a4cdc90f5a246c3ee8748944b20ac03f419d8ee604ec4d7819d1361004637d8010943f1594163870285b317043b482d907fe4e2224fc62b093d28663518256828f3c6c0a383f0942b009486591fd240a47cc2ae9084941b25cc25d4a0b8c92076c3674a098e2a1c643da4a01804a3dca4adc62f08ae195465a490f8c5e116c47648d98ee636ba2a5c9b1119e243a0cec54b0872067212ec25d11b1105612e841480eb097403a402184ba00822a7c25d0a9d187612e861c831b09740c6400992b6002246dc8db0011258612e896093fb519c00441ed84ba07b2304c25d0c11153612e854c8a33097428c42b384ba0aca3cec25d0f39199e12e866693f309747be468584ba1a1209ec25d027927b612e8c748e9b1d3400449e99c9e0022084c10900110f9e1f380088a1b1434004489984ba22624f2cc9d0011278612e8b32939f097458f497b84ba25ea0c1c25d0305271e12e94fe8d870974361477184ba1dc24dfc25d1ce91b7612e86dc9017) (q (ReplayFast.packedGroup 6 0x6c4a738b352baa2cec0bc850b287e2d1209dc3451b4d04262c883670ef616740a1964f1e3a0b7c3178339043a01144fc805f021104e61d7811989e62e72062c7ff103a02fc07280c51052208c6018025201a2f0406dc39d023103164ee87ff017e2324072881d0d261d64782875f0eae1fd436586bd179220349c588e7012e3a2c52596770e36401205fc81d294602fc40e9419010601e40628bd301fe2f2405f84ff0a222f2c5e38a4b0e9220043708b9d0272036c9668b5c81b7020c5e9836301b62eda09cc56d0a36171c96a83d7124e0e1206dc13b026a2ea443d8b40818b01e407f8bc913b6277405f87890bda207405e87db10864c3c1ae87571066137c27f8bc70e6a020c52589b913762f2c2b6897f264e146c4388927125a4c444868ed91b921184028809d10021b84017884f018a04e496a40bf903a1ffc43e85cd00f21f3c3ff887d103a01e496680ff261e2f445ae8bc9178e1da42be8135142e020c06d810b028213fc5e580bf0e6a50da0a0c81d2d59036e28d930f178e03fc5e485cd2552249c96a9443179502f6a7380bd047e06bc4e240bd847e277c4fb833513ae1d1450289df047e05044ff882f01b627ac4e48411082649249f3962112ea0ebc05e89d511b2274219ac335138a1d1450289df1392293c1ee4745847e036c4f589c902f2104419a89c527ce02f43a2933d13ce20c62ec884c8e8b272411f8335138a0af44eb89df028227fc41785c101b627ac48d93110cbe251c4c494bd0e6a278c6a78ad101061cfc4fd43ddac4627ea19aca4713bd05064ef823f13ee25544e440db9392282c4fd80db140a277c11f81791062291c4e282bd270a275c4ea83450ed625544ff839f066a1d1206dca0b13f61da411f8825139205e44de840f13be291c4e2924927ce050406d857b149e275c1ee92f313aa27fc1a285c90e89293e0bc95cb135e197c4aa89ff1ece1d163a280829417282c4ef4a47836608fa505c9c9047e588c4fbc1b3138908fe11f89fb0d4227da11fc23f138a277c4fb92cd148d08fe50589ff0f12277c4fb941b047e2812505c9df13ee282c03c8a04948f06b44e44a0b937a189a4f7c123068d2796321839893c309944f246358c6a09943c249a993c243cc13589a8833f067c88b49e99216176c97981930b62271a4f2c26b2149278634782651351276631086d693531a3c82b825f207525ae7a28f430b7115062cc869b04d615044b5913f0f2644da4b5c7910f1e44e249ac4a312b5172e012920e87a30f442e590ff04d624d24b1cd9d074235ba08bc11701051456014851512c6084412f878492c7258c1328635042a3e024b1c785042a3e820c1c54f0305186ea3b88bb0c352586b2e84348c6b18d48324957a24e421c13591e2896f12dc5b549338f161b7c10882151f0214541388fb0923f117422c908a92233f147de82671f71243e8e0826920c9140622e8a47239901a6280941700d123e67e582651f0522ae2ed818b2aee59c20bec5cf02fa4bf2449c5d9287e05f694e817d04a5217613890428f37048c18344c5885a076a24bc1230f35114e86f826b2095082e229849704d609943c2820b21b9125e31a84970989214e8e0820b22b501a62a8855500d10dde1bb8c5104da214a3d8c7b110ba099c13690f690bb467c12f912c90b33e841338fb090a725ac1bb4827a3fe3fd410a91c090434234132919e8fb3062c3ebc6490092076a3eac7d520b609c48d047d584ce099484947c9a2fe46fc132906c8f17105c8b640298fae2fbc0144785a1de1df6829826b22f51de61e891828ec74104101904e8e4f4264903826b22751bd67b68f3904d63d32364d027204a097c815469f8d4e224c2b444d389a623e234dc69b212a41b43c790968d371a6c3c686c88d231a7c34846858b321a14138826523491b967f98ffb0f1a3fe2297c52f0f160f5a36ec61d2c7d1b3e2e689d91bd11b068379071205241a47c1885920d51a7e1da86df0f26105e20b906f04d64432348c3b50dbe52ac3c9916a8d0b1a14829826720dd1a16342826721261e4c84e4685a0b61e4c82f4635a0a6097c81b45cb87a2417a2ccc691179a46fc3c691c48ad31a9c4cd885304a513ae2758058805300a482d4543a82e13fc075452592c6330a286c5910d3d13d613390dc89d713ac27684f4878f16940e64175878e17743b9933128fe05d44da450b9052150a254c0a71131032e3fb80cb0fe912263048236880b101401241e9915607a2241c7790c69063617b818c88ff20844f7439187222582226c035121d100e2e2891e87d31cc43ec4087810e42ba084c35f02110f5e2ef84a883e307c43c243c38df61a121ccc1c30db90e5e20e8911124e403c4bf437f8c92190c392435d8b1236fc3fa930501971f243cb40798376209c03c89ab27ca1a8406541bb860601e44d592cd03760fa403c81bb0b9e4b244d592cd24d201e44d58f1100f206ec0d680790b9e4b2407f85252cee1a841bf81bb13564b343ff85ed16c22da420e835123a20d7448e83bd242a0b0c1fb41bb8b9e26ac96693e501fe17b492f81ba86ff0c0c03c89ab259a4f9407f85ed06fe2d3c0dd89c30b120c6a1bfc079035a0c0c9f285cf259226ac04b92cd01fe2dac5b08b5f16a601b43af8a17085e402c04143038b9e497c11fc07913564b349f2823f0501090e160871b0769) (ReplayFast.packedGroup 6 0x6a2016c5490f120b1416082c3004a440c16e8f4722460db438887190e3e1e8c3d7911f22360ddc02e808f207200b4023819e86ef446c88f84df1f4e0fb414d82a5001a0ddc26d9647098e1cda1c7c2c105861312069c11323d2435c06991fa869f28a43c542e9853e07ca173d0e3041a3ea216ec02522321c8c891425d84fe0a8414f829b238642dc8a4805513963a6434a91bf0e2a47020fad04d21021ad483f4169867e05a20f0c661295d06ae0d590791f0a420483d907f20fa128410a895a835706ac13491ff240e209c8f6893523ed06ae8c48fcd129e461a0b4c2c105861314010816882db255c0b6827104da40ea0b6ccb7222905a616282c329ce0d1c350812882570b14094c1f3146a2b0a083c7210e461ed2073c849080d008602482c505820b0c07381c105361a740b483470a92041c2a885630aae04a436b802103e904a616180e703820a6c34e8169068e012409441078586039c0e0829b0d3a05a41a38049020e04a632286470c9229f424b41078586039c0e0829b0d3a05a42a483470e0e1c5402482c505821b5c0fa866f0aa615942ac8021820e17f401041078256078409485d102da076c29c891505fe041c17484ae804307d430c80e70d3a0b0402486d70e0e1c6423a82c303820a6c0b48549068e1c6c42b802107d20e3c2578537035507d616180e703821a7402482c10dae152416e852103ea215c17387310bb2271a0fac0e703821a7416080490dae0b743a982c301ce070414d869d02d2012416086d7068e1c6c0d5c5d90972125a0b4c7070e2a1c64504863f022f4984406866f0b35039e38d87070e2a1c6402482c5058206ac073863f24c250640b481ed0dae21d40fa96470cce045a0fac71b0e321c549309419058a0b0416187d9236e0f44202825c82d31c6c07387190e2a498431f8a0903561c1c35f85d9048220342c1859b031642e4337811d025a07d208bc3d1080a2322073c2c3068e1c6c160812301ce1764996819309722562073c2c3068e104c38c93e502461c6c383871500920b14160861d069e25cc31e86491f864fb436b81db0dba4ed400980150042039c1b984c9142a2534472811704ca427c8488169205d0d3e23583d084bb1afc9da871683cf164431241ab8e2a1c6402482c10586185431086d701fe06f40df802907a2082c2028a5a80930b041618049037a07042458f5913de0892024cf592b6606ac4958049069e1c6c38c82c10586176c0f387d7044a0a744a5825d1eb6008c05584dd0d9e16e44b5894504d63cca112c63522e5079e2ed81930b5a0d6c0bc89e90a1245f20d5c34f009222ac1608ae1053a45440728a352b661422072d1b9239209b48824049869e0b0416180490d96175c2ce872309110126072834f044a4b3499d82c505820b0c02487190e2a1c6c36286bd035626fc81a856d04b20a7414f947c8357062423e89730ada0a7414f81a90aaa4d520c4c0051d16239c0f38fea80930b04162817905861e2c0c5897303120bc402482fd023a076c06e87f513ca183c388872307ae40fc14e8259035640d4a3d843f8e2e0012112c0e5069e10fc37d8225106e52c221fc2c5058656cc33083f3087e4c3c561443f812e3a2c7f1418983122b3a072c34f058a0b042fb85db082610fc97a866107e646e42e691c90e3203948e545cd84e2419a2ceca0d0f1515b63bc8635004913763f782e90601122638d83d70f161fe43fa864d03b61f3400a89ac869f3d641a78489099f0b0c1628b7689130b0c7ac8347099e0d242fb82c50911133e7ac834f058a2ea21a7c2c3058a133c1a0834f1761133e5b98345170512262098d14800b025c745800488c31da42de88252889109689c90ed041a3eda209d24905524f9a208c2c10e0e0a8426984110426081c488441187ba104410688591f4d104686e826707d90f0e37d81f3053a10941e143ed9b32084c1038fbc87bb43a4899820d1f610f5e1eb83dd04d209c48bd43dda0a6099c48743d7a30241bc13291c0870b116c4b388630cd50d9e11382310ca10d8e1b1922d0f2248aa1b1c7930f1e48a219ccbb9167d0cd604b80eb1d923a2c7ca430386ae4c8a16cc88b17d90a0e0d6812f96820ce45a78283169a0c0c5a882d9138613749c283ed167a04bc38183450ed6020c2b285792bee2cfa141c30316a20b64141830325822d42181cb41018a0ce45a7810f06690b6619c8b4f05b22d445a0810f06062d2a16ccb4105b20d8c9608b4a86c70ce45a78367167e0e7c59d83b305b20d8c417883b23ce0fac59e8b3b05b20d9c59f8339169e20bc1b1838510760e7c1648b3703be37448af4385907612221b3c10106c50b665a08b4d06c60b64080c3e50202062a16cc363167e05e416c85ed06722d3c1ae880886c70ce45a084dd25822b0a19cc33915ba2d4219ccb4125da2cd40d8833886bb4e145614339818a0cd60dd8b4a85b34b345a5410f8362539c59a8179021e2d349ba8083047f12d439f814187f60b62087c1b129ce2cd40bc85c10f8217b4087839f287e2cfc5a2842727be2cf404186870ad626bc4578f3d099e138c2c68689168e1a043f6410f8362539c59a8179287e539c0a08b3d0d0e26d479680c503622cd40bc9375010649ac2b587c1135e197c7118f3d0b822d14250810e828332bca7381b1166a052c7ef89c302822d1c1bc88ba8283))))) (q (q (q (ReplayFast.packedGroup 6 0x1a74112897313f21f5c23e879880c3003416082c304fe0f5c14d878b12e627e400fc061003e45248df95b91fc2229c8dd4061a29e475c7f4844d239d007e1388f83209641b4a7490688023476c1389074801b0b1416082c30e3e1c54386872107ae070414e829f0fd21e2c4b989f90d820034138887d238d003643e91da800b0b1416082c302d2152400f81e300c20744121801101ca098c08b80050e2a1a2404b814c800b0b04136825f038a001438382a709a6081c8a34005858209ac12f82c5058607a4152800d049e0e3c38d84db2c8e3a2c0028fd92a723e4a127c2c505820b0c04b82e700be163438d8531011d07a60e28029040e412208bc1c5058a0b0416181c105420a7c14d81170e2a1c6c34e880d03ce3a2c04b800504c23ecc2638bcb091a31243e586d683cf1634241411785360a7415082c104d609b40e282c5058656dc20295d30d121eac7458097203a135c81092dd14b103960e282c505820b0c19c825f0efa0a8414d81e901ca1c942768689012d03960e087150d3a045c50440118486007c16081e3038a05a41b6894504be1e140b4824306da007c0e282c103820a740f38011049e1a7407284130cc1090e00f81c502d20b0438c831b06210746267806183c6007c16282c303a2018441d8841170a2e1c5c0810f8366043a030c1c50582090c03080252465090e3c4827f053e0a6c121871500c2009486586530866457a121c2a1053a574c14d829f04860b0416195b705460ddc8fe920b241a432c35a915e84870714151824286ef09b401683a324320ef46b542a380c200920e8c01f05820a8c38d959105460ddc391871b03c6007c0e2854902d20b0414e81e904c607441fe816c83d31c6c0f443778e36007c0e2816905820c6e1b6878a8547007c16081e3038a05a4151836d00920c6c160836d038a251412f826d0f0a0b041b6894507460e7428681c10542079c43a824f0d3a3a7c751882923b50a8e0f1801f038a15240b482c106ee09b4203842507d20a8c392814d053a0a6c52c83fd0fd50536136825f038a2b845038fd7029a08148a342a38582097c38a843509120ff424582a3126e3f3a245c48b228a08147ea448b8426081c7dc4489a346084c7ed4435853a0a6c1fd843522c6081480044358426167a212c2c104da097c16282c3012e163434484250e0e10d40e0829b0d3a2034241c7b32c5e166a21ac26b04be07141e8802907fa081c82b82a32091109639282a10556469c1fe9196880f0b04135826d038a1c6438f82e7080b1b7c103904e871f09b41c7829b132a0fb610982071f890e3e136825f038a134c1098fd686ef078c00f81c50a9205a416083390622098a19cc94506371c643c54311858a1c640f1801f038a04a2173c29b2b21098e01281c5058a0b041618a0104c6025c3448653040e0f4414d915e84c707146b48ffb029a3b420f1c01f038a05a41608589108e0b9c0f183a306360c441b6934d038a0b1416082c30e361c8428880970f2a0a6c131821309a50c4618882c086374b0416282c300f22e1a173c2c505862ddc4238589003e07140b482c105ce0c46265878a85cf162400f84d106da211c0e282c505820b0c173959105420a6c18880970a224cca188c84707da1b7c390941885cf211c2c482c505820b0c12f826d26b23a2c04b8fd70bf60a6c3908fc5040e405a120c9f91f09078e18592c1058a01e4605401f8d42007a016cd7f0746369200fc2c505820b0c00f89cd005a1aec38f87150e4256dc14381e3224647f44b989f923e612ec842868d1ff5078e00f80ca805b007c0b4802d0197133c030c2c505820b0c1ce83a3170a1d64420923516e900b61c784cf004a1e2413f910305ba446c89187a70e221c64890911f223a18b432a869511f619dc4af884b127e1b9c26390a9054a0aa48709115077a078a00fc2c505860e3c0c58123025a01841888715005a007c0df808f084a0b4c4ee402d86221c6c383871500c2062c08e812d024605a41c7802d0a76152416282c1058609041738377086a0c6c203822507a20bec202900d0bb6284c06587f7106a10fc241839d07fa0a8c19c8fa8880f0c543d2431b8a7604b41bb843506360d3c3bb8405947209948db83d11f02247c23d434f869e1eea1bbc58d2c8e15841a7926085cf40d404b808f0b1a4b4c23c96190d7e283c1bb42418e0e1c5416282c30d3a11d440682e7012e1634120834f85f61eca173c29b05ce10947d983fd10062f52188c38f0316048c09541e98f160b02030c18b025a048c0b4838f005a14ec2a482c505820b0c40e87230e3e07a404b965b011e1634af0806108f251541a7806100be007c420871f0e321c8c38882c10f4e1e8c02e866f0a423d442fa8f4b1e7e1bc42638e9b073a3b0a0f4c2c10e321c7c36f88410e461c4408e812d005a09fc20284070caa12247d28fb110b21e9c17686950c56070414f829b05ce3ed47d1903f1f1e3e7c3f187290622131c02a8b1b03d1122616081230e321c7c36f802d041a0cac14d857e86570b0438c871f09121c8c2038711080a0f748518267098e437414e832a89130a7c15284d307ba083427a441184e23e02203c7b1053623f2202cfb322760a6c13390fc86570fa416282c3158652340d487370ac60caa1f4c2a70e1a1042173c29d05360b9c8924377901a01720cfc29d053e) (q (ReplayFast.packedGroup 6 0x844b980050c9a117c0068193006e0b142e780b9804a172c05c91f321b6149c04141938582008401b86b9034d061e1628928806f1c8c40e82c5006e20fc423803fac26012201bc1930e3e1c8c16182c1004225cc0de82c504fe00fc7bf80b9121600dc8da8fc3033d02e601081bd058a048c09683b0807f09fc16182c1058a00840c9871f0e4606f40068caf007e048c09681a9158500fe4b9890b006e55d40c38848806f35cc3a58973097600fc01b80b903c6020c29387a104d247b205cc9730976193417c83d713f211f40d5403f9ae625cc83f907920fa18ac2508457007e03bc210886f11fe193417c82f310fe09041eb80b920c1064e0c982c1034f0b1449483db034e00320d4c1790ff9069e1f1965e833f0d1c1b883d6832722ac01041699af60e8c6d04049a59a03fc2f6812f029206ec16c8b6c80532e1c036812e804301242e78029053a05a4573883f0aa600842f94169809206242e7925f02d10626b09872327c905a602482c5259a03fc2f6812f0292053603c84ac8293031436841078e461c64170406186e20d1c112402980920b042bf93e5058a0b0c2e792c9012e07cc38d8715005250640978061020e089428a83511705041e03c93e5058a04bc96682c3020e4224256406196ee2f443398bc68093018416082c3082605e402487110e461c642bf81c1053e1ef400681291efe0d1c3c5404982f2052414f81f3058205e40a4829f07a20a942098049058a1c5401484cf041604a484480c482530b0c0068a2106e1012616080490e3204a4030817902930a5c3de800c82530a7c1e8802501a60aa44d44049858a0b040f981c105420a7414f816d01a60ed439182e10092136426d81290b4a16d424a844b0af6064a024c4df071207cc150829d053e0a6c02482c52aae07cc150829d053e0a6c02482c10a4a05b4162819b16c6138c5b340d387fa0092024c4df058a0b04161841302f206a43de8565009200346ea814d052e20ec1b88347048503160628bd4819744c4135909080431c6c1e182c0801b0034966802081830dc41a3801e80bb011404b808f0a22161c25f400d8042012400282c5058603040e2800d01a61c6438f88490afe0a6c0cf81490eb619440d3871f0e320b0436f80cb00ba0f74208820d0655034e06981e10041034e0608049000a1854307860d0aaa15940698169129a1a0c2cd87b282d30ed416040d38aca158c2aa800d038a03040248005058a0b0416187150e36191c3639479297e025c4a68371068e10647f581891d223622006c0c101a6009416083b5004a0b0438a8707240a0034906412b8bb212f2069c0c10e32071409540c185860b041628005009200840b486430c9a25cc30a81c503c215542b18565028a1ecc0c687110e4614f423c81d909e6037481f83e127de10fc494809712e6034c27280c117b9078638182a91fbd0716209802082d31924209894d10920dc41a38a351aa503861b6879a80430084030c2c505b50176002868305820e3c0654021838a05a4160805d03e60084112405d838a05a402e80ff00c201240028629058a0b0416182a1053e0a6c07081e10e321c5431f8645004215040f48bd10746301a0f4c29b237a0ee412e41e18f160b840b6852503c207a4127904d2072080c0fa424f84de129482e911e83d31c9c8ad911d098e080c51941e187f2078413895390e4d07861fc81e104da1c9c3b184c7146507868199043061e55820e2c16900ba03fc024800505820b0c4b986490c9a190c0f08711108e07a414f829b01c20714121824f20e6245c835902920de41c43f184c71dfd093e13891cf23ae42ec2ae91d2848746f483291c3238219fc8a441c5858601740f08847038907a60e283d683c748248f89083114a46420f0c05d2d5905a602e82c302d2211cb09837082d301741618107ac2617ec2c4837080bb0b0c391805d0ea2017439187210e36018400282c1020e078417b86150c1e173c0ec851f265a006c12c816883c3144407f86510b9e528c9d4816d265a1982083c0050c2a183c306859a80bb144439187210e36001430a860f0c1a0b1416082c300ba19340f0829b0b361a442428a5d27ca025a02ec5110e461c8438d80050c22183416282c10586041c3c381e30bca09fc1eb829b0f1625cc507801f008a024c04b858b00b9078e9f2834683c31854307860d0c9a2b849f2859b068d0716b09834680c30a7403083f306b6062c0c882f106ad018614e81c500c207ca0e8c59b0f690186024800505821c6438d863f0c920084b56894d00c225120e2c2c3038a0dc40e8858909a20a740f9829d058607141b881d1108e1624175830307e507460e282c5158507161f9829d038a0bac1ab95ee838b0db414e8049058207cc2bf871b130625341e84049800a1854308860d05820b0c02487970ebe210441b837103a2104c0e2829d03e507461bd8048838b05b497a866082d30fcc0f0414d873a0e8c5e14117a416194c8f9915f29d23fea002d4e7000903961ce83a31599003684283d122460a7c14d80390c62432c6d9915e800b0b0c002834706e201240064061a306097c889400d80c21c6c3838719001a0b1416082c301ca045c14f84750d3a1b5c07f8d4b129a47548ee90bd098e2f2c1d18bf4822f08943e4897313f211f447c85011d160e8c5f040e5928a03fc4ce86d70dba) (ReplayFast.packedGroup 6 0x41c81f892903ea157412791ec846b0e1c671825483871bd413682711e5d038644d8c02812316a42d8817f0ad1008601081190e3e07cc006836b01c20c04183812d0386097c1c382af04a60b1c11a801b1a7e024212fc78b07fe05b20e1c0211076005a010c021000b00143da402186d60462002c6890cfa1a0c34582610e4200143db84c500420b8438f8747160e0ed401285ef03e60c04474843704a6258c52a84ea800b070c130870d0cc61a0c345800507e2097c0f9838710ad098613086830d161dec26281f300421c7c983833b066e23bc16f801b04a5098612f868303862904344868b02da1c843c581f300420b8408c871f0e1a1d1c4f686a7076a100413084eb01e213649a686b7087a1d52130d353050d097e341868b0989097612e91a704e2417a12ec26504ce427212cccad03663c52077cec71d7e138c0774243a0424884915844d22ed09063b695be844b017c477420b85160d542638de70c0507f66448cff104620a465c41e99c1e201202ec98d00b9078e2a98dd2817f02fc60541e18e361c644ce41d98e962084138826720b1075e49588370fe9071640a928f0572540a066c379019906ee40e823b15fd06ae55e83a115d1044e0d581132422116c90b41ab83563ff422e9212835711641df41a982b204ba0d3c86b1a71067ea9b86688327245c2518d47239d063e7e882691f0d06261ec94ca830f1acc693417584e622f42054173845e04620b5c05303ae4f820a4c17925c622120a2c76d08c5050e35b81299462343208cc00d059d041640e900c81bb0fdc17a8a6c818b0ebc9b483ba8183131c1488e3680bb26a4347401d803a062c09188cd158500763ed8bcf179203045e8846b00ba00740418dd713164dd200ec57517521dac00b851b0e7e0e0c5e380c50b4a07345e584e3248a0d2c1a4801d025d031600b932d031e2edc0b985b50f861d9c40340c19792005c4ee853b0bce020c5618179042e005c4ee85e7025e3c0c9ec8bcb0db21bcc376885f0b362b445e3401da16a2dda00bc0c5002e17b400e80ff0b9e497c368401da59a005e00e8129002d0076561819f030e00740a48bd0803b01740c54017802e50ecb11808317a2061c02e93ef0285005e0bc8ba9018a2f544ee80c106f205ac08283e1176e005c99880dd146e26bc004865f0a76020c0ba8bd31eae0072082c37902d62f545d48119179e04bc2bb877313ba2e741f881450312068445d810525da2f4a082c52317aa0de408c8bcf025e15dc0608773018a277423f88a116ee4c245e488e7092638d49b5880d0c96193c1b58104831317ac4ee88851fbe12542ad81b7101e137c23f8bd282d72774279861b028904664ee83af07a604620a4c6a105b503060c481790a7e061c5e88193025e2f44062804917a603145ea8bcf00ba04a49f78ba901822f220a1c1490bda2f245ea8bd10ed203146eb80830b86069c5e9805d0e7e0e0c5e3858f03522d740d58ba9028605ac19f84610dfa12842e441ab87aa369caf6834916ed06a609f827b2491069e6eb8187010505265e792cd0291067e6eb80828253109c094419d994e2b0a0c9c789031303140248ac2830f539c0ba8187025e03140d78049179d05d62ed818902ea57bc5db417586162f3c2b585bd0a36064c5d4818717aa1f1406283c90ee64cd426f93310bba05d40ce8bca832756a40c4c30b025e2f3c0d78187a5da2d720a2cb9d17962ea40bc8bcf17aa0314593801c8253005c5db8179179e27749c295d502962f5406283cd173a068c3e2837911762f2c460801da87e2f2200bccaf004605e494d8179023a063c5e98ba90302005c00e8bcf13ba17642ea8bc9010615ac0a28bcb01d2107c094414597a617645e485d501062f3c2d394770302038c0a283f1178e3c0c5e8846b15e50516657947707e20514291813917a205e4976805d078e063a09cca1f26d504a65ea8773018a27742718b27027211fa060c77306961cfc20185c90942118202ec78102161e242358bd30e7e595c79e8991024604bc561923902f22ea44b684272baa2f541e683ac806f20e4b1e402996f2139c5c0401f808a38f2006c00500420b0416187d8800b539c01b829b0042007c00280292d020bdc93d400580420b1401b801f05860b0402e829b12e609fc002800d0c864b0406040b9908a1fd2014c03700420b0c160829b053a02e419982f906c20bdc19e801f14560b1407f805d0bda577c48587fb025200a403c81488053173c014881d009100a62f992c90e4200a437284d71e4904a60c382c081732f6c010401f806e0b1405c82c51586008400286430c1e003401b829b053e0a8416182c112e60b1413f8129144237ec1a38259206a007a05cc907158500de16280370df60ab4155800d0172062436d8ac2831300dc37d800d0e261c4415582a70042173c2f984c105d60cf205cc0370df6003415582a700420d7c1ac405d92e608b402e403785860b0401b8193058a02e484481170b9e0624964809701da3a2c03c802980522f8a08bc0251ac902e60c980370172008400286430c9a003416182c112e606f4162827f2582179c5688315004a025c08b40b9833e008400286430c9a00340c9803705860b044b982c501720624ad8805d06e20d1c2cc81fd1fc102e616182c1004225cc002864d08be00340c98037058a02e20cfc2c30582))) (q (ReplayFast.packedGroup 6 0xc4470823122b60814059918d00e21c7c1118b7711a6069405640b3840a00cc2788895039101c601880a7053e505c38f92cd11a5019601086d9006201940f980a7053e1a9ca0b8071238208c408c407180d600c419f81a90da61c7c4694065a23a00cc8fb91ff0c621954109845d29090086863911d03e6019439081f3223a00c47b68f6f23fe008410082110426081c8e08ff522b60a6ca8b95150e4619b4469808b0a220302010c02123da47fc88e863120fe00e40388ff500a2116c2234071a3fe195488e907f007207cc0188f6d1ede01c4110829b2a2a1c8c05988d32382144427f8db10183059404b40b38c6200c408c8723265e482c44f879326b901c688e91ff0c6241fc01c8174804347fc01880b300423fd4236822f06d1008688e907f0072084c060907f223a084c4448153223a084c83f8051007201c42288535223a41fc04e803100421152059d11d23fe18c483f8039238208440598ff500a2055c86c820f00e2114406385352411083e88e91c1042241fc01c80c082af084401c81570499031e8ff91c104221194377889c81674474018804708da585c0ba40658382431c83f809d0db200c48fb84c700ca3fd405991ff072a47b402380c7238208440fd915b0442057e14a8b7c818f011c0188f6d1ede08bc0af829516fa081c006915b160211c4b0a40b380ca3fd4863907f23ee131c01c809d0ede456c02a8291018e21cc434820f23da128c059420f84ce5302032d0c723ee131c83f809d0db209148ff820f00ca114413482238e3e03fc469420fa0fe47dc01891ed0976253c251846f17c901968fb8f6d1ede0194100820f040a47048ad829b0cca550ca89871f0abe0c9c009826108ce5732032d0c7098e1b6401881fb22b6088c03242458c621954109845d048909360608888843f0144146819b2d0e254210ac17d11a5082602a8291136507ee02a8291138106fe0df91ec82ef456c104837b238105d61be915a818328744304067870e46ba018c2cd0062019c00682cb03f618340608771098a07ca060c031059a019c0069503240e05dc13d88ef23fe47b48fb90c7098e0e5483f406784f603047fa817723da47dc22c803100c6431c03382cd001a0b2c10f881d0e3e1c448ff847d240e25a426383951b0638bc7538213042a0a4c0ba41bf91ae4fa40f192b082ef00c4641827b02ee47fc320800d11de1c7c00982611bd905de01882cd02ee431c16589730ee207ca0bbc0c11fea47dc22e907f005e00c41668051059625cc88e81f3042618c4159807102ee481a060c031037e0b34641805f001a0b2c07885a111de03dc0fd907f218e481c8ff91f70c1a131c4df81f311ee0e548f681951bd900c6641915b00623fd406091ed292647fc166800d059603c407b8973218e47dc88e81f3040e1a9c1268711240e136426382911ab1093607b88d304c20c4a060d15b00623fd406091ff01e203dc83f90c70aba47da060d15b04be47dc0188ff51906003438f80f10e1a41fc46990c7240e128c12680c080630b340188209040a08348e0911d23fe0b2c38f872105f225cc469907f23ee48248f685ed094618e42774031990600c4131845104ca47b413991ff08ba47dc13dc51704ef1c8c46942739906097c134d26f04cf1c7c1304265889a11648ff825f23ed00c601a8033006247b488e833121b1098e029807110ca250413191ff144623b40b5911d0c5a482417c82f32861098e38f821e84c32674469425f8a2e1c74469421f9356234a0f5c7070e32204a069c0d3079d075e7468e891d0d00a60148b7a807f00fc25b41b588ba137c13b8981223a4064274892512e1060e01a87e7299e53da0b8cf57059504ae1d082ca818b587406a81b6817f076c17b81b481731414685403f905a07aa010c021004602e440e8723107e00fa05cc0c50046046400681f30b9e02e439082310be60e4418040b983e6003401192cd025614942e78183018a0ed405c8f31004202fc37a81710e8221f2095c6a7014e1bdc2a140bf8042008c05c818302da02fc1da87e104e20ff40958ed4817f008c9668183018a0ed405c800d1e6207cc01080bf0256420c0f587dd034a3b5205fc5cf04de44847a387dd02e21d0405f4183818a008c0f9838b25f904ae36f83b529421e3415a8904818b008c00681f3130a266c06292cd1231031600681f304aa183c01183b50172070401087e910f9008e0f9800d0042008c0b6812b130a094c4cc899b0156031493c80e6818b5034062412b8046062c0068021159e039c0f9812303062b0a011c1f3001a00840118253070e2b3c073852905b5008e0c5800d03e60084011812b1336048c93c835d01cd04ae01181f3015600849f1929b01cd008e01183af001a07cc11a812b04aa0e34567800d03e6095408c8301043e08c419f80a70a4a02ac00a818b02161a9c0e08f310042039c2948c35131e097c1b3885503ad097e20d81f3014e14940558119001a224c0c895d11a2a2b0c04185bb16de15bc9928ec9096e24c416983a32691075e00686a7131e095408581c109fa15cc524866f103a1c8c08384450892254c38b84b703d6020ca2f8bb2825707cc0068023046a0c040e0860f0d4a1a8c12883f107de075c0f980ab001a1a9c798898f0a321c8c09580151bda046411886df043e07cc05385250046005410081c10e46) (q (ReplayFast.packedGroup 6 0x1964c08f3a8043016c02a800d0026000c012800100421c8c90681f3210a1a5455d94db09f6373402380f28043016c02a800d0ffe000401091f90d2a196c0f9907b15762d242618895127e1b8a010c05b00aa0034009800303e6029c55d89230052124c010402981261dfc01440598d2a0dbc8424055801a004c001802500021be4388870d0e260aec89183b50ca647f48af87331ff6012602d8abb03e5011632d86e2807f1f4c8cc403d83662e02018d20d2196457c011c055017500862a2825a8027000c01281f3001a0b2435383b50e221c8c00984d909aa1b0c0538903282d004e164800d03e6004c075854f0d85004e001802505920ed441d8837004600340f986a7040217a400982551336094cb2c80ab131d004e2928003004a0ed4083883b106e1c8c3888023001a07cc35385e900021f4c9f18091131e59642fe8257003607fc0fa89d3049d001e1a3837120ca45247f091bf237a08342528b7a80074b34a0d8013000e004c41f80030b9e56c4a58941b259a2a0407f8001025e0d448e3802116d62d845b18b5f0d6613848fe8031001a2d6c0758b5721960ecc8f383ef063e457c14886008063506c960867b05920dc2010d41b0505004e00192cd258203fc2f686d080072a04966941b0b9e56c40018001107e52c45e980ff17921acc00682c90669001e9608280800720fca58941b259a4b04140882d064900060188001240e000c2e792cd0042001c41f92c115021bec01b920b01d6004a01ac8470091001e001802100f200c400340218062005c0188003259a00049038a810df60082013d2cd16d100860758ec9218d004e01f90c68017005c03c8007a9ce4b34256812e80070004903871111a500060008013000e00c410c81188003456c0098031023200847fa800b23ee0004003822b23fe117401390c7139607ec2ff800311d9009e00591f700423fd4003822b23fe117411391c10026000483f802f0f722a840b5827f051e4634186899900ce478a010c013000e00c401a40138042001c0188f6d1ede004c7fa8045004e456c10e87612c2a37ac2c782a503e259ba013c00700263fd4000803104ea08a4013918c802701ac01e915b000e09d4009918c807b008483f800b0002001c36c803104ea086447082a51bd646345b895270cda0a2405491e3029600f41f586e1170d00f600591f723fe000400386d900623dbc5be8395269e06fa010d07f001647dc00080070db200c4863809d098e08248ad803d1fea01444788020807b06f4022821d02bd003ea73812e8017001c018800b04ea003c7fa803584520462007c007001614ac8ad805304ea00040188119044e08ac8e091ff02b2003c13f829f053a235486391e31152087c431800300dd003e01e8274801746340078007085a002c7fa81bd006200d48ad811920fe062c01780a10162219c94a8355218e018c081872325fa234a01ac0010062009e142800d16e1004e00081d5014241fa007c00700163fd40008031044e08ac10c91c10436456c0ac8053050a07944548863025e01bc0398125006a114431991ec8017001c114907f0062046402281bd0016431c02d965b004e09da005c0a1000e0d5445c886d0025000600380310402002c863800f023241fc13a809d231a0d5445c886d000247dc009c0b1016e00ec24c94d323d900061aa88b910da027426380b1000223c2007c007001e004c010c2752319004e003800b218e003c7fa819f20fd003e100837b098a190c413400b800e002c7fa800f11c205da007c00b1fea001c01891ff104e08348ad82a50a560adc175918d23c60e4c1ba82891735002e100800700623db47b7800f20fe001c00582010062046413a918d014247dc022805b0126456c55288b910da004c42991ff08e647b401d84a30169004e5b28df521b1002e83f8201000e00c47b68f6f023209d48c680a10016003e1528deb03e2549a005c007040200c408c8275231a016c022809308da47b423b91ff08a2456c4298aa505f22d9445a920908464362003c031223a0084003800f00263fd402d800b03e5004e109820500c9003e003802100b207cc009800f007b1c8c10a40138cb61954032400f800e003c39091fe801f00f47fa911d154e227c4a08631004207cc0538059000e00c4038872309fe03fc2888679241603a422d800f002647b49ad920880e309dc003405985d2008201ec1f30042016c003803100170a7c55d872309fe234a003c021223a1b6401891f700b23fd402d800700162d94117807102e643648ff803d0c621954997889f128219e422884570126011c8f6400b840244740188f6d1ede01c48ff820722b60a946f59527001619b418f831d011605940f980970562110c462407183e6016c018829f15761c7c46984f903dd001e010911d2382001c108820300cb47fc470915a800f062c01080591fea016c88e8031008601948ff8007112a08cc049811908e60232003c06523fe01647fa80430042016c003807700860084018811b0466596a003d29510960084018918d11c208cc8ad8119000d01968fb911d0ce218c432a8071113e250433b86790e5e01949044071a23a073c01c907e80cb114422b853523d90166010911d00d600cc03280ad11c201c48ad91c100b20724029911d0066027c44e40ada3ee47fc31886fe80e30194010911d0db2) (ReplayFast.packedGroup 6 0xa667986a11356291472f4011a9ce00445548a1103664b3455a4011858a004445b85bb0316010c21588b329ce52d47e092cd0216231c4668065008a00940148e611cba395c72d8e5909c64ca40398e5e805307dc02d834702ba00a202dc0252292471c02d81b31c2a03c438890b70522470a02dcc6518be318427180f7237900a602d8029069a319462f8c470a1617846354045802222dc2dd842b1166539c0c594b51f824b34032805b00de0d1c0388073069a0112039c10b118e22cc4668e5d1cae396c72c8c5b0aee24e4456894911623cf42b2852d0e6a34fa037c011085622cca73818b296a3f04966806b0216231c466817900ca01bc7308e5d1cae396c72c8c5b0aee138c9948e5f00e224e40ad89470266151c9889129034501c640e93d303d101be0c594e700ca01140d992cd00ca39f4033c3a30595011645b88b318d20e7c1d188ad18b2092c057401180b6011407c801105961c8438d8932802301147ef85650aaa062c07c92cd29ce01942168149146a09e413a8987031a1c8c2a78347128a07a40084045831622cc0224065a9ce019c032806f06e20c2c51682bf02422ad2037d24305960034b3985db00de3d6403081c100ea094c44c82bf0c4e03749fe406fa46e019c03281bd057e28b2033c06515520afc679406580ca019c91b8e5c80cf019c03794e7061601fc0d68c6680df01940d694e718c9019e91b82d280cb06c4a738063835e316a02fc07f1d01016e02d8d671ac601e46b6926516e5016e6b181b329ce309202ac72303b1014630a89d8809347348e984a7122d011606488ac80830eac49040058eba001201fc2930e4d00f60088944807347cc1389220806f0d5c94e4035a95e261c0b6403184ba3592014c34d06823182011c6c913c22042010c4912d15002e36581f28007539c001881d107e00d2001d4e7025e4b3401480030042539c00594a301064b042e7812f259a03fc2f6828106a20c9441680230cf62474384945e804703fc96085cf25924b341408083064a1cfc416823d0bda008cb1f872d0e56173c3824023a41e488c1cf803118d9002e9608a8100061aac2e792c929ce04bc96680ff0bda2f245e88bcb16ba1b445e3857d026a008a001c0210b9e4b24a73812f259a03fc2f6800b15024b04001803717922f4c5e88bcb16ba1b445e3857d026a1f84011c0231e2100dea518036806300c45dd4037a9ce04bc96680ff0fa2020c28d800b00064b0454080210b9e4b24a73812f259a03fc2f685c3006e2da45b18b5f16d620b42ef8487087613841cb839f02de2d6c33d891c806f539c14140318fe20a02010c5cf29ce04bc9668021006e00a2010d4e7025e4b340108029829a005a011c4e1090e10ec28d85c3083a14ba010d2cd010e1c1c00683168027539c1a3400780061ffc0008013000e0084011871f0e221c8c08c803105ba42a488f820b098e00a48784031823200c401c8ff71f2a3fc434a8655098e1b8c4bb895d1f0900e608c8213154e227c4a080392192430c22e851c8073014408c82130d2e00f45bb40318c6e431490091f50d2a41f42ca84a52d19008e0018040804300340098003004a008401c80311076008a01cc7c7106e381c8af878300be0712018c00d002600c4010800700061ffc00090e1215a00948af871f0e221c8c8ac915d22ae195434a84c70dc625dc4ae904c806317a4a8a95170f06183430c866d0062206c2d385af00722c040458dbb065a0c0453a87648073017c01c803f0bfa354201fc5852cf500e60218163011d00c602f832f063e0ca417f83012a324ac43b24023804a17a4500915f0b42545402f9517044a259439287830cda0cbc18f83290ace0bfc0b18a3c804300840ee8007000600943ff80010046448c86580310e2647f41e590848047077400387ff00021c443918039004643248fc83cb03e9008e34a802321860dbc8154039a152008c88f40218006009401080390e22000c01280210072001c0008723007e081c16e90a9223e1f9481c403fa18a48048fa87e520f900e60e591228043001c001802500021c7c390870d241a432c8fe87e52109001e001800d000e008401c81dd002600943ff80010232015402d80490986011441d871f077207cc01f8923278a0166a738370808b0774891920d17f601145b289792a5a436a02ac1dd0f2a1c7c247912280730094388870d2246081c32940218026000c012802105761c448af4021801a004c001802500020464010872303e600fc02c90e122ba455c82686950072129451d4007801a004c001802500aa046400380210e4600040f9803f009e0166a9393c50221013e870915d22ae01bc8264021a2be549c0318887124607ca003c055000600943ff80010042001c26f87230e420b749068ffb0ca61a542668161112a227c24c893f1282011414c849e800f008402a801300060094000805910761c7c0398067009e001c16e8fa722361174032400780e218dc34a81dd0eea058418484990f7e001a02cd123241a01648fe4073a23e47e490087331fed019e0108055001a000c3ff800103e62aec261802900ce225449f8071008a47e43999200808b1a5402240719fee3fc47c2806f8d2a0dba033c637169253847c2402985ba3e9c88f81b52235008602a801300060094000805b00420b74891911f09be00a438f84512236)))) (q (q (ReplayFast.packedGroup 6 0x1e4976806e80f302ac0074073803206cca7380a700de286c60a82bf168501be057806f0ffe006403c80a1012e01ca04ec08f0031020600c8081013a0022057c01900f20b4a055c02916bd0206a738019192e06b49668d2080df02ac29d801900f20204a73806e8103006403c80810012027400c4081803201e400480ab0366539c0408c908157006403c8009014206cca738c948153002400c81b303622d0c4638c148103006403c80090362513c29d87ff0366043c60a83790156020464680b100c9029e0d88018805306b400cc0a700122b4c0148ead0032342c5e38a2500fe3abc3138880803302bc5698bc701660afc00c80a91d5d02ce4668ea5014e020435b40af978e029c4668ea5015e334c35b40afa70a2b4c05482bf1d5d02a64668ea515a6231c75480291d5a39543b580a7001220ac39f93290b7e042c19f815527224fdc63e4029814e00240148eaf015202bc484853b1d0a21dc5e388cd19a63a9403280b102560092058c9391292197c0b840af815e395405480a7001200a475785c115a63ac423d87c10ee62f1c46388cd10ee3a9404080650d6e2c9c99a88bf1c39020606a8081112e12c2057c0a900523abc05393850296109caea95df1d6211ec9a38e1d075e2f1c0538009119a587475288c100c902a605380a881571764a1f850f0da900a60538ad301561a4c01440ab978e2b4c15f40a9a9ce00a2053c5cf24be539c63e80a71d4a4b346858ead021a20742e785f90a2e2f1a053c5e3178d0286a738009036206cc60a8b431436231c648823f057e325a04ec1b329ce325a04bc009012e216c04e81b30362305204ec123021101161f0819907c205fc1f389fd048e16cc1728eb3008a051204bc00929ce06c40d98b4318ba3054aeb808112123e246468065193229e4625408f83660022033c101010e02340338d20811b06c4004408181aa140cb0e856306f22c3c0db85b301a101ce004807300eb06c468f40739df200240d9842717be325473588cd0f5227c43b98ee11c664bc403240099d5601d40048e950202002474a8073084e39a2039cef71d560ef4039808f1de901ce77b808100e63bcc04b8eaa810301cc77980091d2a3aac0408ef5013a3474b10943b249239a415e8ef1075e023204ec0731de63aac04095351de90206755895500e901ce75580811a3a01ccb118c9280e73aac0408d1d15f62f7405080ab02a22bec75580091d2a02740408d1d17ba231c778944f119a3b7c2e180a91cd2029c71880731dee45a41d1809f114226bc1688d851e7a02b61b581d281573aac0048e95013a02a473483431dee029c71883c100e602ac475840a8157027477b80a91cd23aac0538e310782002474a807325f2223406b93eb1b0a3c1477a40a99d56002474a8081084e3472053ceab00123a540408d1d07c251945ee409f8d0e0d0c09b854a813b002474a8eab29ce324c08081ad1a390026755800900eb020468e400980123bdc57d807529ce00641ae4075811e3bd41b98eab013a50ecb1180751de502767558e69011e3bd41cf802500123bdc1b98afb19260d0c5ee88c71166230c03a8e311de620ec8e3836b25723612047cbdd15f60afa004ceab0ffe023c779809d15f62f7404f8d1d118e3bc44668edf0b860dcc00c82bf019a0de473488dd07e23bd43b681a1073e018c3598008811f2bec7558bdd013e347446383b70ffe0dcc04780a1857e3bd204fc0811d55027601280db08f50206a73808080e7041423d407180ce347c03986a11a39019e03880671a3a01ce0d994e7182901c6033807329ce01c477b8097075e0ef4aef8e68812f324c1a881791b4e4dd4778407180e6539c04b938d00e1025e39f8093028212d2049c1b31931023e7788ef71d2a0e7c980408d82763bda045c76b068a49241d7882d0e7e517c6d392450216138c9f783a680e7539c03940778ed60d143f940759d2a39a48598ef080e7019c03993851cd206cc62e407382f20d143b5810100de15e49ba8ef100e306cc648406f9d2a06cc6374067a59a01e4691926516bd01960328ee900ce4b3468d40679d4e539c0d68c8e80cb019c0328d1b00de2554647406f83663a9a033c0671dda01bc7498ea7105e019468d8af51dd62f6446384271dce399c1a28c7880df3a9c41780651a36019c775857517b22bd475388c7119a3b9c76d8f670e7e57a44d28eef12864e147bc8e6680cf3a9c0328d1b2c4606cc647406583623a9a031c6cd0d0d017e18287a705fd011606c82491e6900a605c8eaa8023539c00883710086011401481af035a397202dcad10de61bb42cd4029832e06b40144045808a1a8463240458362316a021d4e700220dc429d833f00ca010c5088c1118b631a463180cd119a17141d7837918be4b34632856b05a6011420588f31e5a17c449c84df018a3182022c06718b5010e02194e700220de41b880650d4233dc73e8e5d156a2334459800d05a603347378e15075e062c17682fb115a0324458842b029215542b18739161e39fc3a68e770f8206248094043a9ce00441b88065036633cc0068e130316233472b88b31cc22aa42f682ed05f622b406488b1085615542b18739161e07a47318e590f821812008c0430022539c0228cf300c63972022d4e70022010c51694e7008606b4aa64043802200a43509265135601e440e805f19f1) (q (ReplayFast.packedGroup 6 0x3fec019915e80cf1e7c00a8898809f1144033800511ad00ce318803311d900be16682cb004e25cc00687110e3207cc08386df1e620244017897d03160644307804b0ba500be000804f0c5601dc292845d03ea00bc476403980720cfc00680030a2e0b2c16689ab004e25cc38c94e70b9e4d040f9854d0722011203bcfbd1fee3fc435a8f94807300e4034c71f00a726ac00140398e2a000438f8721004a47f47fd915f00a6000c16582cd210a0ed44b981830071016e02d8c9e803b007468b40638a2e000a022c5892cca0d1a021c0450085016e4718eb680af17b40d98128803b069c0d6801c808b01140d681b3030e069a022c01d0d66005c64f401d803a32e2021c1290d66345a013c47d014a002200ec1b1034d005e60b81b118fd003e3ed87890316042cb2b892725f2003c40e894d10562b7c68982cd0cb205e404c859712da32147138e8d00220bbc1e2400f8316042c00788b7059a595c79e8991002e2b7c6bc86590c0e321472e83531196207c7694017919a595c79e89491322249c446856f0f124ca46ba86070086577c4658427075e075c9d68ec51272264a007c18b0216595c79e8949085615bc6878d131272343446d80051079000e0078003002e05449768ac2802f005c007815100062b0a00bc08d002e0c2401392cd0039009e001808d002e011402b805b00d22f043c0839f004a27d40858309024604b4097834328be009c1d8802513ea018a034d3b7178201a4097943b11a2020c859802680d30c240bc8151068601a42c9802680d34edc1cf802513ea2884031c83b128a0dac026861e80b70404022405780b6011400b808d057a50ec041812322de4fbc2d288d1004e0d143b5873f00ee49145dd84e7177a07340044045802e05e40468069008a06cc087812f00ae20c45f64057ac4650ec0419249027e4f9c501830902f2009c1a2944d28be01dc0458c7b02162f145fb8009010a25d40a388ba808b01a400b8179011a01e496693750d0e26c446789af1e7a0ef418480830a3612d40139623025e0d0c09b809f0ae2113c18c82d10cba018c02280570aaa16347ef870300120fc421d80e317e1018e01385c513e61a1c4db88f5135e197c1de80bd07461c2c16b806317021d0c39d86af06d61a2c9d191be80af05e404183bd096a009cb11812f013e15c428d844f06861a1c4d888cf026e0c6432e805705a217144f989f5135e197c79e87c1061202f41bc943f17d201145e0839f2c020b5403187430d5a182c49e895f06ca10e40048689088219d45898f6b23c246fc329838107e21e8c8c58249111d0116b11812f0ae217140228ba1114202b45c04079a59a3012034c08d104620bc0018c04802f01e40409385002e01a49c28017011a023c01392cd270a05e400b8bc12baa2e84602965305a6052c50f80932bbe0ebc7ef943f17d2025c4cf89a7111a24bca658bf101be065404188b70b4604e41b28008812f4e1400b839f02f250fc5f485c7270a3014aea8ba10296024caef83af1fbe0d8465783791f3a22ec0048b9717e1024e1b095fa81032ea4a738081025d01e60468427175201e40d9810f025e0af45da4079884e01e2046c00f17a605440d6808d01c1023e0018c032a6a2d9c0bc8427270a0e6c5e08c050dd20e7c980853e811b4b345b54081836601e69668bae804f01e401394e7025e06b45e8407998022f44034c1b3001d016e0d9812e809b1a2441d8ad10eee1634b4a805b0eb6079c30b887480930c8c3d183708043064c024400b8012105436f82e1002a117422b84311fde3eac1358f86800f02940ec87d508ae11740c79008800b002c0068007287e16b407f851309be143c2838723023200140488064800b1bac2d685b10b5218cc002894d006215a40c2819c801700340058007287e16dc2da85ad0b6216a407f84b30c8e1afc38a87070e3201e44b9804d043226fc1668081004205e40344081809a16dc2d685b10b5200840bd842912c101e62d685b10b6e16a44bd84f702f205fc06983f500b9002ea1f80ff037a0704005808d037a07040f94007a87e01e404781bd10a216d404092bf000d023e03c81c1037a2144a1f80ff011b1c6427b8025010305fc03a4079a87e16dc03c86470d7e15cc0f54079801a50fc2db85ad0b6216a428987230e26205c34f81f30c9e1aa203ac0e5035500161b5800480e71a6c138836280e31b7c3ca807104da0fb2038c7950dbe0f74138896f1f0101be2b185aa80cf009490e406581f646da014c47d0011006601291f28013019ca73800900ea31ba004c07300e200640378029259a0b4c00494e700ea2d0c0548cd3119a32440328c8d0ad602c203ac019011e00a2039c029259a0024a7380190366286a038c01900de00a496682d300ce020441b933b0bb609f431389cf046e2a32014c02900de28fc03886271a4101c60148071003100a600c8029011901be037801929ce32640d6807300f20022039c01900de01ca033c06f003200a4004806700e706cc039406780ce00a6037807529ce3264014807980de01e203ad2650005019e00c80090126019c03a80970031024e037809307ca4b3404e8072812701bc00c9249259a002405087d301250286966924900de00640508c9900ce1eb464a40a18032023e966808e80f34b346914073a9ce3262037c07900e601bc91b800880f3) (ReplayFast.packedGroup 6 0xb34005800f07ea004400680350e0e1c5438d805d06fe0062007c00b00260034014800f001a0b2c35392bf0046002c4d58013059a4f7ca73802b0e421c3401680e7076a0b843418689050e00943aa81fd03f20024217806d005e03c426c82d3028500be7c38271201100b6007802b05960b34029402ba9ce008c00589ab05960b3401589730a5600b401384c506f2062c32682f7017e253401e824300e609c44808168805b003416586a700160b3407880f713f21c94306860f14321c049d58a548057539c00682cb0d4e008c00589ab00260b3407383b5050e103401580f101ee14941708725003a0b4c2f78a191486295406193cf1d8100ae038893306c227b2007c2cb0e3600ac0068899005a008c009800e805b176400293a6801f0704007402b80160034009802982fe085c39e40238016003400980230f9a05fc39e802327720b2c00696731131008e2ed800b0026003416583f5139e004401186b915dd008e009800d0016004416583f5059a1c5438d86c500ba00664b989f9022600a2008c039079d002e009800d001652c40438707062d002e4d582cb0016070408f80750031002e4d580130596002c008800d10161e0c0c5823b004607ac24d81f30e1a0bdc342929680470bf44cb813101f61b740f5800511bd004600581c70026003417183610e9e1d6c309900704762462005c0110d760034009877700561bb437981d106f60034009877700561bb4379859b0e0e1c4c166804d0d7614ec16583b503760fbc1ef865100664e840054011859a0044a738347004500ae6d683ef1031008e4d5800d05960b34a73837100c2251420b80a313da226438387150e3612a41358453013641b4835902920e2081c0fd4011859a00444d5800d059604f401594e7068e008c4a28279007a389c43c81df209609c48a7402385960b344b989ab0032008c38a871b0c7a1f2423e88f90a020022015c2cd00b1008e1eb82ca8033009c01280310c7a13da003c47d000e0022009c8b30316004c0648019037a22b200cc0190026062c4598a5703e5006600980c9031605e494d88cd116600ec4564013803222cc166800d1fbe052c0fb85650aaa4f9c11d818b02f24a6c96682cb00461c8c3908a3d0e26204c01582f7031a004c4a6803c80570ed4038828680473f7c0a585650aaa4f9ca028181116e17540c5817925364b34459800d05960b3461680f9012a01440f982350056039c01186890e220d3a015c3e50c120954b2c83710c1e215a011c2cb059a3f7c07c93e71166062c616809500a20b842928451001a052c0fb80110856158c58785650aaa50140c0823b02f24a6c96688cd096203441208149013608d401780e70d121b7c392881d00560e8c12c80230082364c526802d164e3672028c5630aaa25cc1168478805f0094000802f00ae016c6f282e100a247f202dc02522be4134424826f031a438202bc0250a4a432c028c18d109100be01782f700b500ae17085251aea00ac263872700b601061708525098e1c9c011820710b900ae24e8e211d86228464040238956131c138905080331c6c07c871b0e2a0b3407888b7116623340c58fdf27ce1754a5a85550ac62cba007c42b06f2062c08e87070e36015c38c89ab059a1f5c006871503da59743cf810b29ce005c00e840900320e8c1d0800f0fbe008c032869d0dae1914847826b225d008e0eb81431aea03bc2f7847d1d8232146898e2500d603c403d80c3026a15c401580230082094419f835303a23072007c9ab003a0e8c27b80cb0d3a050c07786d71346307403f800e803300640129085094647f201dc051059500e6387807d02cd00ce00282ca805f55a48d84027807200cc017803b0002009c39087230dbe0ed401285110012116c027d07904de445a013c039007600bc013871f076a01a4012403b805e00ea01cc02f007200ee38d8715004d00e6017803b004e018c017803b004e1c4c3918001007200cc0128077009e0064329908522be48341c2851c807708ac0294039807614ac10c81190072145c3918116807308640178053004d00ce01980ed173e00e47de803b84321f6201cc03900663f340dc80ed173e19240178fef081e3e140338fdd00de3fe431c872900763e6c3eb82f7073208047f080271fe603d432b8f951122228c6a4893b04724a1a01dcff90e5200bc7f78639081e00ec07e8527022a1c1c4418ff70d320ea2037c03315222e7a033c03317b62e7a01cc033173e03b40178119045600e2019c0330e2a00cc01780398e36009a019c02f00661c7c391802680673e14000826f1f4e3fec0128033045626ac08c40339ff6009401780270066145c08c403380023fec0128f8504de3e9c2958201044e00e47f0402f8006019c01282cd12e60014006803303e60ed438f807900de01c40174079859a25cc019800d03e61a9c79880910476263a033c03300cd01be47b879d1bd9019e166897303e600340be405ba10209bc88f40578d621362019c00d0e361c640028715145e00cc11e806727d213dc4d0802480671c6c38a8719006600340f080250ca63ddc8fe8ffb08ba002400181e30b020b340378480802f016c02b801680a7190c262402f8e4600bc00140338066002402980250ca63fec22e91fc80ef00943298ffb041a457a019c451004e000c16582cd135625cc01286532246))) (q (ReplayFast.packedGroup 4 0xb340078549130e001400587230e32004c04884c5085a183c12b897d003603e466f801103b61934455823b0316553c17b8021002a0d1c1d28848802b244c69f4011800a002c391871f08fa022400682cd0596003c4c3801f038201ec31192fd0e3258940098016801f002c3888723001a0b2c35387190e3e001400780f109b21b7c79882e12c4a004c048817d25360044000804f0086115c513800880230b2c00587190e3e1c8c002800f01e2149417096250e22004c0088089003a010c1d18727098e343c76081af190100460058719000a589400982cb29ce00741d18142801f1b7c170802708fa002422e8457005d00160058719001a0b2c1668973000a07cc79886a7001e25f430786a50122062c4c79454801f0b2c0058719059a25cc79881f3000a1c8c3888013001a149400c801102da008c023800f002a00fa011c127001500660058723001a0b2c38c82cd12e607cc79880050026009c0008047002b1a9c048823b02fa4a6c4c78043144e10c2008c00b0e320b2c166897303e63cc40028723002600340e1869f0022183c325825704aa00541c38305060214cc2188a2701f201242348321029d00464b98f3103e6070c34f85a90b4e1a9c2e9898f0bb60054025825304ae0e1c182805f2cb1003e1fd819b19cd002e009800d0596) (q (ReplayFast.packedGroup 2 0x3c4000800929ce22ac0c5842b003a0bc426c83a3074200dc0eb400980161c8c165871f0e3200140078007059a00342bf89f90c1a545ca73818b26820bdc178804507ad000600782cb00161c6438f8723000a001c02a962500260004067863b0942115c0048089279a005a007d4e7059600340be82cb001a) (ReplayFast.packedGroup 0 0x30596004c00587190e221c7c39180052c4a003c2bf8055000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38923 : (runProg 6 (evenMask 217) (s38923,get4 s38923 0) p38923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 30] [40] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h88 h90 h94 h96 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s38923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3216,Z6858,(R u1 Z3 1)⟩,⟨Z989,(R Z4044 u8 8),(R Z7788 u94 94),Z989⟩,⟨Z1632,(R Z4895 u8 8),Z1632,Z1632⟩,⟨(R u49 Z2492 49),Z5496,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z178,Z3418,(R (R Z7006 u70 70) u94 94),Z178⟩,⟨Z1159,Z4362,Z1159,Z1159⟩,⟨Z1888,(R Z5014 u96 96),Z1888,Z1888⟩,⟨Z2663,Z5706,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z434 65),Z3639,(R Z7435 u94 94),(R u65 Z434 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4616,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2084,Z5262,Z2084,Z2084⟩,⟨Z2839,Z5822,Z2839,Z2839⟩⟩,⟨⟨(R u109 Z657 109),Z3830,Z7593,(R u109 Z657 109)⟩,⟨Z1483,(R Z4794 u8 8),Z1483,Z1483⟩,⟨(R u107 Z2270 107),Z5382,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3042 107),(R Z6716 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3267,Z6880,(R u65 Z27 65)⟩,⟨(R u88 Z1021 88),Z4096,Z7829,(R u88 Z1021 88)⟩,⟨Z1754,Z4937,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z5544 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3498,(R Z7036 u70 70),(R u1 Z200 1)⟩,⟨(R u88 Z1178 88),Z4416,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1955,Z5033,Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z5746,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3690,(R Z7459 u94 94),(R u78 Z496 78)⟩,⟨Z1392,Z4676,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5283,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z5867,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z767,Z3874,Z7623,Z767⟩,⟨Z1528,(R Z4821 u8 8),Z1528,Z1528⟩,⟨(R u109 Z2313 109),Z5415,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3083,Z6780,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z3301 120),(R Z6942 u70 70),(R u1 Z45 1)⟩,⟨Z1065,Z4220,Z1065,Z1065⟩,⟨Z1807,Z4963,Z1807,Z1807⟩,⟨(R u113 Z2551 113),Z5572,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z318,Z3540,(R Z7138 u94 94),Z318⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4520,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z1995 u70 70),Z5056,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2764 120),(R Z5769 u96 96),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z547 107),Z3739,(R Z7492 u94 94),(R u107 Z547 107)⟩,⟨Z1418,(R (R Z4741 u8 8) u96 96),Z1418,Z1418⟩,⟨(R u43 Z2212 43),Z5315,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2960,Z6298,Z2960,Z2960⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3954,(R Z7737 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1581,(R Z4854 u8 8),Z1581,Z1581⟩,⟨(R u45 Z2332 45),Z5449,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3108 45),Z6800,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,(R (R Z6983 u70 70) u94 94),(R u65 Z118 65)⟩,⟨Z1101,Z4296,Z1101,Z1101⟩,⟨Z1859,Z4995,Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z5670 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z345,Z3599,(R Z7402 u94 94),Z345⟩,⟨(R u90 Z1283 90),(R Z4571 u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2050,Z5221,Z2050,Z2050⟩,⟨Z2807,Z5793,Z2807,Z2807⟩⟩,⟨⟨Z605,Z3794,Z7539,Z605⟩,⟨(R u90 Z1443 90),(R Z4776 u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2238 107),Z5339,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2991 90),Z6565,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z957,(R (R Z4012 u8 8) u96 96),(R Z7771 u94 94),Z957⟩,⟨Z1612,(R Z4874 u8 8),Z1612,Z1612⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5473,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3173,(R Z6839 u94 94),Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3235,Z6865,(R u1 Z9 1)⟩,⟨Z997,Z4056,(R Z7792 u94 94),Z997⟩,⟨(R u16 Z1644 16),(R Z4902 u8 8),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2502 49),Z5502,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z185,Z3434,(R Z7016 u70 70),Z185⟩,⟨Z1163,(R Z4382 u96 96),Z1163,Z1163⟩,⟨(R u45 Z1898 45),(R Z5019 u96 96),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2671 120),(R Z5710 u96 96),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z455,Z3653,Z7447,Z455⟩,⟨Z1360,Z4628,Z1360,Z1360⟩,⟨Z2088,Z5267,Z2088,Z2088⟩,⟨(R u120 Z2871 120),Z5827,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u109 Z664 109),Z3847,(R Z7599 u94 94),(R u109 Z664 109)⟩,⟨Z1504,(R Z4799 u8 8),Z1504,Z1504⟩,⟨(R u107 Z2274 107),Z5388,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3052,(R Z6725 u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3274,(R Z6891 u70 70),(R u65 Z32 65)⟩,⟨(R u88 Z1027 88),Z4112,Z7844,(R u88 Z1027 88)⟩,⟨Z1770,Z4944,Z1770,Z1770⟩,⟨Z2522,(R Z5549 u96 96),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3505,(R Z7073 u94 94),(R u65 Z233 65)⟩,⟨(R u88 Z1182 88),(R Z4474 u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1964,Z5037,Z1964,Z1964⟩,⟨Z2731,(R Z5755 u96 96),Z2731,Z2731⟩⟩,⟨⟨Z500,Z3708,Z7469,Z500⟩,⟨Z1397,Z4700,Z1397,Z1397⟩,⟨Z2176,Z5289,Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R Z5996 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z775 u80 80),Z3879,Z7632,(R Z775 u80 80)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z4839 u8 8) u96 96),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2317 109),Z5420,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3092,Z6785,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3313 u96 96),(R Z6946 u70 70),(R u65 Z69 65)⟩,⟨Z1071,Z4234,Z1071,Z1071⟩,⟨(R u107 Z1827 107),(R Z4969 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z5584,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z3557,(R Z7142 u94 94),Z328⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4536,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2008,Z5203,Z2008,Z2008⟩,⟨(R u120 Z2773 120),(R Z5776 u96 96),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z556 107),Z3759,(R Z7522 u94 94),(R u107 Z556 107)⟩,⟨Z1422,(R Z4745 u8 8),Z1422,Z1422⟩,⟨(R u43 Z2224 43),Z5319,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2971 u26 26),(R Z6316 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z904 u26 26),(R Z3983 u8 8),Z7744,(R Z904 u26 26)⟩,⟨Z1585,(R (R Z4860 u8 8) u96 96),Z1585,Z1585⟩,⟨(R u109 Z2356 109),(R Z5454 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3137 109),Z6805,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z139,Z3373,(R Z6994 u70 70),Z139⟩,⟨Z1105,(R Z4330 u96 96),Z1105,Z1105⟩,⟨Z1867,Z5000,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z5675,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z349,Z3613,Z7407,Z349⟩,⟨Z1306,(R Z4582 u96 96),Z1306,Z1306⟩,⟨(R (R Z2072 u8 8) u56 56),Z5226,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R Z2811 u56 56),Z5797,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z613 u80 80),Z3800,Z7552,(R Z613 u80 80)⟩,⟨(R u90 Z1453 90),(R Z4781 u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2242,Z5360,Z2242,Z2242⟩,⟨(R u43 Z3005 43),(R Z6577 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z962,(R Z4020 u8 8),(R Z7776 u94 94),Z962⟩,⟨Z1616,(R Z4878 u8 8),Z1616,Z1616⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5479,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3181,Z6844,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3252,Z6871,(R u1 Z18 1)⟩,⟨Z1004,Z4074,Z7797,Z1004⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4925,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),Z5521,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z3460,(R Z7026 u70 70),Z189⟩,⟨Z1167,Z4392,Z1167,Z1167⟩,⟨(R u109 Z1925 109),Z5023,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2678,(R Z5716 u96 96),Z2678,Z2678⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3671,Z7451,(R (R Z480 u14 14) u26 26)⟩,⟨Z1371,Z4646,Z1371,Z1371⟩,⟨(R u120 Z2092 120),(R Z5271 u96 96),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z5836,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z3859,(R Z7603 u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1510,(R Z4805 u8 8),Z1510,Z1510⟩,⟨(R u107 Z2278 107),Z5394,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3067,Z6734,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3283,(R (R Z6908 u70 70) u94 94),(R u1 Z37 1)⟩,⟨(R u88 Z1033 88),Z4196,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1779,Z4954,Z1779,Z1779⟩,⟨(R u49 Z2526 49),Z5554,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3517,(R Z7098 u94 94),(R (R Z268 u8 8) u14 14)⟩,⟨Z1186,Z4488,Z1186,Z1186⟩,⟨Z1980,Z5044,Z1980,Z1980⟩,⟨Z2751,(R Z5760 u96 96),Z2751,Z2751⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3715,Z7478,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1404,Z4728,Z1404,Z1404⟩,⟨Z2196,Z5298,Z2196,Z2196⟩,⟨(R u113 Z2937 113),(R Z6044 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z787 16),Z3883,(R Z7702 u94 94),(R u16 Z787 16)⟩,⟨Z1573,(R Z4846 u8 8),Z1573,Z1573⟩,⟨(R u109 Z2324 109),Z5424,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3098,Z6789,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,(R Z6956 u70 70),(R u1 Z89 1)⟩,⟨Z1088,Z4248,Z1088,Z1088⟩,⟨Z1837,Z4974,Z1837,Z1837⟩,⟨Z2574,Z5658,Z2574,Z2574⟩⟩,⟨⟨Z333,Z3579,Z7226,Z333⟩,⟨Z1254,Z4552,Z1254,Z1254⟩,⟨Z2021,Z5211,Z2021,Z2021⟩,⟨Z2777,(R Z5781 u96 96),Z2777,Z2777⟩⟩,⟨⟨Z565,Z3763,Z7530,Z565⟩,⟨Z1432,(R Z4750 u8 8),Z1432,Z1432⟩,⟨(R u107 Z2228 107),Z5324,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2979 90),Z6338,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z908 u26 26),(R Z3995 u8 8),Z7753,(R Z908 u26 26)⟩,⟨Z1589,(R (R Z4865 u8 8) u96 96),Z1589,Z1589⟩,⟨(R u109 Z2360 109),(R Z5464 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),Z6811,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3382,(R Z6998 u70 70),(R Z164 u8 8)⟩,⟨Z1115,Z4346,Z1115,Z1115⟩,⟨Z1878,Z5004,Z1878,Z1878⟩,⟨Z2628,Z5684,Z2628,Z2628⟩⟩,⟨⟨(R u88 Z385 88),Z3617,(R Z7414 u94 94),(R u88 Z385 88)⟩,⟨(R u90 Z1341 90),Z4589,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2076,Z5247,Z2076,Z2076⟩,⟨(R u120 Z2817 120),Z5802,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z617 u80 80),Z3816,Z7557,(R Z617 u80 80)⟩,⟨(R Z1464 u96 96),(R Z4785 u8 8),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u43 Z2246 43),(R Z5373 u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3016 43),(R Z6597 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z971,(R Z4028 u8 8),(R Z7780 u94 94),Z971⟩,⟨(R Z1620 u96 96),(R Z4884 u8 8),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨Z2456,Z5483,Z2456,Z2456⟩,⟨Z3201,(R Z6850 u94 94),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3262,Z6875,(R u65 Z23 65)⟩,⟨(R u88 Z1016 88),(R Z4084 u96 96),Z7814,(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4931,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z5537,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z193,Z3491,(R Z7031 u70 70),Z193⟩,⟨(R Z1173 u24 24),Z4404,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,Z5028,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z5731,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3680,(R Z7455 u94 94),(R u78 Z486 78)⟩,⟨Z1385,Z4664,Z1385,Z1385⟩,⟨Z2097,(R Z5276 u96 96),Z2097,Z2097⟩,⟨(R u120 (R u88 Z2881 88) 120),Z5855,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u16 Z727 16),Z3863,Z7611,(R u16 Z727 16)⟩,⟨(R Z1516 u94 94),(R Z4812 u8 8),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2306 45),Z5402,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3075,Z6743,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3293,(R (R Z6937 u70 70) u94 94),(R u1 Z41 1)⟩,⟨Z1051,Z4212,Z1051,Z1051⟩,⟨Z1784,Z4958,Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z5560,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3524,Z7132,(R Z272 u14 14)⟩,⟨Z1192,Z4508,Z1192,Z1192⟩,⟨(R Z1991 u70 70),Z5049,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2757 u56 56),(R Z5765 u96 96),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u43 Z525 43),Z3722,Z7482,(R u43 Z525 43)⟩,⟨Z1410,(R Z4736 u8 8),Z1410,Z1410⟩,⟨Z2203,Z5305,Z2203,Z2203⟩,⟨Z2949,(R Z6086 u70 70),Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3887,(R Z7733 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,(R Z4850 u8 8),Z1577,Z1577⟩,⟨(R u109 Z2328 109),Z5429,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3102,Z6793,Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z113,Z3326,(R Z6965 u70 70),Z113⟩,⟨Z1093,Z4258,Z1093,Z1093⟩,⟨Z1850,Z4991,Z1850,Z1850⟩,⟨(R u49 Z2587 49),(R Z5665 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z3589,(R Z7261 u94 94),Z340⟩,⟨(R Z1276 u26 26),(R Z4564 u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2046,Z5216,Z2046,Z2046⟩,⟨Z2787,(R Z5788 u96 96),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z582 16),Z3769,(R Z7534 u94 94),(R u16 Z582 16)⟩,⟨(R Z1437 u26 26),(R Z4772 u8 8),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2233 107),Z5333,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2985 90),Z6434,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u90 Z929 90),(R Z4008 u8 8),Z7762,(R u90 Z929 90)⟩,⟨Z1594,(R Z4869 u8 8),Z1594,Z1594⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5468 u96 96),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3153,Z6815,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z173,Z3412,(R (R Z7002 u70 70) u94 94),Z173⟩,⟨Z1128,Z4351,Z1128,Z1128⟩,⟨Z1884,Z5010,Z1884,Z1884⟩,⟨(R Z2651 u56 56),Z5693,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3632,Z7418,(R (R Z401 u70 70) u80 80)⟩,⟨(R u90 Z1348 90),Z4600,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2080,Z5257,Z2080,Z2080⟩,⟨(R u120 Z2821 120),Z5815,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3821,Z7584,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1471,(R Z4790 u8 8),Z1471,Z1471⟩,⟨(R u43 Z2250 43),(R Z5377 u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3033 107),Z6613,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z984,(R Z4032 u8 8),(R Z7784 u94 94),Z984⟩,⟨Z1626,(R Z4889 u8 8),Z1626,Z1626⟩,⟨(R Z2485 u80 80),Z5488,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R Z3208 u94 94),(R Z6854 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3220,Z6859,(R u1 Z4 1)⟩,⟨Z991,(R Z4046 u8 8),(R Z7789 u94 94),Z991⟩,⟨(R u16 Z1637 16),(R Z4896 u8 8),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2495 49),Z5497,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3420,(R (R Z7007 u70 70) u94 94),Z181⟩,⟨Z1160,Z4364,Z1160,Z1160⟩,⟨Z1889,(R Z5015 u96 96),Z1889,Z1889⟩,⟨(R u120 Z2665 120),Z5707,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3641,(R Z7444 u94 94),(R u65 Z437 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4620,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u120 Z2085 120),Z5263,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2867 120),Z5823,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 Z659 109),Z3842,Z7596,(R u109 Z659 109)⟩,⟨Z1489,(R Z4796 u8 8),Z1489,Z1489⟩,⟨(R u107 Z2271 107),Z5383,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3044 107),(R Z6721 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3268,Z6883,(R u65 Z28 65)⟩,⟨(R u88 Z1022 88),Z4100,Z7832,(R u88 Z1022 88)⟩,⟨Z1755,Z4938,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z5545 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3500,Z7068,(R u1 Z206 1)⟩,⟨(R u88 Z1179 88),Z4418,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1956,Z5034,Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z5752,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3691,(R Z7460 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1393,Z4688,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5284,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u120 (R u88 Z2886 88) 120),Z5868,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z772 u80 80),Z3875,Z7626,(R Z772 u80 80)⟩,⟨Z1534,(R Z4823 u8 8),Z1534,Z1534⟩,⟨(R u109 Z2314 109),Z5416,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3085,Z6782,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3302,(R Z6943 u70 70),(R u65 Z63 65)⟩,⟨Z1067,Z4224,Z1067,Z1067⟩,⟨(R u107 Z1815 107),Z4964,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z5578,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3542,(R Z7139 u94 94),Z320⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4524,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1996,Z5193,Z1996,Z1996⟩,⟨Z2768,(R Z5772 u96 96),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z548 107),Z3741,Z7494,(R u107 Z548 107)⟩,⟨Z1419,(R Z4742 u8 8),Z1419,Z1419⟩,⟨(R u43 Z2213 43),Z5316,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2963,Z6310,Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z3974 u8 8),(R Z7738 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1582,(R Z4857 u8 8),Z1582,Z1582⟩,⟨(R u45 Z2334 45),Z5451,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3115 45),Z6801,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,(R Z6986 u70 70),(R u65 Z126 65)⟩,⟨Z1102,Z4302,Z1102,Z1102⟩,⟨Z1862,Z4996,Z1862,Z1862⟩,⟨(R u113 Z2604 113),(R Z5671 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z346,Z3601,Z7403,Z346⟩,⟨(R u90 Z1284 90),(R Z4572 u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2051,Z5223,Z2051,Z2051⟩,⟨(R Z2808 u56 56),Z5794,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z606,Z3795,Z7541,Z606⟩,⟨Z1447,(R Z4777 u8 8),Z1447,Z1447⟩,⟨(R u107 Z2239 107),(R Z5353 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2992 90),Z6566,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z958,(R Z4015 u8 8),(R Z7772 u94 94),Z958⟩,⟨Z1613,(R Z4875 u8 8),Z1613,Z1613⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5475,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3176,Z6840,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3236,Z6868,(R u1 Z12 1)⟩,⟨Z998,Z4062,(R Z7793 u94 94),Z998⟩,⟨(R Z1647 u24 24),(R Z4903 u8 8),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u49 Z2505 49),Z5506,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z3436,(R Z7017 u70 70),Z186⟩,⟨Z1164,(R Z4384 u96 96),Z1164,Z1164⟩,⟨(R u45 Z1899 45),(R Z5020 u96 96),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2672 120),(R Z5711 u96 96),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z459,Z3654,Z7448,Z459⟩,⟨Z1361,Z4632,Z1361,Z1361⟩,⟨(R u120 Z2089 120),(R Z5268 u96 96),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2872 120),Z5829,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z3848,(R Z7600 u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1506,(R Z4802 u8 8),Z1506,Z1506⟩,⟨(R u107 Z2275 107),Z5389,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3057,(R Z6727 u70 70),Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3276,(R (R Z6892 u70 70) u94 94),(R u65 Z34 65)⟩,⟨(R u88 Z1028 88),Z4114,Z7845,(R u88 Z1028 88)⟩,⟨Z1772,Z4947,Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z5550 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3506,Z7078,(R u65 Z237 65)⟩,⟨(R u88 Z1183 88),(R Z4476 u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1965,Z5039,Z1965,Z1965⟩,⟨Z2734,(R Z5756 u96 96),Z2734,Z2734⟩⟩,⟨⟨(R u90 Z501 90),Z3710,Z7474,(R u90 Z501 90)⟩,⟨Z1398,Z4704,Z1398,Z1398⟩,⟨Z2177,Z5290,Z2177,Z2177⟩,⟨(R u113 Z2921 113),Z6006,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z776,Z3880,Z7691,Z776⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z4841 u8 8),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2320 109),(R Z5421 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3093,Z6786,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3317,(R Z6949 u70 70),(R u65 Z70 65)⟩,⟨Z1076,Z4236,Z1076,Z1076⟩,⟨(R u107 Z1828 107),Z4970,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z5585,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z330,Z3559,(R Z7144 u94 94),Z330⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4544,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2017,Z5205,Z2017,Z2017⟩,⟨(R u120 Z2774 120),(R Z5777 u96 96),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u107 Z557 107),Z3760,Z7525,(R u107 Z557 107)⟩,⟨Z1423,(R Z4746 u8 8),Z1423,Z1423⟩,⟨(R u43 Z2225 43),Z5320,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2972 u26 26),Z6326,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z905 u26 26),(R Z3984 u8 8),Z7747,(R Z905 u26 26)⟩,⟨Z1586,(R (R Z4861 u8 8) u96 96),Z1586,Z1586⟩,⟨(R u109 Z2357 109),Z5459,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3139 109),Z6808,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z141,Z3375,(R Z6995 u70 70),Z141⟩,⟨Z1112,(R Z4332 u96 96),Z1112,Z1112⟩,⟨Z1875,Z5001,Z1875,Z1875⟩,⟨(R u113 Z2616 113),Z5677,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z350,Z3614,Z7408,Z350⟩,⟨(R u90 Z1335 90),(R Z4583 u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2073 u8 8) u56 56),Z5227,(R (R Z2073 u8 8) u56 56),(R (R Z2073 u8 8) u56 56)⟩,⟨(R Z2812 u56 56),Z5799,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z614 u80 80),Z3810,Z7553,(R Z614 u80 80)⟩,⟨(R u90 Z1454 90),(R Z4782 u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2243 43),Z5361,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3009 43),(R Z6582 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z967,(R Z4023 u8 8),(R Z7777 u94 94),Z967⟩,⟨Z1617,(R Z4881 u8 8),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5480,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3182,Z6847,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3258,Z6872,(R u65 Z19 65)⟩,⟨Z1005,Z4076,Z7798,Z1005⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4926,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5522 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z190,Z3465,(R Z7027 u70 70),Z190⟩,⟨Z1168,Z4396,Z1168,Z1168⟩,⟨(R u109 Z1930 109),Z5024,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z5718,Z2681,Z2681⟩⟩,⟨⟨(R Z483 u26 26),Z3672,Z7452,(R Z483 u26 26)⟩,⟨Z1381,Z4648,Z1381,Z1381⟩,⟨Z2093,(R Z5272 u96 96),Z2093,Z2093⟩,⟨(R u120 (R u88 Z2876 88) 120),Z5837,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z3860,(R Z7604 u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R Z1513 u94 94),(R Z4808 u8 8),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2294,Z5395,Z2294,Z2294⟩,⟨Z3070,Z6735,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3290 u56 56),(R Z6932 u70 70),(R u1 Z38 1)⟩,⟨(R u88 Z1034 88),Z4200,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1780,Z4955,Z1780,Z1780⟩,⟨(R u49 Z2527 49),Z5556,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3519,Z7102,(R (R Z269 u8 8) u14 14)⟩,⟨Z1187,Z4492,Z1187,Z1187⟩,⟨Z1981,Z5045,Z1981,Z1981⟩,⟨Z2754,(R Z5761 u96 96),Z2754,Z2754⟩⟩,⟨⟨Z512,Z3716,Z7479,Z512⟩,⟨Z1407,Z4732,Z1407,Z1407⟩,⟨Z2199,Z5300,Z2199,Z2199⟩,⟨Z2942,(R Z6062 u70 70),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z796 16),Z3884,(R Z7704 u94 94),(R u16 Z796 16)⟩,⟨Z1574,(R Z4847 u8 8),Z1574,Z1574⟩,⟨(R u109 Z2325 109),Z5425,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3099,Z6790,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3322,(R Z6961 u70 70),(R u1 Z91 1)⟩,⟨Z1089,Z4252,Z1089,Z1089⟩,⟨Z1844,Z4976,Z1844,Z1844⟩,⟨Z2575,Z5662,Z2575,Z2575⟩⟩,⟨⟨Z334,Z3581,(R Z7248 u94 94),Z334⟩,⟨Z1266,(R Z4554 u96 96),Z1266,Z1266⟩,⟨Z2022,(R Z5212 u96 96),Z2022,Z2022⟩,⟨Z2779,(R Z5782 u96 96),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z576 16),Z3764,(R Z7531 u94 94),(R u16 Z576 16)⟩,⟨Z1433,(R Z4768 u8 8),Z1433,Z1433⟩,⟨(R u107 Z2229 107),Z5325,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2982 90),Z6342,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u90 Z920 90),(R Z3996 u8 8),Z7755,(R u90 Z920 90)⟩,⟨Z1590,(R (R Z4866 u8 8) u96 96),Z1590,Z1590⟩,⟨(R u109 Z2361 109),(R Z5465 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3147 109),Z6812,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3384,(R Z6999 u70 70),(R Z166 u8 8)⟩,⟨(R Z1121 u24 24),Z4348,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1879,Z5006,Z1879,Z1879⟩,⟨Z2648,Z5685,Z2648,Z2648⟩⟩,⟨⟨Z386,Z3618,Z7415,Z386⟩,⟨(R u90 Z1342 90),Z4592,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2077,(R Z5248 u96 96),Z2077,Z2077⟩,⟨(R u120 Z2818 120),Z5808,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z618,Z3817,Z7558,Z618⟩,⟨Z1466,(R Z4787 u8 8),Z1466,Z1466⟩,⟨(R u43 Z2247 43),(R Z5374 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3018 43),(R Z6598 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z979,(R Z4029 u8 8),(R Z7781 u94 94),Z979⟩,⟨(R Z1621 u96 96),(R Z4886 u8 8),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2482,Z5485,Z2482,Z2482⟩,⟨Z3205,(R Z6851 u94 94),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3263,Z6877,(R u65 Z24 65)⟩,⟨Z1017,Z4086,Z7821,Z1017⟩,⟨Z1731,Z4932,Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z5541,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z194,Z3493,(R Z7032 u70 70),Z194⟩,⟨(R u88 Z1175 88),Z4410,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1946,Z5029,Z1946,Z1946⟩,⟨(R u113 Z2712 113),Z5736,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3682,(R Z7456 u94 94),(R u90 Z488 90)⟩,⟨Z1387,Z4667,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5278,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z5856,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u16 Z732 16),Z3866,Z7613,(R u16 Z732 16)⟩,⟨(R Z1517 u94 94),(R Z4815 u8 8),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2307 45),Z5409,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3076,(R Z6755 u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z3295 120),(R Z6938 u70 70),(R u1 Z42 1)⟩,⟨Z1056,(R Z4214 u96 96),Z1056,Z1056⟩,⟨(R u43 Z1789 43),Z4959,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z5561,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3525,Z7133,(R (R Z273 u8 8) u14 14)⟩,⟨Z1193,Z4512,Z1193,Z1193⟩,⟨(R Z1992 u70 70),Z5050,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2759,(R Z5766 u96 96),Z2759,Z2759⟩⟩,⟨⟨(R u43 Z531 43),Z3733,Z7483,(R u43 Z531 43)⟩,⟨Z1411,(R Z4737 u8 8),Z1411,Z1411⟩,⟨Z2204,Z5306,Z2204,Z2204⟩,⟨Z2952,(R Z6088 u70 70),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3888,(R Z7734 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,(R Z4851 u8 8),Z1578,Z1578⟩,⟨Z2329,Z5430,Z2329,Z2329⟩,⟨Z3103,Z6796,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,(R Z6966 u70 70),(R u65 Z115 65)⟩,⟨Z1094,(R Z4274 u96 96),Z1094,Z1094⟩,⟨Z1853,(R Z4992 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z5666 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z341,Z3591,(R Z7264 u94 94),Z341⟩,⟨(R Z1278 u26 26),(R Z4568 u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2047,Z5217,Z2047,Z2047⟩,⟨Z2801,Z5789,Z2801,Z2801⟩⟩,⟨⟨Z589,Z3773,(R Z7535 u94 94),Z589⟩,⟨(R Z1439 u26 26),(R Z4773 u8 8),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2234 107),Z5335,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2987 90),(R Z6536 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z932,(R (R Z4009 u8 8) u96 96),Z7765,Z932⟩,⟨Z1609,(R Z4870 u8 8),Z1609,Z1609⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5470 u96 96),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3158,Z6817,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z174,Z3413,(R (R Z7003 u70 70) u94 94),Z174⟩,⟨(R u88 Z1134 88),Z4352,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1885,Z5011,Z1885,Z1885⟩,⟨Z2652,Z5699,Z2652,Z2652⟩⟩,⟨⟨Z406,Z3633,Z7419,Z406⟩,⟨(R u90 Z1349 90),Z4602,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u120 Z2081 120),(R Z5258 u96 96),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2822 120),Z5816,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3823,(R Z7588 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1472,(R Z4791 u8 8),Z1472,Z1472⟩,⟨(R u43 Z2251 43),(R Z5379 u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3035 107),Z6625,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z985,(R Z4039 u8 8),(R Z7785 u94 94),Z985⟩,⟨(R u16 Z1628 16),(R Z4891 u8 8),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2486 u80 80),Z5489,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3209 u94 94),(R Z6855 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3232,Z6863,(R u1 Z5 1)⟩,⟨Z992,(R Z4047 u8 8),(R Z7790 u94 94),Z992⟩,⟨Z1638,(R Z4897 u8 8),Z1638,Z1638⟩,⟨(R u49 Z2496 49),Z5500,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z182,Z3432,(R (R Z7008 u70 70) u94 94),Z182⟩,⟨Z1161,Z4376,Z1161,Z1161⟩,⟨Z1890,(R Z5016 u96 96),Z1890,Z1890⟩,⟨(R u120 Z2666 120),(R Z5708 u96 96),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3649,Z7445,(R u65 Z440 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z4624,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2086,Z5265,Z2086,Z2086⟩,⟨(R u120 Z2869 120),Z5825,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u109 Z660 109),Z3843,(R Z7597 u94 94),(R u109 Z660 109)⟩,⟨Z1490,(R Z4797 u8 8),Z1490,Z1490⟩,⟨(R u107 Z2272 107),Z5385,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3045 107),(R (R Z6722 u70 70) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3270,(R Z6886 u70 70),(R u65 Z29 65)⟩,⟨Z1024,Z4102,Z7836,Z1024⟩,⟨Z1756,Z4940,Z1756,Z1756⟩,⟨(R u113 Z2520 113),(R Z5546 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3501,Z7069,(R u65 Z231 65)⟩,⟨(R u88 Z1180 88),Z4420,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1959,Z5035,Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R Z5753 u96 96),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3694,Z7463,(R u78 Z498 78)⟩,⟨Z1394,Z4690,Z1394,Z1394⟩,⟨Z2155,Z5286,Z2155,Z2155⟩,⟨(R u120 Z2887 120),Z5872,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z773 u80 80),Z3876,Z7628,(R Z773 u80 80)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z4824 u8 8),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2315 109),Z5417,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3087,Z6783,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z3304 120),(R Z6944 u70 70),(R u65 Z64 65)⟩,⟨Z1068,Z4228,Z1068,Z1068⟩,⟨(R u107 Z1818 107),Z4965,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z5579,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3553,(R Z7140 u94 94),(R Z321 u8 8)⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4528,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2003,Z5194,Z2003,Z2003⟩,⟨(R u120 Z2771 120),(R Z5773 u96 96),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u107 Z551 107),Z3756,Z7496,(R u107 Z551 107)⟩,⟨Z1420,(R Z4743 u8 8),Z1420,Z1420⟩,⟨(R u43 Z2222 43),(R Z5317 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2968 u26 26),Z6312,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z883,(R Z3975 u8 8),(R Z7739 u94 94),Z883⟩,⟨Z1583,(R Z4858 u8 8),Z1583,Z1583⟩,⟨(R u45 Z2335 45),Z5452,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3121 45),Z6802,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,(R (R Z6992 u70 70) u94 94),(R u65 Z128 65)⟩,⟨Z1103,Z4326,Z1103,Z1103⟩,⟨Z1863,Z4997,Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z5672,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z347,Z3602,Z7405,Z347⟩,⟨(R u90 Z1286 90),(R Z4580 u96 96),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2054,Z5224,Z2054,Z2054⟩,⟨(R Z2809 u56 56),Z5795,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z611,Z3797,Z7542,Z611⟩,⟨Z1448,(R Z4778 u8 8),Z1448,Z1448⟩,⟨(R u107 Z2240 107),Z5356,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2993,Z6568,Z2993,Z2993⟩⟩,⟨⟨Z959,(R Z4016 u8 8),(R Z7773 u94 94),Z959⟩,⟨Z1614,(R Z4876 u8 8),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5476,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3179,Z6842,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3237,Z6869,(R u1 Z14 1)⟩,⟨Z999,Z4064,(R Z7795 u94 94),Z999⟩,⟨Z1678,Z4922,Z1678,Z1678⟩,⟨(R u113 Z2506 113),Z5507,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z187,Z3437,(R Z7023 u70 70),Z187⟩,⟨Z1165,Z4386,Z1165,Z1165⟩,⟨(R u109 Z1918 109),Z5021,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2673 120),(R Z5712 u96 96),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z463,Z3656,Z7449,Z463⟩,⟨Z1362,Z4640,Z1362,Z1362⟩,⟨Z2090,(R Z5269 u96 96),Z2090,Z2090⟩,⟨(R u120 (R u88 Z2873 88) 120),Z5830,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z3854,(R Z7601 u94 94),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1507,(R (R Z4803 u8 8) u96 96),Z1507,Z1507⟩,⟨(R u107 Z2276 107),Z5391,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3063,(R Z6730 u70 70),Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z35,Z3277,(R Z6897 u70 70),Z35⟩,⟨Z1031,Z4116,Z7851,Z1031⟩,⟨Z1775,Z4949,Z1775,Z1775⟩,⟨(R u49 Z2524 49),Z5551,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3510,(R Z7086 u94 94),(R u65 Z239 65)⟩,⟨(R u88 Z1184 88),Z4480,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1970,Z5040,Z1970,Z1970⟩,⟨Z2742,(R Z5758 u96 96),Z2742,Z2742⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3712,Z7475,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1400,Z4708,Z1400,Z1400⟩,⟨Z2178,Z5291,Z2178,Z2178⟩,⟨(R u113 Z2924 113),Z6008,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z783 16),Z3881,(R Z7699 u94 94),(R u16 Z783 16)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z4843 u8 8),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2321 109),Z5422,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3094,Z6787,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3318,(R (R Z6950 u70 70) u94 94),(R u65 Z71 65)⟩,⟨Z1078,Z4244,Z1078,Z1078⟩,⟨(R u107 Z1830 107),Z4971,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),Z5586,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3572,Z7147,Z331⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4546,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2018,Z5208,Z2018,Z2018⟩,⟨(R u120 Z2775 120),(R Z5778 u96 96),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u107 Z558 107),Z3761,Z7526,(R u107 Z558 107)⟩,⟨Z1430,(R Z4748 u8 8),Z1430,Z1430⟩,⟨(R u107 Z2226 107),Z5321,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2973,Z6334,Z2973,Z2973⟩⟩,⟨⟨Z906,(R Z3986 u8 8),Z7748,Z906⟩,⟨Z1587,(R (R Z4862 u8 8) u96 96),Z1587,Z1587⟩,⟨(R u109 Z2358 109),Z5462,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3141 109),(R Z6809 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z161,Z3378,(R Z6996 u70 70),Z161⟩,⟨Z1113,Z4337,Z1113,Z1113⟩,⟨Z1876,(R Z5002 u96 96),Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z5681,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z351,Z3615,Z7410,Z351⟩,⟨(R u90 Z1336 90),(R Z4584 u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2074 u8 8) u56 56),Z5230,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨(R u120 Z2815 120),Z5800,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z615,Z3811,Z7555,Z615⟩,⟨(R u90 Z1455 90),(R Z4783 u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2244 43),Z5362,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),(R Z6586 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z969,(R Z4024 u8 8),(R Z7778 u94 94),Z969⟩,⟨Z1618,(R Z4882 u8 8),Z1618,Z1618⟩,⟨Z2435,Z5481,Z2435,Z2435⟩,⟨Z3184,(R Z6848 u94 94),Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3260,Z6873,(R u65 Z20 65)⟩,⟨Z1009,Z4080,Z7802,Z1009⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4928,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),Z5527,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z191,Z3488,(R Z7029 u70 70),Z191⟩,⟨(R Z1169 u24 24),Z4400,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1931 109),Z5026,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z5720,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3674,(R Z7453 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1382,Z4652,Z1382,Z1382⟩,⟨(R u120 Z2094 120),(R Z5274 u96 96),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z5845,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z3861,Z7607,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R Z1514 u94 94),(R Z4810 u8 8),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2299 45),Z5396,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3073,(R Z6739 u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3291,(R Z6933 u70 70),(R u1 Z39 1)⟩,⟨Z1039,Z4206,Z1039,Z1039⟩,⟨Z1781,(R Z4956 u96 96),Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z5558,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3521,Z7103,(R Z270 u8 8)⟩,⟨Z1190,Z4494,Z1190,Z1190⟩,⟨Z1986,Z5046,Z1986,Z1986⟩,⟨(R Z2755 u56 56),(R Z5762 u96 96),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),Z3718,Z7480,(R u43 Z519 43)⟩,⟨Z1408,(R Z4734 u8 8),Z1408,Z1408⟩,⟨Z2201,Z5301,Z2201,Z2201⟩,⟨Z2946,(R (R Z6066 u70 70) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3885,Z7708,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,(R Z4848 u8 8),Z1575,Z1575⟩,⟨(R u109 Z2326 109),Z5426,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3100,Z6791,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3324,(R (R Z6962 u70 70) u94 94),(R u1 Z100 1)⟩,⟨Z1090,Z4254,Z1090,Z1090⟩,⟨Z1847,Z4977,Z1847,Z1847⟩,⟨(R u49 Z2576 49),(R Z5663 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z335,Z3582,(R Z7258 u94 94),Z335⟩,⟨Z1267,(R Z4556 u96 96),Z1267,Z1267⟩,⟨Z2043,Z5213,Z2043,Z2043⟩,⟨Z2780,(R Z5786 u96 96),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z577 16),Z3765,(R Z7532 u94 94),(R u16 Z577 16)⟩,⟨(R Z1434 u26 26),(R Z4769 u8 8),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2230 107),Z5326,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2983,(R Z6416 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u90 Z924 90),(R Z4003 u8 8),Z7758,(R u90 Z924 90)⟩,⟨Z1591,(R (R Z4867 u8 8) u96 96),Z1591,Z1591⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5466 u96 96),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3150 109),Z6813,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3388,(R Z7000 u70 70),(R Z167 u8 8)⟩,⟨(R u88 Z1122 88),Z4349,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1881,Z5007,Z1881,Z1881⟩,⟨(R Z2649 u56 56),Z5686,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u88 Z389 88),Z3619,Z7416,(R u88 Z389 88)⟩,⟨(R u90 Z1343 90),Z4594,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u120 Z2078 120),Z5250,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2819 120),Z5809,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u45 Z634 45),Z3818,Z7561,(R u45 Z634 45)⟩,⟨Z1467,(R Z4788 u8 8),Z1467,Z1467⟩,⟨(R u43 Z2248 43),(R Z5375 u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3028 107),(R Z6599 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z981,(R Z4030 u8 8),(R Z7782 u94 94),Z981⟩,⟨(R Z1622 u96 96),(R Z4887 u8 8),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R Z2483 u80 80),Z5486,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3206 u94 94),(R Z6852 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3264,Z6878,(R u65 Z25 65)⟩,⟨Z1018,Z4088,Z7822,Z1018⟩,⟨Z1742,Z4934,Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R Z5542 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3495,(R Z7033 u70 70),(R u1 Z195 1)⟩,⟨(R u88 Z1176 88),Z4412,(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1949,Z5030,Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z5738,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3683,(R Z7457 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1388,Z4668,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5280,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 Z2883 120),Z5862,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z750,Z3868,Z7617,Z750⟩,⟨Z1521,(R (R Z4816 u8 8) u96 96),Z1521,Z1521⟩,⟨(R u45 Z2309 45),Z5410,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3077,Z6758,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3296,(R Z6940 u70 70),(R u1 Z43 1)⟩,⟨Z1063,(R Z4216 u96 96),Z1063,Z1063⟩,⟨(R u43 Z1792 43),Z4960,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),Z5564,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3531,Z7136,Z300⟩,⟨Z1194,(R Z4514 u96 96),Z1194,Z1194⟩,⟨(R Z1993 u70 70),Z5054,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2762 120),(R Z5767 u96 96),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3735,Z7485,(R u107 Z542 107)⟩,⟨Z1412,(R Z4739 u8 8),Z1412,Z1412⟩,⟨Z2205,Z5310,Z2205,Z2205⟩,⟨Z2957,(R Z6098 u70 70),Z2957,Z2957⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z3895 u8 8),(R Z7735 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,(R Z4852 u8 8),Z1579,Z1579⟩,⟨(R u45 Z2330 45),(R Z5444 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3104,(R Z6797 u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3340,(R Z6967 u70 70),(R u65 Z116 65)⟩,⟨Z1095,(R Z4276 u96 96),Z1095,Z1095⟩,⟨Z1856,Z4993,Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R Z5667 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,Z3596,Z7398,Z343⟩,⟨(R Z1279 u26 26),(R Z4569 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2048,Z5219,Z2048,Z2048⟩,⟨Z2803,Z5790,Z2803,Z2803⟩⟩,⟨⟨Z593,Z3774,(R Z7536 u94 94),Z593⟩,⟨(R u90 Z1441 90),(R (R Z4774 u8 8) u96 96),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2236 107),Z5337,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2988 90),Z6540,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z936,(R (R Z4010 u8 8) u96 96),Z7767,Z936⟩,⟨Z1610,(R Z4871 u8 8),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5471 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3169,(R Z6830 u94 94),Z3169,Z3169⟩⟩⟩,⟨⟨⟨Z175,Z3415,(R (R Z7004 u70 70) u94 94),Z175⟩,⟨(R (R Z1146 u70 70) u94 94),Z4358,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1886,(R Z5012 u96 96),Z1886,Z1886⟩,⟨(R u120 Z2659 120),Z5700,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3635,Z7420,(R u1 Z414 1)⟩,⟨(R u90 Z1353 90),Z4604,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2082,Z5259,Z2082,Z2082⟩,⟨(R u120 Z2823 120),Z5817,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3824,Z7589,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1473,(R Z4792 u8 8),Z1473,Z1473⟩,⟨(R u43 Z2252 43),(R Z5380 u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3037 107),Z6628,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z986,(R Z4040 u8 8),(R Z7786 u94 94),Z986⟩,⟨Z1629,(R Z4892 u8 8),Z1629,Z1629⟩,⟨(R u49 Z2490 49),Z5492,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3210 u94 94),Z6856,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3234,Z6864,(R u1 Z8 1)⟩,⟨Z993,(R Z4048 u8 8),(R Z7791 u94 94),Z993⟩,⟨(R u16 Z1641 16),(R Z4901 u8 8),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2499 49),Z5501,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z184,Z3433,(R Z7012 u70 70),Z184⟩,⟨Z1162,Z4380,Z1162,Z1162⟩,⟨(R u45 Z1892 45),(R Z5018 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2669,(R Z5709 u96 96),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z449 65),Z3652,Z7446,(R u65 Z449 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z4626,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u120 Z2087 120),Z5266,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z5826,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u109 Z663 109),Z3845,(R Z7598 u94 94),(R u109 Z663 109)⟩,⟨Z1503,(R Z4798 u8 8),Z1503,Z1503⟩,⟨(R u107 Z2273 107),Z5387,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3047,(R Z6724 u70 70),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3271,(R Z6888 u70 70),(R u65 Z30 65)⟩,⟨(R u88 Z1026 88),Z4104,Z7842,(R u88 Z1026 88)⟩,⟨Z1768,(R Z4942 u96 96),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R Z5548 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3503,Z7072,(R u65 Z232 65)⟩,⟨(R u88 Z1181 88),Z4472,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1962,Z5036,Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R Z5754 u96 96),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3707,Z7464,(R u90 Z499 90)⟩,⟨Z1395,Z4692,Z1395,Z1395⟩,⟨Z2175,Z5287,Z2175,Z2175⟩,⟨Z2893,(R Z5994 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z774 u80 80),Z3878,Z7629,(R Z774 u80 80)⟩,⟨(R Z1541 u26 26),(R Z4825 u8 8),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2316 109),Z5419,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3091,(R Z6784 u94 94),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z3307 120),(R Z6945 u70 70),(R u65 Z65 65)⟩,⟨Z1070,Z4232,Z1070,Z1070⟩,⟨(R u107 Z1819 107),Z4967,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z5580,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3555,(R Z7141 u94 94),(R Z323 u8 8)⟩,⟨(R u88 Z1239 88),Z4532,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2006,Z5201,Z2006,Z2006⟩,⟨(R u120 Z2772 120),(R Z5774 u96 96),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u107 Z554 107),Z3758,Z7497,(R u107 Z554 107)⟩,⟨Z1421,(R Z4744 u8 8),Z1421,Z1421⟩,⟨(R u43 Z2223 43),Z5318,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2970 u26 26),(R Z6314 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z899,(R Z3976 u8 8),(R Z7740 u94 94),Z899⟩,⟨Z1584,(R (R Z4859 u8 8) u96 96),Z1584,Z1584⟩,⟨(R u45 Z2337 45),Z5453,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3134 109),Z6803,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3372,(R Z6993 u70 70),(R u65 Z130 65)⟩,⟨Z1104,Z4328,Z1104,Z1104⟩,⟨Z1866,Z4999,Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z5673,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z348,Z3609,Z7406,Z348⟩,⟨(R u90 Z1287 90),(R Z4581 u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2060,(R Z5225 u96 96),Z2060,Z2060⟩,⟨(R Z2810 u56 56),Z5796,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z612 u80 80),Z3799,Z7547,(R Z612 u80 80)⟩,⟨Z1449,(R Z4779 u8 8),Z1449,Z1449⟩,⟨(R u107 Z2241 107),Z5358,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R Z6572 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z960,(R Z4019 u8 8),(R Z7775 u94 94),Z960⟩,⟨Z1615,(R Z4877 u8 8),Z1615,Z1615⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5478,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3180,Z6843,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3250,Z6870,(R u1 Z16 1)⟩,⟨Z1003,Z4068,(R Z7796 u94 94),Z1003⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4923,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z5508,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z188,Z3447,(R Z7025 u70 70),Z188⟩,⟨Z1166,Z4388,Z1166,Z1166⟩,⟨(R u109 Z1924 109),Z5022,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R Z5715 u96 96),Z2674,Z2674⟩⟩,⟨⟨Z474,Z3658,Z7450,Z474⟩,⟨Z1365,Z4644,Z1365,Z1365⟩,⟨(R u120 Z2091 120),(R Z5270 u96 96),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2874 120),Z5831,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3858,(R Z7602 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1509,(R Z4804 u8 8),Z1509,Z1509⟩,⟨(R u107 Z2277 107),Z5392,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3065,Z6733,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3280,(R Z6900 u70 70),(R u1 Z36 1)⟩,⟨(R u88 Z1032 88),Z4120,Z7852,(R u88 Z1032 88)⟩,⟨Z1778,Z4952,Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z5552,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3512,Z7091,(R Z244 u70 70)⟩,⟨Z1185,Z4484,Z1185,Z1185⟩,⟨Z1975,Z5042,Z1975,Z1975⟩,⟨Z2743,(R Z5759 u96 96),Z2743,Z2743⟩⟩,⟨⟨(R u78 Z503 78),Z3713,Z7477,(R u78 Z503 78)⟩,⟨Z1403,Z4724,Z1403,Z1403⟩,⟨Z2195,Z5295,Z2195,Z2195⟩,⟨(R u113 Z2928 113),(R Z6042 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z784 16),Z3882,(R Z7701 u94 94),(R u16 Z784 16)⟩,⟨Z1572,(R Z4844 u8 8),Z1572,Z1572⟩,⟨(R u109 Z2323 109),Z5423,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3097,Z6788,Z3097,Z3097⟩⟩⟩,⟨⟨⟨Z88,Z3319,(R Z6955 u70 70),Z88⟩,⟨Z1083,Z4246,Z1083,Z1083⟩,⟨Z1833,Z4973,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z5653 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z3575,(R Z7218 u94 94),Z332⟩,⟨(R (R u88 Z1248 88) u96 96),Z4548,(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z2020,Z5210,Z2020,Z2020⟩,⟨(R u120 Z2776 120),(R Z5780 u96 96),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z559,Z3762,Z7527,Z559⟩,⟨Z1431,(R Z4749 u8 8),Z1431,Z1431⟩,⟨(R u107 Z2227 107),Z5322,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2976 90),Z6336,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z907 u26 26),(R Z3992 u8 8),Z7750,(R Z907 u26 26)⟩,⟨Z1588,(R (R Z4863 u8 8) u96 96),Z1588,Z1588⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5463,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3143 109),Z6810,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3380,(R Z6997 u70 70),(R Z162 u8 8)⟩,⟨Z1114,Z4338,Z1114,Z1114⟩,⟨Z1877,Z5003,Z1877,Z1877⟩,⟨Z2626,Z5682,Z2626,Z2626⟩⟩,⟨⟨Z352,Z3616,Z7413,Z352⟩,⟨(R u90 Z1337 90),(R Z4588 u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2075 u8 8) u56 56),Z5234,(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u120 Z2816 120),Z5801,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z616 u80 80),Z3813,Z7556,(R Z616 u80 80)⟩,⟨Z1459,(R Z4784 u8 8),Z1459,Z1459⟩,⟨(R u43 Z2245 43),Z5368,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3015 43),(R Z6588 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z970,(R Z4026 u8 8),(R Z7779 u94 94),Z970⟩,⟨(R Z1619 u96 96),(R Z4883 u8 8),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u16 Z2455 16),Z5482,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3189,(R Z6849 u94 94),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3261,Z6874,(R u65 Z21 65)⟩,⟨(R Z1010 u24 24),(R Z4082 u96 96),Z7803,(R Z1010 u24 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4929,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R Z5532 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z192,Z3489,(R Z7030 u70 70),Z192⟩,⟨(R Z1172 u24 24),Z4402,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1939,Z5027,Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z5726,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3675,(R Z7454 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1383,Z4656,Z1383,Z1383⟩,⟨(R u120 Z2095 120),(R Z5275 u96 96),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u120 Z2880 120),Z5854,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z724,Z3862,Z7608,Z724⟩,⟨(R Z1515 u94 94),(R Z4811 u8 8),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2300 45),Z5400,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3074,Z6742,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u120 Z3292 120),(R Z6936 u70 70),(R u1 Z40 1)⟩,⟨Z1044,Z4208,Z1044,Z1044⟩,⟨Z1782,Z4957,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z5559,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3522,(R Z7128 u94 94),(R (R Z271 u8 8) u14 14)⟩,⟨Z1191,Z4496,Z1191,Z1191⟩,⟨Z1990,Z5048,Z1990,Z1990⟩,⟨(R Z2756 u56 56),(R Z5763 u96 96),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u43 Z522 43),Z3719,Z7481,(R u43 Z522 43)⟩,⟨Z1409,(R Z4735 u8 8),Z1409,Z1409⟩,⟨Z2202,Z5304,Z2202,Z2202⟩,⟨Z2947,(R (R Z6068 u70 70) u94 94),Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3886,Z7719,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1576,(R (R Z4849 u8 8) u96 96),Z1576,Z1576⟩,⟨(R u109 Z2327 109),Z5428,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3101,Z6792,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3325,(R Z6963 u70 70),(R u1 Z104 1)⟩,⟨Z1091,Z4256,Z1091,Z1091⟩,⟨Z1849,Z4978,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z5664 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z336,Z3585,(R Z7259 u94 94),Z336⟩,⟨(R Z1275 u26 26),(R Z4560 u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2044,Z5214,Z2044,Z2044⟩,⟨Z2785,(R Z5787 u96 96),Z2785,Z2785⟩⟩,⟨⟨Z579,Z3767,(R Z7533 u94 94),Z579⟩,⟨(R Z1435 u26 26),(R Z4770 u8 8),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2232 107),(R Z5330 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2984,Z6417,Z2984,Z2984⟩⟩,⟨⟨(R u90 Z926 90),(R Z4007 u8 8),Z7759,(R u90 Z926 90)⟩,⟨Z1592,(R Z4868 u8 8),Z1592,Z1592⟩,⟨(R u109 Z2363 109),(R Z5467 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3151 109),Z6814,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z172,Z3390,(R (R Z7001 u70 70) u94 94),Z172⟩,⟨(R u88 Z1125 88),Z4350,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1882,Z5009,Z1882,Z1882⟩,⟨(R Z2650 u56 56),Z5688,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u88 Z398 88),Z3620,Z7417,(R u88 Z398 88)⟩,⟨(R u90 Z1347 90),Z4596,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2079,Z5253,Z2079,Z2079⟩,⟨(R u120 Z2820 120),Z5810,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z639 u14 14),Z3820,Z7563,(R Z639 u14 14)⟩,⟨Z1468,(R (R Z4789 u8 8) u96 96),Z1468,Z1468⟩,⟨(R u43 Z2249 43),(R Z5376 u96 96),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3031 107),(R Z6600 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z983,(R Z4031 u8 8),(R Z7783 u94 94),Z983⟩,⟨(R Z1623 u96 96),(R Z4888 u8 8),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R Z2484 u80 80),Z5487,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3207 u94 94),(R Z6853 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3265,Z6879,(R u65 Z26 65)⟩,⟨(R u88 Z1020 88),Z4092,Z7826,(R u88 Z1020 88)⟩,⟨Z1745,Z4935,Z1745,Z1745⟩,⟨(R u113 Z2516 113),(R Z5543 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3496,(R Z7035 u70 70),(R u1 Z199 1)⟩,⟨(R u88 Z1177 88),Z4414,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1953,Z5031,Z1953,Z1953⟩,⟨(R u113 Z2718 113),Z5745,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3684,(R Z7458 u94 94),(R u78 Z492 78)⟩,⟨Z1391,Z4672,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5282,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z5866,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z764,Z3873,Z7619,Z764⟩,⟨Z1523,(R Z4820 u8 8),Z1523,Z1523⟩,⟨(R u45 Z2312 45),Z5411,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3078,Z6779,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z3298 120),(R Z6941 u70 70),(R u1 Z44 1)⟩,⟨Z1064,Z4218,Z1064,Z1064⟩,⟨(R u43 Z1793 43),Z4961,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),Z5567,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z315,Z3536,(R Z7137 u94 94),Z315⟩,⟨(R u88 Z1228 88),(R Z4516 u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1994 u70 70),Z5055,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2763 120),(R Z5768 u96 96),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3737,Z7488,(R u107 Z545 107)⟩,⟨Z1413,(R Z4740 u8 8),Z1413,Z1413⟩,⟨Z2206,Z5313,Z2206,Z2206⟩,⟨Z2958,Z6110,Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3898,(R Z7736 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,(R Z4853 u8 8),Z1580,Z1580⟩,⟨(R u45 Z2331 45),Z5446,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z6798,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,(R Z6970 u70 70),(R u65 Z117 65)⟩,⟨Z1100,Z4294,Z1100,Z1100⟩,⟨Z1858,Z4994,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z5669 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z344,Z3598,Z7401,Z344⟩,⟨(R u90 Z1281 90),(R Z4570 u96 96),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2049,Z5220,Z2049,Z2049⟩,⟨Z2806,Z5791,Z2806,Z2806⟩⟩,⟨⟨Z599,Z3793,(R Z7538 u94 94),Z599⟩,⟨(R u90 Z1442 90),(R Z4775 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2237 107),Z5338,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2990 90),Z6545,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z941,(R (R Z4011 u8 8) u96 96),(R Z7769 u94 94),Z941⟩,⟨Z1611,(R Z4873 u8 8),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5472 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3171,Z6833,Z3171,Z3171⟩⟩⟩,⟨⟨⟨Z176,Z3417,(R (R Z7005 u70 70) u94 94),Z176⟩,⟨Z1148,Z4360,Z1148,Z1148⟩,⟨Z1887,(R Z5013 u96 96),Z1887,Z1887⟩,⟨(R u120 Z2660 120),Z5701,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3637,Z7422,(R u1 Z417 1)⟩,⟨(R (R u90 Z1354 90) u94 94),Z4612,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u120 Z2083 120),Z5260,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2833,Z5821,Z2833,Z2833⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3825,Z7592,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1477,(R Z4793 u8 8),Z1477,Z1477⟩,⟨(R u107 Z2269 107),(R Z5381 u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3041 107),Z6652,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z988,(R Z4043 u8 8),(R Z7787 u94 94),Z988⟩,⟨(R u16 Z1631 16),(R Z4893 u8 8),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2491 49),Z5494,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3211,Z6857,Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38923 ok38923)
