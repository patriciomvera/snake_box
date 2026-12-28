import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s24388 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217431) (lf 3589) (lf 3589)) (node (lf 6589011471) (lf 16513913380894) (lf 6589011471) (lf 6589011471)) (node (lf 100933) (lf 17074675576944) (lf 100933) (lf 100933)) (node (lf 8742248285049000) (lf 6627328632320038) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 27829026447) (lf 26213939230) (lf 27829026447) (lf 27829026447)) (node (lf 63275697) (lf 17067426214956) (lf 63275697) (lf 63275697)) (node (lf 15187877449) (lf 14525355555882) (lf 15187877449) (lf 15187877449)) (node (lf 29663793) (lf 8316592164207664) (lf 29663793) (lf 29663793))) (node (node (lf 49100435) (lf 51181644) (lf 49100435) (lf 49100435)) (node (lf 16255315481) (lf 15416549752878) (lf 16255315481) (lf 16255315481)) (node (lf 56994457) (lf 6696731277808648) (lf 56994457) (lf 56994457)) (lf 32827965)) (node (node (lf 14105727527) (lf 16513104910360) (lf 14105727527) (lf 14105727527)) (node (lf 8740695599) (lf 8742242753765440) (lf 8740695599) (lf 8740695599)) (node (lf 124651) (lf 6486038971179028) (lf 124651) (lf 124651)) (lf 202023))) (node (node (node (lf 18092549) (lf 200045) (lf 18092549) (lf 18092549)) (node (lf 14910508559) (lf 11979770059816) (lf 14910508559) (lf 14910508559)) (node (lf 60657287) (lf 16385201724424) (lf 60657287) (lf 60657287)) (node (lf 16806894125) (lf 8177090283216934) (lf 16806894125) (lf 16806894125))) (node (node (lf 47001235) (lf 12805219316782) (lf 47001235) (lf 47001235)) (node (lf 8527424342803602) (lf 16521157978156) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 63292113) (lf 15972895346736) (lf 63292113) (lf 63292113)) (node (lf 16593130201264) (lf 8316455798995000) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 25443865) (lf 17074693664880) (lf 25443865) (lf 25443865)) (node (lf 50688665) (lf 8741141899952182) (lf 50688665) (lf 50688665)) (node (lf 128733) (lf 6697968228399112) (lf 128733) (lf 128733)) (lf 33342017)) (node (node (lf 22726658697) (lf 6555859302240286) (lf 22726658697) (lf 22726658697)) (node (lf 25954186935) (lf 15420039413832) (lf 25954186935) (lf 25954186935)) (node (lf 30722597) (lf 8314941286140964) (lf 30722597) (lf 30722597)) (lf 197939))) (node (node (node (lf 43855495) (lf 211867) (lf 43855495) (lf 43855495)) (node (lf 25681548943) (lf 8739490753450024) (lf 25681548943) (lf 25681548943)) (node (lf 7614145052117128) (lf 15346766466084) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6597218146260130862) (lf 8386547786739754) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 14433815) (lf 15419383005238) (lf 14433815) (lf 14433815)) (node (lf 49629845) (lf 7893829671742510) (lf 49629845) (lf 49629845)) (node (lf 8600134121530516) (lf 16385215355964) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17075377129684) (lf 8319479992864828) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 5263725831013024772) (lf 6766964731039768) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 5660817894048289818) (lf 15418159841338) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 32815693) (lf 8599298724896776) (lf 32815693) (lf 32815693)) (lf 206083)) (node (node (lf 6486041818646664) (lf 8456227726056478) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8740698681) (lf 30097326156) (lf 8740698681) (lf 8740698681)) (node (lf 61197991) (lf 8315628480913444) (lf 61197991) (lf 61197991)) (lf 205117))) (node (node (node (lf 52777609) (lf 26212341784) (lf 52777609) (lf 52777609)) (node (lf 8737020457) (lf 17065011376168) (lf 8737020457) (lf 8737020457)) (node (lf 14919441935) (lf 15348109172774) (lf 14919441935) (lf 14919441935)) (node (lf 15195757105) (lf 6626917657633840) (lf 15195757105) (lf 15195757105))) (node (node (lf 14955017) (lf 16518897262656) (lf 14955017) (lf 14955017)) (node (lf 25684176563) (lf 7261747920015406) (lf 25684176563) (lf 25684176563)) (node (lf 126687) (lf 7328538151626760) (lf 126687) (lf 126687)) (node (lf 33484559033) (lf 8601232533936208) (lf 33484559033) (lf 33484559033))) (node (node (lf 24606232199) (lf 6768201681630232) (lf 24606232199) (lf 24606232199)) (node (lf 96829) (lf 25802348608) (lf 96829) (lf 96829)) (node (lf 30257295568) (lf 6909075267811342) (lf 30257295568) (lf 30257295568)) (lf 205077)) (node (node (lf 31452649122) (lf 13215378472990) (lf 31452649122) (lf 31452649122)) (node (lf 17068593) (lf 8459670947676244) (lf 17068593) (lf 17068593)) (node (lf 33483510503) (lf 8177090014781476) (lf 33483510503) (lf 33483510503)) (lf 216397)))) (node (node (node (node (lf 34311) (lf 215387) (lf 34311) (lf 34311)) (node (lf 14911036967) (lf 14591099689000) (lf 14911036967) (lf 14911036967)) (node (lf 5840188786643076100) (lf 15346490689544) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29152811) (lf 8386547249868838) (lf 29152811) (lf 29152811))) (node (node (lf 107151) (lf 15415754145832) (lf 107151) (lf 107151)) (node (lf 15450533427) (lf 17068231524396) (lf 15450533427) (lf 15450533427)) (node (lf 15192072781) (lf 15971283161130) (lf 15192072781) (lf 15192072781)) (node (lf 32409244369) (lf 8388197859500080) (lf 32409244369) (lf 32409244369))) (node (node (lf 113301) (lf 27700033614) (lf 113301) (lf 113301)) (node (lf 10985779033828376) (lf 17065816682542) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 65385161) (lf 6486037360566280) (lf 65385161) (lf 65385161)) (lf 33353327)) (node (node (lf 7663276581) (lf 8459662894612504) (lf 7663276581) (lf 7663276581)) (node (lf 17062723119) (lf 17068233125952) (lf 17062723119) (lf 17062723119)) (node (lf 124579) (lf 8316176089247764) (lf 124579) (lf 124579)) (lf 197931))) (node (node (node (lf 69127) (lf 205711) (lf 69127) (lf 69127)) (node (lf 23802500775) (lf 12529525877800) (lf 23802500775) (lf 23802500775)) (node (lf 14114132549) (lf 15347297571854) (lf 14114132549) (lf 14114132549)) (node (lf 32274502884) (lf 6697148158074922) (lf 32274502884) (lf 32274502884))) (node (node (lf 18977855382532) (lf 26218108974) (lf 18977855382532) (lf 18977855382532)) (node (lf 49637029) (lf 16522768597036) (lf 49637029) (lf 49637029)) (node (lf 108227) (lf 15349991373874) (lf 108227) (lf 108227)) (node (lf 65922739) (lf 6909218880781372) (lf 65922739) (lf 65922739))) (node (node (lf 83491) (lf 33337179256) (lf 83491) (lf 83491)) (node (lf 65368729) (lf 16517134606390) (lf 65368729) (lf 65368729)) (node (lf 114331) (lf 8316449356544008) (lf 114331) (lf 114331)) (lf 32825953)) (node (node (lf 31319216807) (lf 11978407434270) (lf 31319216807) (lf 31319216807)) (node (lf 25954184863) (lf 17069306343496) (lf 25954184863) (lf 25954184863)) (node (lf 61196997) (lf 6696735035905060) (lf 61196997) (lf 61196997)) (lf 210231))) (node (node (node (lf 9808654857) (lf 219519) (lf 9808654857) (lf 9808654857)) (node (lf 32128196263) (lf 8458428091505704) (lf 32128196263) (lf 32128196263)) (node (lf 8177645701662856) (lf 15348108648484) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32409245359) (lf 8175716430542890) (lf 32409245359) (lf 32409245359))) (node (node (lf 48050839) (lf 13426116558906) (lf 48050839) (lf 48050839)) (node (lf 12944004434068) (lf 6768204634420270) (lf 12944004434068) (lf 12944004434068)) (node (lf 36375) (lf 16247776925758) (lf 36375) (lf 36375)) (node (lf 65400563) (lf 8601229849581628) (lf 65400563) (lf 65400563))) (node (node (lf 30645766818) (lf 8455814603886616) (lf 30645766818) (lf 30645766818)) (node (lf 25684698795) (lf 17067427295290) (lf 25684698795) (lf 25684698795)) (node (lf 48719) (lf 6625951021549582) (lf 48719) (lf 48719)) (lf 222127)) (node (node (lf 8175442375035016) (lf 6556821374921758) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 17071673) (lf 32245342284) (lf 17071673) (lf 17071673)) (node (lf 60657319) (lf 6908803342692388) (lf 60657319) (lf 60657319)) (lf 202053))) (node (node (node (lf 10615537167) (lf 26212366360) (lf 10615537167) (lf 10615537167)) (node (lf 5480322201191733288) (lf 12805191785516) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 6020685853485732878) (lf 15350793537574) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29679185) (lf 6908804953305136) (lf 29679185) (lf 29679185))) (node (node (lf 12664958429320) (lf 25812597824) (lf 12664958429320) (lf 12664958429320)) (node (lf 25683650215) (lf 13767282298926) (lf 25683650215) (lf 25683650215)) (node (lf 126615) (lf 6203737748031496) (lf 126615) (lf 126615)) (lf 17144231342264)) (node (node (lf 6415535501558918) (lf 7050088977301528) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 21723960603692) (lf 8458431312731200) (lf 21723960603692) (lf 21723960603692)) (node (lf 54887) (lf 8386956345506830) (lf 54887) (lf 54887)) (lf 215327)) (node (node (lf 8200149547) (lf 15414394394654) (lf 8200149547) (lf 8200149547)) (node (lf 25953661617) (lf 16521161138260) (lf 25953661617) (lf 25953661617)) (node (lf 33483510501) (lf 8390120394250276) (lf 33483510501) (lf 33483510501)) (lf 216399)))) (node (node (node (node (lf 75399) (lf 204131) (lf 75399) (lf 75399)) (node (lf 8468059687) (lf 22581631016) (lf 8468059687) (lf 8468059687)) (node (lf 30654171842) (lf 15348101308424) (lf 30654171842) (lf 30654171842)) (node (lf 62248619) (lf 8175715893671974) (lf 62248619) (lf 62248619))) (node (node (lf 90761) (lf 26216560680) (lf 90761) (lf 90761)) (node (lf 10774259677545490) (lf 17069305270316) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 30253883081) (lf 16383600024618) (lf 30253883081) (lf 30253883081)) (node (lf 32408720049) (lf 8601228238968880) (lf 32408720049) (lf 32408720049))) (node (node (lf 5155429569463331854) (lf 17070935568468) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 48590505) (lf 7894105623393334) (lf 48590505) (lf 48590505)) (node (lf 47691) (lf 8174887233413128) (lf 47691) (lf 47691)) (lf 33356401)) (node (node (lf 14107824677) (lf 8742237385056280) (lf 14107824677) (lf 14107824677)) (node (lf 17062196791) (lf 16519547361352) (lf 17062196791) (lf 17062196791)) (node (lf 28627557) (lf 8317825356701716) (lf 28627557) (lf 28627557)) (lf 216367))) (node (node (node (lf 10231303) (lf 200053) (lf 10231303) (lf 10231303)) (node (lf 25682075303) (lf 12804404311080) (lf 25682075303) (lf 25682075303)) (node (lf 14116229641) (lf 15349981936654) (lf 14116229641) (lf 14116229641)) (node (lf 62248164) (lf 8315629286219818) (lf 62248164) (lf 62248164))) (node (node (lf 76435) (lf 16518892544046) (lf 76435) (lf 76435)) (node (lf 64317093) (lf 17074673999916) (lf 64317093) (lf 64317093)) (node (lf 15725791765) (lf 16247775352888) (lf 15725791765) (lf 15725791765)) (node (lf 13097123769017444) (lf 8386962519522364) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 26147) (lf 6555171302161432) (lf 26147) (lf 26147)) (node (lf 8738943295639704) (lf 24460720182) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 128715) (lf 7331424369671176) (lf 128715) (lf 128715)) (lf 31777345)) (node (node (lf 24876765861) (lf 17063668111390) (lf 24876765861) (lf 24876765861)) (node (lf 25684696735) (lf 16520352668748) (lf 25684696735) (lf 25684696735)) (node (lf 62245541) (lf 8385584908751908) (lf 62245541) (lf 62245541)) (lf 198969))) (node (node (node (lf 9293627408781830) (lf 13422886408216) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 8386960926004390) (lf 8740315387177000) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31461054146) (lf 15349987703844) (lf 31461054146) (lf 31461054146)) (node (lf 16524813913262) (lf 7331428933073962) (lf 16524813913262) (lf 16524813913262))) (node (node (lf 48053911) (lf 26221279290) (lf 48053911) (lf 48053911)) (node (lf 16792833575060) (lf 12805209093166) (lf 16792833575060) (lf 16792833575060)) (node (lf 114393) (lf 16386432490600) (lf 114393) (lf 114393)) (node (lf 17075645566134) (lf 8177093504442430) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 13838864935) (lf 17062862805016) (lf 13838864935) (lf 13838864935)) (node (lf 25145726619) (lf 7895069038252096) (lf 25145726619) (lf 25145726619)) (node (lf 114383) (lf 8385307078052878) (lf 114383) (lf 114383)) (lf 204041)) (node (node (lf 14376787499) (lf 7894102402167838) (lf 14376787499) (lf 14376787499)) (node (lf 33343) (lf 8459670142369870) (lf 33343) (lf 33343)) (node (lf 16270021161) (lf 6909078220601380) (lf 16270021161) (lf 16270021161)) (lf 206151))) (node (node (node (lf 41754247) (lf 13425303909406) (lf 41754247) (lf 41754247)) (node (lf 46489257) (lf 16516057685036) (lf 46489257) (lf 46489257)) (node (lf 8389164252632206) (lf 16385209588774) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 15195230801) (lf 6697973597108272) (lf 15195230801) (lf 15195230801))) (node (node (lf 14868143221896) (lf 15420057501768) (lf 14868143221896) (lf 14868143221896)) (node (lf 8668436978558102) (lf 8458428896812078) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 23374361) (lf 6203875186985992) (lf 23374361) (lf 23374361)) (lf 33356411)) (node (node (lf 8104935922943110) (lf 7894513913724952) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 50690747) (lf 8458843629594688) (lf 50690747) (lf 50690747)) (node (lf 118501) (lf 6203739358644244) (lf 118501) (lf 118501)) (lf 198949)) (node (node (lf 14645746219) (lf 8458426749328414) (lf 14645746219) (lf 14645746219)) (node (lf 25953925296) (lf 28487252052) (lf 25953925296) (lf 25953925296)) (node (lf 33483510441) (lf 6696735304340518) (lf 33483510441) (lf 33483510441)) (lf 211285)))) (node (node (node (node (lf 99987) (lf 202089) (lf 99987) (lf 99987)) (node (lf 14914706987) (lf 11979757476904) (lf 14914706987) (lf 14914706987)) (node (lf 5876288089845695494) (lf 15352396292104) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61707947) (lf 6909215927991334) (lf 61707947) (lf 61707947))) (node (node (lf 27963497608) (lf 32241649196) (lf 27963497608) (lf 27963497608)) (node (lf 49112723) (lf 33317492780) (lf 49112723) (lf 49112723)) (node (lf 63283919) (lf 14525088692272) (lf 63283919) (lf 63283919)) (node (lf 16593399697584) (lf 8316592432643122) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 15281266963598) (lf 30107564128) (lf 15281266963598) (lf 15281266963598)) (node (lf 33470902967) (lf 7894517940256822) (lf 33470902967) (lf 33470902967)) (node (lf 6237280849675981850) (lf 7330599735944200) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 33354337)) (node (node (lf 14105727497) (lf 17062864416792) (lf 14105727497) (lf 14105727497)) (node (lf 8470158879) (lf 8458432386473032) (lf 8470158879) (lf 8470158879)) (node (lf 30726757) (lf 6485353923890212) (lf 30726757) (lf 30726757)) (lf 203057))) (node (node (node (lf 52236935) (lf 215971) (lf 52236935) (lf 52236935)) (node (lf 32128197295) (lf 8457466018824232) (lf 32128197295) (lf 32128197295)) (node (lf 31327621829) (lf 16385203297294) (lf 31327621829) (lf 31327621829)) (node (lf 17075330607) (lf 8386135469876266) (lf 17075330607) (lf 17075330607))) (node (node (lf 109205) (lf 26218133550) (lf 109205) (lf 109205)) (node (lf 64322233) (lf 33319088172) (lf 64322233) (lf 64322233)) (node (lf 29718055573) (lf 16243057796668) (lf 29718055573) (lf 29718055573)) (node (lf 65399539) (lf 8387374836385852) (lf 65399539) (lf 65399539))) (node (node (lf 91811) (lf 8736602387921944) (lf 91811) (lf 91811)) (node (lf 8202774059) (lf 13219137093690) (lf 8202774059) (lf 8202774059)) (node (lf 25475669) (lf 8316999112361992) (lf 25475669) (lf 25475669)) (lf 199555)) (node (node (lf 31321313957) (lf 6556271619103774) (lf 31321313957) (lf 31321313957)) (node (lf 13219823967390) (lf 17070915889228) (lf 13219823967390) (lf 13219823967390)) (node (lf 29151847) (lf 6697147352768548) (lf 29151847) (lf 29151847)) (lf 215355))) (node (node (node (lf 52761223) (lf 13424765463576) (lf 52761223) (lf 52761223)) (node (lf 90673) (lf 15415744446504) (lf 90673) (lf 90673)) (node (lf 11688643994620996) (lf 16247770109988) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 123505) (lf 8317828309491754) (lf 123505) (lf 123505))) (node (node (lf 6565385) (lf 26222827584) (lf 6565385) (lf 6565385)) (node (lf 8470687271) (lf 8457466824130606) (lf 8470687271) (lf 8470687271)) (node (lf 108231) (lf 7328125834763272) (lf 108231) (lf 108231)) (node (lf 31779385) (lf 8601230923323460) (lf 31779385) (lf 31779385))) (node (node (lf 5299825683971458054) (lf 8737701899557912) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8809175004832922) (lf 13769698218048) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 15491736383696) (lf 6626775655276558) (lf 15491736383696) (lf 15491736383696)) (lf 203023)) (node (node (lf 5372024290913567754) (lf 7472302250819614) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17070641) (lf 16520356356174) (lf 17070641) (lf 17070641)) (node (lf 6489131342348980264) (lf 8386821859342372) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 216393))) (node (node (node (lf 54345359) (lf 15419376713758) (lf 54345359) (lf 54345359)) (node (lf 63267503) (lf 13218583964716) (lf 63267503) (lf 63267503)) (node (lf 10892384841) (lf 14524550246442) (lf 10892384841) (lf 10892384841)) (node (lf 15195218481) (lf 8316454725253168) (lf 15195218481) (lf 15195218481))) (node (node (lf 79507) (lf 27700010060) (lf 79507) (lf 79507)) (node (lf 8739122729) (lf 14591915501614) (lf 8739122729) (lf 8739122729)) (node (lf 23368217) (lf 8314937528044552) (lf 23368217) (lf 23368217)) (lf 65918651)) (node (node (lf 5513169417) (lf 13214573690904) (lf 5513169417) (lf 5513169417)) (node (lf 8740697655) (lf 8459668263321664) (lf 8740697655) (lf 8740697655)) (node (lf 117411) (lf 6485626654315540) (lf 117411) (lf 117411)) (lf 207141)) (node (node (lf 14645746213) (lf 8741138678726686) (lf 14645746213) (lf 14645746213)) (node (lf 35395) (lf 17072527568992) (lf 35395) (lf 35395)) (node (lf 8742248285587624) (lf 7330466323521574) (lf 8742248285587624) (lf 8742248285587624)) (lf 221525))))) (node (node (node (node (node (lf 9733) (lf 218455) (lf 9733) (lf 9733)) (node (lf 14911036971) (lf 16513913905182) (lf 14911036971) (lf 14911036971)) (node (lf 11428729413) (lf 32245348464) (lf 11428729413) (lf 11428729413)) (node (lf 120427) (lf 6697697377021990) (lf 120427) (lf 120427))) (node (node (lf 14179607584390) (lf 26213940254) (lf 14179607584390) (lf 14179607584390)) (node (lf 16518490709160) (lf 24997557292) (lf 16518490709160) (lf 16518490709160)) (node (lf 15192072783) (lf 15349989276714) (lf 15192072783) (lf 15192072783)) (node (lf 32409246441) (lf 8317004481071152) (lf 32409246441) (lf 32409246441))) (node (node (lf 79509) (lf 51182668) (lf 79509) (lf 79509)) (node (lf 8739115545) (lf 8742240337846318) (lf 8739115545) (lf 8739115545)) (node (lf 59093705) (lf 7330049980126216) (lf 59093705) (lf 59093705)) (lf 32823869)) (node (node (lf 7661178377) (lf 20433639448) (lf 7661178377) (lf 7661178377)) (node (lf 8740695583) (lf 16518476783680) (lf 8740695583) (lf 8740695583)) (node (lf 120515) (lf 6626776460582932) (lf 120515) (lf 120515)) (lf 204071))) (node (node (node (lf 9710085) (lf 209261) (lf 9710085) (lf 9710085)) (node (lf 14914706959) (lf 11979770584104) (lf 14914706959) (lf 14914706959)) (node (lf 102985) (lf 15346492262414) (lf 102985) (lf 102985)) (node (lf 15195216429) (lf 8390120662685734) (lf 15195216429) (lf 15195216429))) (node (node (lf 7400970914441363) (lf 13425308103726) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 49640115) (lf 17070915889196) (lf 49640115) (lf 49640115)) (node (lf 16522794081480) (lf 16246162642992) (lf 16522794081480) (lf 16522794081480)) (node (lf 30729779) (lf 8317005554812984) (lf 30729779) (lf 30729779))) (node (node (lf 25461279) (lf 32263436400) (lf 25461279) (lf 25461279)) (node (lf 65372857) (lf 15417622970422) (lf 65372857) (lf 65372857)) (node (lf 113307) (lf 6909074462504968) (lf 113307) (lf 113307)) (lf 32830065)) (node (node (lf 31317118629) (lf 6766965536346142) (lf 31317118629) (lf 31317118629)) (node (lf 25954186927) (lf 8742243827507272) (lf 25954186927) (lf 25954186927)) (node (lf 26511909) (lf 6204153822991396) (lf 26511909) (lf 26511909)) (lf 199987))) (node (node (node (lf 52252295) (lf 213375) (lf 52252295) (lf 52252295)) (node (lf 32128196267) (lf 16515252394024) (lf 32128196267) (lf 32128196267)) (node (lf 8177095005538440) (lf 14522669618212) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6597710796860988462) (lf 6697972791801898) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 40185491) (lf 26220230710) (lf 40185491) (lf 40185491)) (node (lf 64322213) (lf 8738254608165934) (lf 64322213) (lf 64322213)) (node (lf 8599858840176788) (lf 16797532219452) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 126583) (lf 8389848737566780) (lf 126583) (lf 126583))) (node (node (lf 10280713976038404) (lf 7048439709847576) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25685227187) (lf 15418160365626) (lf 25685227187) (lf 25685227187)) (node (lf 59095765) (lf 8601222870259720) (lf 59095765) (lf 59095765)) (lf 207763)) (node (node (lf 8175442375036068) (lf 8737702704864286) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 17071677) (lf 30097850444) (lf 17071677) (lf 17071677)) (node (lf 64872167) (lf 8597103459721252) (lf 64872167) (lf 64872167)) (lf 207165))) (node (node (node (lf 13766483841670) (lf 15419375140888) (lf 13766483841670) (lf 13766483841670)) (node (lf 15179471401) (lf 17065011900456) (lf 15179471401) (lf 15179471401)) (node (lf 14918915599) (lf 15349182918694) (lf 14918915599) (lf 14918915599)) (node (lf 29679209) (lf 8315767530480688) (lf 29679209) (lf 29679209))) (node (node (lf 5047131659050690568) (lf 17068653080640) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 24878343847) (lf 8458016579948590) (lf 24878343847) (lf 24878343847)) (node (lf 114327) (lf 8313700577454088) (lf 114327) (lf 114327)) (node (lf 33481405113) (lf 8390129521055848) (lf 33481405113) (lf 33481405113))) (node (node (lf 24607805063) (lf 7894101596861464) (lf 24607805063) (lf 24607805063)) (node (lf 8740173357) (lf 25802872896) (lf 8740173357) (lf 8740173357)) (node (lf 52837) (lf 8175712672446478) (lf 52837) (lf 52837)) (lf 206101)) (node (node (lf 31455794850) (lf 13215378997278) (lf 31455794850) (lf 31455794850)) (node (lf 33337) (lf 15421649502292) (lf 33337) (lf 33337)) (node (lf 32407670441) (lf 8317827504185380) (lf 32407670441) (lf 32407670441)) (lf 210255)))) (node (node (node (node (lf 9739) (lf 207763) (lf 9739) (lf 9739)) (node (lf 8468585999) (lf 15415736555560) (lf 8468585999) (lf 8468585999)) (node (lf 5840189336398889988) (lf 15346759126024) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62773995) (lf 6697972254930982) (lf 62773995) (lf 62773995))) (node (node (lf 46472841) (lf 15419379335208) (lf 46472841) (lf 46472841)) (node (lf 10770410849977362) (lf 25802342444) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 15192072777) (lf 15972893773866) (lf 15192072777) (lf 15192072777)) (node (lf 32409244337) (lf 8319478382252080) (lf 32409244337) (lf 32409244337))) (node (node (lf 113341) (lf 27700034638) (lf 113341) (lf 113341)) (node (lf 10985778093510680) (lf 17065817206830) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 56988313) (lf 6626774849970184) (lf 56988313) (lf 56988313)) (lf 33349183)) (node (node (lf 6587435529) (lf 8741137873420312) (lf 6587435529) (lf 6587435529)) (node (lf 17062723103) (lf 25802897472) (lf 17062723103) (lf 17062723103)) (node (lf 100003) (lf 8175713477752852) (lf 100003) (lf 100003)) (lf 199979))) (node (node (node (lf 3936775) (lf 209263) (lf 3936775) (lf 3936775)) (node (lf 25682075307) (lf 12529526402088) (lf 25682075307) (lf 25682075307)) (node (lf 10890807817) (lf 15348102881294) (lf 10890807817) (lf 10890807817)) (node (lf 32274502884) (lf 6908254392180778) (lf 32274502884) (lf 32274502884))) (node (node (lf 18977856170500) (lf 14591925725230) (lf 18977856170500) (lf 18977856170500)) (node (lf 49637013) (lf 17072526508076) (lf 49637013) (lf 49637013)) (node (lf 124627) (lf 15349724510264) (lf 124627) (lf 124627)) (node (lf 8813030826419378) (lf 7331431348993084) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 18979) (lf 42794108) (lf 18979) (lf 18979)) (node (lf 33470902953) (lf 16517135130678) (lf 33470902953) (lf 33470902953)) (node (lf 108235) (lf 8386818101245960) (lf 108235) (lf 108235)) (lf 32825921)) (node (node (lf 24874667657) (lf 12528165345310) (lf 24874667657) (lf 24874667657)) (node (lf 25954180767) (lf 17069306867784) (lf 25954180767) (lf 25954180767)) (node (lf 61196965) (lf 7330053738222628) (lf 61196965) (lf 61196965)) (lf 213303))) (node (node (node (lf 9291426234108932) (lf 26218093603) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 32123997839) (lf 8739903070313512) (lf 32123997839) (lf 32123997839)) (node (lf 20748875) (lf 15349182394404) (lf 20748875) (lf 20748875)) (node (lf 32409243311) (lf 8316453919946794) (lf 32409243311) (lf 32409243311))) (node (node (lf 41758355) (lf 15419384053818) (lf 41758355) (lf 41758355)) (node (lf 16792833582244) (lf 7260785847333934) (lf 16792833582244) (lf 16792833582244)) (node (lf 60951) (lf 16385215880254) (lf 60951) (lf 60951)) (node (lf 65400551) (lf 7331843934292030) (lf 65400551) (lf 65400551))) (node (node (lf 85543) (lf 8737289582694424) (lf 85543) (lf 85543)) (node (lf 33738815155) (lf 17067427819578) (lf 33738815155) (lf 33738815155)) (node (lf 65119) (lf 8314800894396430) (lf 65119) (lf 65119)) (lf 198921)) (node (node (lf 7931189803) (lf 6767927609027614) (lf 7931189803) (lf 7931189803)) (node (lf 17071673) (lf 33318563916) (lf 17071673) (lf 17071673)) (node (lf 8671741968485542) (lf 8175440747327524) (lf 8671741968485542) (lf 8671741968485542)) (lf 204101))) (node (node (node (lf 9502945590383622) (lf 21917400088) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 10703752285149224) (lf 13217510218796) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 6020685853350202382) (lf 15352404156454) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 29679153) (lf 8175442357940272) (lf 29679153) (lf 29679153))) (node (node (lf 14863981684872) (lf 26222853184) (lf 14863981684872) (lf 14863981684872)) (node (lf 33201942183) (lf 16516057700398) (lf 33201942183) (lf 33201942183)) (node (lf 8670640303869078) (lf 6625950216243208) (lf 8670640303869078) (lf 8670640303869078)) (lf 8777846451450040)) (node (node (lf 8104935923207842) (lf 13214560583704) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 11126791401141292) (lf 8739906291539008) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 58983) (lf 8316999917668366) (lf 58983) (lf 58983)) (lf 218399)) (node (node (lf 14642600491) (lf 16513910216734) (lf 14642600491) (lf 14642600491)) (node (lf 13288409755824) (lf 16521161662548) (lf 13288409755824) (lf 13288409755824)) (node (lf 33481411241) (lf 8601226628356132) (lf 33481411241) (lf 33481411241)) (lf 218447)))) (node (node (node (node (lf 83591) (lf 207203) (lf 83591) (lf 83591)) (node (lf 6319525391) (lf 6415535471877160) (lf 6319525391) (lf 6319525391)) (node (lf 15696547384002) (lf 15349175054344) (lf 15696547384002) (lf 15696547384002)) (node (lf 62772939) (lf 8316453383075878) (lf 62772939) (lf 62772939))) (node (node (lf 107145) (lf 26220194860) (lf 107145) (lf 107145)) (node (lf 49114803) (lf 26876088364) (lf 49114803) (lf 49114803)) (node (lf 54894281) (lf 16385210637354) (lf 54894281) (lf 54894281)) (node (lf 32408707761) (lf 6627330242932786) (lf 32408707761) (lf 32408707761))) (node (node (lf 25677344399) (lf 28505339988) (lf 25677344399) (lf 25677344399)) (node (lf 48590489) (lf 8738530559816758) (lf 48590489) (lf 48590489)) (node (lf 48715) (lf 8315624722817032) (lf 48715) (lf 48715)) (lf 33356385)) (node (node (lf 14103628297) (lf 16513108074520) (lf 14103628297) (lf 14103628297)) (node (lf 8471207455) (lf 17069305272392) (lf 8471207455) (lf 8471207455)) (node (lf 30724709) (lf 8601224480872468) (lf 30724709) (lf 30724709)) (lf 219439))) (node (node (node (lf 37556871) (lf 205173) (lf 37556871) (lf 37556871)) (node (lf 23802498703) (lf 13216708067368) (lf 23802498703) (lf 23802498703)) (node (lf 5912387943877872708) (lf 15352397864974) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 63036132) (lf 8597104265027626) (lf 63036132) (lf 63036132))) (node (node (lf 55913107) (lf 17065826906158) (lf 55913107) (lf 55913107)) (node (lf 64317077) (lf 32244817964) (lf 64317077) (lf 64317077)) (node (lf 6128983214411523140) (lf 16385214307384) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 13096848487663700) (lf 7331843665856572) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 84643) (lf 6766277536267288) (lf 84643) (lf 84643)) (node (lf 95803) (lf 7472306008916026) (lf 95803) (lf 95803)) (node (lf 104091) (lf 8175849306094600) (lf 104091) (lf 104091)) (lf 31769153)) (node (node (lf 23800924809) (lf 21238929438) (lf 23800924809) (lf 23800924809)) (node (lf 25683648159) (lf 27681397836) (lf 25683648159) (lf 25683648159)) (node (lf 64342725) (lf 6274934884556836) (lf 64342725) (lf 64342725)) (lf 201017))) (node (node (node (lf 9293627408781828) (lf 26212325400) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 8385998717799566) (lf 8459665042096168) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 14651005509) (lf 15352403632164) (lf 14651005509) (lf 14651005509)) (node (lf 16524813900974) (lf 8316591358901290) (lf 16524813900974) (lf 16524813900974))) (node (node (lf 48049799) (lf 25007291450) (lf 48049799) (lf 48049799)) (node (lf 93751) (lf 12805209617454) (lf 93751) (lf 93751)) (node (lf 111303) (lf 16386969361516) (lf 111303) (lf 111303)) (node (lf 127609) (lf 8317831799152708) (lf 127609) (lf 127609))) (node (node (lf 5298136284355380230) (lf 6767377047903256) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 33737762475) (lf 8458018995867712) (lf 33737762475) (lf 33737762475)) (node (lf 114335) (lf 6626363338413070) (lf 114335) (lf 114335)) (lf 206089)) (node (node (lf 5370334616419582986) (lf 12803062133790) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8740172337) (lf 15420844195918) (lf 8740172337) (lf 8740172337)) (node (lf 15194165801) (lf 7331290688813092) (lf 15194165801) (lf 15194165801)) (lf 211273))) (node (node (node (lf 45948551) (lf 13426109218846) (lf 45948551) (lf 45948551)) (node (lf 32392961705) (lf 17065815596076) (lf 32392961705) (lf 32392961705)) (node (lf 8389164252630158) (lf 14523476500522) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 15195230769) (lf 6909079831214128) (lf 15195230769) (lf 15195230769))) (node (node (lf 14868143220872) (lf 16519569137736) (lf 14868143220872) (lf 14868143220872)) (node (lf 8668024526163094) (lf 8739903875619886) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 25473609) (lf 6626087655197704) (lf 25473609) (lf 25473609)) (lf 32831035)) (node (node (lf 86569) (lf 8457463871340568) (lf 86569) (lf 86569)) (node (lf 96955) (lf 8740318608402496) (lf 96955) (lf 96955)) (node (lf 120549) (lf 6625951826855956) (lf 120549) (lf 120549)) (lf 199973)) (node (node (lf 8200149541) (lf 14177451678750) (lf 8200149541) (lf 8200149541)) (node (lf 25953923248) (lf 8742247048732768) (lf 25953923248) (lf 25953923248)) (node (lf 32407655081) (lf 8385585177187366) (lf 32407655081) (lf 32407655081)) (lf 212309)))) (node (node (node (node (lf 26080781446) (lf 207209) (lf 26080781446) (lf 26080781446)) (node (lf 14910510607) (lf 7893279110618152) (lf 14910510607) (lf 14910510607)) (node (lf 54366919) (lf 15961199519240) (lf 54366919) (lf 54366919)) (node (lf 8812479994762410) (lf 8386959566732326) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 13380115) (lf 33337176108) (lf 13380115) (lf 13380115)) (node (lf 63796915) (lf 32544812) (lf 63796915) (lf 63796915)) (node (lf 32405562057) (lf 15349722413104) (lf 32405562057) (lf 32405562057)) (node (lf 8495820645179568) (lf 8317004749506610) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 15281266961550) (lf 30115952736) (lf 15281266961550) (lf 15281266961550)) (node (lf 33468804777) (lf 13218599698486) (lf 33468804777) (lf 33468804777)) (node (lf 114397) (lf 6627324605788168) (lf 114397) (lf 114397)) (lf 33354305)) (node (node (lf 14107824649) (lf 20434188312) (lf 14107824649) (lf 14107824649)) (node (lf 17062194735) (lf 8459669337063496) (lf 17062194735) (lf 17062194735)) (node (lf 28625477) (lf 6626091413294116) (lf 28625477) (lf 28625477)) (lf 204081))) (node (node (node (lf 39657095) (lf 199555) (lf 39657095) (lf 39657095)) (node (lf 25681548967) (lf 13216720650280) (lf 25681548967) (lf 25681548967)) (node (lf 31325522569) (lf 14522665423892) (lf 31325522569) (lf 31325522569)) (node (lf 15195741743) (lf 6627329169190954) (lf 15195741743) (lf 15195741743))) (node (node (lf 77335) (lf 23396678702) (lf 77335) (lf 77335)) (node (lf 48581269) (lf 33093676) (lf 48581269) (lf 48581269)) (node (lf 32939281045) (lf 16246165788732) (lf 32939281045) (lf 32939281045)) (node (lf 33484557013) (lf 8177093236006972) (lf 33484557013) (lf 33484557013))) (node (node (lf 84517) (lf 10878110940184) (lf 84517) (lf 84517)) (node (lf 8202774043) (lf 13768892387386) (lf 8202774043) (lf 8202774043)) (node (lf 25475661) (lf 8177086256685064) (lf 25475661) (lf 25475661)) (lf 201607)) (node (node (lf 31317117577) (lf 6767377853209630) (lf 31317117577) (lf 31317117577)) (node (lf 13219822918814) (lf 28486707276) (lf 13219822918814) (lf 13219822918814)) (node (lf 27577895) (lf 6908253586874404) (lf 27577895) (lf 27577895)) (lf 219451))) (node (node (node (lf 27017941639) (lf 13425302336536) (lf 27017941639) (lf 27017941639)) (node (lf 6589012521) (lf 8742239532539944) (lf 6589012521) (lf 6589012521)) (node (lf 11688645606021706) (lf 16385209064484) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 15195757161) (lf 8319477576945706) (lf 15195757161) (lf 15195757161))) (node (node (lf 6564361) (lf 14594751899712) (lf 6564361) (lf 6564361)) (node (lf 8470160935) (lf 8738941802938414) (lf 8470160935) (lf 8470160935)) (node (lf 126675) (lf 5991532002289672) (lf 126675) (lf 126675)) (node (lf 16271069753) (lf 8319482677219408) (lf 16271069753) (lf 16271069753))) (node (node (lf 24607806119) (lf 11977622576152) (lf 24607806119) (lf 24607806119)) (node (lf 8809175004828826) (lf 15418957797440) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 15491736383696) (lf 8315625528123406) (lf 15491736383696) (lf 15491736383696)) (lf 206095)) (node (node (lf 31590276779) (lf 7894514719031326) (lf 31590276779) (lf 31590276779)) (node (lf 17070641) (lf 17070111649870) (lf 17070641) (lf 17070641)) (node (lf 6489412817325690920) (lf 8597928093448228) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 211277))) (node (node (node (lf 54353551) (lf 16518888349726) (lf 54353551) (lf 54353551)) (node (lf 50684585) (lf 16517131430956) (lf 50684585) (lf 50684585)) (node (lf 13040393805) (lf 15349183967274) (lf 13040393805) (lf 13040393805)) (node (lf 29676113) (lf 8386823469955120) (lf 29676113) (lf 29676113))) (node (node (lf 95899) (lf 30115938380) (lf 95899) (lf 95899)) (node (lf 8739122713) (lf 8459665847402542) (lf 8739122713) (lf 8739122713)) (node (lf 59093717) (lf 6204150064894984) (lf 59093717) (lf 59093717)) (lf 33752208570)) (node (node (lf 14103629349) (lf 7472851201331224) (lf 14103629349) (lf 14103629349)) (node (lf 8740697647) (lf 8741143242129472) (lf 8740697647) (lf 8740697647)) (node (lf 120551) (lf 6626364143719444) (lf 120551) (lf 120551)) (lf 208165)) (node (node (lf 89647) (lf 15414401744926) (lf 89647) (lf 89647)) (node (lf 101059) (lf 17072528093280) (lf 101059) (lf 101059)) (node (lf 8460291869348008) (lf 8174891259944998) (lf 8460291869348008) (lf 8460291869348008)) (lf 210263))))) (node (node (node (node (node (lf 5639) (lf 210267) (lf 5639) (lf 5639)) (node (lf 8468586023) (lf 17063669723166) (lf 8468586023) (lf 8468586023)) (node (lf 13578312261) (lf 33319090296) (lf 13578312261) (lf 13578312261)) (node (lf 29153899) (lf 8175441015762982) (lf 29153899) (lf 29153899))) (node (node (lf 73353) (lf 11979780283432) (lf 73353) (lf 73353)) (node (lf 91699) (lf 15418957791276) (lf 91699) (lf 91699)) (node (lf 13040392777) (lf 14526160865322) (lf 13040392777) (lf 13040392777)) (node (lf 32409246417) (lf 8177091625394224) (lf 32409246417) (lf 32409246417))) (node (node (lf 96923) (lf 15420862808142) (lf 96923) (lf 96923)) (node (lf 10981929802813464) (lf 16516060864558) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 65389273) (lf 8315212405953544) (lf 65389273) (lf 65389273)) (lf 32815677)) (node (node (lf 14107824679) (lf 7895475986406424) (lf 14107824679) (lf 14107824679)) (node (lf 17062723127) (lf 16518477307968) (lf 17062723127) (lf 17062723127)) (node (lf 120483) (lf 8315626333429780) (lf 120483) (lf 120483)) (lf 207143))) (node (node (node (lf 18098693) (lf 197999) (lf 18098693) (lf 18098693)) (node (lf 5444222897855681550) (lf 6767928951204904) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 10890808841) (lf 15346760698894) (lf 10890808841) (lf 10890808841)) (node (lf 16805829165) (lf 6486041923969066) (lf 16805829165) (lf 16805829165))) (node (node (lf 76309) (lf 13426113413166) (lf 76309) (lf 76309)) (node (lf 48588453) (lf 28486707244) (lf 48588453) (lf 48588453)) (node (lf 43603) (lf 16247773255728) (lf 43603) (lf 43603)) (node (lf 64349875) (lf 8598480533620792) (lf 64349875) (lf 64349875))) (node (node (lf 25461273) (lf 32263437424) (lf 25461273) (lf 25461273)) (node (lf 48583321) (lf 15417623494710) (lf 48583321) (lf 48583321)) (node (lf 114379) (lf 7331286930716680) (lf 114379) (lf 114379)) (lf 32830049)) (node (node (lf 24876765863) (lf 8455815409192990) (lf 24876765863) (lf 24876765863)) (node (lf 25954186911) (lf 16519550525512) (lf 25954186911) (lf 25954186911)) (node (lf 62247653) (lf 6485628801799204) (lf 62247653) (lf 62247653)) (lf 202035))) (node (node (node (lf 6977933276680327) (lf 215423) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32123999887) (lf 17065010305064) (lf 32123999887) (lf 32123999887)) (node (lf 8177644761352328) (lf 15347303339044) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6597710796859939886) (lf 6909079025907754) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 41759383) (lf 26220231734) (lf 41759383) (lf 41759383)) (node (lf 64322197) (lf 12530331184174) (lf 64322197) (lf 64322197)) (node (lf 8600133718083732) (lf 15350799829054) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33354359) (lf 8600954971672636) (lf 33354359) (lf 33354359))) (node (node (lf 10280714512909316) (lf 7259545943953432) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25685227179) (lf 8742241948459066) (lf 25685227179) (lf 25685227179)) (node (lf 115421) (lf 5992632319232014) (lf 115421) (lf 115421)) (lf 209815)) (node (node (lf 8174891678910600) (lf 11978427882526) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17071677) (lf 17074673999948) (lf 17071677) (lf 17071677)) (node (lf 62770855) (lf 6626916047021092) (lf 62770855) (lf 62770855)) (lf 209815))) (node (node (node (lf 11279883) (lf 16518886776856) (lf 11279883) (lf 11279883)) (node (lf 15183667757) (lf 22581671976) (lf 15183667757) (lf 15183667757)) (node (lf 14918913551) (lf 15349719791654) (lf 14918913551) (lf 14918913551)) (node (lf 15195755089) (lf 6627329974497328) (lf 15195755089) (lf 15195755089))) (node (node (lf 20574972553) (lf 25812596800) (lf 20574972553) (lf 20574972553)) (node (lf 25684176551) (lf 8739491558756398) (lf 25684176551) (lf 25684176551)) (node (lf 126663) (lf 5851894024521736) (lf 126663) (lf 126663)) (lf 17144231350488)) (node (node (lf 31052357287) (lf 8738526533284888) (lf 31052357287) (lf 31052357287)) (node (lf 16793237037) (lf 7473268886903872) (lf 16793237037) (lf 16793237037)) (node (lf 54885) (lf 8316450161850382) (lf 54885) (lf 54885)) (lf 220441)) (node (node (lf 16105367754402) (lf 13765134290974) (lf 16105367754402) (lf 16105367754402)) (node (lf 33329) (lf 15421650026580) (lf 33329) (lf 33329)) (node (lf 33481412265) (lf 8388196248887332) (lf 33481412265) (lf 33481412265)) (lf 213327)))) (node (node (node (node (lf 34315) (lf 220075) (lf 34315) (lf 34315)) (node (lf 14914708015) (lf 17065010288680) (lf 14914708015) (lf 14914708015)) (node (lf 5840189336935760900) (lf 14522662278152) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 65919723) (lf 6909078489036838) (lf 65919723) (lf 65919723))) (node (node (lf 54861449) (lf 16518890971176) (lf 54861449) (lf 54861449)) (node (lf 10774259678340642) (lf 25802866732) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 11829656495364168) (lf 16246161070122) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 32409232049) (lf 8389847126954032) (lf 32409232049) (lf 32409232049))) (node (node (lf 29577262228) (lf 15421668114516) (lf 29577262228) (lf 29577262228)) (node (lf 10985779033821208) (lf 23386978350) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 65385113) (lf 6908249828777992) (lf 65385113) (lf 65385113)) (lf 6885977045520137278)) (node (node (lf 14105727525) (lf 15413596438552) (lf 14105727525) (lf 14105727525)) (node (lf 8471211567) (lf 14183076239432) (lf 8471211567) (lf 8471211567)) (node (lf 8530729332999330) (lf 8316450967156756) (lf 8530729332999330) (lf 8530729332999330)) (lf 203051))) (node (node (node (lf 10228231) (lf 218023) (lf 10228231) (lf 10228231)) (node (lf 23802500751) (lf 6768203829113896) (lf 23802500751) (lf 23802500751)) (node (lf 14112033289) (lf 15349176627214) (lf 14112033289) (lf 14112033289)) (node (lf 32274502884) (lf 7330466860392490) (lf 32274502884) (lf 32274502884))) (node (node (lf 40184467) (lf 14594747181102) (lf 40184467) (lf 40184467)) (node (lf 64322227) (lf 30097326124) (lf 64322227) (lf 64322227)) (node (lf 108179) (lf 15349992946744) (lf 108179) (lf 108179)) (node (lf 125557) (lf 8175856285416508) (lf 125557) (lf 125557))) (node (node (lf 20003) (lf 51182716) (lf 20003) (lf 20003)) (node (lf 33470902937) (lf 17066890424374) (lf 33470902937) (lf 33470902937)) (node (lf 128723) (lf 8597924335351816) (lf 128723) (lf 128723)) (lf 32817729)) (node (node (lf 31321313959) (lf 12803044300830) (lf 31321313959) (lf 31321313959)) (node (lf 25684700847) (lf 26876639304) (lf 25684700847) (lf 25684700847)) (node (lf 64346853) (lf 8174478674646052) (lf 64346853) (lf 64346853)) (lf 214327))) (node (node (node (lf 9293627404848132) (lf 23396648494) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 32128196239) (lf 14178793856040) (lf 32128196239) (lf 32128196239)) (node (lf 28088907) (lf 14525085546532) (lf 28088907) (lf 28088907)) (node (lf 32409231023) (lf 8386822664648746) (lf 32409231023) (lf 32409231023))) (node (node (lf 48049811) (lf 17068651507770) (lf 48049811) (lf 48049811)) (node (lf 16792833582228) (lf 7894104549651502) (lf 16792833582228) (lf 16792833582228)) (node (lf 6165082517612825622) (lf 16797532743742) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65400503) (lf 8176268870715454) (lf 65400503) (lf 65400503))) (node (node (lf 7394316839) (lf 15413589071896) (lf 7394316839) (lf 7394316839)) (node (lf 25684694683) (lf 24997591098) (lf 25684694683) (lf 25684694683)) (node (lf 48671) (lf 6626088460504078) (lf 48671) (lf 48671)) (lf 200969)) (node (node (lf 7930664459) (lf 12528184224798) (lf 7930664459) (lf 7930664459)) (node (lf 17071665) (lf 33319088204) (lf 17071665) (lf 17071665)) (node (lf 119401) (lf 8316178236731428) (lf 119401) (lf 119401)) (lf 206149))) (node (node (node (lf 9505146761122822) (lf 26212367384) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 10703754299202600) (lf 14179586563116) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 8389164252632262) (lf 15972892725286) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195742769) (lf 8316179847344176) (lf 15195742769) (lf 15195742769))) (node (node (lf 14868143221908) (lf 26894702664) (lf 14868143221908) (lf 14868143221908)) (node (lf 6697699689188502) (lf 17065815611438) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 111193) (lf 8174062599686152) (lf 111193) (lf 111193)) (lf 17144228196536)) (node (node (lf 8104385361822854) (lf 7261195211407384) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 21732014455340) (lf 14182014557248) (lf 21732014455340) (lf 21732014455340)) (node (lf 58987) (lf 8390117441460238) (lf 58987) (lf 58987)) (lf 205089)) (node (node (lf 8199099941) (lf 21238945822) (lf 8199099941) (lf 8199099941)) (node (lf 13288409755824) (lf 17070916956244) (lf 13288409755824) (lf 13288409755824)) (node (lf 31332864681) (lf 6204154091426854) (lf 31332864681) (lf 31332864681)) (lf 203089)))) (node (node (node (node (lf 99975) (lf 199017) (lf 99975) (lf 99975)) (node (lf 14910510631) (lf 6556272961281064) (lf 14910510631) (lf 14910510631)) (node (lf 30657317570) (lf 15349711927304) (lf 30657317570) (lf 30657317570)) (node (lf 62772907) (lf 8386822127777830) (lf 62772907) (lf 62772907))) (node (node (lf 107185) (lf 26221245484) (lf 107185) (lf 107185)) (node (lf 48064147) (lf 30089975852) (lf 48064147) (lf 48064147)) (node (lf 32405562063) (lf 16795916888106) (lf 32405562063) (lf 32405562063)) (node (lf 32407659185) (lf 8175717504284722) (lf 32407659185) (lf 32407659185))) (node (node (lf 15277104901262) (lf 16522790363232) (lf 15277104901262) (lf 15277104901262)) (node (lf 65368759) (lf 12806282834998) (lf 65368759) (lf 65368759)) (node (lf 42571) (lf 8385993467518984) (lf 42571) (lf 42571)) (lf 33356353)) (node (node (lf 7663276553) (lf 16513108598808) (lf 7663276553) (lf 7663276553)) (node (lf 17062196783) (lf 26876090440) (lf 17062196783) (lf 17062196783)) (node (lf 27576901) (lf 5992772710976548) (lf 27576901) (lf 27576901)) (lf 198961))) (node (node (node (lf 39654023) (lf 207221) (lf 39654023) (lf 39654023)) (node (lf 32124526247) (lf 7261197358891048) (lf 32124526247) (lf 32124526247)) (node (lf 5911824443228325896) (lf 15972886433806) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 122479) (lf 6626916852327466) (lf 122479) (lf 122479))) (node (node (lf 78485) (lf 17068648362030) (lf 78485) (lf 78485)) (node (lf 49640101) (lf 32245342252) (lf 49640101) (lf 49640101)) (node (lf 6128138514200037396) (lf 15349993995324) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 13097123365570644) (lf 8176268602279996) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 85667) (lf 10878098357272) (lf 85667) (lf 85667)) (node (lf 8471737907) (lf 7894518477127738) (lf 8471737907) (lf 8471737907)) (node (lf 128667) (lf 7331836686534664) (lf 128667) (lf 128667)) (lf 29672001)) (node (node (lf 31319216805) (lf 21239453726) (lf 31319216805) (lf 31319216805)) (node (lf 13219823971502) (lf 15421642156108) (lf 13219823971502) (lf 13219823971502)) (node (lf 64342693) (lf 6486041118662692) (lf 64342693) (lf 64342693)) (lf 205113))) (node (node (node (lf 40178311) (lf 11979106311192) (lf 40178311) (lf 40178311)) (node (lf 8386960926004366) (lf 8741140020903976) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 5984586550283113540) (lf 15972892200996) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16524812852398) (lf 8386960103603242) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 78361) (lf 26221280314) (lf 78361) (lf 78361)) (node (lf 8470687283) (lf 7050091930091566) (lf 8470687283) (lf 8470687283)) (node (lf 126681) (lf 16799286225004) (lf 126681) (lf 126681)) (node (lf 16271600233) (lf 8319481066606660) (lf 16271600233) (lf 16271600233))) (node (node (lf 5299825684777029154) (lf 7893276963134488) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 6697975103968410) (lf 8739493974675520) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 115297) (lf 8315213211259918) (lf 115297) (lf 115297)) (lf 208137)) (node (node (lf 5372024291182269986) (lf 7050089782607902) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 17070649) (lf 8742244632813646) (lf 17070649) (lf 17070649)) (node (lf 16267907625) (lf 8175715625236516) (lf 16267907625) (lf 16267907625)) (lf 213321))) (node (node (node (lf 54337159) (lf 13770109259806) (lf 54337159) (lf 54337159)) (node (lf 50684591) (lf 23386414124) (lf 50684591) (lf 50684591)) (node (lf 8389164117101710) (lf 15348110221354) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29678161) (lf 7331292299425840) (lf 29678161) (lf 29678161))) (node (node (lf 15482395) (lf 17069324955720) (lf 15482395) (lf 15482395)) (node (lf 8668436978551958) (lf 14179598638126) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 25473561) (lf 7329775102217224) (lf 25473561) (lf 25473561)) (lf 33355323)) (node (node (lf 6587436581) (lf 8738938850148376) (lf 6587436581) (lf 6587436581)) (node (lf 99005) (lf 14594331420736) (lf 99005) (lf 99005)) (node (lf 124645) (lf 6626089265810452) (lf 124645) (lf 124645)) (lf 202021)) (node (node (lf 14642600485) (lf 7895889108576286) (lf 14642600485) (lf 14642600485)) (node (lf 25953398960) (lf 16522771751008) (lf 25953398960) (lf 25953398960)) (node (lf 33481396905) (lf 6486041387098150) (lf 33481396905) (lf 33481396905)) (lf 214357)))) (node (node (node (node (lf 5509637) (lf 209257) (lf 5509637) (lf 5509637)) (node (lf 8468057615) (lf 8456229068233768) (lf 8468057615) (lf 8468057615)) (node (lf 52792967) (lf 15972884860936) (lf 52792967) (lf 52792967)) (node (lf 121453) (lf 8598065800838182) (lf 121453) (lf 121453))) (node (node (lf 39660179) (lf 51181612) (lf 39660179) (lf 39660179)) (node (lf 63792787) (lf 17070110579756) (lf 63792787) (lf 63792787)) (node (lf 59089609) (lf 15349990849584) (lf 59089609) (lf 59089609)) (node (lf 16593399685296) (lf 6697974670850104) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 7824008685366414) (lf 30107565152) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 33468804761) (lf 13218600222774) (lf 33468804761) (lf 33468804761)) (node (lf 113363) (lf 7331012052807688) (lf 113363) (lf 113363)) (lf 33350241)) (node (node (lf 23800925861) (lf 6133646834028574) (lf 23800925861) (lf 23800925861)) (node (lf 17062194719) (lf 8741144315871304) (lf 17062194719) (lf 17062194719)) (node (lf 28625445) (lf 7329778860313636) (lf 28625445) (lf 28625445)) (lf 207153))) (node (node (node (lf 43851399) (lf 201607) (lf 43851399) (lf 43851399)) (node (lf 23533014671) (lf 13216721174568) (lf 23533014671) (lf 23533014671)) (node (lf 31329723081) (lf 15349178200084) (lf 31329723081) (lf 31329723081)) (node (lf 17074789935) (lf 6697697913892906) (lf 17074789935) (lf 17074789935))) (node (node (lf 8139287) (lf 26218134574) (lf 8139287) (lf 8139287)) (node (lf 64320165) (lf 6556823522405422) (lf 64320165) (lf 64320165)) (node (lf 8600134121530564) (lf 16243057802812) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65399525) (lf 8317830725410876) (lf 65399525) (lf 65399525))) (node (node (lf 10276865685341188) (lf 10878111464472) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8471209515) (lf 8459667458015290) (lf 8471209515) (lf 8471209515)) (node (lf 24422989) (lf 8317823746088968) (lf 24422989) (lf 24422989)) (lf 203659)) (node (node (lf 31321318057) (lf 7048852832017438) (lf 31321318057) (lf 31321318057)) (node (lf 13150432353438) (lf 28487231564) (lf 13150432353438) (lf 13150432353438)) (node (lf 29150759) (lf 7330466055086116) (lf 29150759) (lf 29150759)) (lf 198973))) (node (node (node (lf 44380809) (lf 13426107645976) (lf 44380809) (lf 44380809)) (node (lf 8737021485) (lf 16515255558184) (lf 8737021485) (lf 8737021485)) (node (lf 11688645606021700) (lf 14522670142502) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 29679213) (lf 8390121199556650) (lf 29679213) (lf 29679213))) (node (node (lf 14955029) (lf 15418975371328) (lf 14955029) (lf 14955029)) (node (lf 5588619561984091158) (lf 13217525956654) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108183) (lf 6202638236395528) (lf 108183) (lf 108183)) (node (lf 31773241) (lf 8389851421921360) (lf 31773241) (lf 31773241))) (node (node (lf 23532490375) (lf 11977623100440) (lf 23532490375) (lf 23532490375)) (node (lf 8809037429298330) (lf 16518473619520) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 30257297624) (lf 6627325411094542) (lf 30257297624) (lf 30257297624)) (lf 198933)) (node (node (lf 25010198178) (lf 8457464676646942) (lf 25010198178) (lf 25010198178)) (node (lf 33341) (lf 17070112174158) (lf 33341) (lf 33341)) (node (lf 6489413298765205544) (lf 8316590553594916) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 212301))) (node (node (node (lf 23529856647) (lf 17068644167710) (lf 23529856647) (lf 23529856647)) (node (lf 32397157033) (lf 24460684332) (lf 32397157033) (lf 32397157033)) (node (lf 15187877453) (lf 14525087119402) (lf 15187877453) (lf 15187877453)) (node (lf 29676081) (lf 8597929704060976) (lf 29676081) (lf 29676081))) (node (node (lf 41760403) (lf 32263430220) (lf 41760403) (lf 41760403)) (node (lf 16257413687) (lf 8741140826210350) (lf 16257413687) (lf 16257413687)) (node (lf 56994505) (lf 6485625043702792) (lf 56994505) (lf 56994505)) (lf 32831037)) (node (node (lf 7663276583) (lf 7895063669542936) (lf 7663276583) (lf 7663276583)) (node (lf 8740697631) (lf 15418965147712) (lf 8740697631) (lf 8740697631)) (node (lf 124647) (lf 6696732888421396) (lf 124647) (lf 124647)) (lf 197927)) (node (node (lf 6589011495) (lf 15414402269214) (lf 6589011495) (lf 6589011495)) (node (lf 102083) (lf 30097864800) (lf 102083) (lf 102083)) (node (lf 8741766846058664) (lf 8315628749348902) (lf 8741766846058664) (lf 8741766846058664)) (lf 213335))))) (node (node (node (node (node (lf 9735) (lf 212315) (lf 9735) (lf 9735)) (node (lf 6589009423) (lf 21239494686) (lf 6589009423) (lf 6589009423)) (node (lf 11428727301) (lf 15343537888264) (lf 11428727301) (lf 11428727301)) (node (lf 28628523) (lf 8316178505166886) (lf 28628523) (lf 28628523))) (node (node (lf 90767) (lf 13423695911976) (lf 90767) (lf 90767)) (node (lf 7933290003) (lf 16518473613356) (lf 7933290003) (lf 7933290003)) (node (lf 15187876425) (lf 14527771484202) (lf 15187876425) (lf 15187876425)) (node (lf 32409246385) (lf 8317829114798128) (lf 32409246385) (lf 32409246385))) (node (node (lf 96917) (lf 17070130262094) (lf 96917) (lf 96917)) (node (lf 10985779033828392) (lf 16516061388846) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 59093657) (lf 6274931126460424) (lf 59093657) (lf 59093657)) (lf 16807942717)) (node (node (lf 14103629321) (lf 8740313239693336) (lf 14103629321) (lf 14103629321)) (node (lf 8740691487) (lf 17068232601664) (lf 8740691487) (lf 8740691487)) (node (lf 124611) (lf 6627326216400916) (lf 124611) (lf 124611)) (lf 208167))) (node (node (node (lf 18106885) (lf 203119) (lf 18106885) (lf 18106885)) (node (lf 5444222897720151054) (lf 7893828866436136) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 14112034313) (lf 14522663851022) (lf 14112034313) (lf 14112034313)) (node (lf 6561611630829422636) (lf 6626779413372970) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 18969802318852) (lf 23396653102) (lf 18969802318852) (lf 18969802318852)) (node (lf 48588437) (lf 28487231532) (lf 48588437) (lf 48588437)) (node (lf 109267) (lf 16385212210224) (lf 109267) (lf 109267)) (node (lf 64874163) (lf 8601229312710712) (lf 64874163) (lf 64874163))) (node (node (lf 38679904280) (lf 33337178232) (lf 38679904280) (lf 38679904280)) (node (lf 65368745) (lf 8742241411588150) (lf 65368745) (lf 65368745)) (node (lf 128735) (lf 8175711867140104) (lf 128735) (lf 128735)) (lf 32830017)) (node (node (lf 23800925833) (lf 11566111543326) (lf 23800925833) (lf 23800925833)) (node (lf 25954184879) (lf 16519551049800) (lf 25954184879) (lf 25954184879)) (node (lf 64344805) (lf 6626366291203108) (lf 64344805) (lf 64344805)) (lf 205107))) (node (node (node (lf 70153) (lf 217471) (lf 70153) (lf 70153)) (node (lf 25681546895) (lf 22581647400) (lf 25681546895) (lf 25681546895)) (node (lf 8177645701663880) (lf 14523474927652) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32409245391) (lf 7331291494119466) (lf 32409245391) (lf 32409245391))) (node (node (lf 40185479) (lf 13219146793018) (lf 40185479) (lf 40185479)) (node (lf 64309909) (lf 12530331708462) (lf 64309909) (lf 64309909)) (node (lf 60999) (lf 15352410447934) (lf 60999) (lf 60999)) (node (lf 33353271) (lf 8390123615475772) (lf 33353271) (lf 33353271))) (node (node (lf 60117669) (lf 7470652178059288) (lf 60117669) (lf 60117669)) (node (lf 25416263339) (lf 16517672001594) (lf 25416263339) (lf 25416263339)) (node (lf 113365) (lf 6203738553337870) (lf 113365) (lf 113365)) (lf 220075)) (node (node (lf 8175442375036040) (lf 11978428406814) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 8740696625) (lf 32244817996) (lf 8740696625) (lf 8740696625)) (node (lf 64868007) (lf 6627328363884580) (lf 64868007) (lf 64868007)) (lf 200005))) (node (node (node (lf 73231) (lf 17068642594840) (lf 73231) (lf 73231)) (node (lf 10700453750265896) (lf 12530312829996) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 6020685853485732934) (lf 15349988228134) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195755057) (lf 6697698719199280) (lf 15195755057) (lf 15195755057))) (node (node (lf 24870464137) (lf 26222852160) (lf 24870464137) (lf 24870464137)) (node (lf 24878337687) (lf 13767281774638) (lf 24878337687) (lf 24878337687)) (node (lf 102039) (lf 5992631513925640) (lf 102039) (lf 102039)) (lf 17144231350456)) (node (node (lf 31050256007) (lf 12802256827416) (lf 31050256007) (lf 31050256007)) (node (lf 16794286637) (lf 7895481355115584) (lf 16794286637) (lf 16794286637)) (node (lf 51779) (lf 8386818906552334) (lf 51779) (lf 51779)) (lf 213279)) (node (node (lf 6588487205) (lf 13765134815262) (lf 6588487205) (lf 6588487205)) (node (lf 25954185905) (lf 8742245438120020) (lf 25954185905) (lf 25954185905)) (node (lf 31333388969) (lf 8319476771639332) (lf 31333388969) (lf 31333388969)) (lf 215375)))) (node (node (node (node (lf 4650039322884967428) (lf 197987) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14911036943) (lf 22581106728) (lf 14911036943) (lf 14911036943)) (node (lf 28506688194) (lf 15347295998984) (lf 28506688194) (lf 28506688194)) (node (lf 62248651) (lf 7331290957248550) (lf 62248651) (lf 62248651))) (node (node (lf 54878863) (lf 17068646789160) (lf 54878863) (lf 54878863)) (node (lf 10774259140674578) (lf 16519547359276) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 11829658509417544) (lf 16247771682858) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 32408720081) (lf 8390122004863024) (lf 32408720081) (lf 32408720081))) (node (node (lf 16530959) (lf 16521179750484) (lf 16530959) (lf 16530959)) (node (lf 50688695) (lf 6768205708162102) (lf 50688695) (lf 50688695)) (node (lf 8741146621743256) (lf 7330462296989704) (lf 8741146621743256) (lf 8741146621743256)) (lf 33356409)) (node (node (lf 7661177353) (lf 15413596962840) (lf 7661177353) (lf 7661177353)) (node (lf 8471211551) (lf 15420031539272) (lf 8471211551) (lf 8471211551)) (node (lf 117349) (lf 8317000722974740) (lf 117349) (lf 117349)) (lf 208171))) (node (node (node (lf 18616839) (lf 199029) (lf 18616839) (lf 18616839)) (node (lf 32124526251) (lf 7894103744345128) (lf 32124526251) (lf 32124526251)) (node (lf 14114132489) (lf 15349713500174) (lf 14114132489) (lf 14114132489)) (node (lf 63036138) (lf 8174891796815914) (lf 63036138) (lf 63036138))) (node (node (lf 40184467) (lf 15419380908078) (lf 40184467) (lf 40184467)) (node (lf 47008405) (lf 30097850412) (lf 47008405) (lf 47008405)) (node (lf 109141) (lf 15972897443896) (lf 109141) (lf 109141)) (node (lf 16808995413) (lf 8316593774820412) (lf 16808995413) (lf 16808995413))) (node (node (lf 22051) (lf 10878089968664) (lf 22051) (lf 22051)) (node (lf 33468797593) (lf 17066890948662) (lf 33468797593) (lf 33468797593)) (node (lf 108187) (lf 6909211901459464) (lf 108187) (lf 108187)) (lf 31777377)) (node (node (lf 31317118601) (lf 15414394378270) (lf 31317118601) (lf 31317118601)) (node (lf 25684700831) (lf 15420836846668) (lf 25684700831) (lf 25684700831)) (node (lf 62245573) (lf 8315216164049956) (lf 62245573) (lf 62245573)) (lf 219447))) (node (node (node (lf 4758337233296296964) (lf 13421544225816) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 6697148857535630) (lf 8458840408369192) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 61710027) (lf 15349719267364) (lf 61710027) (lf 61710027)) (node (lf 16524813913294) (lf 8597928898754602) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 41758343) (lf 25007290426) (lf 41758343) (lf 41758343)) (node (lf 16792832002196) (lf 8457054507267118) (lf 16792832002196) (lf 16792832002196)) (node (lf 111315) (lf 16797534316612) (lf 111315) (lf 111315)) (node (lf 64874167) (lf 8317006360119358) (lf 64874167) (lf 64874167))) (node (node (lf 7392742919) (lf 16513104893976) (lf 7392742919) (lf 7392742919)) (node (lf 33738815147) (lf 7261750335934528) (lf 33738815147) (lf 33738815147)) (node (lf 115423) (lf 8314938333350926) (lf 115423) (lf 115423)) (lf 201993)) (node (node (lf 14376786475) (lf 6768202486936606) (lf 14376786475) (lf 14376786475)) (node (lf 17071665) (lf 33093708) (lf 17071665) (lf 17071665)) (node (lf 16270021193) (lf 6697971986495524) (lf 16270021193) (lf 16270021193)) (lf 209221))) (node (node (node (lf 9505146765057542) (lf 13423693290526) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 10703754299201576) (lf 15416541862956) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 7825252091006094) (lf 16247770634278) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 29678185) (lf 8386548592046128) (lf 29678185) (lf 29678185))) (node (node (lf 7612489329617032) (lf 14183106911304) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 8668436978558118) (lf 23386429486) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 23374409) (lf 8314800089090056) (lf 23374409) (lf 23374409)) (lf 17143959761080)) (node (node (lf 8104935117636742) (lf 7472301445513240) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 50690747) (lf 7895893671979072) (lf 50690747) (lf 50690747)) (node (lf 6381115388755739682) (lf 5992633124538388) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 206113)) (node (node (lf 14641550885) (lf 7895476791712798) (lf 14641550885) (lf 14641550885)) (node (lf 25953925304) (lf 17070917480532) (lf 25953925304) (lf 25953925304)) (node (lf 33483510473) (lf 6626366559638566) (lf 33483510473) (lf 33483510473)) (lf 206161)))) (node (node (node (node (lf 83603) (lf 201065) (lf 83603) (lf 83603)) (node (lf 8468059663) (lf 6767379195386920) (lf 8468059663) (lf 8468059663)) (node (lf 20746823) (lf 14527762571272) (lf 20746823) (lf 20746823)) (node (lf 65918635) (lf 8597928361883686) (lf 65918635) (lf 65918635))) (node (node (lf 54878857) (lf 26222821420) (lf 54878857) (lf 54878857)) (node (lf 63794867) (lf 32241653804) (lf 63794867) (lf 63794867)) (node (lf 59089615) (lf 15349185540144) (lf 59089615) (lf 59089615)) (node (lf 16593399697616) (lf 8316454993688626) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 15281266963606) (lf 17072546181216) (lf 15281266963606) (lf 15281266963606)) (node (lf 25952612009) (lf 12806283359286) (lf 25952612009) (lf 25952612009)) (node (lf 63051) (lf 6626912288924680) (lf 63051) (lf 63051)) (lf 33354353)) (node (node (lf 14107828777) (lf 17062863892504) (lf 14107828777) (lf 14107828777)) (node (lf 17062196767) (lf 7895482428857416) (lf 17062196767) (lf 17062196767)) (node (lf 27576869) (lf 6203878945082404) (lf 27576869) (lf 27576869)) (lf 201009))) (node (node (node (lf 43848327) (lf 203659) (lf 43848327) (lf 43848327)) (node (lf 25682075279) (lf 7894516061208616) (lf 25682075279) (lf 25682075279)) (node (lf 5912387943877872648) (lf 16247764342798) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17075330639) (lf 8315766725174314) (lf 17075330639) (lf 17075330639))) (node (node (lf 55915157) (lf 23396677678) (lf 55915157) (lf 55915157)) (node (lf 49640085) (lf 33318563884) (lf 49640085) (lf 49640085)) (node (lf 6128983214411523092) (lf 15352409923644) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 13097123769010260) (lf 8317006091683900) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 87715) (lf 7469964983286808) (lf 87715) (lf 87715)) (node (lf 8471737899) (lf 13219136569402) (lf 8471737899) (lf 8471737899)) (node (lf 8811378329097370) (lf 8176261622958088) (lf 8811378329097370) (lf 8811378329097370)) (lf 197891)) (node (node (lf 24874666633) (lf 6415534129699870) (lf 24874666633) (lf 24874666633)) (node (lf 13219823971486) (lf 16521157978188) (lf 13219823971486) (lf 13219823971486)) (node (lf 60132005) (lf 6626778608066596) (lf 60132005) (lf 60132005)) (lf 212283))) (node (node (node (lf 44372615) (lf 13423691717656) (lf 44372615) (lf 44372615)) (node (lf 8386960926002318) (lf 15415743922216) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 11687544482993220) (lf 16246159497252) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 16455422287022) (lf 8317003675764778) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 3361483273) (lf 13770118172736) (lf 3361483273) (lf 3361483273)) (node (lf 7664854567) (lf 7894516866514990) (lf 7664854567) (lf 7664854567)) (node (lf 111255) (lf 6624438387743752) (lf 111255) (lf 111255)) (node (lf 31779433) (lf 8600956045414468) (lf 31779433) (lf 31779433))) (node (node (lf 5299825134215644166) (lf 8456226920750104) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8809175004832938) (lf 13769697693760) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 49745) (lf 8385581955961870) (lf 49745) (lf 49745)) (lf 197903)) (node (node (lf 5372023466279846922) (lf 13215365890078) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17070649) (lf 16520355831886) (lf 17070649) (lf 17070649)) (node (lf 6489413298765219880) (lf 8316453114640420) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 214345))) (node (node (node (lf 45956751) (lf 26213914654) (lf 45956751) (lf 45956751)) (node (lf 32397157039) (lf 23386938412) (lf 32397157039) (lf 32397157039)) (node (lf 107089) (lf 14523744937002) (lf 107089) (lf 107089)) (node (lf 29678129) (lf 8175717235849264) (lf 29678129) (lf 29678129))) (node (node (lf 81563) (lf 26894727240) (lf 81563) (lf 81563)) (node (lf 94777) (lf 8740316192483374) (lf 94777) (lf 94777)) (node (lf 31765065) (lf 8174200038640648) (lf 31765065) (lf 31765065)) (lf 65922747)) (node (node (lf 7661178405) (lf 13214573166616) (lf 7661178405) (lf 7661178405)) (node (lf 97855) (lf 14594331945024) (lf 97855) (lf 97855)) (node (lf 117443) (lf 6204151675507732) (lf 117443) (lf 117443)) (lf 204069)) (node (node (lf 14645748269) (lf 14589768017950) (lf 14645748269) (lf 14645748269)) (node (lf 99907) (lf 16522772275296) (lf 99907) (lf 99907)) (node (lf 8742248285587656) (lf 6626778876502054) (lf 8742248285587656) (lf 8742248285587656)) (lf 217429)))) (node (node (node (node (lf 9703941) (lf 199021) (lf 9703941) (lf 9703941)) (node (lf 14914706983) (lf 8737704047041576) (lf 14914706983) (lf 14914706983)) (node (lf 54365831) (lf 16247762769928) (lf 54365831) (lf 54365831)) (node (lf 16806894157) (lf 8317003138893862) (lf 16806894157) (lf 16806894157))) (node (node (lf 47000211) (lf 51182636) (lf 47000211) (lf 47000211)) (node (lf 32664022707) (lf 27681397804) (lf 32664022707) (lf 32664022707)) (node (lf 63283913) (lf 15352406777904) (lf 63283913) (lf 63283913)) (node (lf 16593398636720) (lf 8175718309591096) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 17055257) (lf 30115953760) (lf 17055257) (lf 17055257)) (node (lf 50688681) (lf 8459666921144374) (lf 50688681) (lf 50688681)) (node (lf 113355) (lf 8316174478635016) (lf 113355) (lf 113355)) (lf 33350209)) (node (node (lf 24874667685) (lf 6415121812836382) (lf 24874667685) (lf 24874667685)) (node (lf 17062190623) (lf 15420038889544) (lf 17062190623) (lf 17062190623)) (node (lf 30722629) (lf 8174203796737060) (lf 30722629) (lf 30722629)) (lf 208177))) (node (node (node (lf 52240007) (lf 213919) (lf 52240007) (lf 52240007)) (node (lf 32123999911) (lf 8458015774642216) (lf 32123999911) (lf 32123999911)) (node (lf 8177645701663940) (lf 15349983509524) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 6597710796861000750) (lf 8316179042037802) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 14430743) (lf 13426115510326) (lf 14430743) (lf 14430743)) (node (lf 64320149) (lf 6767929756511278) (lf 64320149) (lf 64320149)) (node (lf 7755433910044820) (lf 16247776401468) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65399509) (lf 8388199470112828) (lf 65399509) (lf 65399509))) (node (node (lf 10280714513697314) (lf 6133646028722200) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 7932237339) (lf 8741142436823098) (lf 7932237339) (lf 7932237339)) (node (lf 32815701) (lf 8388192490790920) (lf 32815701) (lf 32815701)) (lf 205711)) (node (node (lf 31321313929) (lf 7893277768440862) (lf 31321313929) (lf 31321313929)) (node (lf 98881) (lf 16522768597068) (lf 98881) (lf 98881)) (node (lf 62771943) (lf 8174890991509540) (lf 62771943) (lf 62771943)) (lf 199997))) (node (node (node (lf 52769417) (lf 13770107686936) (lf 52769417) (lf 52769417)) (node (lf 15179472429) (lf 16515256082472) (lf 15179472429) (lf 15179472429)) (node (lf 106063) (lf 15347303863334) (lf 106063) (lf 106063)) (node (lf 15195757137) (lf 8601227433662506) (lf 15195757137) (lf 15195757137))) (node (node (lf 7656974857) (lf 15419385626688) (lf 7656974857) (lf 7656974857)) (node (lf 5588619561984085014) (lf 13217526480942) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114375) (lf 6624850704607240) (lf 114375) (lf 114375)) (node (lf 33485083321) (lf 8390126299830352) (lf 33485083321) (lf 33485083321))) (node (node (lf 31050257063) (lf 6767926803721240) (lf 31050257063) (lf 31050257063)) (node (lf 8809174868251802) (lf 17068231530560) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 30257297616) (lf 8386544028643342) (lf 30257297616) (lf 30257297616)) (lf 199957)) (node (node (lf 16105367754402) (lf 8738939655454750) (lf 16105367754402) (lf 16105367754402)) (node (lf 17068593) (lf 27681945678) (lf 17068593) (lf 17068593)) (node (lf 6489413298764681256) (lf 8317002870458404) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 215373))) (node (node (node (lf 27829018247) (lf 21918971934) (lf 27829018247) (lf 27829018247)) (node (lf 63267497) (lf 16517668303916) (lf 63267497) (lf 63267497)) (node (lf 13040393801) (lf 15349720840234) (lf 13040393801) (lf 13040393801)) (node (lf 15194169905) (lf 6909217270168624) (lf 15194169905) (lf 15194169905))) (node (node (lf 49102491) (lf 33337176140) (lf 49102491) (lf 49102491)) (node (lf 7664849433) (lf 15416549228590) (lf 7664849433) (lf 7664849433)) (node (lf 65385173) (lf 6626362533106696) (lf 65385173) (lf 65385173)) (lf 32828013)) (node (node (lf 6587436553) (lf 15413589088280) (lf 6587436553) (lf 6587436553)) (node (lf 17062723131) (lf 15418965672000) (lf 17062723131) (lf 17062723131)) (node (lf 118467) (lf 8315214016566292) (lf 118467) (lf 118467)) (lf 200999)) (node (node (lf 8468586027) (lf 8742238190362654) (lf 8468586027) (lf 8468586027)) (node (lf 104131) (lf 17074675052656) (lf 104131) (lf 104131)) (node (lf 8742248285573288) (lf 6626916315456550) (lf 8742248285573288) (lf 8742248285573288)) (lf 214359))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fc4f973e590674149065410cc4e1349e9641054131859a820899a1e099982e160856a6709a3a0a49e462d59a6a69d89620cb8db650489865065e9b01e82d97a5d07a3cb5e930fd8226687826610483ca69f504709982913a2ce8a4115e8f41d8ef91edccb21ed84d17a2ce7a3c04edb4148ed91a3c3d60fb868e6815e5f32c8ca1796cc1a3078a6d792cc163285e376819a1e30083fe1749a613d9cefa41d8f29224cc1669e43b341e8f15089c2260ce83b2698846209988920a443b30899e3679783b1224de5a6708b6a6a082260ce9e462d588862579e4a68e9a7636d8b1e2b89e6e6819e3669a804a1fc82660b582da014807a66c80ca224861269885d268c8136351801e3598f6639b48931699e5a6708b6a6a082260ce9e462d588862579e4a68e9a7636d8b1e78d83b269885d22245e6f0ce826611482922b983c178dc33a099825e0989a0668c84520a48ae22b982d61499e35797c266199861268184520ee461319b867a1845e3711483bd184cec668c43b379699c2089833a7919a6a78d9a822588b3e7929a3a09982922d58b6269d9a7a36d83b21849a4a154889368c8d462248d663d08f6741d905d184d9c22588b3e68e87823838d6e4188e763d99dd218443b32d89a7a2b89e366a082260ce9e4a68e826616985aa0b782d668c807a0fd845215499b26819a4a03283e21e08e0e0ec86d578dc2260ce86170998b6a0a442271859a820899e6d224c13614542270899a621859a82224866a20648932249e366815e4307d86b178dd9ea7929a3a0899a6216c86166a08b6a0969e5a67082660a482e60da856269d9a322dd81361458f4639d8efe0aa83f610f9e31224de4a68e822669899ea16c86166a08b6a0969e5a6708266108866e0a482e60da856269d9a322dd81360aa9e6614543b30e99e5e3de42271859a8278d85866929a7a0899a060f88c0e67a825a79699c27929a3a1589a3204d85ae19c85163d28e7a3c69e420ec42271859a822da99ea7969e4a68e826611582920b9836a1589a7668c85ae6709a3204d8b76096982e60c83c20ee8b0630c8c2a199869a69f85163d18e763bf82aa224844201499b200d81462738226236810578dc6166a09e3679bc5866925e371859a822da826679b9a060a482e61859a820998b6a1589a3219c99ea0969e4a68e85ae79699c204d85163d18e763bf82920da9a762dd810e78d5e831838f4279cd0763d85e6f30884560f0481b1589a31185d9ea099861669d836a79c46171859a321549a4a3809e4a68e8db62c99e5a670830a2dd9e822ed88462578d6e4198e7e3e58bae552881a69a554b1fd8b6e208481b79699c2211895e2c98d5a60b87f2200804a2069e6e7a29a7a31195497a2ccb22d88c5a3058cc669f495f257896269a9e871fd8b6e2095e837929a3a36d8b2679699c240b8e764188d6e257896269a9e7f1fd8b6e20a5e7b30883c53b1c552692498727f89853a1ce863b15e770999e732d5829179bca8e2625e5f41d8f11185c25a79699c27929a3a04d8d4616b851e3d08e7241786167919a6a2cf896236c8d65185de4a68e85ae0968d4679699c204d851e3d08e723d882e60da9a7636d9dd21855e5b0999e5a69e8b620a4836a160855e1639a766929a326a08b263809e5d79ac2aa1469e673bf9e6341e8f45796de4a68e8266160855e1639a4a68c9a8238382623518b3279782922b88ae62d59a7636d8d624178e723be8f4279699ea798851a19986720f19a05798c5a616a82d61189a61796c2620c285ae7965e5f35182627929a3a0b9833a0da99ea69d85ae36d8d624178e723be8f42796c892795c00e1475e5327e8a8e2604f9341b8f91793c4560ee5e4b0d89e4669a82660a48576152857a15a8ae62c78b626709a326a09a4a69e813625882623518e0e35a905e39c8f42148866619c866a6819a6211583bd791c2662db8291790c0ca04399b178fc57a6a04eeb41b8ee978ecc320f1468f1a39a4978dde2e66c5e3369f8c6730a83c12adca8627d8ab5317cc5e2b98c6578bc25e01884260ab5e2336b9e2178ac05a2dd82ad789d41a2e99521527d4ba52d8d5e5275e233378dfe5ff5e1f0e383822d58bed786c63e1fa5e170f486725344fb34168fb1300d9ea68783fa681493b2a78a0624e8ab5038c0e27824bff3008ae22ff59db0c082ea6765e132a79e0f2828ab9782c1ee08a5df32a89df1781cc2e0f05e031ae9dff37c8dee2c648932dd82b1221c892269888525dc7f625d8b6620a5dfb07c80352efd07e3f94bbb2ef8ac62ee5df722588ad3a3ce8e3f55df320d88e532ac8362a7892223743cb30a83c9329ccaa2bd8ca577bc63a28681e11abc3ba0f081f630b81e730c8a6d074c1e626b81d11aac6ae29a86a977acc0e3135de712582e1778cb4e2fb5ddf2bd8ae23165ddb07f822d4fcccca32f9d8149cd2724ef96f609092e949cd2724fc823e4c55dd707b822d49cc24a0919271774d9c206e9a39773da7e69e8cc26875dcb0958281) (ReplayFast.packedGroup 6 0x30085b61a3868916dd9ea41a82e60049a0609782263008b320dc9a762dd800a3c58e763bf82aa16d9a6278b99b23c48e723ca820a687849a69f8cce135400b67a906a2cc837269d8b7600482263009a0608282e6002867215a9a49002c25e0ea83a62b6800a00582ae79985212ccc0120898c0267a9a06097820a41a82e668e8b323139a3216b82aa3bf8e763c58f463679a4a19c90222b683a9367c012681825e16099c204d851e3519ea5313c22668e9a1e3678b32004822630099ea681820a41a82e61549a4a1589a823139a7a3038e0e3d38e85313d06a089838e2d58c4e3058d063164c4f69f822668780123009a3a41a8e6e08282e668199ea2cc8c123138e870978efa3c482ae00283ad39bc2266878d9f1e98ec52cccad641a82260048c0267a9a0609782e639b8e8669285521609a326708d9e04d800a2cc4e8739b906a08999ea2b49a3a0048c02681825e08282e668787a63d883ae0028e860a94f630899a1e68e87a639b906a67a80123009a0609782e63c48f1639c8e763d88efe18282a60028d9e68c855e7744f4f39c8f7a1b64e6f00482263009a3a2b499ea2de9a7e16b9a321549a4a68787a616c9a62681825e0828e6e39c8f120eb80ca66c849a1fa94d539bda3a67a85ae68c855269285626a08f7a0899a1e1e9820a38086d91a3c6661a34d9f004822630099ea681825e082906a0b98ad22b58b760eb9a763c58f1a0dc8e7639e9a3a3bf8f4a16b9e560a94b331479e660a946d339b801d1a2c0126818226687856a1529a4a7859a31004d06a0b9822668782660049a3a1b487a61e39a4a69885821a2858615499c26a09a3204d8d460988b3267a9e9216b851e3d18e763bf82aa2de9a7e12183c92ccc01268e822668786d21e39a621e99a4a1a2826611d83b91b4c6d26988b3267a847641a8346082822668782667a083ba0f08c2230a9a7e34d950e538874210794f266c4b331b49a620049a3a082906a0b98226687826636785ae68c85521a485626929e926a083ba0f184863018c2269e9dce2cc8e0e4104d9f09686d2698801268e820a41a82e60899a1e36783f6121848266c8f4e3be8e723ca84d232c9e3e7734d9f1b49a62082822668782660ee83c230a9a7e10494d61d094cd1b4c01268e906a0b9822668782661b48e723be8d9e67a825a10285b27aa82aa2de9e31367d12660b820a41a822668782667a094f679a82b63675e8341a834669d822668782663398cce69e9a7e308847e0f05e6b53882b653d582f41a834669d91260a3801268e820a0899a1e16a9a3215485626929a8260c9a7a3398e0e55954f311e807a0f08af60b851271b48e723be9e6a32c86ee41a828e0049a3a08282e60899a1e09983c60f086660fd9eaa13499ea3cb82ba0ad82be39d8f7e44985aa68c85521589a4a6a08e021b5512744994f200d8b1a1b7853260b5e6b0049a3a41a82e60899a1e3088c2a69f8d36106834667a825a16c8b7a0aa46d3082906a0b9822668782663ca86d232c84d20fd8d9f1069e311b4d06a0a38012082822668782661b4950e44b9e3e69e9dce3398c2a69d83c62df8b1a14d83461bb9a3a67a85b236794f11b4cf2a082906a0b982266879e3e1b48c2a69f9dce10684d11b4cf7a08282660f186661b786d26925e3f41a828e3088c5560bcb0e37b803644cc2021ac4d9f36785dd408c25a16b85193d3c3f67aa80626989eae0ab4e873be8c4f41d8f2a13340133138c2a0044c4f41a833e67a825a0dc9a7608282266879a7e333856a15e854a6929a8268c8b2635180123089a7a34d8e0e44c8c4d004c01219982660f140130048e8539fcb623154013004868f41a833e67a825a15e85766a099c23518136148401341a82e60cf99ea0dc9a762dd8f4639d8efe1a382266878266004841278c401378f906a0cf99ea3d18e763bf825a0b9837269d8b760ab80121a38f4e39f90220998b263518ade30183c11a3c25a0fd82aa0ab85b60189a6212099b1082d06a0b9822668782660828ae62d58b622da9a7669e9a820f583ee6819a4a0f083c60fd86661a3868a68c9a620988d4660b9a3a0cf99ea2dd85b679a582f0899a1e0828b6269e83ee69283d66818ae609983c61a29a621a39a3219983c22da9a822d59a7641a82e636d982e1e385aa7a05eaf2de848669f420b0829a4a0899a1e0fb9a7a0f498326815eab0fd825a16c82aa0a98b7a0189a7e12299b160bc262351982e14658333088c6160bc5aa16b9a6211d99e9082c226687826660b98327aa9a7a0f59a061b982160829e3a0f18c2e29b5eab60b98327aa4f673d984d97aac2160829e5a3185ea71619a81504ce723d0851d41ac2660a4906a0899a1e0998ae62d89a7a0f583ee6819a4a1b983c53aeceba3b2d0763d04e933a48ec941ad41269286166a08226687826640f9a7a3838cee0a48b5635095653a1c54a68c4d6b35a81523a1906940fc2662d88291313cc0a2dc8c4e2b7903e41d901d20ac7f620a5ea32df8bf57a7cb7e)) (q (ReplayFast.packedGroup 6 0x9c8541776c19277b42372a9823508acaa608a422f2a9822d546c26e79e45d709a85d5543c26e78e415b00d815a06181d5542d50a54395132a294fd543cefa544950e38b9519775ca8a24e5dd32848bde375423b2a982396a0caa6775498327f8a8e253817226055177538962751550b5429a825455dcf2a980e204280360659e09260cd7e2605a83389951969fc0ee07f876208ccaa608c41672a381660865a7b27481d93a1c82e77d886a3a18fb93b1cec62194faf41c8fad69dcd9a18e8dd93f5c652184496b25289692aeca9e2ae4ba32e88baa5474e8320188650a4c292165401f00790163a04fc72d28b193d7c4f224f81313d6d0823f1495f09b895d3c8c7363c84a2f3658bc237248d32a58f5e3d6901a41c8fd642288d228b8e193c8c29a16f45df4168f21176c5da27485dd68eca4229186b11d7caa61d75a33039813153fca9e53f5a1f1ba821902ac0aa00d5a0714087e967ac94e79459c33d58f6f41f8f6d66cc94a20189653d4d0823d4582f0588035508c82e3fdd0823fd89993c6cf1a50855030528219507d08e3f4d05a3f4541b19081d13c6cf1a5068e1e50754ff2508abd14fddfe14f54f71d094e71b887d5535c1ee3de541705a81d13c4c95629b453f1d686b21ad853e3c454132868dd2274816a076512f24c88e544acd9a37451272a9874a77645ab25385a941ad0723d64d933658d922c6416705980353b5ca9e3b549872538985413c43673d5033253898125ec94e25e4c033058d063004feb35c8d7a2c64f1b3c694213f9c5261aa4f9b19187dd3e0c5261ac4f7f28681d93c6d41e3be8f193decaa61d481a208b4f4b2868f4939dca1a39d40e306780e13d8ca8a0864f4f2848bde3764f4b05a81da3d1c18606380353d0c16a0864f1b38994153c5c19600d4f130ed8b193c0ca1a0628aa6038815a19481d9056c15a00d4efb2a78a8a7834ed72a28ab93b1cfe63a1d07e3ea4e7b41c8fe91d7c75e0689dd939dc1920764e734068ed52adca9e2ad42830138281377c47e3194b933be90763a54b8f2e48b8e2754dcf30a8ca1353cb2636b8bad004c26a2e4801131fcb0a2bd806e0b64c573088c532d28c610f1c26e0f14c4f3438c550a1c2560a14c133c08e1641b904e31f4c032d28c512ccde963b947b72e087b52b6cb5a3184acb36e8cc62eb495f30883c1224ca12275481b3488c5d1edc07a0b8478f3488b4a2e083522fc45d71198b820d49e9916dd0523e045ab2a18981134d0163e643ff11683c10eacc522b88ca10e9de8e3b843a31f3834a11885050a2c2560a242271538219082c7f22588815006c9fa275401302182dd002c01a2b4906a002833e68e80126818226687820a0e883fe16d9a621699e3668c8ec669287a6175420b0028012681801a3049a7e2b4906a0d19a760cf9a3a08283a669285521619a326a08ec636d85aa1e343a70049a060068c0e69e8b62301906a08282e60899a1e0e987b631543a70049a060899a1e41a800a0cf9a3a1e983aa698866e0068ada097820a3ca8f2e39c8e763c48f423df83a61b58e020059a8214888190eac00a0049a060068c1269f8b8a3018ad22b2906a0d19a760cf9a3a08282e60899a1e1249e5e1348f3239e8dba40c8bad006d06a002834669d801a2dc9a7e0ea9a4a3008c4e1589a6235385d219985b62cc43ab0068ad62b1906a002834669d833e68e8012681825e0b98552160858668c99c26a0813636d83aa16d85a6224851e3d08e7240a905e2578bb90ead06a002833e68e834669d85866a08db61549a320068b7269f820a0ea878f6988492539861337389aa37743ab41a800a0cf9a3a0049a06097820a0b98226687878e18485aa0ea860e79c8f11006ce86692855268c801a16d85a63b1c012681825e16085866709a8204d8d465048ec5006ce86692855268c906a002834669d8012681825e082858216199c26a08d462c98ec639c8f1240783ae0068add3b1d06a002833e68e834669d8db62c982e640a905e2ed895f35988462574e8741a800a0d19a760cf9a3a08282e60899a1e1e98c021589a822c98db63139a6217485b62cc86663539a7e33384d22eb8e6f3cc8d9f41b9031353c00a17485b641a833e68e834669d9a8236d820a09984922e294e60b880221508d4e37345b700280126818226687826616d4c4f0049a060899a1e0ff86122cc4c030899a1e41a800a0cf9a3a1e986c20049a0668c86722cc83fe1759a612ccd06a0a38226687800a0cf9a3a1e9834669d8012681825e08282e60ea8f1239c8f2a1348cb23338ce669f9a7a1a3cc1631545d741a828e00283460049a06082822668782660fd84061009a7e66c8b8a01e82e2175868e22494fe350820a44a800a2e2906a0a3834669d833e68e82663058b1a36e950235c8dcd224c00a0049a060899a1e1019a7e2e283f641a834669d8ce62249e5d1a3c74244b9e021a2c20200d45b7101840269f99b22e2807a779400b2cc854a68c800a3c68e7a3d28b320048226) (ReplayFast.packedGroup 6 0x5c18e265bc5fd72df8aa23058d063275fd307080957f3cb7a0ab5fb37ec87717c8caa67c85ee31889ee17f2ce325fa5fc72a88c2a2e28cad7f0caa230a8b7e32b5fbf18785e97ecca522939fb17eec9c22689fb73768dd22f08fe97ecc5261ae546723d94657ebce9e3cc5fab2ec9fa74048f0d7e8c55e0865f9f2e29e097e6caa22a9807a041535b1ca873e4d65f972848a1a0315f9311e83c17e3cc220ff5f3712283c15d8c7567cd573309082464b7572313a87d55c6d7325c888fe5d8491324497197e2c8fa240971d5c6c90624597195ccc8f62429731072c06a07280c521dc876416506f284906d3f0c9de3f05f872d28b5a3725e83068875208d416f05b8a8e280897e40c8b6620880be7a0445f11783c17e0c16e25f5f672118bed672df660c683020cc99c97d9df660c982f66785f677d999d1789de267249baa0f39ced789de260f483e66d65e276df83da7174ba33c68ba278995617dfc5a204f85417dec10e04a88dd7ddc5021f85efb15e9efa4115f730bd83026db534b09090c94a4d29209093496dcdb727dc9bba0fb9b9d7dcc3e60fa9d5d6dcdb7274083f27385f6f11f82d57dac3966f85f670c39b2d148cb8a1485f632a189f62ae5f5f2908a461ad5f5b0af8b9527ec9fa223500b0f08c2a3088d39233cc7a20b88962338e1928ad9f606d9aed059ddfa059419f7d2819e08d489b0398035067c19e00d48330389f4a00d405f28a88962268ff6402805e20c5dcf77381317d5c0ae77e5f5326b89ce2225f4f20f80ea2375f2f0309f2d7d2c1fa065822d7d1ce264cc54f307e94f17d0cbb20269f3f3a990357cec19e3c55063243889620b90617cdc0ee08c5f3324b8abd508ca92508486f2a4882e21b493728189362b04fc329e88063f05f2f2f9893e221569b7cb969a38c96817cbce1e39296857cac3ce0fa83e67255f270f683de73c5f237c89f261cf872a4e45f274db872e55e5f237c787221ce93717c7c7321c687364e95e6b03d81313b1ca7a2258ec63379e6978ec82e78e48cb2328e197c6ca7a25b496b20189697c5ca7e2a097717b3c8067b35f132b983c17c3c3b23cb54cf1ce873e5335f0b2848bde21f5f0719186117c0cb820b8512b18c91297bfc9de79a5efb13d87d97bdc10223a4e7f3088e7d7bccb560d190457bbcb6a3605eeb38995717b9c2c600d5ee30ad83857b7cb5a7b6cc162c64a0f2838ed57b5cbe21845ed32d788213f0c9663f088b97b3ca7a77d8fc22595ecb37990057b1c64a0745e3305b8a0278c5ec3272888d7afc0be0745ebb2d9882541ec82e41e5eb72868be21978dd97acc23a03ec0fa00d452301e85217abc0ba0744bd72f58b197aacbe624f84fe2219e7e0e45ea728e82197a6c9d20785e9723d90797a4cb5220a5e7305a9e717a0c1d679ec18e0565e7319481d1507c17225f4fb315f85720864afb2728dd921bc99a3ec886d227c89e32388d914acafa360419b066852920dc83623750530699051233d41e2335e6b201896a3fbc8aa3f0cfc23fb5e570389e553b1ca7a2018ec625a5e6705c8d81797cfba77d5e570449e533c59e0578fca122fa906f41b888978ecffe4228e1978dc0ae00d452b14a814578cca8e25f903278acb662085de72a28abd676ca0a2b04b337728b3213754f30658145007c01e402512f2d48821420c2b617a507f30a83c541ec89623350771578346179507314985d941bc9ca375506331b88cd416cb52209407301c89d5415cb5a2d78dca272887d414c19a00d504b22a88ce3d68fb51abc26e1ab4f233638f2140ecaa244b42832d18281409c26e53c4c6709b8c65407c2fe676501b0c39e290a9c25a0a9452309a9de5147c262147451b0988519145c26214843af09885150abc25a0ab42ab09682a9097c25e0eb48131fc8811205c7f2205427f095827d25bc94a25b49672528965088ca9a0884e1b2a58e19235ca9223548cf2a488cd09ec25609e4ffb4068ff93a7d06e3a7501741e90613e3d07a3e34ebf41e8ebd3b9d07a3b94fc34168fc13ffd0723ff500341f90013eed07e3ee500742090053e2cf8a41550133e290393e7cf8a3e7483340588313f7d0163f74edf4058edd3add0163ad4ea74058ea53dad0523da4ec34148ec12b7d0762b746d341d86d1403d0764124eaf41d8ead2b7d01e2b7500b4098add28cd01228c50074028a31400d00e28c499b40089993ffcffe2664ffb40189993e8cffa26648333e88831785cb760acc25a0ac5e0f07b818a08b5a772869a7539dc63a39d47b709a87b50ffc26e0ff5e0b09a9e99377c26e37740e32a980e1781caa67825def09b9e050f2c26e0f248271fd8825355c956355414725681450b7c26a0b742e309a82e10eec26e0ee4abf2a78abd2acca9e2ac42db09a82d90b5c26a0b542d309a82d1262c94e262497f253897d228c7fe228481f1fd881d208c7f620848df2a888dd2b0ca9e2b043bf09b83bd0f0c26e0f048e32a888e1236caa223648e72a888e523acaa223a4543))) (q (q (ReplayFast.packedGroup 6 0x64183da40f98a161ec3e20fc9906628945b0f192632b99045497c786420c28a1df996a80f926265a879265550330a2877e27089c61ee996a802a03e516845242044730fb83d284d445380f8622516428b0a28452083a0e5114caa61df828a114925e154855a155a12a1db85a61dc85d228d89a240c987e11c87c661e587f1f1989511cc3f6011987e0a18ee27a3992e11c82a964bc7c663144730fd82a62de80621f28472653849a615587f2c78b462d0882a667581783e8285497c28a84a89c6114828a1df89c22a987721db85e60ad9f99114c28a27089a284b84521568dd1114c4520a2877e2a78aa61f1995a804992e130925d4d7e0c2048a0aa0c782ee60544530a2877e27089c61bba03e178855683984510a2c77e0a2a03e498c626114ca9e114926209187164c752632a992621bf9279114ca9e2a9824a08f93a21bf93f90a2c77e2a78aa6114828a1db8626497428b1148572151856e15a98a261f9952666804604d8b420a28eee3b08a9e2a9814e092845b08f935d114e13215a98a284e993a15c877e27089a28008dca114881a664445315a98a284e993a15c999a2d085466548d4615b987e04d80462718a520518a36268903226f8dfe0f78d6a641896209b83c666283ba2c18876116845284fc08a00d613b0fa83ce84dd992546990584ccaa61df876e18aa12f1dfa00184ac7a21f19959848caa61159e6e848612705a925f849925e092935d849c23e0919299848e0221dd611f172a11b2e082d5145cd4614561175568e4255d5f9b7e68e4239694c9844d11644480a9842cb56842610f11d8775842c37641160bb0d7a0b983fca4e29486ba1219fc680e601327089c62a9a01160ed83a83f9895841cef23a98095840c0960538ebe3a660ff609832665760fb3a98ef183dcbf62bd8c5983cd80639097e97f6dfda2a796fa5c58e3a5c160ef2e282dd7f5e0ba7f557672a88a9e22997665e088fe5ca60eb31b9995604e0ea60498920c79821604c32a0c4981183ad92e625831660960e727189a207660e35a69691837c24242e60db2bf82ce00d60d762498220c99941834cb820b75fe783487b27f960d364d87be65560cf01b806612960032a7a0028298e5a38a97f5832d3b220193a980fcaa680fa0ca80ca02780993c5832e03e2a9939658ea0c71cb961d830e0be64b98920bb98c182fe0be620831263160bf0be82ea62560bb2e0a0b701b82dd82ccc0e09760af38e9609808c9c227185ea179a0227ec60ab604830662060a72a7a0a6800980a39097f1829ca9e5c596fa38c970d820caa256ea01f5c58c7a5b6600b2a9a00a820a01e80b60a32e282d5827ca9e58695fe38c9611826caa6586938a1ce958962fd6165838e5e58058430b999660c8831e668a052610586b0b9985a61183220c7986a814980d614d8be110842a61458bf612843662f5fbf27089c67ef609701e82d1824c57a1fa6083824a00b802a081824caa680b939e821c73e59c606381898c260882f2624606381882ea0bf9811818d8160c5988180bcaa656fa02e3e0a0857f6ca9e824a0627f68e5a5fb60632a78e5681860933888e2a7f6608f583a08b3898e2257d608782193761c2936d821c7161ce957d820caa682095a61c59371820caa61be86fe4e35fdf2a99f224e39fde563607f396a07b38a960181dca9e81d9602392961581dce2681cce1e57e606f2a7a0693e0ca522938f8181ad5ae38995bd819d89e64d82ea632583b60e83360c798a960ed83a0c89811818ce525bf60372e0a03560fd83e60a605f01b82d9658d962655605b6278e0662c605701b82d160fce0660f605301b99ab2e082d9661d9aa6618dfe65f5963381996166ace0638099a9518d8ca38198dd515d45651898820c698d9518c3020ba98a9515d89265082f6630542b50a8e2638794a950ad4c238c94ad4d3c056026533f4cf934e1cc94554cfc73e1cd933d4d0d42a4d0873e1c994614d0caa64d3872a4d0604f52aa04b38994c57eeca9e52b94ca44894ba38c9fba5305fd77f584ad0e9c3a67fb60232a986921dc5f9b2a794b238a94ad106e04a808841a7e660238089939812d872665841665360472d08d46358603f2a9a03e810c7161c286fe4e4603f2a9a03e58b86fa4e6603f2a986f21c193a580eca5229389c22718aa61ac85e61dd60370b6802a2c6545b2a9945a2a9a0364d1872e51e60372a986fa1bf934d80cc73a1c8939d80bcaa656493761cb95bd80ac05a7f360271c796717e6c3f6111843e6159f9a63060230fd841e10498627e698cd807c7261ca93c5806c06e805cb8a0b660131dc876e11885e5803ce6a38f8e565fe600b2a987121c386f64e9600701682b1800ca9e38d9fff3998e4e5fe5ffb3339ff72dc8bb17fcc6921db5fef01884427f3447311c846e61c5deb2a88ca632c8e0677a5fb32a99fb21dd5feb01b80357f9c7aa64b5fe318f83857f7c71e56947d718f87d550acaa650a94461cb9339516d45a4d087165185fdb2a7970a) (ReplayFast.packedGroup 6 0x26f89c600d83c60f086b26368482022445741189c22688b622da8dd2661a0a510bc8c20898aa22a78aae5b3434b0d284f210b82267f6442f13a83490ffc21e4f1434b2948a4e0d283fe1bb86b680284f60ff8a52293834a1bb86b6802878e1879fbe292826a27089c6178852e4d49342303986a10b98f6622831e1158322607991631f8b4a80d442f2948a4e1bb86b64d0842e3c7812260e90820f6982a0c79955420caa262798b60f8866e62c95a65658d2231b959d303c3fe2948a4e0d286ee1ada00a1e3861e27089c61788a367e84a4b04584f64d09e0a1758ae241198391e3caa67c89fde6669f1e1c9962d0ffc3fe0d28a4a1e39fb2048810e61689c6268980e07881c20438aa22a7812a14098663298aae61c8cd24c44a4b0ff8a4a1e3c10e61843ff0d28a5229383fe1e38a4a1ad990665a83da628836261e4a4b0d287ce7ec478f0ff80ce0d289c22689082303936210d985263d8a4a6479356622878e2068dd91e3c78e6458b723318dba0c88b2e2eb902e3b9828600f9365292c0ce0d29362614826a10d98fe63d8a4e2928c3a0fc8cba3818c36622833a3e69fba64583364d9c1226074c0f42083fe0d28aa2329983e1158c0e64185027ec4c0f10993660f898ca303989d4d9d83e63798b2303c33a3035363649998210983da0f898e262d99a64d5c33a40f508342093554d6d8be4d695fa38b95f54d6ce3238e96054d5d3562a795fe82b96194d5ca9e8229602394960d420c226140a06e56e4f1f2a889c22688ca63458dda81da09d3a2cb6213d90450ffc34a0898a9e54283fe1f38e8a53b94de1408e3a5384e8b0338aa227089a23a28f1e10d985263d9082376991636e953a31e9571420cb820d48f9a0b68f1a622806e0c7981d3c7d92610998e23c78f9a0d498b66108f193e6c33a79d4f1f6598aa22708aa626899a23768dba54e80d24d84e8b2a88ca660f84fa3468d163c68f1e3a2842663d830a6454f1f420a01a60e4e8b26f89a2791887e30398de51898d65d998d1303caa22e28e890ffc226542834a2a8990665a83fe6288c0e10d842666598ce2e2833a3a2d26232b4c0f2a894da53b850232993550ffc3fe6648c0e03282265428aa209d8b3a3e694da53b825e3c78e8a1409dea4d5e0ea5384f9b089950a2a8843610999966338ca62e284fa3458cae3c68c7e828861e60e43ff60f83fe10d99950ffd83e6658aa253694ee2308c6e6638d26538434b25799620d289c226883fe4d4810e3e6985e65f935a4d58c4281d86463769fc26608e16140960d4d6c44610e99827f198c93e6c10e0ff99620d2935a61b8f9a111843a6699fc66374f9b4d58f9a81d535b043834a0ff935265883f24d69356661a05a2da9ef94d6d35a6119e6e319984a10f98714d6c44610e8c6662d9e6e63853572a9a09a4e2961a3e0872e56843ff293834a29489c2268996a6648e060ff83f2319810e62883ba665986279b86b263385621528442374a09d0ffcaa22a994ea55d953e4d98c7a03499966188c2a0ff53532a993564d494ee533872e3e094d14d5caa653e936a4d58f824d654fb1cf87261cc95063e094f9666caa67f79f1e7c89399662c55e1ac53572a9936a4d487364d559630d28a52293895e0ee86b20898a522a78aa628d821a05a8566657d986656d6fa4f082424bb593f31e96d560fcaa23438ca50d2c95e0d258274d1946e09092810d2d82679b993e816834a09b822627189a279383c264b8c7e1d085ca078983e658831e070928164fd8267f19e6e0d2826e0899e4e64b8742172a08251d984262d542b50a94c9609c10e60958ab2a9877618aa039609c3c22c1826e793869229489c6048982605881450d2c34a0d884f6848434b2a9834a13d8776188a021497d7e65ff87c738998010d2c9c2268834a0d48dda09b9e4e0f086922b98b021649e661654227089993e1f1501b2948a4e09c826e1ae445711598fe0f7997d115c3da0fc991d0a2cc362c642270a286e6089925d096c25a406422708986220a2877e2948a4e2a98a361b9821a115854e1dd86b1089c28a1df98aa089845614142277e6822662a828a13c812265687ba1b9982a62782f263244572948a4e28d86e6086854e1ac84561ae595b0a28a52293856a15290467c486b9654c5261dd42270a2877e089993f1b98289089ca5228d8226636592f0b58af60f058db2948a4e2a986b21ae85ca84358c764f83e665b58ab0a286e6497589715d8219620cb6231850330f3989d0a2caa61df90321db828a18aa001497c7ba1f299350a2caa61df90321dc925e13882891f1c7ba1f199550a2c28a7f9587f65f99360fa989d609c9be271a13d4d7ca5228d8219497df9a2a9877e40c87720a289c22689fe6804846249790821588dd684b525f40c8aa61df87720a29fe61189e764d7812263198960bc9825420d08249798aa0bb98d9497c30a0c89881420d8c665782f6625503342090320b9828a497987a2948a9e2a98a36849821961ed87a664951a)) (q (ReplayFast.packedGroup 6 0x429419607c0f278158130388035506c16a506580f552898902dc0be28580b6056576709985915c8c74e5c8571b20e88811a0c3961a0562f18b84f653d55a30b0838d567c7061be962d400e04240093a5565ddc26c8896276950731d6907154fdb824879c6154edcbe76483da6f5467b6b29a960f69aa919bc66e7299d3219c9d5d19bc66e725866a71b466f19e866e74b550726b9e7953ec0e60b1936953ac53253a54ef2b98af62fe54eb0618145538dce66dd83f274141db26789ba07654df26a9a79536c4f224c9e69534c27209a85e5533dce673e89626c154677579d522299d551e4d4661ea87921ef9ce1519d46673387b274e54671e68786732536b20e8089400c6fa4da48832239e9222040a72528a7a40040a30288002029546307a9ec943fc64a7ab4d4b16885923528541063d0fe440803502dc18e02d81d53d0c1f61b98f41515ca8e07d86e6281c172086492328189222ac541f06887666a0538b24b8ab226989ae2378a6608a496b29e89694dac6f21bf9399415cb4a415467f195867d4d9c70a80c536324497194d7c9067e252270658229487c3ce7c952032a29f3147ecb8a7db445f30a845d0a0c2560a051ef09b9e4d479c18a4494a3727d8a35006c94e006504b225904944ec1ee5d849eb27a89e2486511f1ba816a07481221fa508305a8e75280ca8e2804ba73be90822e9511b1ff8b061fe8afe24b935e2374a871fd89f62a1941d2e9c7f62bf8aee7d89dd62fb911a2e9924e489920247b8b9e2019daa31191392e9cba639191fd2e9cc3e2e9911e39191e9447c80639192212e9c7f676a8cfa3919d0647a84f62e9911d446caee2bf8bee2c38d821fd924247e91e6491921e2018d5e76b8baa36e911a18f9d4937dcdf629b4cc376d9d0a3309db94d7c0f632888d94d5cca223a534b0d99045420cb062bb8c59407d9ca420901e6cf831667b50074d2922919fc4fa2f8838d19dcf5240185be16e867619f82f26d3469b1a68a6d4d4c4521f851f313e87e9477c6561fa51db47688f624291dd476d1f223f91d9280ca027e052834a08e664d0ce4249452834718e3247550836729a226df82f26fd50331fd87fa7c24bcb2c68bca406ce5238e92590a4c36a0a44fc70da9e753e0ca1a25487fa36681922754f1f09090e5303c23e43c4bcb2f28b192f5c7461f84bcb48d8e2248f4a9f3978e2e48f4a5346c880646d4a4f0f783c671d4a372a1897d1e3cbca2f5447330a9f35115c45611c98fe0f9988911cc3d240c445764d98920f698e9114c95e1d1951910bcae22bd8c61106d87e10683e60fc9949106d8920fb98b1089ca9e114834a089950a115878e11c901a1068a522938a36086816a0588c0e00d8f1e042806e049a0be819908215386620f986ba1ac98aa611848610b98b53c7ca9e0d2822654284561e38472818981215398d92a7c34a089950a115878e1068a9e51b8aa251a8f1e51990813c7c2261e3841a2a7946e2a9934627189a204982424a0816a07544530d2822654284561e3841a2a8993662483da0fc98ea652895e0fd845211d848212198c2615994e2de80623c79822818803e51e946a0ab8c6e2308efe51c90823b98d1e0a18b2e6504f1f0d28226542845662499360f698ea0fc994a2578452121994e120985610b812642044530d28226542845662499360f698ea0fc994a257878e11c83b6406841a2948a4e1ac934214c85361148f1e00d80e63e09fd601b94553e0e062835a0da3f14f1f2a9947a4d1873a51249bf2d788291e3c34a089950a11589be64d98920f683f263a878e65249bf089950a11589be62783d20fb988a1e398b126fc34a089950a11583e60f3987e63f878f257951a1d68f81106c34a089950a115841a11ccaa61dba03e4d0441b089841a11c827214c80364d7816a30344532a991d6439873a45f441b1148456089950a0d28a522938aa602b83820ae807a1dd9342802a02e1ad8dde10644731148456089950a0d28aa616489be3c7826e1dd84760e080ba02b8c0e60b44530b982262948a361928c0e086854e058878e089950a0d28a5229386b211484711e3ca522938aa61db877640686ba0ed803602b878d11cca52293996a64e86b211c5343628996a0f99939420d8c66294c7f3258c922c64a4b1dc82b617949bf2938a521ae8226542834a27089c62a98f1e42085e61db44572948a366258c7e1158266089950a0d28a5229389be27089c62a989a24d781e2157858e0588a4a0d190763038f1e1dd876e1ae848284f4f1f2948a4e1ac8f1d303ca9e2a98c0d292c34a0898a52293838e2929082257951a11d86b1420c226542834a2948a4e2a986ba3c79fb20ad876d3c7c9c227185e23c74c7f115828e0998226542834a2948a4e27089c62a983420dba10a4d7858e05a855e31f86ba179876e3c7e03e64e847265a4c7f2708a4e3558a5226f8a9e2a98a4a308951a1aca0fe2e58b1a303d1be83790e5292ca9e2a9995d115ca5228d9896115478f2948a4e) (ReplayFast.packedGroup 6 0x145c13614559eb20899ea20a5e6f2dd82ad799c9ca3725e4f2ed9f3e0275df32c08c61595c9620128d6b04d8d4635a5653393979d1a0c6c61a04f5b3d68969593c0b200d4f5b3f88f5a41e49ef27b8d5e7b3563f59496563898e1e58f8efa5935deb1ca8c7a37a8e19223ca122235dc33818e0272f5dbb09c826a17655e338b8e3252955c738e8e2252b55c32b582b123ec8fa24388f257848fb57188fa570595f7249c221099ac50abc2ae7e98bad55fc0fa1209f494f9d95e3928e5e5c153931939ed54dbc80622c470705a9ec51c0c7061c093921bd936d1c0c6f21c093711c1c6fa1c153e32d094e92fdc26a09b84a51c7d5924dd871e55f4bf32fc93e631d94052fccc7a31c93e1224cbf62fc8d9a22453f376e93f275d8cb675e5dbb75f9d863389d8d76dc10e08a521f76d9f2a4879c4d76ddb6e6eb83d66d35daf58095fe3889dad061db22061854176bc50257d4b8f05a941a2e38591752c74a1d4854174ec31e0c19b35649ce2257f481700e8b26216896220599262ed5d331048c8171bc1921785c631d086461b787dd6e5cb7e3288ae62fc5b6b1d384ee1f94de737986ca1a05b270629b2305a8f7f1948f7d6c4cd7a2d286116a5c1a208b5a7b0f087460f159573378d4d3e5c47a2e09e090a2c9522558a56296828935bcb3e35b481365596f25bf8e225be414f22988562044017005814d35bc9620828f9635b4d67258820a3e58d65246ccbe2308919173c9ae17380115f9d6d25e88e425ec49d75f99a7a6a58e5e38b96fd004c0120b7808227559c76719b1257e8e4e56b5b133968e4a56d59c758495fe39995b90e9c3a60a154ff4c7931a3879315530ce4a38c933521ecdc621e8bfd528cd461474283010828202654972cb8285522c5ae67152970bb8285240d4c252a8a8a53f94b65229b124a594c252a9dd652089f24809f6252594a220b8a7a201890206d8e856c4ca0e52a94c381294c16aacc9a34e48af3ee88ad4e2c92e4e25a3304d814d5f9da325f98e3e39a97f55f9d7e639098016a5da7a5c28e325bc5a7b38d8e6239997ed68cd95e5bd5a23687946e52a8e625295a1f6878e5e39294b9687d4b667bce5253059cb7eb80a10a0e0fa0a040eb24980e9671de8e3b2a0062b5851d669ce4a3878e465fb48af20188ad668c1ea060871e088599f2ca825a2048f8e3bf598b1609989666c1ee2a38172687599730b83c5664ca1a374598f018840e0ab59876da9b960c09b3108cc1ee08c538b03c938a28f8a4623799672738229658cb4a2fe594f1cd829a70d51f319591f1650c94267656ef30c83c1567d94216652274898e4239697e1489d6ea38996ed415d9663898e5a5ac50036538e5a6584ec75679001289ca12415496b277896907ec1fa489405f289805d240c9023b1598302ea111233c8f223350770dc90753a1c8f23a14afb2698af965ac8762098b6637558636189335495ce4249559675ab8e425d659635c38e4260242bf0af838d657d71238e9701655d9565c58e525c2595738e8e265c1595338992ed653d712389970d652d8624ca8e524cd586338e8da33899325245c5fe3c847c72458e521f149175ff8e3a602490724198625a94907245890514fc6461f642cb1d682ca14f4b872e18da1587c72658759437bb859164edd9272783d673e576709c97650b2c2ca12b59273e3902d60ac16260a4f132c69dfe3c458632459861647c4e268c4907241969d645c0ce31a903a5b354171899415641c9aa7a64fcf3f38fae63d586323f96d155ec2720998592165814a6184f8b00f8b3a0a147071c19579080cf8a3c3415f0578201567c716567528b0bfa02949fd27e034928953ec0b206994f963fc0f6326903963dc82e23c886963ac07a0b755ab1c995bd1cfc73e56a58e309092d5019c06600d54eb00f8285080c20253a4cab28f8ca9498d2620f04a4b29285e155ec70e55e58df2a298c141ec8f241e58db24f8d41635c73a83158d361b9f51630c6e663058cf2d7882505bca021fd816d632c29a57f4e832438e81631cc3a22d48a330c88a1630c1f608658bf2d78b4a21f58b71c5870659258b30ae838962ac6ba65486b5629d6321ce96fd628c92677c589f627966a1c59685627c6fa1cb96fd37dcb0e2c187fe37d53572bf87fa2c187fe4d55873190911d43fc16a43f4b8f0d9861528ccffe28c4a377df8595288c6ea1fa49f70b482d60208b8d16ac17216a48bb0818a6d16ac9f616a9e2a28d48b322c8a2222e586761c9865625c9aa26b85e5624c87244b588b26a89ae178587f6c981b66a14d832b98b02360587b04a8abd61cc1ba07099c561bcb6620a580f2a3857a603586b2688a6d619db1206d9a3d518c6ca4b14a9b2a69461618cd5a7c6585f0309ea903ac0ea04c585b09b94424489ee5615d8561cb873e56658575a1872658058532a3980f67a980d612cb5a36058471ba9f75610c83e23a583f2a38a6d60ecc9a03d88e103fc0fe00d498b2a3898960ac1f206658230629e06)))) (q (q (q (ReplayFast.packedGroup 6 0xa8222090818d088cc7a1ca90f248d921a07a80d229f82226b38ece2ef8e0225b491705f8c7a264899605e9dea43c908e3f49e9643b417f535891605f8f51245c6463d48d8e77a908a41a89163d5911613d8a213d5cb062c38b162bf8aee1ba8bca38987ea14092453d4d18238991853a4cefa21a85be3034df700c802a063ce2606345671968a1a3668e7654b856644a4c0f47391be2a6ce26475486b21a8a9a3038a0e4344c0f21a8c0e38a90d9303ca0e2a6cc0e352923d22aca8225288062778a9a3ed8fe222a8dfe2594d4b38a9235322caa62548a8a07b8df5321ce3e3959259303cc0e39682464404c0f3908aa621a877e19990da3e08ad30629e0e1b6c6da781486b0928efa21a899b260921921acb0e2c58aee2c18afe1d5899a3be8bca48a8a9225289e248f88d2478882e47d889629e88f229388ae3848c7a3e8817e21a4a4f20189e23d6907a06d8fcd266c99a396823e3be90f1266c23e44048d324f903121ac24a457941e46048670928c0d203c1f61db480b18f90451fbc112781475748487564838e1e48546772bf802a13a86751d5d2123be920a38992151d4cafe00a8d9a068875250785ea1f9867713d82d916fc65a44745bb58086f65a145131b886a9143cc862b48c890a7c29e40097f50e7d4be39794b10a7dffe5c58e4a5bf42532019efe22a8fbe3eb81b621a401f1d5801e0949dae0a795fa0e6c646288429f1d5801e0949602387829d094c2521d487564e2839a0e7850e05f85123be9605144d942250893658595e67d88ac257295da2a58d8e57b89da0a8450f58f9942561450b2a482a10e7c39a0a787565448e1e583439b0a787563be839a38896150e6ce460a7c756586801e1d5829e57f42a323c882e2528a7a2019e5e3e8429f2a582521d487564e29f62775958a57a95f257395de05f8d8e25289e229e882e20188f23e88ff62668bbe3e98fd225988664188dae55a425361c87564ad875661c92ba00792aa3878e224ac99424ab401f1ba82520a787ea13d801d094c2a20a741c709481c658542a318f801d094ce32094429f1d487565638e2656242533929619071ce26584405f062981d00bd9d60bf9b35007c74a1d586ee007850a2bc909a44291764508a963638dea1ba914e608999a42a915620a802e1919166387916d00bca7a278894a17f817e09b8266094802e169957a3528fe23fc814a3d48e9216e85be07185120a8809219d82f2017880a6e4401f169875603882d21af8aee44390461ba87561d2914660890ae00c8b0e752999a456801e1b29171007d15217f83ba45190961fd87ee234850e1448a4e6cd9b4e6e882a20a7839e0e6880e202801d293c5fe0ee8b062bb8f562938c627504f572c18aee1f38c6248748d371a9b8a74983ce1f39cc1142d82255c9a6e03887561bb999a1ba92b651095f205f85fe5778a7a60b81ee5778d8e038821a2a29e5600d95fe7ce814608a981e76d850a03395ea16e889623d8e3a3d588d25828fba31a98c634e5a6f1d5961955cc6ea1d595723928e26394961658395771919a0555cd5725808efa5449616391960d55cce1e388956a57e9dae55bc6461fa556b3be951258155675599b0e07099bd559c1ba06d9a35558c0e2794555b0e09f020e4555713a87e13a1ca7a3a1554f0bb9cd5551cd9a2f886363765543193838d1b6c0ee1da46bf1af95423878e2e1b6951255955431b686be544956a3919575233cd8e1cd88cd1afc6be55c95425588e2255b554354486d954dc26a09983851afcefa1b641e707986bd54cc35e814456706485661794c372908c3554bc1920789b6a8174d973658bc237655271d3a05d547cd427b78d3d1b6d51e1b695263898e5255a552755d8e3a55946db7b986da542552305f8915547dee6542955a5578e2255486db1b68bd54a8c80673442930a485954a7c5021f94f87702831a6fa4edf74e99e52f5c6ea6814ba36fb9ab21099c4d21ec5ca82846db21e8efa1b6487b21e9ee6542493b1b884ed21ec6461b6c6da555419f0b5a0962bf819d13bc4ee2f546db7ba9eca1b6877e28386611b6deca2a28ed62af951221e9f623b78a8a24e8f862e8950a1ba8abe2838aaa3c6881e1b6929e39192a254795314a7cf1a4a7952e547c09269b4edf3b795453e1d5225498e4654746db1b695353a1c8063a14edf5538e2e55046db3c6880675a86da3e18ede69b80920935a6f201812669b5eeb7ba861e5425eeb7ba8e2a38d956d7bad5723939575555d5567ba955e38795597bace4a38c9575555d5567ba956d7b9e1163968e2a557529b11692997b2deca195950a7b995763908efa5565ee73968e2a3be955d7b3df863185ecb7b2863e5428e2a39395717b2d56e18f950a38d95757b1c056216809a7cf8bb978bc4260189e2e0358eb63c24c4f3058c4d7abd5b257d8e425835eab11aa0157a6cb760c38bb27e99e2d7a4c666150599f0c38b7621680422cd999e0968c467ea420b0128209522c1365225e7b1698541) (ReplayFast.packedGroup 6 0x38d8e2a5fc4a9b59497992a4d6ae20196e92a1cd9a1dd469b1a786991d5c34e1d5491b05388563e48fda246405f45e805e4578e2645c405f029805e24a917a676916a3879171017c99a4578a8645280a6092824642b805e4374a872bf8b0645780a61fe87fe32888da279811a2a190de090941a42b4a8702980f200782311b5c60e1b585a67a44a770128d6d173c9d2173471f1c0871d27ec65250449f32cf9655053cb3605340eb02c80e919dc3d619d487b1248879082cb3e08249eb0d6a11d279d356029499b44680a5265c47a7828af67e442cb2fd82c9262ca7a7bf497f02b991d25bc71663548cb05c980d22bcb820d7952682e486f06f809d1d5c06e7aa474b26f89fa7b446df1259f9d19dc402032a0b116fc5be19d9b7a0c09bc119dc2f60ba9d0916fdc426fc831a6ce453f16f853e66182fa0c29b7d16fc5be3e183120c89bf516fdb326cb832e6cf453f0ba82f6553422f2a98a6e26e822d113c44e711841e6a7444f104840e6b643cb0ba84ce3cc8eea7a29dca2b1998d0a8c48a0f242534f093b235793bd034c74655540a709480d202982a261c896d0a8c6765448ba5094c0d2094853e11342530348da64a040a709480a60a885be322919516fc2a216f867721b80d116fc5be26b8ed516fc252034853e44991ce38791d514fc0d23938e3649644ef25e858e25f42a30348e323929259094c8ca034c0d22a2825278480d30a8923e2c38b162bb8b062bf82a20348bca48a40d313b82a214f91be02991961b885be43c82521d58b062bf802a19d87461d0915e0418cae46082e20349aa20a691f244546770a8853e46f80a646586e27dd44ef0a8853e46f80a646586e21d58c6e31e922a13b915d16fc2a209480a61d58b062bf802a16f8efa46591be07f874a3de976248f91824578cae0b88c7a653911613d865653945bf0948efa14fc2a235282a2094923e6508c8649242a309482a216f853e0929b26436453f19d8aaa2c18b0e2c58afe2bb853e2f2924914fd1d61d2850214f467702991a916fc5be0298e2646845bf09482a21d586de16f875e19d46df3898c7a69f917116fc5a63898b0e2c58aee2aa8b062bf8bca00a9a7e32b82e245c83be1d2994e4919122195929d0a8c2520a886de4068246470824216f90c91b7d0f638e91050a8c252029875623491da26282a2438910631e90de390893a43942a31d580a609488d247687f60908246265889629d899a27986de0a889ea42e8a0277691b6294808e22b8faa63d49eb140863253d42a309182420a889f247542a32348242091899a0a88995266ca8646b499746c85be43042a3090899a27982460908a921fd90ba45f8a020608d8e0a891b5262c8d226587f6090824627a91ae46c90ba2258a7626249eb09089ea27c4a8716f90bd27cc5be43649eb090899b38985be434499737d9105262d07a2808fca22b91b51b7c98a42d453f1b7853d264ca12222498b16f91911f9c65a1f946774618e2646243bf0ef8e4239692590efca9a473425309483be283922d0efc0a646682520ef90fa091987247143bf479934247142531d5924e094891648b425343391fe2259dd64938a8644d91ea7c59222312882e23c89f209440a719d80a60ef922e493891738992510efd5120ef4677245951219d886f48d8e1e48f467719d886e25bc24239290d1245c3be19d886e2a790050efcba60ef486f21b88cb4408e1e441486f1d4886b21a8e1e392923d21ad23638c92591fbdc8e71683e66d547532a28ed62af89ae1fb439f578839d19dd8720efc6760ef80a61d4924238d92491d4c3be029875238f92511d4ce620ef467754486751b6c17226246831bd868119dc0a60ef86764a0922d19dce6638d923d0efc0a647183be113d1be4758e2e54491c10efc0a64a0418f60d886d029c18e0298e923be90da48f925a1998b062bb83c644f8c621b2920631286ea72582420e5910644e9179063c0a621a91d5029cefa21a80a646f8e26473417f1b69a81029c17e02983be3be8b062c38b162bf8aee063844e44e8bca458444f2c18b0e2c58afe2bb8bca43d418f00c802a063801e191929d0efc0a605f8efa43c913a45740a70ef8efa1d5844e19d824247d899a2258d8e05e872e07a8dea2a4894a27880a63b390863e888ca66846773be8242460444f18c83be05f8efa090915e1ba97210efce923be90c6088ce26434417f3a487562c18afe0fd8c7a32b817e19d8916033822218c8751088cc7a1ca86662c3803215090b23639dea42385de0888b0619983f60ef844e71c829a16b90a218f9c81245cb0619983f60ef8b0e00c8afe00a9e8215090b20b8822271c9be616b864672046772bf8b060fd8cae19983be3a4875600a909e04180d26ab82230e590a505fcafe2c183f632b86661d58c7a1ca8efa00a817e04182222c183f60ef8afe00a82e21de9ad270d842672a422331e8b0619983f60ef863208881ba6af9c82109840270486767374223245817e26086ea27a8032)) (q (ReplayFast.packedGroup 6 0x1af83ea646801e0b9831a0ba831664498ba606826a2e0a0ba817806609e85ca12a401f25389be64281e22d0801600098f20a18eee3b0854615b98ee61d81362588151005d8fa0f986bd000c00262e801663e801e63987a60f9831208e82563bb8ee63da8f2e13383f609d984e10599025428f1a22b981a070822d09ec9562548b4a7b642772e098fa63987a61ed9e0a169835e18281c2606425700798e60c4801663e83e609e827e0788b3a646423b00798e60c4801663e83e61e999122cb827e3b98f2e08e991a33984dd08ec01e639831200598fa0f999122cb827e3b98f2e1e9800262e84de1338cb233383f66488b8a79241e3253804e26f9909007c00262e826a255895200799222e28756606803e0c782561df81e23058b1a2c78b4a2d68286644992a3bb8db63da81c218641e3095877e00098ba00799221d5981a0c7803e08e801663e8d6e09e8eee3da82760d481e28464277005800262e801e6488756606803e0c7825663e8d6e09e8eee41985b63da991a1df8956256991209d990a0a0992a36d8e0e81186d663b4283253986d09dc00262e801e6488756606803e0c7801663e8d6e09e8ef2134991a216814e643811261380560a0425700598fa1ea800262e801e64887566068b8a09a85ee255895226c89b626782563058b1a2d28b5a2d7991264a8dd6642888a36d885a5aa425700598fa35b9509078c5a60aa401f0078c6a08e800262e85ee29589b226e899e0958e1664082760d3835217588ae61388ea60681e20c781c249f434f267825609d85ee26d9912376832236e84f6240425700598fa1eb89b617b899e0d39912376825636e97110d3cc6a00098ba29589b20d485d623a83ad095c9b617b899e6448dda0c88dba33194c613e9801007c9b22958c6a095801e0d383af08e800262e85ee26d899e0eba05e2e09912376832236e94c50ebc01663e87ae08e981a0c7947a526944631d850252f434f00098ba0b9834e0d4981a644803e2cb8b725258ef64048ac90aac1c2182401f007827708e801663e800262e87ae09d82aa2e08352817981a0c7942e31e94690aac5ee26d899e6448dda36e993e56d427731a8275007cc6a00098ba17b8a5626c89b6267801e23a85d66448dda2cb832236e8b723318bae240902e0d38ee653a9819007ce16640823a00098ba17b8a5e26d89ba26782aa08a8f7a007807a17582d231e8c726448dda13e8dba5ea42ab2678a3a2ae823a00598fa17b82aa31e8bf24f78aae1af990e3498d6d0aac99e28e8aba26d9dae2ab8e3238e990e4e1938234a8dd909dca5626c825723a811e236423b13a801663e800262e8462640878229789ba119823a613846a648809f0878e164f14017083809e61d804606e8122606831e043984e01580963a682563af8015095c2563a58e9a3b982864f88ace64a86d2156858a63b813661d409f63987be0c485ee25389b226e899e027981a07881c208b8f1a0fa991a26f82aa6429912222885a4a1422f606803e639831217b82760e482aa6468f8a0fa8ef208b8ea601480950aac00262e8b8200f894e26f8b4a6428b460a18eee3bc8f6a3a9861a0288da621188562fb8d1e643422f0c485ee09d827a3bb8ee63da8f2e18284ce16983f6556409f00098ba09a89522569fe9003c85a5204003253840a08b8ef23a9809e642804e00385ae63b82720008066606805a0aa4003000800e16b98ee25585a625685421a198fa08b809e642804e61383ae04898e61ea83e610383c90ebc22e027990a013984e0188ef23a9981a0aac2ee7f4400f08b809e642804e3bc8ea63b88eca7a382ee003981a01682a60eb984e10398e604a82a90ebd81a64281120aac09a215990d003c122639800e10383ad003c2aa0a98ad60038062147984e63b8272019409f3bd90123bc8ea60bb894e146990e10e991221d905a606884600f805a070809d146c94e624991261b881e2dd992a2118db62ed443b25389be6468b763388bb22eb884636d9eba64a422f0bb894e08b894e10240032538002102cb462ce990a26f9919000c0023bf8ee60bb894e08bd29609f804e011990a61d89be35b820e63e400364085b20bb894e08b8eca3b8800278582b26448ac64a5804e00f990a21d9819000c2ee25380020169296525981a2d1991221d990908bd90216c82ee08b82aa801843a60683af042984d08bc3ae63e990216c89b617b89ba0a585ea0bb8a5e2968a5628e8ad610298ee147902200382a61ca872608b9399102cac664085b20bb8272155987614682a6102843a639984e0458c8a606451b018805a613806660643af64085b226d85ee26e829617a82ee2978a5a255895a1b086b615098ee19a83ae146800e5704067254895a0194d6f0fc83da6464d4b2679869322c2f200f81be8419295246c8a62464c872de9fee0808c812fdd48a3a54bcb2b88ae63284ba7253983d0a7cda60a78a9e38c8e1e5be4b1727799b12c1caa66008e566024aa738a8e3e5ff4a9f0a78e42) (ReplayFast.packedGroup 5 0x8a8db63bf9016358401f60680026218152163992a15d98f236c801e003827663e86be1b28002621815215d98f205a81c24cb401f63e800e09d86be1b280026218152163992a253825626f990a2cf87f215798ee351826215d8266255895226d899e3698dd61e38d620d1801e301905e62e99222de8add095d8fa08b98e664683ee1af400f0009886054857663c858e63e822e639903e003991a0fb825509dc2760009886054855e63b857663c8a5a29786ba26d89ba09e834641d98ba16b962909ec002621815215d98f2163992a26d899e6448dd636d8002621815215d98f22968a5e15786ba63b89b626e816a4b281c2606834262e85e616b962509dc0026218152163992a38098f9095c22e6398002621a10a3c6832e644423b25389b22679e7e222422f000988608b8616048981a000988608b858e61d803a0b9833a0d8836a62e98f2644805a2dd823a642885a21b8e967a382b216b856263b423b0168002621858e61d803a2539e86211856221b8bf663b422f0488002621894e64a822e00382e60ce83620da98ba63c99122c98db679f99122dd981a0168002621990a2168bb640a9e8e0ac85ae15798ed003c002621992a60689b226d899e7918576411990a63c8b566448dd62228db60cd800d08bc002621822e63c836208e9e76644423b61d8002621822e63c8362791990a258812226e899e07589b226781222e6888a606990a216894e06d92f508bc122606987600e8002621894e26e899e17b81be077822e0b9833a0da98ba644805a2dd8b2636d88166429e862119e4d08bc12260681be00098862539e4664289624a383060cd98ba3e6991108acb7666341e3214812664341532979ea504bc4124a2401f2df8279005cee65254003054801e005822e04b80026468dfe04a990e33a8aae5fa412f356899e26d811e3728a2e3488bd26468dfe345828a472925648c411f0a78a9e40096f5000c1e208b81520058a5e26d89ba26789d67e18c4e648823a04b811e606984e08a80026408e161e883fd000c01e2d0801600098f20e898ba0bc83a508ed922054801600098f20078d5a26789b608b89d6372837a1418a5626c990e2368cd25f988c261385d6045846e62e981a64082f21e88aae51b422f28e899e2ae4153007801600098f22978a5a28e899e1f387d264086b62ae98fa3808956256861e191854263b866a838401f64a800263c8a5e28e8fb1005c00263c98e6005801e15c9929007d8e600098f2))) (q (ReplayFast.packedGroup 3 0x82401f172848e825400f0d0a05d000c002621801e8428002621801e003858664a9912019990a2ca856a160855263c987663b8db60128d460788d65019c002621801e2539e862db80c2411401f0038002621801e15a98f1007c01e644981a000988600385ee160987606f899e26e81de25389b6161992a3758db64c38962642823a7a1401f0009886606822e639832a0039e761608346154987662e98ee00e81be522805a3a58095003c0026218152163992a15798ee351857663c98fa08b98e6099894e00382e609d825626f990a2cf86be1b2801e019a10a0d0984e64498ba) (ReplayFast.packedGroup 0 0x6fc30208a41530cf8879019c846))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,14315832778760),(3,15828877396617),(4,2273100658525699920039),(5,27020857723396),(6,8670639898856598),(7,13150294462095),(11,1736990112672209195556),(23,51207214),(25,22292118931989),(28,4439367835568378503),(39,6766272033357327),(40,18151616032777),(41,105667),(42,13353361941641),(45,13838695608980),(52,25953400495),(56,81543),(58,27835850887),(62,6837815878689935),(63,7296520131519631),(71,65126592),(75,20218437193225),(81,12252775786643),(83,11407237869474308),(84,16449639108261),(86,7613177733124230),(87,49099411),(89,14663336150150),(91,55919769),(95,13219151822486),(97,8777563775788697),(99,561584912377357735586704392),(102,24602290323),(103,3429151252303135903),(111,20217631886863),(113,33331659310),(114,13766483585673),(116,24736245896),(118,28368253588),(121,1182763120097559780877466),(126,41756302),(128,188199),(136,13420732400152),(137,58556604),(138,10351427526348303),(140,49888910),(141,25543126158),(148,4475043132611002398),(150,20217631100425),(151,10492233332577802),(164,2254708166826115293858),(168,32126883471),(169,10347922430381574),(171,567718890720012741398022),(175,4187480712204341896),(178,576527182422131912791110798),(180,12530342776454),(181,15829952975015),(182,15828877659782),(183,15829951401606),(184,15829952974470),(210,58554545),(230,65372848),(231,16522783289896),(233,2003119425784651268),(234,16524814701742),(236,201515),(238,48848043),(239,51216481),(240,61430955),(241,61437099),(262,8318861535430701),(267,121575),(275,4295741783590068783),(276,31860293291),(277,7859057904404525),(278,7892169927186457),(279,62743211),(284,62740111),(315,15147331848357),(322,2128801100641636886),(323,12886153900104750),(324,13288409490602),(325,21043878585877),(328,32125832847),(330,17075374246100),(335,8175442374248489),(336,16655125669522),(345,4494080493966151833),(362,59091656),(366,4041781533458072127),(367,4186670920545378345),(371,4151137043749097111),(373,31319215759),(374,13081444705446),(375,217903),(388,33484296376),(389,64311461),(411,4258096022131628091),(413,20493046666767),(414,2180108500249846241806),(415,8777495992421512),(416,5660818100069358106),(418,13356719748742),(419,32275028708),(422,4006951489216804523),(426,13081982624938),(427,15285306875051),(431,44),(438,64072388),(439,32122162831),(448,6556823548625471),(449,44380808),(455,3465321337369165358),(463,1848139302702573190687),(466,8354667072948872),(468,115359),(469,32124522121),(471,49114783),(484,13081981837377),(497,33348972641),(501,13288409751721),(505,17137103626393),(507,1921854294739407362602),(514,30652330661),(515,13219822910619),(516,32271073344),(518,62247601),(519,55677125),(520,59871429),(521,30657319109),(522,59877573),(524,26088129695),(525,14321487286926),(537,15419376697881),(538,58820217),(544,7614420870335624),(545,15970888681608),(547,8776879538801800),(548,581386830296207356271087766),(550,13355109131407),(551,16592989691590),(552,54105771),(554,1154455548531271038495),(556,22829382801988),(558,8811378329097365),(562,55931557),(563,2292126543291641391),(564,33483494083),(565,11759150042745870),(566,16383207118022),(567,14321487285390),(568,16383207117966),(569,16383207115918),(574,4330717390196480558),(576,33330098216),(577,4330717392616596032),(580,14183085425233),(581,17068635517025),(582,2003438906652758532),(584,30256766665),(589,63292105),(590,32397162159),(599,62217387),(601,11970670340647492),(602,23376050819604),(603,6768205724679711),(605,64326293),(606,16797136956100),(607,27963249287),(608,127701),(609,17143954770068),(610,1948551218563944980),(612,8776878598490248),(613,22995357327),(614,63029955),(623,62236869),(629,33349025984),(633,32263462030),(634,16037322251431),(635,2256062974621686345),(636,8536936703509),(637,4006810749039628455),(638,65398937),(640,55937177),(641,29583833242),(643,115353),(648,50688176),(649,17143019446473),(650,3176525669672703001),(652,295536007888346133676176406),(653,4404040798633553060),(658,1163476399381655666900118),(659,3876132708717081),(660,7472512969771584),(669,4371124198607381),(673,8777908180835486),(676,3826102569230699072),(678,33319065665),(681,17074675839041),(684,30256771280),(685,59091664),(687,59095248),(688,59093200),(692,13219151822489),(694,64346858),(702,33481133752),(705,33348972609),(709,11970670339856969),(716,1034821363151667218948),(737,17075645570742),(739,4420331162640671385),(740,151305),(744,1737170469836129591343),(745,17209721459866),(750,12674635349135400),(751,213845),(754,32275024558),(757,63275704),(767,17074703667368),(768,62773993),(771,30115987520),(772,5318195852086902318),(781,8390129952855210),(787,32140282033),(788,62248169),(789,62247595),(791,123117),(793,62741675),(799,4367980327575576226),(801,1035021001272032513551),(809,32275012782),(810,15491598750350),(816,2199422119911302156368),(850,17209454072986),(851,12674429190720552),(853,17212950832818),(858,2237908869945502212),(864,33350342356),(868,8777913827689634),(869,17143556845752),(871,203625),(872,8454711736844824),(883,16524812836011),(887,62740135),(889,5660923447027194394),(902,13449173917031486),(923,185137),(924,219935),(925,33468265108),(926,215893),(927,32274470565),(928,3027305320353377849926),(929,3102076522762760),(930,31860286117),(931,219983),(935,203529),(937,207625),(939,199439),(941,207631),(942,157461),(943,201493),(945,12806291751487),(949,115416),(950,204577),(951,1736990112672211292710),(953,201509),(958,127713),(960,17137230495385),(964,566865534806481813436712090),(965,13353363517062),(967,6874167928717337),(968,5588935808879710742),(976,57767577),(977,26080785047),(978,17137236264089),(979,17144230548152),(982,3876132708717076),(983,16588417604744),(984,30248350868),(985,10387094950403112),(986,204601),(987,213819),(991,33460399252),(992,17140997254809),(994,20080727443977),(995,201541),(997,16034633436815),(999,208709),(1004,32941109914),(1006,213837),(1008,4088820295309897),(1009,61170341),(1013,33484296345),(1015,207697),(1017,13081982627498),(1018,8777776389260450),(1019,6146716136868451396),(1021,7444104811786046486),(1022,7732335187937758230),(1023,7588219999861902358),(1026,16589357407403),(1027,199535),(1028,208745),(1031,8174891275718697),(1033,24472538767),(1038,16593392077966),(1039,62214309),(1040,300343515571110536610863144),(1041,59855013),(1042,1016519721563463126084),(1043,2198555448270330287631),(1044,26086294679),(1045,26893926984),(1048,11760322838567497),(1050,215863),(1051,4494186185598529672),(1052,12875286273702),(1054,22967089928777),(1055,62747819),(1056,65367705),(1087,86681),(1099,61182149),(1100,8809175004832915),(1102,50683551),(1143,17137103102121),(1147,25684435627),(1150,16448427479207),(1152,115407),(1159,4258024827678390317),(1161,28504539732),(1175,17074701267056),(1176,23398797477),(1180,8741143252119672),(1188,4329377494894428712),(1190,7892177451516460),(1192,1811101766850277830704),(1231,6415121815199272),(1234,30648126089),(1235,9293627406422532),(1236,16312469381291),(1238,17074701294638),(1239,15420035998287),(1240,16520375747153),(1241,6768202503454263),(1242,7083486392946823),(1243,11688644666497609),(1252,33484300969),(1273,17074692866624),(1276,4295746327954907708),(1285,48050824),(1286,50672264),(1287,48062111),(1288,7444104398663094806),(1290,17072539105320),(1301,109243),(1302,25009410213),(1304,2069391371005626440216),(1305,2180469704806582484028),(1319,4476029670761226280),(1320,21043877537298),(1328,20432863768),(1331,2254040225876890908720),(1332,16929735394966),(1334,32400825992),(1335,33200091796),(1336,2180253249584195723309),(1339,17074032578728),(1340,23932512403),(1342,27025825415),(1343,17072534896664),(1344,29577262101),(1345,13353361944200),(1346,50364460),(1347,53310635),(1348,123617),(1349,2254761083836634001429),(1350,62223531),(1351,1159216193984630490751138),(1352,10915890115400217),(1356,31318429321),(1357,15967660888739),(1358,2254760801407108962349),(1359,2180108711771348426797),(1360,8776875235429512),(1361,17143552896681),(1362,52529829),(1368,26080788110),(1369,6627326236325913),(1371,33470904496),(1373,33483489980),(1375,6837817087442575),(1381,2254761506879107541584),(1383,4476100042207356052),(1384,4185826977995100295),(1386,3464895261824546335),(1393,15415744717352),(1415,1774244517161117179423),(1419,25953136297),(1423,32260022326),(1427,13838695605385),(1446,30113591866),(1467,53304491),(1478,7614420870303879),(1484,7472301448931359),(1497,25281250964),(1529,8459670163349582),(1540,26080788114),(1541,18224093612548),(1543,54345366),(1545,4041992231683391528),(1546,93843),(1547,26080782982),(1548,62245035),(1550,16589365548207),(1552,16383071558791),(1553,63275710),(1554,17075377134292),(1556,32805046932),(1557,7894104549654047),(1558,1690963467359837248552),(1559,16589900837033),(1560,16513108066840),(1561,8316176096614425),(1563,64334021),(1564,98969),(1566,59095217),(1567,4403826936893200409),(1568,62248101),(1570,14937676148402),(1572,61186757),(1573,14936870577318),(1575,7894518477127199),(1576,31998186126),(1577,4041993185411497503),(1578,2309308401263407873178),(1580,4185544952321740935),(1581,7893819194637855),(1583,8354461990884038),(1584,57767572),(1586,4041355880981877287),(1587,31865278661),(1588,8636142587293320),(1590,16593130197680),(1591,59078292),(1592,6765857840594975),(1594,15829951401615),(1597,5911824375046506504),(1599,32400837807),(1601,33200091784),(1605,1140159931321785052069903),(1609,7893273612173358),(1611,12530343563431),(1614,2254760801820231104557),(1616,65397473),(1618,32252150296),(1620,6765861872631832),(1621,12674428788067368),(1622,7894514733742144),(1623,2143215012239865051183),(1624,8742042127143080),(1625,26751087758),(1626,2301058793629967282313),(1632,7891833059590184),(1634,8809174864835733),(1636,17144231325849),(1637,65893547),(1639,1967268544432590345),(1640,19661703626254),(1641,32271039097),(1642,16035036089990),(1648,161591),(1649,17072545422382),(1650,20969114578953),(1654,65389264),(1658,32808995476),(1659,8737285285921320),(1665,32397162680),(1671,17074686575144),(1672,8742247067635752),(1676,18973426985476),(1678,15212555105970),(1693,33481125529),(1694,31457640107),(1695,49110687),(1701,25549422234),(1706,8495679441559727),(1732,33482459832),(1736,65352342),(1737,65355417),(1756,4258096021861596205),(1765,8742249091652776),(1816,33470903991),(1819,8668436978558105),(1868,3377775690885187002919),(1870,3392558803611570697),(1902,25549696675),(1904,8601227435997738),(1907,7331704637832846),(1908,8777846453801656),(1909,115401),(1910,33468265096),(1911,63036135),(1912,8742592823282888),(1913,115408),(1914,13449173369910831),(1915,65887403),(1916,63822564),(1917,11687544483519044),(1918,26080786054),(1919,8847113526539938),(1920,1088250721305268557792410),(1921,41757838),(1924,65389276),(1926,25953394857),(1927,1173364647401716808240264),(1928,17074673212009),(1929,4185967233640484909),(1930,64327877),(1931,1838984329988414986),(1932,55939225),(1933,13354303825033),(1934,157513921144741622433232223254),(1935,4494184054620508808),(1936,17205419931314),(1937,51728549),(1941,28102444191),(1942,8354875116201114),(1944,201523),(1945,17143959761095),(1946,14321480457864),(1947,1108825958292836601350),(1948,65352328),(1949,61165733),(1950,16655124866103),(1951,55675557),(1952,25952075406),(1954,203559),(1955,199463),(1958,1034912703362023300617),(1959,8742249091680424),(1960,8460704588861608),(1963,8459668279582766),(1964,1792763079285679926418),(1965,17144230531737),(1967,27026076308),(1968,8706511870202504),(1969,1108825956161720947204),(1971,17144229516504),(1972,62230725),(1973,17143962103977),(1976,8175373657133732),(1980,61165221),(1981,8388132652801695),(1985,33484296385),(1987,156459),(1988,60120235),(1994,8316453904472613),(1995,32399263913),(1998,26080788119),(1999,185097),(2000,529875341137308364835844),(2001,8736186447217176),(2003,27971654791),(2004,15969947823752),(2005,13354303829641),(2006,4439931887864602281),(2007,15212555105962),(2008,115413),(2009,8742248285587529),(2010,1755508979623324834342),(2012,3392910653373043239),(2013,32397163708),(2014,27836124337),(2017,17144229513944),(2019,31856088719),(2020,31451860623),(2021,17140319064710),(2029,2301059674753244688546),(2034,8459659542327920),(2035,10351839440555526),(2036,9292596612697092),(2040,8176060850326692),(2043,20218434833935),(2044,6768549335750302),(2045,6489131755068493864),(2046,6489096157701104168),(2051,58778177),(2055,7261191461961775),(2057,3465319681634631223),(2058,10351839440555529),(2067,8741140022226984),(2069,12530342776457),(2071,15828877659785),(2074,7894516874117166),(2076,4475464103966851118),(2078,7893273339265582),(2079,15416549474862),(2081,3465313213546520095),(2083,8459665850818606),(2084,16862225195173),(2088,16448428265639),(2093,15829951401609),(2094,31320526473),(2098,1958964517782580133918),(2099,8385998717784711),(2100,16036109831814),(2107,16448426692230),(2108,16522771750977),(2109,8460567149908136),(2112,721421810836704260),(2114,61164169),(2118,16036111405223),(2127,1829728308366578097288)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24388,get4 s24388 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24388 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2049202041444f76383ea6ec43a71e5844e6db9cf273d803e2ce81120e99ab12decb7a0fd848280a8c126dc4e6f09b9dfe665444f36d81120a58e926b2844e7638e6e7fb4e931af83ea6ec812e1048e6f7a38f2a1f0c7ca13642030fa9bb230282011e5c7961af87c23a49cf273d8cba39b94853a4cdb61f086be1f687965218eca6eb8e6f31294b91f0c6be1f698920d681121f09b6e3a49ab11f0cdb639b9ba26ec9a926e380421f04e6f1af8e6e39947db1f69b3536dccee36cccd676347970a786be1e59b6e6eb9bb26cd8db22659a921078ec211d9b723858db53b0cb8284682da50c8022312985936cd8926e880426ec9b6e32c81120d69a926e387c301587c11e5c6be1068cb20a787da3b08b822658e663b29cf236c84766dc879617387e208d821e1e8934536dd4ca312948d36cd93284683ba36c9cca1ab89ea36d4ecb1af829e2658e662e0841a39b85ce3b284766dc879e1f8823608793453b2ddee84689ea0ee85c67904ec31af8cb20d681123998e6e3a4dcf27328db3015803e070809636c8e9939bc05600f86be0fa9d4276387c31f0841e383ce0e1364e676ac83ea6b247db6fb83ea70947971f69cca73d9ce2385879651e4e0f3cc8e9e7f442cb2d2826e257806e82e8e0e546868a0b24e0f0d78f9537dcb6a15c4def6058099376c0422ca8dd74d39f3e7fe4b8f2e2847e373420304b82022e34db71719a3936ccee63e24d9732d9ff535dcb624d2401336f80111cfd3aa1cf96b1197d63256b829a51b40bb02e865e6419eb5142c9de1424d6f2ef85b5359d6b65b788065a84d6362d98a531bcc6e2934d5760a80351c2d35e5cb890e5d746f31c296861bc9649351d686592871a580415b24f815932bd3ca20193ed322c72e1c5966d30fca8a61e497b30f97ea25e978130fcc8a5548c3e54a4cab83293ad322cc42312977d31dcc7e31d4aeb2ba9df1321cc864c98c4a4c04c873108c464c14c7f31f8c4231196c131fd70631296b931dcc5e6c64c7328f88e1279da1673a8856739425702980f214689e507fc1fe0954bf71c486fe4dc4aa71908aa52e3cb7a74c4a3b13f8a39246c04224645cf26e85cd204ca462044acb1fe8ac9102cdee102414f010814d2a9c6ea2e345bb2a985b9067c26a0674bf30329e2d27bc8f227b4bb709b957d2e6c8c21108c852c3c53253c4acb2bb8b0e2b242c306982c21794b9302989321b44b533908e5a5034b4f3fa93912d0cb424898e2a5f14b4348997c92cfd63e57d829a5294b1723780a52b7d6865808396557489b02988992b5ce2a4fd4acf3668a0a374470b1c286fe5884acb15c87fe7bd80a52b1cbba7cf80a12aed64a52c829a58049d326b89d23724aa71c486fe5664a9f2a78e2a39096452a7d6623969649298d336396931d297d55e13094b1296cd9a71b4a5732a89211d9c7666a54a47803a0f23968e2a5fb4a3b2f998d928bdab24139c4d285ce6a3969325267de8e096498b0ba9ba525ecc461af495324c983918ec0f654384a917aca6229986b1077ca1a18e8dd6077953217a465b18e8d9a664456769d8be21968a1a36585650f2c4ba0f2494f1969a0524ac9d226b864e2f88dd523ad77a23a976a389977523ad7763be977239195125db469b228869913bd54a13b48db71d84266ae48af4bc99524b8488b48996dd21ed47621dd47a389946d21bc0f224c88e240e8a6665947ef2428fc11c0ca461ae46d70f39c9d05bc7ee05b83da1b5416f1c09ba5056c0be285815a05b9719205c63e40f47836dd9ae21e09b8508ac3021038f6608a47f30168b767d047d368583da67d47b76c183ce6bd47a7726841e6a9478f0109ec5146c7fe146478336b8a751d8ce6e136471f1a187e9128c57212847031fb83d26de46d772383ce73a46d31fe87fe23680a51b0d21e1b086d20f483ee6d746d36e083e26d146c34879f2a0fc953d1a1c37279d467714c913117bc5ee236466b2699e6517bc47232696ee23745b729e8b15162db2a6cb83d26cd45831609bde0f39bed160c3e60f69bd9146c7fa14680a515ccc9a0298c7d13ec4fa615937e1ca93f915acd4234c8ae22b9893232b452b1039bdd147cae22b98cad146c93223744fb61593a1137c90e4db44d713581b606e99f9135d9b60709af1134c32a6e644cb0e5872a6be44672258989118cae214a443b3949861105ce52532439f0e794b667b94a908bd33e08b9425102c53635543ff19380c278f43cb13284c250e43af1c0871e0eb871a1cc939d0ebd61e4e543a324a99d90dacf4e2848572372434f0d387121c593790d3d5d21c393cd0c4c0962e4a0290acd73620197c10abc2ae3988e4656e42af56d8e5658442ab0f5840219d9f0e135429f48786bd0a2da5a37f9a5109dc276679428727f828635d8dc90a1cb522d389790a0c0622dd840e0ab427709d9c2109fc42610d9c2909eda160c39ced09dc3266cd426324b9e69095c7627ac423b11e83b908bd4461ce9339082d70a5c18e1e5c041e338d8aa5) (ReplayFast.packedGroup 6 0x1f280ba147c51e41140bb54480ba22b864e4e4858e559479f0ef923e48d8e2a30342ab0a78c2a1e98c9a325848602988a221e99da35089762f48bde20894661e786be0f18e6e10682aa07d8ba6240cd662228806415487b1e9829e11f8d1254481260e2824e1f288791e9cc660a7452b2e6829d0aadba20fa9d6d013cc122bb8c7679d98da5529e7635087ea0119f760548cb2049811215e86be41185762b9854a2de993a013891e0aa87a6691404f0138dae24043fb14a9aa60fe9a9931dde1a2bb452b1008529304cc120114c2f69e87e1304c29e2bb8c0b30a8b792e6c4861f84b7b69e9f75282c85a4d349ef1a98d5215048733449de5011c872011818f3be881219189e9011c872063804627b8b79181ca0e7889cfa8248a0a2e68dba5c086064c84bab788a09273e4b7b73b9cf273d8cba7889cfa2de8dba2e6c57a7324b7b5e297fe31286bd2ccde1a27549ef21c89ee2cc8b377758bfd2ccc18e786887273c9cf632e81e127bc18e21c80462d59cf227b85cf15d85ce15e99ea73945e741485e527bc7ea275487321c8b32011497727b89752cccd322c8cbe279d48730118d3234e818e73c8b222cd88722cc4b375528b3373985cf15d85ce6c14b231fa8aed173cb36012857a1529cfa1739cc12bbd5120474827260882527fe08e582423b52e823a529420b68794a5078c20a0788b06393980527cd0565a849ef27b978638a978127bce5a390979d25dd6c25b18e265ad44ef27f8a8e13b444f113932d063c18e25d812634c8db677988121fa864614343cb58195f63929609063c04625d818d0aacb220a28332762418f34c8db609986be27b90462b88ae62bb8b6a0aa8576232818e0f286461f89a7a64e949e24799fe0f59a510f2cdb62049dd628387ca27c418f36d8d320aa86be0f2864618787e25069a7a0b598ea64e913a04c949e14388ee3b5920277589da2c8978e4c994025d297d260197fe5eb817a29380923848baa0634b230a28dfe0cc9d810f2c6be36d83ca19487ca5c192e631d81b60a249f351c97064b996a602482890f2c6be27c8a8a2838abe637866204483c60e982360f295b127cda2213089f10aac2aa1fa8612282d4ba51c8e4e52d49ef27b838e18f89ee0e386be34c8db615e864e1f28c7e5c09d8236b9d9127bc33e1fa8db634c833e43f86be1f289ee31f92e6184858e61949ef1fa87ca31f97027608dba7504977011868679d897636d89ea3b592027759f627868a0a1f297025ae97065b496a627b96e127cd3e65bc49eb1fa881125dcd3a25087ea2f8811d247c3320bf9c211f6c28a69687a766f89f268b45cf2588dfe35a41c7071960281c95fd143d25e6699fca601444f7d19315101cdfe27c43a70b18d550cbe06a56e42ab0aa9a4e0ca9d3d0aac3320cb9a3508ece2652f40132e08dc600442371e984061009acd013dc9276082aa6b14047011823a013404708e829e6db804668582f26fb832673b831e73282020b999362e085ce3e586be6ac9ce273c82361f887a20e9423b01186be08e84c21138db60b9829e0498d3a77988fa0ba891e14387d923edbae23e9ba5247c31a171c3ea760450f0498d3a2e0a05e11d9b721f88e165c2423b1af829e011802e093823a0c5832a6e382020b9841a2e085ce26584c26dc9a926eb82361f883a708793ae31293c1093c24e67583326ea424f0c68316693420311d89e900bc02e0c582ea67940470808046685804f73c812634e824e73a40470118d3a36d82021af844e08e810a0139bae6e9824f2ab9de625e404f0a783ea3999d7a10788c22ab87ca1368f323ca8f363ce9e8a4038eda3f79fee143824e24787da38581aa211806e6dc80c611d83561fa95b1011c2020118126695404736d8202044812666b99d6694841e1f283ea3028b3a4108b3237f804e0119a5a691897666f423b67583ea6944203023829e08086be0e986d24fc85c673a9b6e73c9cf673b885e00f8b3a36590363a987f202687da015823a6ac45c74fc86d2023844e2de9bae6ea9ba63028b222dc885e7fe902a7a3900e04b87da08e9a9210788c2320423b09b899608e9f92409807a0e4868a30b85c617286b12dec03e0fa9d7a760885e2cb8b9a7fe43a72de9b6e73c9cf673b803e2ce8b9a2dc8d96655884621683a673e4b9b005902d2dec6be34c829e36d844e2de9bae6ea8b220449a92107875e6e887ca31f84da1f88f3269e8d9e2b98d9621188212dec6be0fa9d822cb8b720449aca107875e75b87ca1368f323679ffa353884678a9d911d7c85a37643a778a9ce5080c29e0e98d3a1d786be106820273a9cf264c9cf632f8c0a2e69ab22de86ae2a288fb2ab8979080c3a61d786be0168d3a36d844e04b8f0a3a98c120fa8c0a0809ba62e688be23e9a91304dd7a6eb803e0268a47211885644b9d6d23ec12e7a38f2a10486be0a783ea3029ba62de95d623e84da7758a451e5c8a6739475f0e98d3a0a786be1f6875e02381311d7d02608e807a11e899658b875e)) (q (ReplayFast.packedGroup 6 0x54888a1e38cea2ab9bae72582f210994352d0c0ba29d84f62d080462de4b9b71d9d420f79b8d2dec23a1918a552d0c0ba04a8a7602e84f62bb8b3a1f689220119b9521dc8766924b3b02e84ea29d4aef011850d10adc1e723842a75f4a770118811295ca563b79c01295ca560bc9d3a6e34a5767582ee68d49f370a9bb20bc9a55248c92275e8cde75d492333a8cf676047db1f69d7e32e9d791f6ccd233a9d8d1b4c6d227c443f10f87da74f82ee6ea48a76a482f26a648776e982f270744436ec83de72642531109d866b184467564047011850209447a71d587a513bc88621d9c8a70684326b0842613b48771d58c1224888a67259aca7099e9a69447a775a885e6914757214885669342531d580460948d1621d846a0ce87a6185811e28ec62a184492376088a675a487701184fe21d48db2369c0121dc75601182521178d16346861621d8122043852a791888610c840618499c66578922002830e70749232ab88525cf973a39396a1101de4615d854a101487713c80451d5c046140804609484fe1d547971e59d811d5cd16047852a21d875611aa0a218a832121dc52a3458277048827514ac52a21d8e5a38a94b1222d9d669483de67f47db1f6843d054c15275e43230c89baa67583366e34323222831e0c89a4d240d42e5118e4250d488b74f832668d48737619c9210d9ac5209dc866e783de75747db0c282f66e347a70b587a32b89045118cb42222425309480463f1846113bd43e50d8e4a510440710c87da13b830e7609d8a6c5840674a44ef7099c2e6ba84066ff4443110832669599ae1119a41110dbb26a484466e7427713b82750a7c29e0bd9d861109ac5013c04e70947976ea83de72444ef13b82f60c399d51e3c6066b246d341587a638a9741181da920f79aa514ad4ae5328e4251d451f67f9a5610d99ad0cbc32e81f95fe390961913bdbaa69382f2708443375a9a460c39c19108c4ee10c9c2a1089c9913bdc86758842a705443f7089b360c89c0110cc43e10c9bdd094c046094846304a8d2d0aac9022018b41094c6be13c850234a810e0aa82527639d7a7259aca2ab843657fa07a56b4253054811e2f7912e1e582510aac10e04884f21408d2a1b4826e0f096ee0ee9dee5588ae623881f60478bde44b89760aa9d6e7639d7a6b29a522158aae230972d0aad6ee23886be0aa8c4a2299d726b08aae23097a50aad6ee1af996e2e9882a759811e2f78976312890232b8b4209188065cf429f6ec84426a4427f09f9c2a6f784366a6427f0a7827e10a9acd0a7dc9a1109aa5094dba20f79c89054dc8e0f79ba5013db360f79bdd011c0ba2a2815201380467849cf20948aee73b8cde0789e1a181425373c829e0aa825273b42ab3379e220789cfa7d887e21188486373425330a8a8a2df89223739e1a121848a7389ab22099f6273e82321e8821e094415302e81522508d41054c04621c80bb054956e204851e011804e054852a73c8c963268c9213b8d4202e9cee0298da60aa9cfa1848dfe0499e4615d9a167399b062168a7502ecc9a0298c9229580b9147c15255b8812011804e05484ee14a8d421e3893214747a7415973d1e3c52a0b98d4273b8cb23698a3a04981125529a166ac878e73945cf1e39a1513bc046013815214a84ee01385cd13bc04e0118d1273a9cf2054852a2f784ee7398797229897514ac29e1e984862de829e1e9847e6fb848a6ac806212183f673c9b6e2ce8da632c879673b87e214a47977dc9e6d14acd122f79cea25d912e1e541530138046054852a2759cf22cc8c0e2ea9ced14ac9d60a78b9a14a4c0b0bc9a1514ac29e73c8dce1438b7e3379ced054c04e73c804631d811e05483f614a9f7679d98da1249cee3509bee552812632045cf1739cf1054c11e31d804e73c80463029f761fa9e76636815273b8d425529ce66fb812633b86be6679a1533bcc660448ba1173c7ea2d585cd302cc0a0a74c836859ce666786bd31dde1a0474c135c7972639297292fbc1260e24a57099826e0a748272df8c9e2959de11c7c71e0ba83026ea471f6cd831a70842af0998df5063de76411864635e8611013c04e063804e01182ae1c78bee0998c0e20981e21438ed62a289a626b87ea1f89de6054849a15d821a07c899a049a13d303cb567a74bef0a78c2a11f84862fb8a8a24888261f881e1248cb7e2ff89223274bef1438cee0e79bae0ba9c251c7c2ae2fb871e78681e22098aef2df8b562bb471f14388121c788252fbc29e30a84862de9e1a07888262df92023274b7b1f888112bbddd62fb42af2f287a641186be78681e212f82ad209ccee33e9d8113bcb6e20940bb3258b4d013c04e55b80b90aac2663fa40bb01380460aa80ba2c88d4102ec04601382aa31a80ba3268c96324951224f812625d86be5528aee13b90462da89fa2de4aef0298aed2dec7ca22288ae27c88062de81b66914b7b2018f5a75b8c4a5b64aef0998b4d02ec04601380ba0aa487b366862a3d340bb0498932) (ReplayFast.packedGroup 6 0x4c40871098046027802e2e28d0a021851f8178131021c02e12480861f8811d021c02e10980463418c16027903e021852a093806e83b9f963669ecd109cc5e011442321c832614743fb6ec9a9210d9b4d09fc32209f435f2e28c1611a8ca1027c09e01184fe31743571088cc675f409f00b826a011842632c851a0fe835e0d68d3e24f868e7b48356257951a0ae847669f89761b4809e05982a90d5c6be0d5833e0d682e609a8236789829e13b8da636b99c60ae85ce2d68c620598d81173dcfa1b59bb5027dd726b09ce675487ca02744ef13b90123cf87c21739ab11a3c63e0d7c3fa109802e0d7804610983fa1a38d3e23b893e1fa811e30e9ed635f8d5a25d86d23f084611a3c426011867f3478131143c71e24288f65a7429f6e8829e73944ef2ca8bba2eb885a2dc9a550d7c35e1e543fb109802e0118d0a0fe8046109802e2e28c16146826a1fa8b4e0474087021802d109de1a20443fb0d5813109dc9a62729f85046d3625cd977e23c97a100bc11a204802e0fe91de09d43ab35893b500bc02e046804630583aa13882750fec27604689d6786811a27584f609d433b75d9a4a2169d6509dc11a09d823909fd29252942770ce827609f84250e1c9121c2433b046804600b827b2d2868d09dc11a011802e305827a0ce811a011903e09d83650cec04600b8b4a313427b13a83a9046c11a011802e343833a011802e3058d0e341811a1098c627f88b5a7c18439046c11a042802e0118d06343827a047954214a411b011802e343811a0e1832d046c11e011811a2d8826600b8d0a04b8c163258b4e411438725783f9046c04600b8d06343811a0e1864e047443f47491ba38991c910ac1ee203429f0f39c8904bc7fa1ff8b15046c04600b8d06343842614a402f00b812e046804504bc67e204402f19f842a00b80467e38e7e20484f613a823a143843e13b829e1f39c226a69c16331812d19fc04600b867e308988119fc04600b8c223188b5a19f87564e4842a0e1863e047475710a867e109843a55b852919fc04600b865713c895d10ac02e31580450bec4ea0f0411b4d4802d045c83621d402f00b80460458d761e38119045c42a04687c60be811609e823a195838d0bec11a1f18892477889210a811a1f182fa08e442b011802e04687c619f903d0bec6460be411b204802e1d5842a1f6811a8428d3d1d5c81210a87c600b80461d5954240f47db0fe84a60cb427b09e87da6fb47571f1804600b84332f8903d10ac02e0118d762048d2234984fe13c9e4614a832e221843210a87561b448933f1802d21ddcf63319ced20dccd633e9d851f6c27a24799e50cac11234f42fb0be99e6700832a6fb47c704781161e3c04600b833b786903d09fd03e0114117043804600b811609f8e8a011833a138903d045cb6213f904500bc02e045878e1f191de20447c72f88bee34f47970498d3d1e3c02e0478116786471f5a888f25b345d71758cd23409cf5175dcea3359d7d045c02e13f84f613881160ce450f27f850e38e9925143d6023949619108ccf63349d8500bc50e00b84221fa864610e442300b850e14084ea0f28117043827d00bc78e045802e049810a1c783fa12984222ab9cf634095f5045c50e1e384ea045812227c85d6108ccd22ab95f5045c27e10881161f38a551e3c50e1e3802e04283fa12987ea19181c51e3c502143c52a1e3850e00b832e04283f91e3c52a14384a6042802d1c7dcea2629c1d109c71e6fb9f7273b402f109802e6fb450f043827e143878e0cedeae0ce8e6a38f96011e3c9020118d2209d450f13c836614388a604899ad0d9c3661e38e6a38f94b11e3d4a639094bd143c27613c8046143812227c878e33485d51e3c9f25f988c2175c12a0488875143cb4a628a0f513bdc2a76182f66ec44072d58083020a11908dc23628b424f0939b6e685832673b408712487e1020cb8266a8086020412f111840501cc4123d9812d01ac06a01c43fb0fe8ba110ed42a8138e4a38794b109ec27a0c082fe69342fb10e82fe0be9a3510eda160c19cc9109c02e3029b6d105d34a8428b6a1844407385960d0ced5be38e95ad08ec33a08e43cb511943a38e94350d9d47251b8e3a51e40bb02e850d0d8d4365108e26511408302088910ced5c610594b1082cb56184418f10e931a388931d02ec0ba1f197f638897f102ece2e3978e465fe404701180ba1098fc62ce820a0ce8506063812a248850d082c42602e8fc6011820a0d9836204a84f624889d6184858e1c195664b98a164c4420b2ce842602e8fc601186161419e46411818e043812a0488ae62c789220f0820a0f284ee10188da657830a707442702e812a02e80461098a7613a85d61af84f60488aee23e878e64ba11a054888a1e58aae0c994a51e3c6be02e84f6048804618c823a1f787420ee888a0c78b99175c7da24885d60d4878d094c2521f383211e3cb7e3298ca22f28c2620d9ea1109c0ba04886be2ce8a7602e810e04a84f62d087da117804e))) (q (q (ReplayFast.packedGroup 6 0x648d9a04581dd065c6ea0ef8196067ce2a173417f19f84f21938be254d817e0388aca3c5419738a867e199819e13c83be1ba81a226081961db863a07892e25b793b658c96ce27886de5a88a1219f8bde24f84f20da98da34f89ca62f8c92318419719981e205f80e203b81961468e2a46e8035067c66606886ea0ef867e07881a60678be219381aa1c2845a38a8de207895ae4ed96321488d8e3dd8f6e39c90862be99a23869dea64541ab19f84fe1938be254d876a0958831067c1e20ef86ea068870a06781aa1c98e2a51b93b658c95226708521067c1e206986661da83ba0678e2a54295ae1979f69069c6661c885ba58c41a31ba83be07886e606881a659a86364b141a7072858619f81a613c84e619f83be1ba898206881ca069858660a862a13c81e20f288d22f794fa00d826a14741a71ba86e606881ca156862a366867e1dc988a17885da55181a618a9dba0b68afe41441cb06886e61ba83be078870a13e867e0ef86ea06881ca1b9832a1a3445b11695091a3c98218a8d9a77483cb078868e38a96de5ad96a24ed83ca5b3472f62786fe4ed41cb06886e61ba83be078870a07284fb18d9669072c67e0ef86ea1b981a207884fa1c287724e481c9132c23e4f441cb1c981aa18a8d9a77483ba0e59c7a06e81c21329a02072811506ac1aa542472707895ae08f937d1c2c1e238a92e1068d82a18a8d9a06880e2534981e02980351b7c72e3788a7e189468f63f94da20f80c5189c182363894a2a5870a78e43bf0ef862638986de09183be38986ea1a346df1b993a5189c6e638983be46991aa18992ce3c08e4a5a546270928e260ef86ea59c418b06281ee05a8ad2066862653781d253486dd1c7c0ee55843bf1af81e21ba83be04744e72f89ee10efc6ea1398e2619483be39691d23d2471b2e28d3d139ce261c686ea1c9871d0cac67e13986223668be20ca472709282424f1471f1ba871a38992f209192790cadee224a83291c6ce26078871a1ba81ee19987661c7824a47491d67ce817d1c7ca624bc471b3898666078871e1ba876a396832e58e83961c691d20ef8aae0ee9e56728471f1ba982a389871e09291d247598111c7d82a38990d6436981111bc46e1268d350b1c6fe0b1463b326863a25445cf07885cd1c2c18225281ea277882e3ff8a323b488c66684087781808608c46df507825602a46d739796951a3c6e659c467f1ba81e2204463707886e608f93a106ac1aa0789299077c1921948a5a15681dd18cdb0a7418962748462f12f84c650b45d74ad872649d45cf1b99669148c1ea148455753c9811154c24a49d453f7959dcd148c726379451f14f9111109c80629e842513bc8064b444972778e85078cefa078448f2079d9511ed75638897450d8d2ea0d89321109c82e41241e31ba81e10f2c89623c88a9078c1e25448b060f241e31ba9512078442306d98f5078c1e20d9ce620d943fb3878e2e5e343cb5c0839f5c48e225c343673918e2e5c543633988e3e4cc435f5ac8e2e5aa42373b182350d5c3563878e465ec43575eb8e2e5ef404729f80450cecc4231293d50cac55229243231c58bf50b2c1b668942c71cb872a4dd42ab499873a4af423708da02658e427f09f97150a7d3c21ce963509fcc8a4f0423725b8235093c1b66c042374d99395045c56e15585e1021c1a21da40472a088e900bc23e502401f007810e021401f08d802e045808609f807a66a801e1b7804640f824e0ca836509fc01e0218116011903e09f852a04788120938bde1b48d1e03d9dda25d9ed227987ca14388ae0249a4909fc046045903e00b8086007807a834824e14a401f00b808604587ea00787e1045c27e045808600b811e04487ea0d6862e1488d3d09fcb32045c64e045409f0278975045c1162f89ed6477808600b826a0448d3e35c8b8a1e7951d094c7a60ce42370428085045c02e045808601e89ea18d82e27778045045c02e0218236042811e00b8086125823604582520ca8811045c02e021849603d80a611e807a09a80460d6833e045811234f81661af89be05b8886046425303b80f60ad848e1258bea2f88112175879258f96f25c293ba241873a755423712387e1027c2aa1b4408702182521408046343809e0488236206895e40f832e14a84220fe4253011802e02780860488236206903e141835e09f839e094935909fc04600b809e0218236141835e04a8122206895e40f829e69d9e8218c83220f288720d5827d0a7ddde0b5423702184f213a8811021c046027903e10980860a7895e08d82c634f812609383610b1c09e0a7802e10980463478b82147429f0218426011809e40f829e0b18d3e049824e10e42c70a7811e0118b4a02182c61d3983212a42c71098046173802d0a7c0861098046027903e0b18d3e049824e14a8046027903e109808634f8126093893e7b48da60fd8cb21f884521af9e2613b829d0b1c086109851a011809e00b826a2f785ce0b1867e0b284aa03185ca3d245cf347a0ba) (ReplayFast.packedGroup 6 0x156d9ce6ca83066d242ef0fc855a68f82ee67c455b0c782f2703453f14f9bce0f69cb514fc3f20f89b59113c44e6ea85c673b444f11383e60fc9d15113dbce0fb9b7d109c3d2673439f0f89c55071c1c60a6839e10943cb10b99610cac2d610b83290e8c3ca11340ab00a80a90b1c2c656a93c50e6c02a20c434f26d8dd10d1c9a22708dd10cec34e1cf42e351893190a4c50231742570ce8255063d94a06342575008c464f642235ff86ca07d968903ed4f203e41971b086bd060cc621b040a7411829100ac0a6480802a060819621a924d065c02a3928915060c02a21a922d017c61e150403306087b21ef9d4100ac05e00c802a204418373c87aa736405f0e680a61ff87fa7de4033266802b02983a200c802a1fe80a663f82560d18f1e46f403300a87fa02998fe09580324368196475403300a87fa02998fe0958032431819646f403300c802a1fe80a663f805e09589322a887f60888f8228081961dd917e46c8a522429d961cc90e500cc02a1fe80a663f825623491ae47890ea065824242f402b1fe80a663f8256234802a478824643a402b1fe80a663f825600a923e091910500ac77e15987fa02998fe01787123908a961fe80a663f805e2e48c6a09589322a887f600c8afe00a90c643c8f82280855a460853e0b8877648691f60608e1a2528806277909270c9d963fe829a212998269745671fe80a663f8256219455b3789235155c85269945471ee801d14fd182363923d148c5224dc95a61c59591148c5221c3a085148d3a61c4939d147c6fa1bd938d13eca8e0218a05065c94e1b88195089c226149862a11f85d912cc4b213e85190efc3be7429d1632f9d190efc3be3388cca74743bf0ef9d0d146ccc23368cf277144fb3338cfe76f44e713f8381135c3e26a244c35bb86a235244bb13598660f8956503dc0f6226413f076813e072448f35187221ca9581063c18e4c4444b351844a1c89599116ce066a1444f5a6967d109c426590444b1cd8d45109d64a3879645101c08619d427309c826607243cb2aa969a5a48e265a5439f0e78e4a0e78e2659743bf32d9d1103cc0f238e86d50e7d66238c96590e5caaa530844d0dace2658e434b24f8d390d1c08655d432b828a11a34c430f0d9839d063ccb206342db0d18405004c35a00442d32778e810a4c08628d428323c8425046c386046427f13d9e7508cc3321d742270218fe507ac1e23d841e7021859d077c08616641db02185a1072c08616541ab0218591069c0865d941a30218225067c0860d2412f049810a04b9561064c0860a4418b02198a905fc30e1fc417737c81e5056c08656741171608589040c3020a040fb04080a603e40f35a38e325a240cf19180b9021c116078817e1ba86e61af867e021931a03397fa5be96821bf923648c818a43f84f252b97820569e3238d84c25cf97c65fc8806420881e1db9cfd033c6be57f96fa05a97fa5a08dea06290fe4fd94ae07a8e361a097f23dc8f7e420906a05d964617c8f21021c1e205f81161ba96fa48d923208f93f61c78116078817e5fe86ea5be86e65a086fe1af867e57f808612e839603380f25e097a631e88961128f261778e8e42388d6263872a37a8e1a77a8c6a21b97a505fc11605f8192503824605f81161ba9715064c17e04586ea5c586e6062824a4cd417f39086ea078811e04586e61ba819e05f867e26096ea29c865209f93c259b8dea05a9ebe42096ae5b0876e58d81922428a925b68932123419f1ba817e0789b26047419714085661de87e505fce4204581e21ba995a04586ea05f867e47291ce13c80ee14f417f04586ea1b9966e4bb95ba1ca86be0e582424f08dea05f96361da867e0ee823203c96c25b688ce23d96ae24f9ca105fc1161ba92ee09093c260a81161ba91ca4739811045c1960ef81e2045867e1b9817e067816a1df84f243f94b229781a25928ad21bc85f21db8e4e73386525fd41a339d811d067c17e04581e20ef81961b985ba1df90fe52c819e592876a2ae85f239397f61949e728159c05067c16a39d8e4e5fd417f0658e4e04581e20ef97f604581e20ef931e065923a48f81a605f856e151823e15593f905fc19607881160ef964a17d819e06883be0788116065955e5e18c4a19f84f226097ca1b9877e48e923e03b817e7738a5e24f9cda5d098ce4a841a704581e20ef931e067819650781a308f93f9067c11607883be06586e61df8ade16e823e4fe80e20ee819e193862a2ae876a0b49be1067c11607883be06586e61df83ba16e8ade067964a1da85f671e419f04581e20ef819608f93fa038923a48f8d55065c1160ef81e21ba96fd045c1e204586ea04741932778625045c3be1ba819e06486ea0688982065816a07883be045865219f9b2253789ce38a84623d396324ed96a227786de63f96cd068d08206541936c98195045c1961ba866607883be6c987720458a1a194816a26090fe7af8f7e53781da79c89c627d996a19987721cb8e2a027865e70c4117)) (q (ReplayFast.packedGroup 6 0x2d286be789812605e816e33d868d01ac6be017820e1c888161f884521158212081867e79681c60738126187864605c81622af8aea31881822d2806a2e18d3d01ac06a00d421705880f5071cc5e1af805e083872220587e21148456084820619f9e5a05e801e045863e187864605c854e3ec89be10b8c622d29e2610e901e0cc832663a832a6d19b766d99b863d7874621686723809675045c70a0f98425017c05e54686e231784527dd405f02186be1c8805e2d683962ba8c5e3188182305864618f984a04984fa07c8d3e16283c9017c72219087220178a8e18f89be1af8c5e2ba842e2a282160e58816042812605b861e191a0b61af811607987e200781c615087320a6802212980c60e88c0221186ca78983020bd8781071c1c610e429b00787322ab873a1b296220a695991ced8ca59147332ab872f52b86ca517405f1c888162ba808601782190e5c72219086461cb8c5e54483951c9c0861c9472f02187221af863e40f87271cc872e1c981b6109c42667447331cc873a06d87b51cec7d20f399fd1ccdae606d99d51cbc3e60f68a291c9dae20f49add071c93a1d081c51c8cbd6317471f02187dd01ac0b228780691c6c086065448f0958c860908979112c48e11296211bfc16a07640a70f18ae62c080a51b6c6da527467b6658a6d181c9ba26c895a1bf455b26989ae02244d71c388250c1c67a18183f213542ef1bd8a560bb871615683060f89b41054c1521c683e20fc9b551c6dcb20f69bc51c5d9ce0f899dd135c4d619e405f01781e51c4dcba76383da6f4470f1c383e20f69bb91c3db520fc9ca51bcc57234c46a71eb801d169cb121bc44c31a984c1123c666123444b169844905fc04205f446723c8465089c75a08946df09a86dd02dc26e02d419309c81910e9c26a0e947032908701060caf20998b0a060470b1f499d1000c0021c283d20f899451c2d9320f599751bfc08a00d46fb2e087191bdcb9a1bd9b4a0fc9c7d1bdc3da0f89b99116c45a62398ae0fb9899116c45a0f983f2651445b65d83ea64c428b0a28e0211646f30fe840917bd6ee1ab89b217b46eb1ba9d0d1b9c6f21bd86e667446f70fa83ee67546f368999de0f99a511bac3f26de46e70fc9a150ffcb620ff46df01e80351aec47a1ae42bf2f182bd02dcb7e02d46d74c292fe23c92f91b0c38a40785290dad6360da96311a8d3b638993c51a3caae034462703482420ac45ff63896b5146d26e09293e90a0d07a0a08fca37f8d6d12cc14600d449712584b274083d272944b30fb8625125dd5e72183d6738419b2c3819a1da43bf0ef84b233985190ffcb5634d417f2ca885a05f42fb6aa90090acd32a368804506bcaaa011c04603481ae3be87524ff93ba38d940506bc1ae5c28a0e08f932906bca0e3be8ed67759f6248089da0ac97024b996ba5a996d25b88d8a06b42b338d823e0d841af23c880629e894a1259df63ed8fbe5088e7a06b8969011c046034c0ba034963e5fa868e1af808600786ca7189679034c0861a397ea1af801e1b2967a03480ba0ac868e1af801e25e8c5e61c9312169864635e87ea13d94a62cf904617f9c0e6e6992e0f69c7d0acc68e00786be5fa86ca59e9456317897a38082fa5df98724c49db20ac80ba19183fe75385fe52942fb1af882a79f8ae62d9953a6f583e60be9d211a3c6be5bc97ea1b3868b021801d1a0c086086467f000867e0f483ce626467f64c83da62346774b286ca4cb463b5fc86ca59f405f07d81f2017463714981c9189c3e271445f318985f274546270f483ee72d45f30f89c5d179c21222e45e375e9ba60fa9ce90e5c39653f40b730a81e100ac02a02d45df00a981103fc02a03f43a700a83a5173c02a60b45c700a8e6d16ec02a17945a300a9561167c02a2d3459b00a9fb5165c02a36441ff00a81fd164c02a78d458b00a964d161c02a2ed458300a8f4515bc02a3c4456700a9f55142c02a54144df00a905111ec02a1a2416700a8165108c02a79543fb00a8fe90d5c02a77e42d300a9dfd088c02a78041e300a8b1900dc02a00d417b05e8efa078979a5e78e4601141e305e80463be8e2238b979505ec17a01186be31181e20888faa0fe8b9e0b4882e54492020d543fb011817a1af8c4607882223ea88062439f62775881e3be951261c83fa4cc84225ee892e3179da5108c806277890e1af8c4610884650fec6be31182223f28efa4188e2248097b5088cfba13741e30118efa7d881e25f79f623be8e225f641e30119f6238b8e465f8417b0119dd605e8e4638b975905ed5127758efa11e9751011ddd63be9512011974e5d18e1e5d2404715b9f620789dd62078a8a3be9512011978a23c97ce1af8c5e5ff856631282225408465011c17a01188ee779417b7d895121d4858215b9872601978e5009326362817a14240471af9f62544858215b804635785860fe9791161c89616d88063128fed160d7d238797d515bcefa5449de624b97b25ea8e1e5eb45675ff978a5f388063129d6d) (ReplayFast.packedGroup 6 0x1868e76085366b29cf2763841e0e880c20cf82b66949d4258f80a217e860267284d9028cac62ee85f61d84007021800670980a27bc8086760806603240d71e686f1032c0860019c2637785366b29c960329cf21009a5201583320368492757879a08780d63ab8f2a33e84d9036c08673c80a20e880067098dde7259a5214d813232980860cc85366b28056032840222f8926036954a3ac9d6e3a7804228240a3021800670983a22e38195001c0860289cf200182fe0ba9a52037e10a6eb40070218006023da52019c126130400702180a22df85366b280620e8808e04c989275b804200180960709d421a181960718c663278262007400702180a214d808e04c989275b8b7e6b29cf210380620e88e963ab800606581c63198486757821e03788be327400702185366b2806273c840e3a59e8e0a98ea23da8e9a3e3808e0a583a21a19e76750803207085ae001861a74b9b1a3698562787806676441bf0218a45001c0862d582fe14d9aca10380620e8858e1579d9274b85ae0a98efe3c18f0a7988f6a3a994a218380063699f664d340a302185366b29cf2103806276081be3c28eb61109c9603280da22f83022dd8bf20659e8e3ca8ea63bf83b20e884c20499a5209684ce097823e30180a23278ae20d3425b02181266949cf276083020a584be75b8b6e791882a232838d05fc086760817e75b825a79144430219d820219cf2150879a110454302185366b28cfa08a453704484c114bc2fe01684120c444c30219de6007401b5529e7e1d18019110c5fe757443b0499d7910dc0862ad801d0f2c0860f2440b021836e00c43cb250801d096c0860239d820b982962dd817e096838e75b8f0e5529012211857a2ec8b2676443a30219512007434f0218846216882275b434715083421e8433b193862219285ce1c4812662c42fb0218c2d0bdc0861638b5a10b83060bd8c6211582f90c1c086255867e09b8c2207842fb3068c1e17942f73088ad90b5c0862ab8151086c0860428c7208642d30388442177429f02187d509cc7be383420b411857608241db1798692079413f07d83b9029c0a634584f22f89e7634a8bde140810e0488086676813e5bb88e21b4852a0cb81da08b96da5bea01e23f873e76f422f0218545076c0860a280920e8874d04fc08610e81520c1801e1518aae56b96fa10d9dc102dc9320be40a70218be279d813e079819616080a602d907e34e84220218196191862a17082366dc40b70218be279d813e07981962f08bd2116841a16080a636f8bde1a49b7219183a218a840a07880b60ed8d3a1ab8a8a02185820e6812608b833a0f2829d04fc0862f89e760658bc22f485c6116841a16080a636f820608485e619e8c3216981e1029c0860d18be279d81da04f819611680a6081821218d8679029c0862f89e7604f81962f08bd2171845a0d181da09c80a607285360788c32179413f2f78be279d81da0d1813e2f08bd213c8d2a0bd81ca0b496ee0ee89ee08485e6130834d0b4c08605499da2ab808600781da08184f20b5813e09c852e0b486b668185de1dd452f021872e04882ed0bdc08613c82723668ace1968dd226981ca18d852e0ee81e20bd81522278aae1b582ab0708122109429f021829e0a280920aa92f113bccaa359824213b9731027c09e69a474f22b8a6238a8e424c6474b15c85967d681e10daca9e0da474726a9ec11cfdd7e0fc9bc91cedb0a6c183f26b8473310281e11cacb522b593f91c8d18e1b291c9155c5561c89a61002c5560028723765885a76845571559a5e2179d99155c856155471722c88b622596ca201969d1c4c66225f85cd1bfc36e41146f308793b919ed50e19e447311c81310c9c3260cc9b81134c0f604c431f0c78316134431f736831e6e046eb0f49cad19cc3ee0f89aed194c67219446e30f49a091b1dafe0f49b091a3dcf27608cce763465364e8652748467364e83ee0f49cbd194c3e2719455315493f5146c51a5cc96dd189cc4a4f4447311c8d35178d4f217744bf016885a010817e02684be2678e95146c51a4ec45c31709ff10fac5e20fa83ee6ec45ff1218c65178dd8e0f99bd1162d2a64b0872a4bc42b30ac80d2189824a4ee458716181f90d9c4f21bc4363143835f17f93ad00bccb2275836600b8a0e0d8402f0d9802e5af802e38f8a9900bccb227583660d78e3e1d4802d0d7ccb227583665c49f6277596e60d7920231b96d50c3caaa01183663be8b060c34583099826e065457f194816a6c881a616045430d0a0b5114c5e21ba83ee0f99bc5110c5ce2c340ff03f984200d443b1c482920f883f26d8442722283db1c583f20f69a090f2c78a00743a319486fd0a7c29e5c543970fe86110cac6c61b3919d0bdd0461bd429b284888e2728afa15f8dc90a4c4421c4420f28f8c35073c08667541c730a8c1606541932d58191060cb0a318405f0a4805d01ac88626f874a20e8165017c72220586be017820e081821207187e2114845619f9e5a01a8c5a)))) (q (q (q (ReplayFast.packedGroup 6 0x13f8c6230788e2027c01e08b874e04786d214a83622608092027417b2bc8181033c01e20440bb0079959017ca4229a8681007c17a00783b213d84ea01780ba1f3854a498851102ec05e0ec84f64118b6a09f81da05e861202e405f0ec84f61af84ea05e801e033871e1d081da017823a1a28122094992e1a4869e5bb826e06a83b20678122043860617940cf076817a03343b3076817a0338a21076c17a007805e1af85022f5984624e83d61c6833208883b25bb9dee07643d705e801e24e8bd6140805e202868615a41cb0bd81c90ecc1f60f084fa1918d810cdc47a12c42530ba82e20f6a11a0cd853d021c086094438f02187390e2c086194406b02180690a4c0860a4437702185810d3c0861c2411702181150ccc086116431b02183e9071c08607143170219e410c0c0861a9400302180010bec086109428b02182890bbc08612e42eb02186f50b8c0860bb42db02186e5054c08605442b702187010aac0861ae42a702184510a7c0861254297021844d0a1c086533427302185e905bc08605b42630219565097c086538425b021879108cc0861154223021841907ec0866dc41bf0219f5d059c08605941b30219a39065c08608841930219c89063c08673941870219cf505fc0866ec41030219ba103cc0866c140df02186b1036c08673040d70219bed034c08668540cb0219a9102ac0861aa40a30219c8d023c0866a9406302199fd007c05e02180a200780621af808e09980aa19186421f3854a15d85e2140848e19b80f102ac01e140801e0238fc602886be61c808602e818e105861216384b9023c0a2007806202386bd028c01e13a83b9019c08601980066bd83d66c140971b285d5020c0821b89a25020c3e20fb99f5019c6721b1401f02187ea02186be18f864619080ce019857a5169e7623280821948d3235098da0078e0231a89325d486765f6979629397b5019c086191863e0198195023c12a0b54063021809601880d21af80a219187ea1af808e01880d202580a2191808647b87dd023c09601880d21af808e02a80a203280da35c80d62a9908206140d702186be02380aa032801e03586f5036c08600786f627e80d70aa82e1032c0861af80620348096028808e02a8416007941a0b884ba163855e064861102ac09601880d21af8646028408f021809602386bd028d7f218e8c4200140970188da602e406314080861af8062023ca22191863a00740630188a22020c0861af863e15e90461a18ae60be86520078dae17c404f01383e20f49cd9018c08601886be2f5863e191806606584f21f3844a1354067021826e0ee84f20f18ae62bd8b0207183660d28bf9018c0861879a05013dc4a0fb9c7d011c5ca17481a900cc0861bb86aa0eb401705780a9003c0860134007021800630f801d001c08673c8006763800e0058032019838a335804500cc08600382e600580627094017003808e0cf8a22021800e023833e020801614d9aca73c8006763841e0e8803256c408f0218066694800e0b9801614d9aca73c80067639bae065803e0239d8208c8b2e75b8dd62119f12208408f020804600340830219cf20018db1003c08600585366b29cf20019d8e10783a20209d821a3943a0c683020cc9bae7099a521e8800d020c08673c8082709808e69480960ba80dd025c0860239a5200585366b29cf20019d8e10783a250e8cda10e408f02185366b2801673c8006763841e0e882fe3359439020c08600583a265d997e02082da2b983c2065401702180067639cf233580a2005808e011c0866eb8066694803e14d9aca01582e673c8006763841e0e88272750835a709807214b824a011408f02180a200580660659cf216085366b283a20e298b211d9d5e00d81fa0a780d5005c0860289bae0019d8e73c85366b283a20239d820c6801675e88c252498a223988e251f89a628f94862428ab203440170219bae2cb9cf20c6800676385366b283a265c997a23b8126694805600f823275b948622c8fb63758846218884e0d3881e78a9d92005809606d81b26c68ff625c8d8636a828652d40170c680163a6408f02180a26eb85366b280060e8808e0199a52015803e032989275b8b460368bfe2118ded036c0863be801d032c08676385366b283a275e88c252498a206f947d023c0860289bae73c831602340a30219cf20289c2601882e60c09e76760406302185366b2806273c80067639fee3c28ea60328cda1a39e760219d7a0dc83767509a526249d6e0109fd1032c08614d9aca0019d8e7fb9e8e3ca9cf210784da032808610280da1a18031036c08669485366b29cf20019d8e107817d032c08673c85366b283a27919e764119d822c78b6a0409d9236986d9028c08673c9ef276080a20cc808d028c0860019ef21a39d8214d9aca73c9d8e02880ca69482325529d6d032c0860e881260d09d7a51f9e462149d6d028c0860019ef21a39d827639cf214d9aca0e898a20289e465249d6e230823275e812669440a30218846) (ReplayFast.packedGroup 6 0x2ec0ba039819903cc37610880f2037800503cca0e1a24003000813102ec0f24bf408f02383e901dc07602e408f0f882420f3407b064891a023405f01e805d03cc4ca12340e72aa824a0d740df321825608f84bd036dde608b40d7006868203b8a8a034c07a00180971b38077154823e01d407f006837601282c901ec07a08f824a189855101ec076312819a4bf40770919319017c35e31280b9012c68203b8a8e79f8a8a00187b20128d5a15e85622da81d261990460d780ba1138426392843e01787ee00b405f2fa89927d4883a076404b00187b21a080ee2a28a8e01281de017945a1c1864e02e81ee10286ca61f8d5e114405f1a08a8e2a280061ec804a07780ee79f8a4219980de01d805e14290fe07581da49884761208559017de7e0d7805e007407769c9db274d81b600e85163ae9a31017c6867d48886076811224f936a0ac84760cf8521012c00603b9e7e15281d2619835e02e81ee113834e109869214c85265458e4a107843e012801e014d06e2fa9e75012dd9e08785b26b586de70f401b0dd81f604f83560f18ae6411801a012989225f404b08181f60f18ae6411801a0dc870604f83760d582ba0b98b0201483f641f81f20178076012807e6c0807a03c407f01d803a01f807a6fa8312737407f03581867f38efe3af9a3205580da158828501ec7aa07b404b6869a2a67899ba0349a127f3804a1ea8efe3c18ebe3da9a321829e7a683407701d99ba06e9a1101dc1c2093405f07d83c62b99046006805e00b8be677580cd017c1f60f18ae6411801a0dc870604f83760d58a6607c907e03f8846017986625f80760c3894501dc94212e405f07d813e0f18ae6411870600683ee0dc83760d5897e09883ca321401b07d83c62b9904604f83760d582ba07c907e00680f610a84ad00cc18e0e79d05006c6225684003099800203d80e607c819e000801a126848209980e603d810a04480ee2a28212083803207680ce126826611b83fe14e854a79d82be0784033120826603d84de05082b60ba401b099800203d81f204480ee1af801a26b84de04e81422b0868206c81ca0a88d3a033401b0998002039816603d81f2042811203b86be00681da1a08a8a025401b0998216000c10a04480ee1af810601f807601e80020068206017998a0ee8031017ddee00cc29e15785761768031006c05e006831651598de025c54a1589e7e09681d20d780ba3129866116844e10988f6565401b06883ba019829e0eb941605686860258019056c29e09682ee141401b0068087221808600b4097020878606d8096106400303b810601e840e07d80021a08a422a383021038266149818a0f092622c0862216e84b2056400303b840e07d83021af810601e8112099821200082c21a5857662585ba2b084b204742c30b388a2062400326d8002498869218882c10b5c3be0ac42470918551066d26a091844103bc0e20b585a20e685de03b81990b5c7520b541ef10e86ca106419b07b85ce06644ef6768b35088c2221c683321ab423708d82ea07e401f00784ed148c01e18b451b00785190cec01e0ce436b007836900cc01e00c451300787150eac01e0ea450f00798250c3c01e0c3436300783610acc01e0ac450700785890d7c01e0d7450300786c113dc01e1a8419b00781990b1c01e0b144eb007852108dc01e08d44e70078529136c01e143442b00784290cbc01e0cb44d7007865d133c01e25d44bf0078c7d118c01e11844bb007874d0ebc01e0eb44b30078a85062c01e062449700791b9124c01e141448f00796b5116c01e4b6445700796cd114c01e599444f00792dd112c01e5be444300792d510fc01e4ba443b00792ed109c01e4b8441f00792bd106c01e4b044170079669103c01e1dc440b0079271100c01e1da43eb00795ad0f8c01e4a943d7007939d0f3c01e4dd43b300793c10d3c01e499432b00786610c0c01e1dd42eb007876d045c01e5bf40630d3811607383ce018429b2f78299029cdc202942e3007832a1c8411f007811d0b5c01e08b843d0b3ca6e068c01e068427f1b3800509ac88600b41cb00782361db829d00bc1ca09a827e5d3802e650975500bc26a00b8e4e5d6427f1af826a5d68cb200b86ce3108c5e001426b00b8e2a08b8e3e544974900bc01e1b48a8a784801e2a28abe25096a6007802d072c01e1b4404701185d217281c9094c3c61c6423b21082ce2e541db0d584b1069c1f6065419f173868105ad452007944a05a8e5658f416b05a9512513416b0078e5a512409f30f812204a810e02785a209a826e06784e60b882d6444409f00781a630f812204a80ce13c84fe05a809e0ee81d9069c12207481a5027c01e05a809e076c2ea0be82d60c081c24b8409f007821205a945607d81a203384f20f096ee77b86ae17b8ae635289b220a888202741a700781a630f810e168822e656868a0078c3e0488e06619874d067cc3e033418330f801e0609b12047418304a81223178d2205e806a7b4810e1688d0e)) (q (ReplayFast.packedGroup 6 0x2b98af60c18c1e08c85e62c281a60718532004872679c84b9004e0ce00d400f1c68c1a3078af62b9830608c8a6d001c1c62c286be001982a03d40071c684a601184a9000c376001835617381ea003871a0dd8006173835600681260a98002031857e005825241f94ee0868d3604640030018376059812e02f8032026807609f8001003c376001803660a871a00383ba1618235003c37600180360b4815e004400700e800e0388012026807602c80061b380a2515801d00ec00e15f811d003c37600881a21c683322a286ae03d9dd616a881e00b8a0e038801a00f800e0b6813200e8942027885a0a58efa2ff403f0499de5006c3321c6837606890fe03b801a00880ae0048a8a1ab80f60ae855a3b54013003809a01d86ce0008011006c0ee43f837600d835617386820068a8a14c809a028800500ec05e25080dd006d0fe0b980ee0dd81aa188801a00e85661a08a8a017403b1c6800e0b683ee0fc9b660e3803a01c805a0159b2e4099a8d006c1aa18890fe03b801a00f98de08d403f00180ee0258011006c0060dd812602b80c20df82a6059802e2078296214809d004c01a1c686be0cc83760b6801200f8392193805262c833a05981da07998d2007403f00686be0b680120b9871a0cc8376068804e0d6804a6fe9cc66e0805a00f80726c281720848206173801e19e80ea2f68bce1a6827205d856d01cc1b604da101014c1a25bb813e77b83c213e85e636081e5013c37606a838208485ce0ae8221012c6be00183e6004871a0d69b42012808e31984120c6404b1af80060f980120d69b4203380120b9871a1af8cb22f98072007831a5158c920f1401300186be143831e0c9829600483e613184b60bf82b20239b4202983a60ca40130c982960c7871a0cc81a26e082f26fe8202377899607e9d1e6ad821e11183ce0e980120ca403304980b2030803617381da60a81e606a89ae273832a61b8dc221f401f00180ba02a86bd006c6be03486be0dd805e00180a2515803201298c206c801a1a1801e033807e11c401f1a181260db86fe49884860ff82d5006c6be01780060288376515803201298c228f9e7e07d80ba0778b6a411801a842810a04985920308342051801e2739daa6b59d067699c3e237838608a401b79f80ba1af80ce006985e007404b1af816215d804a02085cd00cc0a201d82b6630858e3808389000c0021c6805e158854a15780060e2804e614806679f81ba113863225886e9000c00204f84fa017800602886920328052033807e4024003033805e00180a21498692017800602880b6035805200c8001035c07607e83aa12e824213d40cb017800602e8c660f08ae620a80ca027801e0d280cd032c00a03340ab207801e027405307d84fa79f80ba09980521a0812628f8a42101803602c9f4e0078362769405307d84fa0998162157857602a808200d404b163817215d804a017800601d86ce79f8426392840a014800602e801e3809db1028c0761b286ce02883d60908415020de7e02e8266842859202c806e411801e2b99d4674d9c3e76a83c20f1830a16b907205a404b01780760018e020a281c2753401b006804a741407f00684fa79f80ba24f805e01d86ce0079d060128e021639db100cc00a24f8126044893223b807e02080ba552802e032814a15d817201387aa070801e116844e00c83ee11940cb020806606d84b9028c0761b381ed01fc0ba5528266228801a028945a66584fa03280d601781ee007807e6c740cb06885e617382ba18140a300680ba552802e01780761b38a82515801e1449d063ef8e7a012814a25a8519012c266012409f09783e66ef404b0129b1d01ac0320f483ee72b404301d86ce0d8400b03b84f21af84fe544809e10380421a2812204a83ba01a870e7919e76002406b1af809e13c80ee103804204a8122544868a0b88d2201a802e7b48555027c6be544809e02880ca07d80ee13c84fe048812a0628a426308f42139811e12e829a00b80920f68616082409f032951213c86be13f812a4988c660278d2e029811d032c65613c80ee032830207d95120628a423d0818218a811d032c1be02a98c23d0854e060400b0028269010c0420b184e9028c122003409b01786bd021c42e05e8c623088195010c32214784e9003c0e600380f23f18085003c0f203980ca003808611a8d160d48491003c0e6032845e04e8d1609e814203980ca117813a345827a0be80f200180fe010800e01688560538f9e3aa88ee02682e602840ff04083de06440cb04e807a03980ca13c80fe13f83c20278ae62bd80a62fe89361a240cb01e80e604a80a2138895e0de809d01ec10601e40a313b868901ec0ca039829204a80060f780e603c82fa028810e01e40cb03c80e6073810205f8106032814304a8151032c006246810e032413b03c8086039410703f8c5d021c12a02140ff03c80e63498d2202140f303f80f220740ff039812a10d40e703983a231740e703984c103cddd61a240e70f280f1) (ReplayFast.packedGroup 5 0x2f4800d007c982047401b033893e00b84ce24c811e260846208b801700480020cb844a045845631e8281004c01603b8011005c11e090857e12e40131ca8011001d2321258e2a48e40031af80ce047800609b8002308801600a83c5005c01600180023088c3a09b80ce04784f21a280260fe89d219a8fd600c8022546800e07f8b5e133801a34f88ee007806e264802e260846201d8e023f0401f0078501006c002001951a308826e033811e009859e139801613c847e122848600640330018002308826e033811e009859e13983fa28e801613c82de00c8d3e122848600683c500cc0ce13c801600980060008c2209b811e16783fa28e82de0498501009c42e00040170018002308826e033811e00e84322d880360038596325823a00c400300180ce04784f2000802600e84860898015001c0ce04784f200183761c6803e0a38be24e48d720d9403f1c6811e1a29e464118b6a0e2820a2618066118896201a4007033811e001803e4e4903d00fc0ce13c82f600f4007033811e13c800626089be011804231882762898126264404301180ce13c811e001868a00b817a318842e0fe859e09d8fd613984ba0248062049816e04b98fe010404703384f20018c5100fc11e0338b22033811e35c82ae30e803e35f846235684f234f88ee0118c1a1339e7e0128fc200b404b15e8afa35c82ae158826635e84f221e89920d1a0ce12984a20aa80fa0ba40470478d7a318403f033811e35c8d7a09b857260c8027033811e13c800234c803a0ed802500ec0ce047803e2c8803900fc28e516403b033811e099904600dc64e4e48afa35c874a3088365005c266033811e0ed8026005828e193859e1658afa3259f59005c0ce04783b6009801600c90462d88b6a34c89d219a91fa1228089009c2662d5802500cc3b61e882660e583fa15d854a2748335005c3b6099811e411a10a2b88b6a0058396274820a11e8036152814500acb4a009cbc2003401f1e580cd006c0ce047868a12784ae0ed86be3258c9a000800e3428d0628985be133802e23c890a13686ce5e9401704780260fea10a082839615281b2630401313d83b1003c3fa1658731001c6be1c68c1a30781c62c28af62b9830608c85e60018a8a1a081f20038c5e25084d1003e0ce0d540071c68c1a3078ae62bd830608c85e600381c62c28c5e03b89520018112042816e01e80a2036802a2ab84da123400703b800e00181c60ba84a9003c6be1c681f60038a8a0478c1a))) (ReplayFast.packedGroup 3 0x28006000400b32c830e000400754481ae000c22e00680ce002801200180020cb811e1a2844a0458dfa380800e0da8d8e1cd80160078e1a31a8d3e0088d39007c00e0da801e118811e15f84ba27880ce00084ce1a280121128e0238281160cb90864228bbe41a85b6259952200b88027cb84e5008cbe22f0802a84684d60fe840270e40171af80ce002868a1b2841607d8df240280ee062400f033801a1338012112801e118800a001811e1a2887a00b80161af86ca10581f6149800e2b98c8e0218d39003cd9a18a859a14998961be8396)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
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
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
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
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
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
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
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
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1551:=zu 29 1 [28,25,13] (by decide)
  have Z1557:=zu 29 1 [31,25,13] (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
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
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3054:=zu 59 0 [58,57,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  intro h8 h16 h64 h70 h72 h78 h90 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24388 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 42 3 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1151,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1151,Z1151⟩,⟨Z1731,(R (zp true [55,59,62] [] 0 0 (by decide)) u127 127),Z1731,Z1731⟩,⟨Z2680,(zp false [18,27,29] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨Z346,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z346,Z346⟩,⟨(R u72 Z1247 72),(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2055,(zp false [20,30] [40] 1 0 (by decide)),Z2055,Z2055⟩,⟨(R u64 Z2860 64),(zp false [23,30,53] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [37,61] [32] 0 1 (by decide)) u102 102) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1423,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1423,Z1423⟩,⟨bk107.2.1.2.1.1,(zp false [3,20,30] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 61 0 [63,57,29] (by decide)) 64)⟩,⟨⟨Z996,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z996,Z996⟩,⟨Z1577,(zp true [31,55,59] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.2.1.1.1,(zp false [9,23,27] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 53 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1167,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1167,Z1167⟩,⟨bk107.1.2.1.1.1,(zp false [3,54] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2749,(zp false [18,39,51] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [22,28] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1306,(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),Z1306,Z1306⟩,⟨(R u72 Z2095 72),(zp false [23,51] [46] 0 1 (by decide)),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2892 u128 128),(zp false [27,29,53] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u16 Z784 16),(zp true [55,59] [32] 0 1 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u90 Z1451 90),(zp true [26,47,59] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk109.2.1.1.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨Z1018,(zp true [14,19,28] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1599,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z1599,Z1599⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,18,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 6 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1188,(zp true [19,35,59] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1885,(zp false [17,18] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2810,(zp false [20,27,54] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u90 Z1350 90),(zp true [22,26,47] [] 0 0 (by decide)),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2204,(zp false [29,54] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨(R Z2993 u126 126),(zp false [29,51,53] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z906,(zp true [11,19,31] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1490,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1490,Z1490⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z1036,(zp true [14,22,55] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1626,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u102 102) u126 126),Z1626,Z1626⟩,⟨bk113.2.1.2.1.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1212,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1212,Z1212⟩,⟨Z2006,(zp false [18,23] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2844,(zp false [23,24,29] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z582 16),(zp true [31,55] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1387,(zp true [22,35,38] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3093,(zp false [39,53,57] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨Z970,(zp true [11,28,31] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1519,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1519,Z1519⟩,⟨(R (R Z2486 u80 80) u128 128),(zp false [6,29,33] [] 0 0 (by decide)),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,(zb 9 3 (by decide))⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R u64 Z1643 64),(zp true [41,47,55] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2659,(zp false [17,39,51] [] 0 0 (by decide)),Z2659,Z2659⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 44 2 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z1155,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1155,Z1155⟩,⟨Z1754,(zp false [3,17] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk49.2.2.1.2.1,(zp false [18,27,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(zp true [19,47] [16] 1 0 (by decide)),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1267,(R (zp true [21,31,59] [] 0 0 (by decide)) u86 86),Z1267,Z1267⟩,⟨Z2063,(zp false [20,51] [40] 1 0 (by decide)),Z2063,Z2063⟩,⟨Z2872,(zp false [23,39,54] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1436 u26 26),(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,23,27] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u64 (zu 62 0 [63,58,54] (by decide)) 64)⟩,⟨⟨Z1000,(zp true [11,47,55] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1581,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),Z1581,Z1581⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 3 (by decide)),Z88,Z88⟩,⟨Z1175,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1175,Z1175⟩,⟨Z1849,(zp false [6,20] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨(R (R Z2781 u102 102) u126 126),(zp false [20,23,30] [] 0 0 (by decide)),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [22,37] [32] 0 1 (by decide)) u102 102),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1338 90),(R (zp true [21,47,55] [] 0 0 (by decide)) u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [24,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk113.2.2.2.2.2.2,(zp false [29,30,33] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z830,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),Z830,Z830⟩,⟨(R u90 Z1455 90),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk109.2.1.1.1.2,(zp false [3,29,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R u64 (zu 63 0 [61,55,47] (by decide)) 64)⟩,⟨⟨Z1022,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1022,Z1022⟩,⟨Z1604,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z1604,Z1604⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 62 4 (by decide)),Z161,Z161⟩,⟨Z1192,(zp true [19,38,55] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z1889,(zp false [17,23] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2817,(zp false [20,29,51] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [28,31] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1354 90),(zp true [22,28,31] [] 0 0 (by decide)),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨bk43.1.2.1.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [29,53,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(zp true [11,19,55] [] 0 0 (by decide)),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1503,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z1503,Z1503⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,17,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1041,(zp true [14,26,28] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨(R u16 Z1631 16),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u102 102) u127 127),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,27,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z320,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z320,Z320⟩,⟨Z1223,(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),Z1223,Z1223⟩,⟨Z2020,(zp false [18,33] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R u64 Z2848 64),(zp false [23,27,33] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1397,(R (zp true [22,35,62] [] 0 0 (by decide)) u127 127),Z1397,Z1397⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128)⟩,⟨⟨Z983,(zp true [11,31,35] [] 0 0 (by decide)),Z983,Z983⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [31,38,55] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨Z1097,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1097,Z1097⟩,⟨Z1662,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z1662,Z1662⟩,⟨Z2665,(zp false [17,53,54] [] 0 0 (by decide)),Z2665,Z2665⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 48 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1159,(R (R (zp true [19,21,62] [] 0 0 (by decide)) u86 86) u127 127),Z1159,Z1159⟩,⟨(R (R Z1780 u66 66) u102 102),(zp false [3,23] [46] 0 1 (by decide)),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨bk113.2.2.1.1.1,(zp false [18,29,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R Z1279 u26 26),(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2080,(zp false [20,54] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨Z2879,(zp false [23,53,57] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨Z750,(zp true [41,59] [32] 0 1 (by decide)),Z750,Z750⟩,⟨(R u90 Z1441 90),(zp true [26,28,47] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk45.1.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,61,55] (by decide)) 64)⟩,⟨⟨Z1004,(zp true [11,55,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1585,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),Z1585,Z1585⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 57 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1179,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z1179,Z1179⟩,⟨Z1857,(zp false [6,30] [46] 0 1 (by decide)),Z1857,Z1857⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(zp false [20,23,53] [] 0 0 (by decide)),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [22,55] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1342 90),(R (zp true [21,55,59] [] 0 0 (by decide)) u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2175,(zp false [27,53] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R Z2968 u26 26),(zp false [29,30,54] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,28] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1464,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1464,Z1464⟩,⟨bk109.1.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩,⟨⟨Z1026,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1026,Z1026⟩,⟨Z1612,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z1612,Z1612⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,20,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [11,19] [32] 0 1 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1196,(zp true [19,41,59] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨(R (R Z1939 u69 69) u102 102),(zp false [17,30] [46] 0 1 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R Z2835 u127 127),(zp false [20,30,39] [] 0 0 (by decide)),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u90 Z1359 90),(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨bk107.1.2.2.2.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z3047 u127 127),(zp false [30,39,51] [] 0 0 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z945,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z945,Z945⟩,⟨Z1509,(zp true [31,35,47] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,18,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 3 3 (by decide))⟩,⟨⟨Z1057,(zp true [14,28,47] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨(R u64 (R u16 Z1635 16) 64),(zp true [38,47,55] [] 0 0 (by decide)),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨Z2646,(zp false [17,29,33] [] 0 0 (by decide)),Z2646,Z2646⟩,(zb 34 4 (by decide))⟩⟩,⟨⟨⟨(R u72 Z331 72),(zp true [14,28] [32] 0 1 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1233 72),(R (zp true [21,22,55] [] 0 0 (by decide)) u86 86),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2046,(zp false [18,54] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2852,(zp false [23,29,30] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R Z616 u80 80),(zp true [35,47] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1409,(zp true [22,38,55] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.2.1.2.1.1,(zp false [3,18,23] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z988,(zp true [11,31,47] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u78 Z1548 78),(zp true [31,41,55] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk113.1.1.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨Z1104,(zp true [14,38,55] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨(R (R Z1675 u80 80) u128 128),(R (R (zp true [41,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨Z2672,(zp false [18,20,30] [] 0 0 (by decide)),Z2672,Z2672⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 51 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1163,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1163,Z1163⟩,⟨Z1807,(zp false [3,39] [46] 0 1 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,30,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (zp true [21,55] [32] 0 0 (by decide)) u86 86),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u90 Z1286 90),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u72 Z2085 72),(zp false [23,29] [40] 1 0 (by decide)),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R Z2888 u128 128),(zp false [24,30,53] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1446,(zp true [26,31,47] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨(R u45 Z2312 45),(zp false [3,24,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z1008,(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),Z1008,Z1008⟩,⟨Z1589,(zp true [35,38,55] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.2.1,(zp false [17,18,27] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 8 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1183,(zp true [19,31,55] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1875,(zp false [6,54] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨Z2796,(zp false [20,24,54] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1346 90),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u127 127),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2199,(zp false [29,53] [40] 0 0 (by decide)),Z2199,Z2199⟩,⟨(R u90 Z2976 90),(zp false [29,33,54] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,14,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1471,(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),Z1471,Z1471⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1030,(zp true [14,22,28] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R Z1622 u127 127),(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨(R u72 Z174 72),(zp true [11,26] [32] 0 1 (by decide)),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1201,(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),Z1201,Z1201⟩,⟨(R Z1966 u6 6),(zp false [17,53] [46] 0 1 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2840,(zp false [20,39,53] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z570 16),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1365,(zp true [22,31,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3065 64),(zp false [33,53,57] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z960,(zp true [11,22,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1515,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1515,Z1515⟩,⟨(R Z2482 u128 128),(zp false [6,23,29] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 6 2 (by decide))⟩,⟨⟨Z1067,(zp true [14,31,41] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R u16 Z1639 16),(R (zp true [38,55,62] [] 0 0 (by decide)) u127 127),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2651,(zp false [17,29,54] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z335 72),(zp true [14,47] [32] 0 1 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u72 Z1237 72),(R (zp true [21,26,31] [] 0 0 (by decide)) u86 86),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2050,(zp false [20,27] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2856,(zp false [23,29,53] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1418,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1418,Z1418⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk109.2.2.1.2.1⟩,⟨⟨Z992,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z992,Z992⟩,⟨Z1573,(zp true [31,47,55] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.1.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨Z1113,(zp true [14,47,59] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2676,(zp false [18,23,39] [] 0 0 (by decide)),Z2676,Z2676⟩,(zb 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 42 4 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1152,(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),Z1152,Z1152⟩,⟨Z1742,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1742,Z1742⟩,⟨Z2681,(zp false [18,27,30] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z352 u69 69),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1249 u86 86),(R (R (zp true [21,28,62] [] 0 0 (by decide)) u86 86) u127 127),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2057,(zp false [20,30] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨Z2867,(zp false [23,33,53] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [37,62] [32] 0 1 (by decide)) u102 102) u127 127),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1430,(zp true [22,55,59] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (zu 61 0 [63,53,29] (by decide)) 64)⟩,⟨⟨Z997,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z997,Z997⟩,⟨Z1578,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),Z1578,Z1578⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 53 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1168,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z1168,Z1168⟩,⟨Z1837,(zp false [6,17] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨Z2750,(zp false [18,53,54] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z455,(zp true [22,28] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u90 Z1334 90),(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2096 u102 102),(zp false [23,53] [40] 1 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨bk49.2.2.2.1.1,(zp false [27,33,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u90 Z1452 90),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk109.1.2.2.1.2,(zp false [3,29,33] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u64 (zu 63 0 [61,59,55] (by decide)) 64)⟩,⟨⟨Z1019,(zp true [14,19,31] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1600,(zp true [35,55,59] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 62 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1189,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1189,Z1189⟩,⟨Z1886,(zp false [17,20] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2811,(zp false [20,29,30] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1351 90),(zp true [22,26,59] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2205,(zp false [29,57] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z2999,(zp false [29,51,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z907 u26 26),(zp true [11,19,35] [] 0 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1493,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1493,Z1493⟩,⟨bk109.2.2.1.1.1,(zp false [3,53,57] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(m.conC 4 (by decide))⟩,⟨⟨Z1037,(zp true [14,22,59] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨(R u16 Z1628 16),(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u127 127),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 29 4 (by decide))⟩⟩,⟨⟨⟨(R Z191 u66 66),(zp true [11,47] [32] 0 1 (by decide)),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1214,(R (zp true [19,59,62] [] 0 0 (by decide)) u127 127),Z1214,Z1214⟩,⟨Z2012,(zp false [18,27] [46] 0 1 (by decide)),Z2012,Z2012⟩,⟨(R u64 Z2845 64),(zp false [23,24,53] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z589,(zp true [31,59] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1388,(zp true [22,35,55] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3098,(zp false [51,53,54] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨Z979,(zp true [11,28,47] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1521,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1521,Z1521⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 9 4 (by decide))⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u64 (R u16 Z1644 16) 64),(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨Z2661,(zp false [17,39,53] [] 0 0 (by decide)),Z2661,Z2661⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1156,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1156,Z1156⟩,⟨Z1755,(zp false [3,18] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.2.2.1.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u72 Z385 72),(zp true [19,47] [32] 0 1 (by decide)),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1275 u26 26),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u86 86) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2066,(zp false [20,51] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨Z2873,(zp false [23,51,53] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R Z1437 u26 26),(R (zp true [22,59,62] [] 0 0 (by decide)) u127 127),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z1001,(zp true [11,47,59] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1582,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1582,Z1582⟩,⟨bk113.1.1.1.1.1,(zp false [9,29,51] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 54 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1176,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),Z1176,Z1176⟩,⟨Z1850,(zp false [6,23] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [20,23,33] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [22,41] [16] 1 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1339 90),(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [27,29] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2942,(zp false [29,30,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [61,62] [16] 1 0 (by decide)) u126 126) u127 127),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1457,(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),Z1457,Z1457⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [61,55,31] (by decide)) 64)⟩,⟨⟨Z1023,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1023,Z1023⟩,⟨Z1606,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),Z1606,Z1606⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [22] [16,32] 0 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1193,(zp true [19,38,59] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨bk45.1.1.2.2.1,(zp false [17,27] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2820,(zp false [20,29,53] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [28,47] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u90 Z1355 90),(zp true [22,28,38] [] 0 0 (by decide)),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨bk43.2.1.1.2.1.2,(zp false [30,54] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [30,33,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z936,(zp true [11,19,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1505,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),Z1505,Z1505⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [6,17,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 3 0 (by decide))⟩,⟨⟨Z1044,(zp true [14,26,31] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R u64 Z1632 64),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u102 102) u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2626,(zp false [17,27,51] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (zp true [11,62] [16] 1 0 (by decide)) u127 127),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1224 u8 8),(R (zp true [21,22,31] [] 0 0 (by decide)) u86 86),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2022,(zp false [18,39] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R u64 Z2849 64),(zp false [23,27,51] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1404,(R (zp true [22,37,55] [] 0 0 (by decide)) u102 102),Z1404,Z1404⟩,⟨(R u107 Z2241 107),(zp false [3,17,29] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨Z984,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z984,Z984⟩,⟨(R Z1541 u26 26),(zp true [31,38,59] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,33,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 14 4 (by decide))⟩,⟨⟨Z1099,(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),Z1099,Z1099⟩,⟨(R Z1672 u80 80),(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2669,(zp false [17,53,57] [] 0 0 (by decide)),Z2669,Z2669⟩,(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 48 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1160,(zp true [19,22,26] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1781 u66 66),(zp false [3,27] [46] 0 1 (by decide)),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u90 Z1281 90),(R (R (zp true [21,35,61] [] 0 0 (by decide)) u86 86) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u72 Z2082 72),(zp false [20,54] [46] 0 1 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2882,(zp false [24,27,29] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z767,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z767,Z767⟩,⟨(R u90 Z1442 90),(zp true [26,28,59] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk45.2.1.1.1.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩,(R u64 (zu 63 0 [62,61,47] (by decide)) 64)⟩,⟨⟨Z1005,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1005,Z1005⟩,⟨Z1586,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),Z1586,Z1586⟩,⟨bk49.1.2.2.1.1,(zp false [9,53,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 22 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 57 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1180,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1180,Z1180⟩,⟨Z1858,(zp false [6,39] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(zp false [20,23,57] [] 0 0 (by decide)),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [22,59] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1343 90),(R (R (zp true [21,55,61] [] 0 0 (by decide)) u86 86) u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2176,(zp false [27,54] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨(R Z2970 u26 26),(zp false [29,33,39] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,14,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1466,(zp true [28,31,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.1.1.2,(zp false [3,30,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z1027,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u86 86) u126 126),Z1027,Z1027⟩,⟨Z1615,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u102 102) u126 126),Z1615,Z1615⟩,⟨bk113.2.1.1.1.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1197,(zp true [19,47,55] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1955,(zp false [17,39] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨(R Z2837 u127 127),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [28,62] [16] 1 0 (by decide)) u127 127),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1360,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1360,Z1360⟩,⟨bk107.1.2.2.2.1.2,(zp false [53,54] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3052,(zp false [33,39,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z957,(zp true [11,22,31] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1510,(zp true [31,35,55] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,20,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 3 4 (by decide))⟩,⟨⟨Z1063,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1063,Z1063⟩,⟨Z1636,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),Z1636,Z1636⟩,⟨Z2647,(zp false [17,29,39] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z332 72),(zp true [14,31] [32] 0 1 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1234,(R (zp true [21,22,59] [] 0 0 (by decide)) u86 86),Z1234,Z1234⟩,⟨Z2047,(zp false [20,23] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2853,(zp false [23,29,33] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R Z617 u80 80),(zp true [35,55] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1410,(zp true [22,38,59] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk45.2.2.2.1.1⟩,⟨⟨Z989,(zp true [11,31,55] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u90 (R u78 Z1551 78) 90),(zp true [31,41,59] [] 0 0 (by decide)),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨bk113.1.1.1.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z1106,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1106,Z1106⟩,⟨(R (R Z1676 u80 80) u128 128),(zp true [47,55,59] [] 0 0 (by decide)),(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨Z2673,(zp false [18,20,54] [] 0 0 (by decide)),Z2673,Z2673⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(zb 51 4 (by decide)),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1164,(zp true [19,22,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,51] [40] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2731,(zp false [18,30,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1287 90),(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u86 86) u102 102) u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2092,(zp false [23,29] [46] 0 1 (by decide)),Z2092,Z2092⟩,⟨Z2889,(zp false [24,33,53] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1448,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1448,Z1448⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,27,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z1009,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1009,Z1009⟩,⟨Z1590,(zp true [35,47,55] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1185,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1185,Z1185⟩,⟨Z1879,(zp false [9,20] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2797,(zp false [20,27,29] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z512,(R (zp true [22,62] [16] 1 0 (by decide)) u127 127),Z512,Z512⟩,⟨(R u90 Z1347 90),(R (R (R (zp true [21,61,62] [] 0 0 (by decide)) u86 86) u126 126) u127 127),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2201,(zp false [29,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2986,(zp false [29,39,51] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z883,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z883,Z883⟩,⟨Z1472,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1472,Z1472⟩,⟨bk45.2.2.1.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1031,(zp true [14,22,31] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R Z1623 u127 127),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u102 102) u126 126),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,23,33] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [11,28] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1202,(zp true [19,55,59] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨(R Z1967 u6 6),(zp false [17,54] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2841,(zp false [20,51,53] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z576 16),(zp true [31,41] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1371,(zp true [22,31,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,9,20] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3067,(zp false [39,51,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z967,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z967,Z967⟩,⟨Z1516,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),Z1516,Z1516⟩,⟨(R Z2483 u80 80),(zp false [6,23,53] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 6 4 (by decide))⟩,⟨⟨Z1083,(zp true [14,31,47] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R u64 Z1640 64),(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2652,(zp false [17,29,57] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z336 72),(zp true [14,55] [32] 0 1 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u72 Z1244 72),(R (zp true [21,26,55] [] 0 0 (by decide)) u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2051,(zp false [20,27] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R u64 Z2857 64),(zp false [23,29,54] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1419,(zp true [22,47,55] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126) u127 127)⟩,⟨⟨Z993,(zp true [11,35,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1574,(zp true [31,47,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 17 5 (by decide))⟩,⟨⟨Z1148,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1148,Z1148⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2677,(zp false [18,23,51] [] 0 0 (by decide)),Z2677,Z2677⟩,(zb 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 44 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1153,(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),Z1153,Z1153⟩,⟨Z1748,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1748,Z1748⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,27,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(zp true [19,22] [16] 1 0 (by decide)),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1254,(R (zp true [21,31,47] [] 0 0 (by decide)) u86 86),Z1254,Z1254⟩,⟨Z2060,(zp false [20,33] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2869,(zp false [23,39,51] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zp true [38,47] [32] 0 1 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R Z1434 u26 26),(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u64 (zu 61 0 [63,45,29] (by decide)) 64)⟩,⟨⟨Z998,(zp true [11,38,47] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1579,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),Z1579,Z1579⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 54 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1172,(zp true [19,26,31] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1844,(zp false [6,18] [46] 0 1 (by decide)),Z1844,Z1844⟩,⟨Z2754,(zp false [20,23,27] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z459,(zp true [22,31] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R u90 Z1335 90),(R (R (zp true [21,41,61] [] 0 0 (by decide)) u86 86) u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [23,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk113.2.2.2.1.2.1,(zp false [27,33,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u90 Z1453 90),(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk109.2.1.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩,⟨⟨Z1020,(zp true [14,19,55] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1601,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z1601,Z1601⟩,⟨bk113.1.2.2.1.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 62 2 (by decide)),Z139,Z139⟩,⟨Z1190,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1190,Z1190⟩,⟨Z1887,(zp false [17,20] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2812,(zp false [20,29,33] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1352 90),(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2206,(zp false [30,33] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨bk43.2.2.2.2.1.2,(zp false [29,51,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z908 u26 26),(zp true [11,19,38] [] 0 0 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1494,(zp true [28,55,59] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [6,17,20] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1038,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1038,Z1038⟩,⟨(R u64 Z1629 64),(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [11,55] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1216,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1216,Z1216⟩,⟨Z2015,(zp false [18,29] [46] 0 1 (by decide)),Z2015,Z2015⟩,⟨Z2846,(zp false [23,27,29] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z593,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z593,Z593⟩,⟨Z1391,(zp true [22,35,59] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z980,(zp true [11,28,59] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1528,(zp true [31,38,41] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk49.1.1.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R Z1094 u69 69),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u64 (R u16 Z1645 16) 64),(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨Z2663,(zp false [17,39,54] [] 0 0 (by decide)),Z2663,Z2663⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(m.conC 10 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z1157,(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),Z1157,Z1157⟩,⟨Z1756,(zp false [3,20] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u72 Z386 72),(zp true [19,55] [32] 0 1 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1276 u26 26),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u86 86) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2072 u8 8),(zp false [20,53] [40] 1 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2876,(zp false [23,51,54] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [41,47] [32] 0 1 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1439 u26 26),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk107.2.2.1.1.1,(zp false [3,23,33] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z1002,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1002,Z1002⟩,⟨Z1583,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),Z1583,Z1583⟩,⟨(R u113 Z2521 113),(zp false [9,29,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 9 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1177,(zp true [19,28,31] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1853,(zp false [6,27] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨(R (R Z2783 u86 86) u102 102),(zp false [20,23,39] [] 0 0 (by decide)),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [22,41] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1340 90),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u86 86) u126 126),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [27,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2946,(zp false [29,30,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [61,62] [32] 0 1 (by decide)) u126 126) u127 127),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1458,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z1458,Z1458⟩,⟨bk109.1.2.2.1.1,(zp false [3,29,57] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩,⟨⟨Z1024,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1024,Z1024⟩,⟨Z1609,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1609,Z1609⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [22] [16,32] 1 0 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1194,(R (zp true [19,38,62] [] 0 0 (by decide)) u127 127),Z1194,Z1194⟩,⟨bk45.1.1.2.2.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2823,(zp false [20,29,54] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,59] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u90 Z1356 90),(zp true [22,28,47] [] 0 0 (by decide)),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2225 43),(zp false [30,57] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.2.1.2.1,(zp false [30,33,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z941,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z941,Z941⟩,⟨Z1506,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1506,Z1506⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,18,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 3 1 (by decide))⟩,⟨⟨Z1050,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1050,Z1050⟩,⟨(R u16 Z1633 16),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u127 127),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2628,(zp false [17,27,53] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1226 u8 8),(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2043,(zp false [18,51] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2850,(zp false [23,27,53] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1407,(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),Z1407,Z1407⟩,⟨Z2242,(zp false [3,17,51] [] 0 0 (by decide)),Z2242,Z2242⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨Z985,(zp true [11,31,38] [] 0 0 (by decide)),Z985,Z985⟩,⟨(R (R Z1545 u14 14) u26 26),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 15 3 (by decide))⟩,⟨⟨Z1100,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1100,Z1100⟩,⟨(R Z1673 u128 128),(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨Z2670,(zp false [18,20,23] [] 0 0 (by decide)),Z2670,Z2670⟩,(zb 39 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 51 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1161,(zp true [19,22,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R (R Z1782 u66 66) u102 102),(zp false [3,29] [46] 0 1 (by decide)),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u90 Z1283 90),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2083,(zp false [20,57] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨Z2885,(zp false [24,29,51] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R Z772 u80 80),(zp true [47,55] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u90 Z1443 90),(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.1.2.2.1.1,(zp false [3,23,54] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩,⟨⟨Z1006,(R (zp true [11,55,62] [] 0 0 (by decide)) u127 127),Z1006,Z1006⟩,⟨Z1587,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1587,Z1587⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 57 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1181,(zp true [19,31,38] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1859,(zp false [6,51] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨Z2787,(zp false [20,24,29] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [22,59] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1344 90),(R (R (zp true [21,55,62] [] 0 0 (by decide)) u86 86) u127 127),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2177,(zp false [29,30] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R Z2971 u26 26),(zp false [29,33,51] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1467,(zp true [28,31,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.2.1.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(R u64 (zu 63 0 [55,47,31] (by decide)) 64)⟩,⟨⟨Z1028,(R (R (zp true [14,21,62] [] 0 0 (by decide)) u86 86) u127 127),Z1028,Z1028⟩,⟨(R Z1620 u127 127),(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,23,27] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(zp true [11,22] [16] 1 0 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1198,(zp true [19,47,59] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1964,(zp false [17,51] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R Z2838 u127 127),(zp false [20,30,54] [] 0 0 (by decide)),(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z565,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z565,Z565⟩,⟨Z1361,(zp true [22,31,35] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.2.1.1.1.1,(zp false [53,57] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3054,(zp false [33,51,53] [] 0 0 (by decide)),Z3054,Z3054⟩⟩,⟨⟨Z958,(zp true [11,22,47] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1513,(zp true [31,35,59] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨Z2435,(zp false [6,20,53] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 3 5 (by decide))⟩,⟨⟨Z1064,(zp true [14,31,35] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u16 Z1637 16),(zp true [38,55,59] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2648,(zp false [17,29,51] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z333 72),(zp true [14,35] [32] 0 1 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u72 Z1235 72),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u86 86) u126 126),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2048,(zp false [20,23] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u64 Z2854 64),(zp false [23,29,39] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [35,59] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1411,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1411,Z1411⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z990,(zp true [11,31,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨bk113.1.1.1.2.2.2,(zp false [9,18,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨Z1108,(zp true [14,41,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R (R Z1677 u80 80) u128 128),(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,⟨Z2674,(zp false [18,23,27] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 51 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1165,(zp true [19,22,55] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2734,(zp false [18,30,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [21,61] [32] 0 1 (by decide)) u86 86) u126 126),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1290 90),(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u72 Z2093 72),(zp false [23,30] [46] 0 1 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R Z2890 u128 128),(zp false [27,29,30] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z776,(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),Z776,Z776⟩,⟨Z1449,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1449,Z1449⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u64 (zu 63 0 [62,55,47] (by decide)) 64)⟩,⟨⟨Z1016,(zp true [14,19,22] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1591,(zp true [35,47,59] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1186,(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),Z1186,Z1186⟩,⟨Z1880,(zp false [9,27] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨Z2807,(zp false [20,27,30] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [22,62] [32] 0 1 (by decide)) u127 127),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u90 Z1348 90),(zp true [22,26,28] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2202,(zp false [29,53] [46] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u90 Z2987 90),(zp false [29,39,53] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z904 u26 26),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1477,(zp true [28,47,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.2.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1033,(zp true [14,22,35] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨(R Z1624 u127 127),(R (R (zp true [37,41,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,23,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z184 72),(zp true [11,31] [32] 0 1 (by decide)),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1203,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1203,Z1203⟩,⟨(R Z1969 u6 6),(zp false [18,20] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u64 Z2842 64),(zp false [20,53,54] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [31,47] [16] 1 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1383,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨bk107.1.2.2.1.1,(zp false [3,9,23] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3070 64),(zp false [39,51,54] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z968,(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),Z968,Z968⟩,⟨Z1517,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),Z1517,Z1517⟩,⟨(R (R Z2484 u80 80) u128 128),(zp false [6,27,29] [] 0 0 (by decide)),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,(zb 9 0 (by decide))⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(zp true [14,31,55] [] 0 0 (by decide)),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u64 (R u16 Z1641 16) 64),(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨Z2653,(zp false [17,30,53] [] 0 0 (by decide)),Z2653,Z2653⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z343,(zp true [14,59] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1245,(R (R (zp true [21,26,62] [] 0 0 (by decide)) u86 86) u127 127),Z1245,Z1245⟩,⟨Z2052,(zp false [20,29] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨(R u64 Z2858 64),(zp false [23,29,57] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1420,(zp true [22,47,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u64 (zu 61 0 [60,63,29] (by decide)) 64)⟩,⟨⟨Z994,(zp true [11,35,47] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1575,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨bk113.1.1.2.2.1,(zp false [9,20,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨Z1149,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1149,Z1149⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2678,(zp false [18,23,53] [] 0 0 (by decide)),Z2678,Z2678⟩,(zb 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 44 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1154,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u126 126) u127 127),Z1154,Z1154⟩,⟨Z1749,(zp false [3,6] [46] 0 1 (by decide)),Z1749,Z1749⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,27,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(zp true [19,22] [32] 0 1 (by decide)),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1266,(R (zp true [21,31,55] [] 0 0 (by decide)) u86 86),Z1266,Z1266⟩,⟨Z2061,(zp false [20,39] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2870,(zp false [23,39,53] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [38,59] [32] 0 1 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R Z1435 u26 26),(R (zp true [22,55,62] [] 0 0 (by decide)) u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,23,24] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z999,(zp true [11,41,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1580,(R (zp true [31,59,61] [] 0 0 (by decide)) u126 126),Z1580,Z1580⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,27,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 54 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1174,(zp true [19,26,47] [] 0 0 (by decide)),Z1174,Z1174⟩,⟨Z1847,(zp false [6,20] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨Z2756,(zp false [20,23,29] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [22,37] [16] 1 0 (by decide)) u102 102),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1336 90),(R (R (zp true [21,41,62] [] 0 0 (by decide)) u86 86) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [23,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk113.2.2.2.2.1.2,(zp false [27,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u90 Z1454 90),(zp true [26,55,59] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩,⟨⟨Z1021,(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),Z1021,Z1021⟩,⟨Z1603,(R (zp true [35,55,62] [] 0 0 (by decide)) u127 127),Z1603,Z1603⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 62 3 (by decide)),Z141,Z141⟩,⟨Z1191,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1191,Z1191⟩,⟨Z1888,(zp false [17,23] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2816,(zp false [20,29,39] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,31] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1353 90),(R (zp true [22,26,62] [] 0 0 (by decide)) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.1.2.1.2.2.2,(zp false [30,39] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [29,53,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u90 Z924 90),(zp true [11,19,41] [] 0 0 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1497,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),Z1497,Z1497⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [6,17,23] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1040,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1040,Z1040⟩,⟨Z1630,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u102 102) u126 126),Z1630,Z1630⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,27,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z300,(zp true [11,59] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R Z1222 u8 8),(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2017,(zp false [18,30] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2847,(zp false [23,27,30] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z605,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z605,Z605⟩,⟨Z1394,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),Z1394,Z1394⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u128 128)⟩,⟨⟨Z981,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z981,Z981⟩,⟨Z1534,(zp true [31,38,47] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk49.1.1.1.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 14 1 (by decide))⟩,⟨⟨Z1096,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1096,Z1096⟩,⟨Z1656,(zp true [41,55,59] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨Z2664,(zp false [17,51,53] [] 0 0 (by decide)),Z2664,Z2664⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 48 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1158,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u86 86) u126 126),Z1158,Z1158⟩,⟨(R (R Z1779 u66 66) u102 102),(zp false [3,20] [46] 0 1 (by decide)),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u72 Z389 72),(zp true [19,59] [32] 0 1 (by decide)),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1278 u26 26),(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2074 u8 8),(zp false [20,53] [46] 0 1 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2878,(zp false [23,53,54] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z732 16),(zp true [41,55] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u90 Z1440 90),(zp true [26,28,31] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2294,(zp false [3,23,39] [] 0 0 (by decide)),Z2294,Z2294⟩,(R u64 (zu 63 0 [62,61,59] (by decide)) 64)⟩,⟨⟨Z1003,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1003,Z1003⟩,⟨Z1584,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1584,Z1584⟩,⟨Z2522,(zp false [9,33,53] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 57 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1178,(zp true [19,28,47] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1856,(zp false [6,29] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(zp false [20,23,51] [] 0 0 (by decide)),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u90 Z488 90),(zp true [22,47] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1341 90),(R (R (zp true [21,47,62] [] 0 0 (by decide)) u86 86) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2155,(zp false [27,51] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2958,(zp false [29,30,53] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1459,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),Z1459,Z1459⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩,⟨⟨Z1025,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1025,Z1025⟩,⟨Z1610,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z1610,Z1610⟩,⟨bk113.1.2.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [11,14] [32] 0 1 (by decide)),Z165,Z165⟩,⟨Z1195,(zp true [19,41,55] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨bk109.1.1.2.2.2.2,(zp false [17,29] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2834 u127 127),(zp false [20,29,57] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1358 90),(zp true [22,28,55] [] 0 0 (by decide)),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [30,33,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z944,(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),Z944,Z944⟩,⟨Z1507,(zp true [31,35,38] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,18,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 3 2 (by decide))⟩,⟨⟨Z1051,(zp true [14,28,31] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨(R u64 Z1634 64),(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u102 102) u126 126) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2645,(zp false [17,29,30] [] 0 0 (by decide)),Z2645,Z2645⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨(R Z325 u8 8),(zp true [14,22] [32] 0 1 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1227 u8 8),(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2044,(zp false [18,53] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R u64 Z2851 64),(zp false [23,27,54] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z615,(zp true [35,38] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1408,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u102 102) u126 126),Z1408,Z1408⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨Z986,(zp true [11,31,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u90 Z1546 90),(zp true [31,41,47] [] 0 0 (by decide)),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u49 Z2505 49),(zp false [9,17,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 15 4 (by decide))⟩,⟨⟨Z1102,(zp true [14,38,47] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R (R Z1674 u80 80) u128 128),(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨Z2671,(zp false [18,20,29] [] 0 0 (by decide)),Z2671,Z2671⟩,(zb 39 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1162,(zp true [19,22,31] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,29,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u72 Z398 72),(R (zp true [21,31] [32] 0 1 (by decide)) u86 86),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u90 Z1284 90),(R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u72 Z2084 72),(zp false [23,27] [46] 0 1 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2887 u128 128),(zp false [24,29,53] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [47,59] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1444,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1444,Z1444⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [62,59,55] (by decide)) 64)⟩,⟨⟨Z1007,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1007,Z1007⟩,⟨Z1588,(zp true [35,38,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1182,(zp true [19,31,47] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1862,(zp false [6,53] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2795,(zp false [20,24,53] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1345 90),(R (R (zp true [21,59,61] [] 0 0 (by decide)) u86 86) u126 126),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2178,(zp false [29,39] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R Z2972 u26 26),(zp false [29,33,53] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,14,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1468,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1468,Z1468⟩,⟨(R u109 Z2328 109),(zp false [3,33,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 0 0 (by decide))⟩,⟨⟨Z1029,(zp true [14,22,26] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R Z1621 u127 127),(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.1.2.1.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z173 72),(zp true [11,22] [32] 0 1 (by decide)),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1199,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1199,Z1199⟩,⟨(R Z1965 u6 6),(zp false [17,53] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2839 u127 127),(zp false [20,33,53] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z567,(zp true [31,35] [32] 0 1 (by decide)),Z567,Z567⟩,⟨Z1362,(zp true [22,31,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3063 64),(zp false [33,51,57] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z959,(zp true [11,22,55] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1514,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z1514,Z1514⟩,⟨(R u64 (R u16 Z2455 16) 64),(zp false [6,20,54] [] 0 0 (by decide)),(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩,(zb 6 0 (by decide))⟩,⟨⟨Z1065,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1065,Z1065⟩,⟨(R u64 Z1638 64),(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2650,(zp false [17,29,53] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1236,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u86 86) u127 127),Z1236,Z1236⟩,⟨Z2049,(zp false [20,24] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u64 Z2855 64),(zp false [23,29,51] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1413,(zp true [22,41,59] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z991,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z991,Z991⟩,⟨Z1572,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z1572,Z1572⟩,⟨bk113.1.1.1.1.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 17 3 (by decide))⟩,⟨⟨Z1110,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1110,Z1110⟩,⟨Z1678,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),Z1678,Z1678⟩,⟨Z2675,(zp false [18,23,29] [] 0 0 (by decide)),Z2675,Z2675⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 53 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1166,(zp true [19,22,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,53] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2748,(zp false [18,33,53] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [21,62] [32] 0 1 (by decide)) u86 86) u127 127),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1293,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u86 86) u126 126),Z1293,Z1293⟩,⟨(R u72 Z2094 72),(zp false [23,39] [46] 0 1 (by decide)),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2891 u128 128),(zp false [27,29,51] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u90 Z1450 90),(zp true [26,47,55] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk109.1.2.2.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,55,31] (by decide)) 64)⟩,⟨⟨Z1017,(zp true [14,19,26] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1592,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z1592,Z1592⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 7 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1187,(zp true [19,35,55] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1884,(zp false [9,30] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨Z2809,(zp false [20,27,53] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1349 90),(zp true [22,26,31] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2203,(zp false [29,53] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R u90 Z2988 90),(zp false [29,39,54] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z905 u26 26),(zp true [11,19,22] [] 0 0 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1483,(zp true [28,47,59] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨Z1035,(zp true [14,22,47] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1625,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z1625,Z1625⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z185 72),(zp true [11,35] [32] 0 1 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1205,(R (zp true [19,55,62] [] 0 0 (by decide)) u127 127),Z1205,Z1205⟩,⟨Z1996,(zp false [18,20] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2843,(zp false [20,53,57] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z579,(zp true [31,47] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1385,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),Z1385,Z1385⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,9,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3087,(zp false [39,53,54] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨Z969,(zp true [11,26,31] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1518,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z1518,Z1518⟩,⟨(R (R Z2485 u80 80) u128 128),(zp false [6,27,54] [] 0 0 (by decide)),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,(zb 9 1 (by decide))⟩,⟨⟨(R Z1090 u86 86),(zp true [14,31,59] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u16 Z1642 16),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u126 126) u127 127),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2654,(zp false [17,33,53] [] 0 0 (by decide)),Z2654,Z2654⟩,(zb 37 2 (by decide))⟩⟩,⟨⟨⟨Z345,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z345,Z345⟩,⟨(R u72 Z1246 72),(R (zp true [21,28,55] [] 0 0 (by decide)) u86 86),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2054,(zp false [20,29] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2859,(zp false [23,30,33] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1421,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1421,Z1421⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨Z995,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z995,Z995⟩,⟨Z1576,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z1576,Z1576⟩,⟨bk113.1.1.2.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩,⟨⟨Z1150,(zp true [14,55,59] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2679,(zp false [18,24,29] [] 0 0 (by decide)),Z2679,Z2679⟩,(zb 42 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
