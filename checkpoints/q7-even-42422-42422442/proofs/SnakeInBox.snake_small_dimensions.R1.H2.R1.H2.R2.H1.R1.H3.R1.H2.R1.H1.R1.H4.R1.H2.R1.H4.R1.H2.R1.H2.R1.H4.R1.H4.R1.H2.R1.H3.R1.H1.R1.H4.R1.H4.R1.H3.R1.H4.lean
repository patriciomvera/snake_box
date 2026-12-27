import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s37216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 1153035865225297962) (lf 57349)) (node (lf 11879620745) (lf 927841584031383568) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035209) (lf 116007872462860) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196226605860044872) (lf 936823494652952584) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9740205143287027277828) (lf 3408215) (lf 140751447654460) (lf 9740205143287027277828)) (node (lf 1071953479747289230) (lf 7527172385566955733016) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523156041) (lf 134155385176180) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 7674674273965792755724) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013707411) (lf 105564055535632) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 8265042165009354391606) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777815) (lf 950363986791481392) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 1153018271562596372) (lf 8523817079) (lf 8523817079))) (node (node (lf 1310868) (lf 900825489529700416) (lf 1310868) (lf 1310868)) (node (lf 141300197695665) (lf 9371900862525073948744) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441441) (lf 1044951125986181200) (lf 141302345441441) (lf 141302345441441)) (node (lf 17248952545) (lf 8707655926492527198244) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204363) (lf 3277113) (lf 1098975073886765104) (lf 1204363)) (node (lf 1342130965958639626) (lf 954873077803057168) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15772246155) (lf 1004399483456716814) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 720654015100207116) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3342691) (lf 8560226106682844512324) (lf 11476787339)) (node (lf 1378164161762451490) (lf 9150539907251877609496) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 62128917192777) (lf 1004417077119418404) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 9002947933666353479692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876933) (lf 878301993096364056) (lf 10268876933) (lf 10268876933)) (node (lf 1515673) (lf 9371900852629469298742) (lf 1515673) (lf 1515673)) (node (lf 6510288969) (lf 116010422599730) (lf 6510288969) (lf 6510288969)) (node (lf 66528440393785) (lf 91270203015206) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12953329823) (lf 927851485340483656) (lf 12953329823) (lf 12953329823)) (node (lf 46734143692805) (lf 8855446073854818779212) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925351) (lf 6493884492663606050824) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 7674728330355460833316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 9003074054247129382960) (lf 10000343173)) (node (lf 4094042125) (lf 1008922871206674448) (lf 4094042125) (lf 4094042125)) (node (lf 112713566560397) (lf 950356288330924052) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 6272631652368769122316) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 17043571204103) (lf 3457393) (lf 17043571204103) (lf 17043571204103)) (node (lf 16443138197) (lf 7822284265248361283614) (lf 16443138197) (lf 16443138197)) (node (lf 1008921229322191048) (lf 1004410480183771174) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132506789224625) (lf 765690006005432334) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282175639) (lf 918841536971112478) (lf 12282175639) (lf 12282175639)) (node (lf 69823216672799) (lf 8855355995265201438784) (lf 69823216672799) (lf 69823216672799)) (node (lf 761939) (lf 122608700391484) (lf 761939) (lf 761939)) (node (lf 8523833451) (lf 140749300826160) (lf 8523833451) (lf 8523833451))) (node (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 9371954912317672259668) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 6272631650169745866760) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 801731997163995174) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 1153035866164822072) (lf 10134560903)) (node (lf 11879637135) (lf 7084369463003828371480) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465358) (lf 122607358967856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541540430) (lf 7674611223571009454092) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 44531361898509) (lf 3187075) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 8265096195010743402526) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098997070630109380) (lf 1004417077522071594) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1675405039932162148) (lf 8560226076996030562318) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 88520954929289) (lf 927841584031490102) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819292319) (lf 9372026958916594040896) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 17181696060) (lf 6510321741) (lf 6510321741)) (node (lf 1153061708850118878) (lf 747687702123823140) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 15503515783) (lf 1080947480969019408) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874309) (lf 950373879711924232) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 792708305234821128) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 9002803834970951778346) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 90119) (lf 3178801) (lf 1153051258388316202) (lf 90119)) (node (lf 15637717129) (lf 1116992771199516688) (lf 15637717129) (lf 15637717129)) (node (lf 8560262138234951729288) (lf 1044951121422778380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 1098953083654209544) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268778629) (lf 3318163) (lf 140753058463804) (lf 10268778629)) (node (lf 1450033) (lf 8855337958876459368472) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 950352990869733412) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 936825693676208140) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46730922074117) (lf 113262784528400) (lf 46730922074117) (lf 46730922074117)) (node (lf 1405189058262908952) (lf 7600977392753112088630) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1827015) (lf 950373882396278832) (lf 1827015) (lf 1827015)) (node (lf 7986798647) (lf 1044916484390223892) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 9150666034429723279432) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564909216) (lf 1071979320820219984) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141303956250817) (lf 7674674287159932289060) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 7674728336952530599984) (lf 7158066364012550996100)) (node (lf 4094042155) (lf 1144024264971190288) (lf 4094042155) (lf 4094042155)) (node (lf 44535388872717) (lf 122605076447246) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 6789041407241773760524) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3309929) (lf 8781695128555888640080) (lf 1155085)) (node (lf 12282388627) (lf 9371954879332323426328) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 1071979317867429924) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363561) (lf 801728704132038670) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 878307490654584856) (lf 14295408773) (lf 14295408773)) (node (lf 16711622809) (lf 9372026953419035902006) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 1004407182856798264) (lf 5973286937) (lf 5973286937)) (node (lf 13872496543863466033208) (lf 828755800662409258) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 123708011454623) (lf 1144024267454660680) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115943859833552900) (lf 9372062994310682837068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 7674476113383164837896) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 8560226089090658467876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 140749434224690) (lf 11074117765)) (node (lf 7315365925) (lf 1080987063388209168) (lf 7315365925) (lf 7315365925)) (node (lf 130306155323533) (lf 122605479100436) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 7010501415318493364236) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961593097067841052682) (lf 3195253) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16443023509) (lf 7527172388865490616350) (lf 16443023509) (lf 16443023509)) (node (lf 1080987069898653896) (lf 1099000915765919782) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9445818464107209818288) (lf 7674638246268285353998) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282224791) (lf 1080953531370700830) (lf 12282224791) (lf 12282224791)) (node (lf 12953575583) (lf 8265069192104676802624) (lf 12953575583) (lf 12953575583)) (node (lf 1007711) (lf 127558314950716) (lf 1007711) (lf 1007711)) (node (lf 2097388) (lf 1098979474886524984) (lf 2097388) (lf 2097388))) (node (node (lf 1351813) (lf 1117015865977405536) (lf 1351813) (lf 1351813)) (node (lf 15503794375) (lf 9372026976508780085344) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 7674584199774221926408) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 1044926379994873894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 1071961172301299772) (lf 11208351879)) (node (lf 16040468623) (lf 8264961083723387158552) (lf 16040468623) (lf 16040468623)) (node (lf 114912858300559) (lf 14966587452) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058063) (lf 1153014972490792972) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175837705) (lf 3383707) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730988573316399126) (lf 9372026940224896368670) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729159) (lf 1071972721200316458) (lf 729159) (lf 729159)) (node (lf 16712114419) (lf 765699907515662356) (lf 16712114419) (lf 16712114419))) (node (node (lf 101715631349897) (lf 954870335600754742) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356260921) (lf 8265060189303468556360) (lf 35738356260921) (lf 35738356260921)) (node (lf 1040479) (lf 1044957721847988286) (lf 1040479) (lf 1040479)) (node (lf 1148553160883421374) (lf 765702100633337892) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 127005875298439) (lf 864777994168942608) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 1071979315988381704) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 8560081958509419560968) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 8707691958588081111082) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 7674674293757002055728) (lf 1106053)) (node (lf 15637880969) (lf 927847081589604368) (lf 15637880969) (lf 15637880969)) (node (lf 5302231115) (lf 87970460360718) (lf 5302231115) (lf 5302231115)) (node (lf 16175145189) (lf 8560145008904202862600) (lf 16175145189) (lf 16175145189))) (node (node (lf 900803497552822404) (lf 3473761) (lf 1099009158747635772) (lf 900803497552822404)) (node (lf 62126769446929) (lf 7822338305145354944536) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412305) (lf 1004403882979688484) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 1098955282677465100) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039678253408260) (lf 123158389325840) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16711622839) (lf 7822347328837284118582) (lf 16711622839) (lf 16711622839)) (node (lf 1630359) (lf 1062965522348212272) (lf 1630359) (lf 1630359)) (node (lf 16712130743) (lf 1153029266679037972) (lf 16712130743) (lf 16712130743))) (node (node (lf 10551960982613777367054) (lf 1080969474624847936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 8265069198701746569292) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1062977069569114216) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 936838887815741476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 8560226095687728234544) (lf 4630585349)) (node (lf 2885984269) (lf 1080976068271767568) (lf 2885984269) (lf 2885984269)) (node (lf 100344237589254090412032012) (lf 1062972117136277518) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 8781289767206029213708) (lf 15772246187) (lf 15772246187))) (node (node (lf 42332338626565) (lf 3211631) (lf 1153052360450097232) (lf 42332338626565)) (node (lf 12282388627) (lf 7084369466302363254814) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595533) (lf 950356289538883622) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347177) (lf 1071944681774759950) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910023) (lf 1080953530968047640) (lf 1677910023) (lf 1677910023)) (node (lf 1556650) (lf 7822320312737077985344) (lf 1556650) (lf 1556650)) (node (lf 16711885013) (lf 1004417078461595704) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283577) (lf 1044928582776586282) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 123708011454617) (lf 1144026466477916236) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 9371900865823608832078) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 7674485120582419595272) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 8707908128071660404772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3408201) (lf 1062950674377441336) (lf 13221798021)) (node (lf 11068532865974057385996) (lf 1144046255204073488) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1062963875027697804) (lf 1098994317488193556) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826572574827) (lf 8707601870102859120652) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13892706443) (lf 3252619) (lf 13892706443) (lf 13892706443)) (node (lf 134152365310100) (lf 8855337962174994251806) (lf 134152365310100) (lf 134152365310100)) (node (lf 1990867) (lf 950360687853895722) (lf 1990867) (lf 1990867)) (node (lf 7852679219) (lf 855761998687207438) (lf 7852679219) (lf 7852679219))) (node (node (lf 13745439023113) (lf 864791194952532022) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 8265096213702441074752) (lf 12953575583) (lf 12953575583)) (node (lf 1007691) (lf 129757338239036) (lf 1007691) (lf 1007691)) (node (lf 14093884496544902529118) (lf 129753110380604) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1324114369164140578) (lf 711652306021711888) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15503777927) (lf 950356287525617672) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 7674593206973476683784) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 140748628918310) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271623) (lf 3293521) (lf 1062957271447273532) (lf 13745036271623)) (node (lf 12819193999) (lf 7379562404179991855128) (lf 12819193999) (lf 12819193999)) (node (lf 131405532717199) (lf 122608701145156) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 7231916387398939181068) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389073414974177288) (lf 3539327) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925158) (lf 7822284278442500816950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 140751649718314) (lf 974919) (lf 974919)) (node (lf 16712114389) (lf 747678906030800916) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822190145161576596) (lf 1080963977066709046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1441187619047702584) (lf 7822347338732888768584) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 140751649882174) (lf 2089183) (lf 2089183)) (node (lf 17249067201) (lf 8781415881189735350308) (lf 17249067201) (lf 17249067201))) (node (node (lf 15637733541) (lf 954849988058529808) (lf 15637733541) (lf 15637733541)) (node (lf 99135754527527676485877768) (lf 1004392886252634124) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 7674647250169005228040) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 1062942977796046890) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 936845484885508144) (lf 1597573)) (node (lf 1044936279761125512) (lf 1116998268757737488) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772262603) (lf 1004392886386851854) (lf 15772262603) (lf 15772262603)) (node (lf 16712081641) (lf 8707800026287440527368) (lf 16712081641) (lf 16712081641))) (node (node (lf 2885804043) (lf 3162467) (lf 8560172060188781084734) (lf 2885804043)) (node (lf 16174817457) (lf 8855364980474223640600) (lf 16174817457) (lf 16174817457)) (node (lf 44535388905489) (lf 122606552842276) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510992464) (lf 1153029266142167052) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14295408787) (lf 136352529055760) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297241) (lf 9371873831031705026614) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288981) (lf 1098994319367241776) (lf 6510288981) (lf 6510288981)) (node (lf 17114783927) (lf 936838893184614436) (lf 17114783927) (lf 17114783927))) (node (node (lf 999903581619609750) (lf 1144019866924613667) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1663171) (lf 8265096220299510841420) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 140753462091886) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 1098968476816998436) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 1153035865627951152) (lf 2483200005)) (node (lf 7315218445) (lf 1008919572671741968) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939109294114897932) (lf 950350790772703252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194661) (lf 792721504743063564) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758472325) (lf 3342703) (lf 13758472325) (lf 13758472325)) (node (lf 12416606357) (lf 9371765731446508404766) (lf 12416606357) (lf 12416606357)) (node (lf 123709085556937) (lf 116009617293350) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347121) (lf 7674584203072756809742) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3691241495) (lf 878301993499017246) (lf 3691241495) (lf 3691241495)) (node (lf 1564735) (lf 9371846814931498893376) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 140751649833016) (lf 15101272217) (lf 15101272217)) (node (lf 9187586568371679461560) (lf 96767761154096) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 352291) (lf 1117005968225271886) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 9372026966613175435342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 792721504474628104) (lf 7047258149) (lf 7047258149)) (node (lf 3162383) (lf 765703200144965670) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 1153029269094957112) (lf 4764803079)) (node (lf 12819243179) (lf 7379409281792660979736) (lf 12819243179) (lf 12819243179)) (node (lf 61028331806791) (lf 122606687879206) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574799) (lf 7674593209172499939340) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892837519) (lf 3449251) (lf 13892837519) (lf 13892837519)) (node (lf 31339772796967) (lf 7822338308443889827870) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 1004407181917274154) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1108019665060905138) (lf 1062927584633257998) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10330573028832560988180) (lf 900819985864613942) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325175) (lf 8855446067257749012544) (lf 17114325175) (lf 17114325175)) (node (lf 1827019) (lf 134155384815676) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 936856485370658884) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368199) (lf 918817891967762448) (lf 1368199) (lf 1368199)) (node (lf 40136939708425) (lf 116007604027400) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 7674611221371986198536) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490073) (lf 7231916403891613597738) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 1044949469739221052) (lf 9739988966106397196292)) (node (lf 16040583335) (lf 8265006119719660945432) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125297806) (lf 129756533358700) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 9002803818478277361676) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 100059182293008) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9371810780636921724982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777875) (lf 950360688256548912) (lf 1777875) (lf 1777875)) (node (lf 2007269) (lf 8781415872393642328084) (lf 2007269) (lf 2007269))) (node (node (lf 2080595987) (lf 1144014369366392867) (lf 2080595987) (lf 2080595987)) (node (lf 106115691323553) (lf 9371873840927309676616) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 1062965523690389572) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904033) (lf 7010555471708161441828) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12416508041) (lf 1144001175226662928) (lf 12416508041) (lf 12416508041)) (node (lf 128107132035269) (lf 950356287794053132) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 8560117987306438590472) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 7674728333653995716650) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 8707908131370195288106) (lf 90117)) (node (lf 15637815461) (lf 954863182198259728) (lf 15637815461) (lf 15637815461)) (node (lf 8560262142083443769540) (lf 122604942229516) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196226605860028488) (lf 1044909887320457224) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 10268778631) (lf 3424599) (lf 1062977062656868412) (lf 10268778631)) (node (lf 1071961176731369614) (lf 7600959361861928157208) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412365) (lf 17181597856) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 8707691942095406694412) (lf 1974385) (lf 1974385))) (node (node (lf 945853788350218387) (lf 105557613084688) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 66524816023577) (lf 8855337975369133785142) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728711) (lf 1004407182319927344) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 7674674278363839266836) (lf 8121147447) (lf 8121147447))) (node (node (lf 1310860) (lf 900825483422752832) (lf 1310860) (lf 1310860)) (node (lf 141300197695649) (lf 8855446071655795523656) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345375905) (lf 1044957723055947856) (lf 141302345375905) (lf 141302345375905)) (node (lf 17248952513) (lf 9002803831672416895012) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335435) (lf 3178813) (lf 140749300006960) (lf 1335435)) (node (lf 1400971) (lf 1008916274136809488) (lf 1400971) (lf 1400971)) (node (lf 8634004080183119200394) (lf 950360685974847502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 6051171644292049518604) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3178857) (lf 8707800059272789360708) (lf 13624270987)) (node (lf 11289920813158002606098) (lf 9371900836136794882072) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750363153) (lf 1062965521542905892) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363565) (lf 1153035863212032012) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220741) (lf 864774695634100248) (lf 1220741) (lf 1220741)) (node (lf 2039993) (lf 8855446061760190873654) (lf 2039993) (lf 2039993)) (node (lf 8120967257) (lf 1062965522482430002) (lf 8120967257) (lf 8120967257)) (node (lf 66528440295481) (lf 936839992696242214) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15100813471) (lf 927851487487967304) (lf 15100813471) (lf 15100813471)) (node (lf 46734412128261) (lf 9371954907919625748556) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 6789032397843495747592) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 1153051258790969392) (lf 11074084997)) (node (lf 7315365937) (lf 1080980466318344208) (lf 7315365937) (lf 7315365937)) (node (lf 130305886871693) (lf 1004399483859370004) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 6493992581253686394892) (lf 15906726093) (lf 15906726093))) (node (node (lf 43432789811215) (lf 3482023) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416491669) (lf 8265006123018195828766) (lf 12416491669) (lf 12416491669)) (node (lf 1080978823360118984) (lf 1004417077253636134) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419117745) (lf 8707628892800135020558) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671546515) (lf 927848736225869854) (lf 10671546515) (lf 10671546515)) (node (lf 1432179870104207390) (lf 9150503900445091135552) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 761931) (lf 116012436029500) (lf 761931) (lf 761931)) (node (lf 17248985325) (lf 97867272781874) (lf 17248985325) (lf 17248985325))) (node (node (lf 1466531) (lf 1117009268907638868) (lf 1466531) (lf 1466531)) (node (lf 5302181895) (lf 9150666041026793046100) (lf 5302181895) (lf 5302181895)) (node (lf 7852564517) (lf 6493992579054663139336) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 828753594928267302) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 1153051259327840312) (lf 11208302727)) (node (lf 16040468647) (lf 7379517368183718068248) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929432590) (lf 122607493185586) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584176538450182222) (lf 8560054939110678544396) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 26939175854089) (lf 3219847) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 8855392005370522796062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 972894631594852500) (lf 1044951123436044330) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1675403390463279188) (lf 8707800029585975410702) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 101715631349911) (lf 927848737836482614) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325175) (lf 9372062987713613070400) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 950367286265937982) (lf 6241820749) (lf 6241820749)) (node (lf 1153061708849987774) (lf 7674593222366639472676) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12282290311) (lf 1116976278524854288) (lf 12282290311) (lf 12282290311)) (node (lf 44535120437257) (lf 936823495659749384) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 7010555456314998652936) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 1153018273038991402) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 801737494722134064) (lf 155655)) (node (lf 12416589961) (lf 1144014369366392848) (lf 12416589961) (lf 12416589961)) (node (lf 8560262142083443769480) (lf 1062965519932293132) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016103) (lf 140746615652360) (lf 16712016103) (lf 16712016103))) (node (node (lf 110511187370117) (lf 3375457) (lf 1071986461069115452) (lf 110511187370117)) (node (lf 4362477585) (lf 9150485864056349065240) (lf 4362477585) (lf 4362477585)) (node (lf 62127843434569) (lf 1004396186398179364) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 1044912086343712780) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243006692703223812) (lf 116559171977232) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526455) (lf 7822338321638029361206) (lf 12953526455) (lf 12953526455)) (node (lf 2023647) (lf 1004417077924724784) (lf 2023647) (lf 2023647)) (node (lf 16712130803) (lf 1062930883168141332) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960965571011592206) (lf 1008911880586788928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231119008) (lf 9372026963314640552008) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564843680) (lf 1098994321514725456) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141303956119745) (lf 8707691955289546227748) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 872488965) (lf 3211583) (lf 8560172052492199690288) (lf 872488965)) (node (lf 3288686605) (lf 927853678659469328) (lf 3288686605) (lf 3288686605)) (node (lf 59928820162573) (lf 1004407180038225934) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 639588116927201292) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957195) (lf 3342697) (lf 1153049061915164752) (lf 1140957195)) (node (lf 16308953267) (lf 9150666008041444212760) (lf 16308953267) (lf 16308953267)) (node (lf 101553901350691461164236816) (lf 140751649669156) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192074449) (lf 828750301896310798) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 900809545872900120) (lf 1237015) (lf 1237015)) (node (lf 12819259563) (lf 9372062982216054931510) (lf 12819259563) (lf 12819259563)) (node (lf 8120901657) (lf 950367285863284792) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543862660726840) (lf 93469226270762) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12953329817) (lf 954875282128011340) (lf 12953329817) (lf 12953329817)) (node (lf 117111747322053) (lf 8265096221399022469198) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 6493893499862860808200) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 8707800041680603316260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 882806686598266936) (lf 13221601413)) (node (lf 7315169293) (lf 1117015860944044048) (lf 7315169293) (lf 7315169293)) (node (lf 130305886822541) (lf 1004407180440879124) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 7231862344203410636812) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593097067841052678) (lf 3228021) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 101167016476820) (lf 7600959365160463040542) (lf 101167016476820) (lf 101167016476820)) (node (lf 696403) (lf 950356289807319082) (lf 696403) (lf 696403)) (node (lf 9445818464106941382832) (lf 8707655914397899292686) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159239) (lf 1080971123556745246) (lf 12282159239) (lf 12282159239)) (node (lf 17114341567) (lf 8855365002464456196160) (lf 17114341567) (lf 17114341567)) (node (lf 680011) (lf 129749620514876) (lf 680011) (lf 680011)) (node (lf 1999084) (lf 107762877497404) (lf 1999084) (lf 1999084))) (node (node (lf 1876133) (lf 1144037463741677664) (lf 1876133) (lf 1876133)) (node (lf 13490512007) (lf 9372063014101892137072) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 8560027915313891016712) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 1062940778772791334) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 140750239547452) (lf 13355835527)) (node (lf 12819194023) (lf 8855256894083166552088) (lf 12819194023) (lf 12819194023)) (node (lf 114912858267791) (lf 116011228725310) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194343) (lf 6789194529629104635916) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642841239) (lf 7379562420672666271798) (lf 105015642841239) (lf 105015642841239)) (node (lf 974937) (lf 1071979318270083114) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 87970862825492) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307817394313) (lf 1008906383028650038) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356260913) (lf 8855355999663247949896) (lf 35738356260913) (lf 35738356260913)) (node (lf 778271) (lf 1062972120357503038) (lf 778271) (lf 778271)) (node (lf 17249067257) (lf 7674611236765148987428) (lf 17249067257) (lf 17249067257))) (node (node (lf 11879637157) (lf 900806791724777488) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 950337596096102412) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 8707655911099364409352) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 882798990016872490) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 8707691961886615994416) (lf 1138821)) (node (lf 828759099600830600) (lf 954868679756480528) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7181279307) (lf 116009215311886) (lf 7181279307) (lf 7181279307)) (node (lf 16712016101) (lf 7674728314962298044424) (lf 16712016101) (lf 16712016101))) (node (node (lf 1138699) (lf 3490145) (lf 140753461166140) (lf 1138699)) (node (lf 1369155863667154960) (lf 8855355973274968883224) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 62127843434513) (lf 90165524004900) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 140746884087820) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876947) (lf 131952334995472) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719513) (lf 8265069186607118663734) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023575) (lf 1062972119417978928) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 765702107344224292) (lf 17114783987) (lf 17114783987))) (node (node (lf 86441664369572064459407374) (lf 1080969471201927232) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 8855365009061525962828) (lf 581699) (lf 581699)) (node (lf 876647) (lf 140753059438696) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 1044925280483246116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8707800048277673082928) (lf 1409392645)) (node (lf 7315218469) (lf 1117004865827602448) (lf 7315218469) (lf 7315218469)) (node (lf 100344827885064449117683724) (lf 1071979316391034894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1071986469458493610) (lf 666609714691473420) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5167521805) (lf 3244399) (lf 8781713156148537688168) (lf 5167521805)) (node (lf 16308953267) (lf 7379517371482252951582) (lf 16308953267) (lf 16308953267)) (node (lf 123709085573321) (lf 1004399485067329574) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 140748226936846) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691192343) (lf 1080971123154092056) (lf 3691192343) (lf 3691192343)) (node (lf 1458346) (lf 8265042170506912530496) (lf 1458346) (lf 1458346)) (node (lf 14564368537) (lf 1044951124375568440) (lf 14564368537) (lf 14564368537)) (node (lf 141303956185273) (lf 1062942981286101034) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1008911880453079192) (lf 1144026468625399884) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111478853765) (lf 8855446074954330406990) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 666607515668217864) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 8781713118765142343716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3424585) (lf 1071957873766400056) (lf 1105927)) (node (lf 11068532865973654683660) (lf 1144050653250650128) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1062962225558880396) (lf 140751649538068) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856929871) (lf 8781388846397831544844) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671480967) (lf 3375481) (lf 10671480967) (lf 10671480967)) (node (lf 134152767963284) (lf 9150485867354883948574) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728659) (lf 1004403883382341674) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 882783596854083598) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 878307492667850806) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200686117023) (lf 8855392024062220468288) (lf 140200686117023) (lf 140200686117023)) (node (lf 614427) (lf 130856044576828) (lf 614427) (lf 614427)) (node (lf 14093884496544902398014) (lf 134151156957244) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1324114368157466630) (lf 819738698689216528) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8486430125394151096454) (lf 1004399483054063624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 6494019600652427411464) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 8707800042780114944038) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13745036271621) (lf 3375445) (lf 1071964470836232252) (lf 13745036271621)) (node (lf 16040583339) (lf 7527136356769936703512) (lf 16040583339) (lf 16040583339)) (node (lf 131405532684431) (lf 116012436684880) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 7674638245168773726220) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10035389090457605750796) (lf 89620398407696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 140752455024682) (lf 581655) (lf 581655)) (node (lf 2040053) (lf 6494019607249497178132) (lf 2040053) (lf 2040053))) (node (node (lf 7969822186296669536392) (lf 1080963973643788342) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047669808) (lf 8265069196502723313736) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 140752455188542) (lf 1826975) (lf 1826975)) (node (lf 141304358969585) (lf 1153014974101405732) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 12416589991) (lf 1008893184392282128) (lf 12416589991) (lf 12416589991)) (node (lf 99135754527527676485861384) (lf 950350790235832332) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642343) (lf 828737102253850632) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 1071950177185005610) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1044931877553012784) (lf 1138823)) (node (lf 1044936280432230536) (lf 1144019866924613648) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13758980235) (lf 950352989393338382) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 8781587002582412951560) (lf 16175145161) (lf 16175145161))) (node (node (lf 9597722763) (lf 3195235) (lf 1153029269497610302) (lf 9597722763)) (node (lf 16174817457) (lf 9371873814539030609944) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 950363985986175012) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 8560226075896518934540) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876933) (lf 139651063988240) (lf 10268876933) (lf 10268876933)) (node (lf 1581241) (lf 8265096208204882935862) (lf 1581241) (lf 1581241)) (node (lf 5973385289) (lf 1099000916437008432) (lf 5973385289) (lf 5973385289)) (node (lf 16577781943) (lf 1062939682751217700) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581619609742) (lf 1144019869408149568) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1613893) (lf 8855392030659290234956) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 140753864646772) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 140748494700580) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8707908134668730171440) (lf 4630683653)) (node (lf 4094042149) (lf 1080977167783411728) (lf 4094042149) (lf 4094042149)) (node (lf 130306155323595) (lf 1004393986301149204) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194637) (lf 87970325954572) (lf 7584194637) (lf 7584194637))) (node (node (lf 112159649513604) (lf 3375473) (lf 112159649513604) (lf 112159649513604)) (node (lf 16443187379) (lf 7379562407478526738462) (lf 16443187379) (lf 16443187379)) (node (lf 132505178579145) (lf 122606687060006) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 8707601871202370748430) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893331) (lf 864780749256523806) (lf 10268893331) (lf 10268893331)) (node (lf 35738356211743) (lf 7600977398250670227520) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711885001) (lf 140752455139384) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 936845490254381104) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 417827) (lf 1117005970372755534) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 9372062995410194464846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 87970057519112) (lf 7852630117) (lf 7852630117)) (node (lf 3244303) (lf 792724797909237798) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 8560226100085774745656) (lf 2617368583)) (node (lf 11879669903) (lf 7822131139562495524888) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806735) (lf 116009886548010) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584177088541573222) (lf 6494019602851450667020) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 927828394254614662) (lf 3473785) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772796951) (lf 8855355976573503766558) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762089264516544363790356) (lf 950367284923760682) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 1071934784022216718) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988168) (lf 918834384642424867) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564831) (lf 9150593972437638709312) (lf 1564831) (lf 1564831)) (node (lf 1728715) (lf 17180549180) (lf 1728715) (lf 1728715)) (node (lf 141304358953199) (lf 1044949473497514064) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1892519) (lf 927825091356721168) (lf 1892519) (lf 1892519)) (node (lf 57729796874311) (lf 122604673794056) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 8707628889501600137224) (lf 1892455) (lf 1892455)) (node (lf 3522841) (lf 7674638261661448142890) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205138888510980100) (lf 3490133) (lf 1062963868517138492) (lf 9740205138888510980100)) (node (lf 16040386703) (lf 8855301930079440338968) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 129757338665068) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 1153018271025725452) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 100060054863888) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 7527172402059630149686) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 1004403883784994864) (lf 1827033) (lf 1827033)) (node (lf 2007253) (lf 792714902304587796) (lf 2007253) (lf 2007253))) (node (node (lf 2080595979) (lf 1144014369366499382) (lf 2080595979) (lf 2080595979)) (node (lf 141300197744817) (lf 8265096218100487585864) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457348696) (lf 1099000917779185732) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249018097) (lf 7231916400593078714404) (lf 17249018097) (lf 17249018097))) (node (node (lf 15637880999) (lf 864791188308672528) (lf 15637880999) (lf 15637880999)) (node (lf 114912455598217) (lf 1004399483322499084) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196226605860044900) (lf 8707691939896383438856) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 1153029268155433002) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 8781713122063677227050) (lf 155653)) (node (lf 12416491657) (lf 1008906378532012048) (lf 12416491657) (lf 12416491657)) (node (lf 7969930299079227113608) (lf 950367282910494732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404873) (lf 1062924286098374664) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110511187370119) (lf 3473751) (lf 1071984262045827132) (lf 110511187370119)) (node (lf 1071961176731336846) (lf 7822320290746845429784) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62127843434573) (lf 17181696160) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 855760899175579660) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 107215269134352) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331224) (lf 9150485880549023481910) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2023635) (lf 950367285326413872) (lf 2023635) (lf 2023635)) (node (lf 8523800691) (lf 882786895388966932) (lf 8523800691) (lf 8523800691))) (node (node (lf 1212556) (lf 927847087293972544) (lf 1212556) (lf 1212556)) (node (lf 141300197630113) (lf 9150593976835685220424) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564909264) (lf 1062965524495695952) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 17248821441) (lf 1153018272636338212) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3195197) (lf 7674701315354766327856) (lf 1597579)) (node (lf 1925291) (lf 1080973869248479248) (lf 1925291) (lf 1925291)) (node (lf 1679437) (lf 1004403881503293454) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 6272532573176966791180) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 3211625) (lf 1153035866970128452) (lf 13624500363)) (node (lf 1378164161560985618) (lf 8855446045267516456984) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 62127843385361) (lf 1062972118612672548) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107217) (lf 1153051256375050252) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295408773) (lf 864780748853870616) (lf 14295408773) (lf 14295408773)) (node (lf 16711622809) (lf 9371954895824997842998) (lf 16711622809) (lf 16711622809)) (node (lf 6510288921) (lf 116010825252920) (lf 6510288921) (lf 6510288921)) (node (lf 66528306077753) (lf 792727003643379754) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 106113677910169) (lf 1008916278633300040) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681079912863791333380) (lf 9150666036628746534988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 630578718649188360) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 8707745998485074772004) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 1153055656837546032) (lf 13221568645)) (node (lf 7315267597) (lf 1117009263874179088) (lf 7315267597) (lf 7315267597)) (node (lf 130306155323589) (lf 950360686377500692) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177957) (lf 6789140486433576091660) (lf 16175177957) (lf 16175177957))) (node (node (lf 43432789794827) (lf 3506545) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443187365) (lf 8855301933377975222302) (lf 16443187365) (lf 16443187365)) (node (lf 1080987069898670284) (lf 1062965521677123622) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9445818464107210014896) (lf 6789194530728616263694) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12282159251) (lf 954870333990141982) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 9371864829330008408128) (lf 12953575607) (lf 12953575607)) (node (lf 1007709) (lf 122609505796156) (lf 1007709) (lf 1007709)) (node (lf 17181868268) (lf 101165807665208) (lf 17181868268) (lf 17181868268))) (node (node (lf 1351717) (lf 1080987066810892384) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 9372026969911710318676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 738665109706276872) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 882796790993616934) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 1153055657374416952) (lf 13355786375)) (node (lf 12819243151) (lf 7600878297068635340824) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644899552838074382) (lf 122607895838776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 8707628891700623392780) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44531361898505) (lf 3416479) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104703966975552176150) (lf 8855446048566051340318) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098997070630109332) (lf 1062965521945559082) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1675405039932047444) (lf 8781587005880947834894) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 88520954912905) (lf 954863182198259747) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 7600977402648716738632) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 1004410481794383934) (lf 794719) (lf 794719)) (node (lf 1153061708313116862) (lf 6494019616045590200356) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 15503646887) (lf 1143997876691730448) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 1004417075240370184) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 7231916385199915925512) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 801734196187250730) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 7674647272159237783600) (lf 155659)) (node (lf 15637881009) (lf 900825483422728208) (lf 15637881009) (lf 15637881009)) (node (lf 8560262142083443753096) (lf 1098994316951322636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 7231979435594699227144) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490004101) (lf 3408225) (lf 1099008059235991612) (lf 13490004101)) (node (lf 7583834161) (lf 9371846792941266337816) (lf 7583834161) (lf 7583834161)) (node (lf 44535523123217) (lf 950356289404665892) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913457) (lf 1062926485121630220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981044251920580612) (lf 116561319460880) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515703) (lf 8855355989767643299894) (lf 1515703) (lf 1515703)) (node (lf 1826967) (lf 1044951123838697520) (lf 1826967) (lf 1826967)) (node (lf 17114800375) (lf 1071938082557100052) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613777399830) (lf 1008913531800387648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231053472) (lf 9372062992111659581512) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 843877) (lf 140751650029648) (lf 843877) (lf 843877)) (node (lf 141303419248833) (lf 855774093315112996) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1409359877) (lf 3277119) (lf 8707746005082144538672) (lf 1409359877)) (node (lf 7315267627) (lf 954875276826345488) (lf 7315267627) (lf 7315267627)) (node (lf 59928551661581) (lf 950373880114577422) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 7674485122781442850828) (lf 16040943819) (lf 16040943819))) (node (node (lf 42332338626571) (lf 3195245) (lf 8781713142954398154832) (lf 42332338626571)) (node (lf 1466515) (lf 9372026936926361485336) (lf 1466515) (lf 1466515)) (node (lf 114912858317001) (lf 140752454975524) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363537) (lf 87970460172302) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677910035) (lf 900827138058944536) (lf 1677910035) (lf 1677910035)) (node (lf 12752142506) (lf 7527172407557188288576) (lf 12752142506) (lf 12752142506)) (node (lf 15101272277) (lf 882806688410271800) (lf 15101272277) (lf 15101272277)) (node (lf 13872496542763149099064) (lf 882798996190953514) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15100813465) (lf 954875284275494988) (lf 15100813465) (lf 15100813465)) (node (lf 125907840344261) (lf 8855392031758801862734) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 639585917903945736) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 8781587017975575740452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 936849882932019256) (lf 11074183301)) (node (lf 7315365901) (lf 1144037459110920208) (lf 7315365901) (lf 7315365901)) (node (lf 1062963875027697860) (lf 950373880517230612) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080994218402152652) (lf 7674584201973245181964) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480971) (lf 3277173) (lf 10671480971) (lf 10671480971)) (node (lf 134152768077988) (lf 7822320294045380313118) (lf 134152768077988) (lf 134152768077988)) (node (lf 1745107) (lf 1004399485335765034) (lf 1745107) (lf 1745107)) (node (lf 9445818463007429755056) (lf 828740400788733966) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6715326495144419672198) (lf 1116999920575774750) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575607) (lf 9150512907644345892928) (lf 12953575607) (lf 12953575607)) (node (lf 1007699) (lf 129756532932668) (lf 1007699) (lf 1007699)) (node (lf 17181868268) (lf 114359947362364) (lf 17181868268) (lf 17181868268))) (node (node (lf 1368103) (lf 1117024662070427760) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 1004393985495842824) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 8707601867903835865096) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 1071947978161750054) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 936856480001851452) (lf 7305658333200028598407)) (node (lf 11476983951) (lf 9150404799263056248856) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 122608298491966) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 792710504258076684) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398541) (lf 3473791) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802505322675) (lf 7527136373262611120182) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 1098994318964588586) (lf 729111) (lf 729111)) (node (lf 2007283) (lf 738671706776043540) (lf 2007283) (lf 2007283))) (node (node (lf 119309428072601) (lf 1008913531129298998) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356228145) (lf 9150503904843137646664) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843423) (lf 1071979319612260414) (lf 1843423) (lf 1843423)) (node (lf 17249067249) (lf 8560054952304818077732) (lf 17249067249) (lf 17249067249))) (node (node (lf 12416508069) (lf 918821190502694928) (lf 12416508069) (lf 12416508069)) (node (lf 99135754527527676485877828) (lf 122606285062156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 1153018270757289992) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 936842186350624810) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 855780690384879664) (lf 1204357)) (node (lf 1044936280432230564) (lf 1008911876090232848) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5302214667) (lf 122606285078542) (lf 5302214667) (lf 5302214667)) (node (lf 15638241481) (lf 1153029265873731592) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739467) (lf 3514795) (lf 140753863868476) (lf 1006739467)) (node (lf 1581233) (lf 9371864807339775852568) (lf 1581233) (lf 1581233)) (node (lf 53331750395977) (lf 116009483075620) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 7674701295563557027852) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876947) (lf 131954482479120) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 8855364996966898057270) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002143725928598) (lf 1071972721602969648) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 792723705108496420) (lf 16577880247) (lf 16577880247))) (node (node (lf 105014166282383) (lf 1080971125838446656) (lf 105014166282383) (lf 105014166282383)) (node (lf 1614019) (lf 9150512914241415659596) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 1071986467847127148) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 1062939679261163556) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 8781587024572645507120) (lf 2483134469)) (node (lf 4093992973) (lf 1144026463994478608) (lf 4093992973) (lf 4093992973)) (node (lf 100344827939109294114947084) (lf 140752454795278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 738678309214519308) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308920467) (lf 8855256897381701435422) (lf 16308920467) (lf 16308920467)) (node (lf 132505178595529) (lf 950360687585460262) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856689) (lf 6272631653468280750094) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080563219) (lf 1116999920173121560) (lf 2080563219) (lf 2080563219)) (node (lf 12752142506) (lf 8855337980866691924032) (lf 12752142506) (lf 12752142506)) (node (lf 15101272265) (lf 1062965522885083192) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302812360888) (lf 1098971778305130538) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 954876383787122766) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 9371954909019137376334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 9003074047650059616292) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 140749836877880) (lf 1006706695)) (node (lf 11068532865974057336844) (lf 6715326495137909162008) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 1062963875027648652) (lf 116009483894820) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826572574823) (lf 1153011673955860492) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 113810124955783) (lf 3408249) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 9371846796239801221150) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 116009885728810) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 936826793187835918) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 900819985864507427) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564855) (lf 9150539929242110165056) (lf 1564855) (lf 1564855)) (node (lf 1007643) (lf 130856849883196) (lf 1007643) (lf 1007643)) (node (lf 14093884496544365527102) (lf 17181179964) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144912192639614982) (lf 864774695634010128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 950360685572194312) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 6789167505832317108232) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 6789194546121779052586) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133315338245) (lf 3391829) (lf 1098986069003108412) (lf 40133315338245)) (node (lf 16040419471) (lf 7600923333064909127704) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 122609506451536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718443) (lf 8560081960708442816524) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605750792) (lf 107212584452112) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9076626847213796245654) (lf 8855301946572114755638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 950357389721616432) (lf 974871) (lf 974871)) (node (lf 16712114405) (lf 765693304540315668) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822190145161576584) (lf 1080971125167358006) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187618913452080) (lf 8855365006862502707272) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843297) (lf 950373883738456132) (lf 1843297) (lf 1843297)) (node (lf 141304358969569) (lf 6789194542823244169252) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11879637129) (lf 1080950779503951888) (lf 11879637129) (lf 11879637129)) (node (lf 110514274869385) (lf 950352989259120652) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 7231952413996934955016) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211559) (lf 1098971775351881770) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1062946276330930224) (lf 1335431)) (node (lf 1044936280432214152) (lf 918844280247222288) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15772278987) (lf 1004396184921784334) (lf 15772278987) (lf 15772278987)) (node (lf 16712016073) (lf 9002947931467330224136) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476770955) (lf 3260771) (lf 8560226103384309628990) (lf 11476770955)) (node (lf 1466419) (lf 8265096191712208519192) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 1004407181514620964) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 8707800028486463782924) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253525) (lf 878288798956634136) (lf 1253525) (lf 1253525)) (node (lf 12953526425) (lf 8855392018564662329398) (lf 12953526425) (lf 12953526425)) (node (lf 8120901717) (lf 140751649767472) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 765703206855852070) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552427150) (lf 1144019866924638272) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 46734412161093) (lf 9150539935839179931724) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 140753864745076) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 7674701308757696561188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 8781695110963702595632) (lf 4630814725)) (node (lf 3288637453) (lf 1117005965339246608) (lf 3288637453) (lf 3288637453)) (node (lf 114912724082829) (lf 950352989795991572) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429734148749317144652) (lf 936836692819181580) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 12013838485) (lf 7527136360068471586846) (lf 12013838485) (lf 12013838485)) (node (lf 132506252353737) (lf 1004407181648838694) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 747675607495917582) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956087) (lf 7822338327135587500096) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564270233) (lf 122608297689148) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 1062946279820984368) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1351843) (lf 1144027568137027662) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 8855446078252865290324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 936836692550746120) (lf 7315693637) (lf 7315693637)) (node (lf 3293455) (lf 7674638259462424887334) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4765048839) (lf 3440973) (lf 8707800052675719594040) (lf 4765048839)) (node (lf 16040468651) (lf 8855148807692109463576) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465414) (lf 122606956314666) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995278) (lf 6789167508031340363788) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9346855575561) (lf 3506553) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638441930791) (lf 9371864810638310735902) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 1004410480452206634) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306159701) (lf 140747018305550) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330573028832560971784) (lf 918834384642531382) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2089151) (lf 9371954901322555981888) (lf 2089151) (lf 2089151)) (node (lf 14899888330) (lf 17181597756) (lf 14899888330) (lf 14899888330)) (node (lf 141304358953151) (lf 1062963872007028816) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12282290311) (lf 954846689523597328) (lf 12282290311) (lf 12282290311)) (node (lf 44535120453641) (lf 1004407179635572744) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 1153014972222357512) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 8560081977201117233194) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205143286557491204) (lf 3539285) (lf 1071971067906097212) (lf 9740205143286557491204)) (node (lf 16040583311) (lf 9150449835259330035736) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 130856044986478) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 801717703512834060) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 107214597963792) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 7600959378354602573878) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777863) (lf 116010288382000) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 7674638249566820237332) (lf 2023543) (lf 2023543))) (node (node (lf 10805747853) (lf 1144021519950659638) (lf 10805747853) (lf 10805747853)) (node (lf 141300197744801) (lf 8855392028460266979400) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457348688) (lf 140751649931332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249018081) (lf 7674638258362913259556) (lf 17249018081) (lf 17249018081))) (node (node (lf 15637733513) (lf 900819985864507408) (lf 15637733513) (lf 15637733513)) (node (lf 128106595131529) (lf 950357387305697292) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 855758700152324104) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 8560226092389193351210) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3506477) (lf 9003074050948594499626) (lf 286725)) (node (lf 15637880997) (lf 1080963973643681808) (lf 15637880997) (lf 15637880997)) (node (lf 8560226109437932765320) (lf 950373879980359692) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145191) (lf 1071931485487333384) (lf 16175145191) (lf 16175145191))) (node (node (lf 13490004103) (lf 3490135) (lf 1099005860212703292) (lf 13490004103)) (node (lf 1071961176328683662) (lf 8265042148516679974936) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523155985) (lf 950350791846445092) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946257) (lf 882782497342455820) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46730922074131) (lf 112163272884240) (lf 46730922074131) (lf 46730922074131)) (node (lf 1405189058732695606) (lf 9371846809433940754486) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728663) (lf 1004410480854859824) (lf 1728663) (lf 1728663)) (node (lf 8523800631) (lf 936830091722719252) (lf 8523800631) (lf 8523800631))) (node (node (lf 10738630796) (lf 927848738507571264) (lf 10738630796) (lf 10738630796)) (node (lf 869299194036617376) (lf 9371954905720602493000) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976446263456) (lf 1071972723750453328) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 141303956250849) (lf 828752495416639524) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1597587) (lf 3244349) (lf 8707718983484380266544) (lf 1597587)) (node (lf 3288686629) (lf 1117002666804314128) (lf 3288686629) (lf 3288686629)) (node (lf 59928820162629) (lf 116008006680590) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 6493893502061884063756) (lf 16040960235) (lf 16040960235))) (node (node (lf 909820592747806859) (lf 3228009) (lf 8707908152260916215888) (lf 909820592747806859)) (node (lf 1499315) (lf 9150593950447406153752) (lf 1499315) (lf 1499315)) (node (lf 62128917192721) (lf 1071972720797663268) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107185) (lf 792721504877281294) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1745045) (lf 864774695835664408) (lf 1745045) (lf 1745045)) (node (lf 16711688377) (lf 9150666024534118629430) (lf 16711688377) (lf 16711688377)) (node (lf 8120901705) (lf 122607895019576) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164312) (lf 801734202898137130) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123705863954585) (lf 1080973872671359048) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681115941660810297348) (lf 9372026965513663807564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 7231754255613330292744) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 1153029267752779812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 1062947375842558002) (lf 10000375941)) (node (lf 4093943821) (lf 1144030862041055248) (lf 4093943821) (lf 4093943821)) (node (lf 114912724033677) (lf 116008409333780) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 738667308729532428) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961593089371192508422) (lf 3178869) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16443187349) (lf 9371810767442782191646) (lf 16443187349) (lf 16443187349)) (node (lf 1080987069898670280) (lf 1098994318696153126) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8892402629997261095088) (lf 792711603769704462) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 1581247) (lf 7822347334334842257472) (lf 1581247) (lf 1581247)) (node (lf 761883) (lf 127557509644348) (lf 761883) (lf 761883)) (node (lf 2097396) (lf 1062950677867495480) (lf 2097396) (lf 2097396))) (node (node (lf 1315106069256880132) (lf 1080987068958376032) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893181639) (lf 9150666047623862812768) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 7231862342004387381256) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 936839987327369254) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 1062953972912341052) (lf 10134610055)) (node (lf 16040583345) (lf 7822239225953552613400) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967755) (lf 14161281084) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 8781415867995595816972) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398543) (lf 3359103) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407757334) (lf 9150666011339979096094) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 1062972119015325738) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114419) (lf 1153035863346249742) (lf 16712114419) (lf 16712114419))) (node (node (lf 101715631349909) (lf 954863182198366262) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581121) (lf 7822338331533634011208) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 1004417078864248894) (lf 778319) (lf 778319)) (node (lf 9445881518900173848766) (lf 6789167521225479897124) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15503515783) (lf 819741997224149008) (lf 15503515783) (lf 15503515783)) (node (lf 48933166948361) (lf 1062965519663857672) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 7674638242969750470664) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 828755793951522858) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 828759092486406192) (lf 77978150488493595035746308)) (node (lf 15637815433) (lf 918839882200645648) (lf 15637815433) (lf 15637815433)) (node (lf 1663051) (lf 950340894765252622) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 7674701293364533772296) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13490135177) (lf 3440993) (lf 140753326932028) (lf 13490135177)) (node (lf 7583703057) (lf 7600977376260437671960) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192783) (lf 1004399484933111844) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 1071933684510588940) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1243039678052057092) (lf 123156241842192) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416639129) (lf 9371864823832450269238) (lf 12416639129) (lf 12416639129)) (node (lf 2023623) (lf 1044957720908464176) (lf 2023623) (lf 2023623)) (node (lf 16712130791) (lf 140747420958740) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777399822) (lf 1080969471201902627) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027619828400288) (lf 7822347340931912024140) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 876645) (lf 140752455336016) (lf 876645) (lf 876645)) (node (lf 9482770504547611443392) (lf 882795691481989156) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 1153029268558086192) (lf 2483101701)) (node (lf 4093992997) (lf 1008918473160097808) (lf 4093992997) (lf 4093992997)) (node (lf 100344827939109294114947140) (lf 1004417075643023374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 8707502790911056789516) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957189) (lf 3162479) (lf 1153051260938453072) (lf 1140957189)) (node (lf 1990835) (lf 9372062965723380514840) (lf 1990835) (lf 1990835)) (node (lf 123709085573325) (lf 950352991003951142) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 936836692953399310) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080579607) (lf 927848735823216664) (lf 2080579607) (lf 2080579607)) (node (lf 1556658) (lf 7600959383852160712768) (lf 1556658) (lf 1556658)) (node (lf 14564368585) (lf 950373882933149752) (lf 14564368585) (lf 14564368585)) (node (lf 141303956283625) (lf 936842191719497770) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15101075617) (lf 1008918479804039244) (lf 15101075617) (lf 15101075617)) (node (lf 112713432342661) (lf 9150539936938691559502) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 7231763262812585050120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1153035864822644772) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 1044936275599523896) (lf 13221666949)) (node (lf 11068316686594471133196) (lf 1117024657037197328) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 936861435992506508) (lf 1062965520469164052) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 8560027917512914272268) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 3309941) (lf 113810124955787) (lf 113810124955787)) (node (lf 134152768077972) (lf 8265042151815214858270) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728707) (lf 950357389318963242) (lf 1728707) (lf 1728707)) (node (lf 8255348851) (lf 7674674275065304383502) (lf 8255348851) (lf 8255348851))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 9371873836529263165504) (lf 106115691372703) (lf 106115691372703)) (node (lf 679963) (lf 129749620613180) (lf 679963) (lf 679963)) (node (lf 2089087) (lf 127554087092284) (lf 2089087) (lf 2089087))) (node (node (lf 1324087979878400006) (lf 1144050657881211000) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 13893165191) (lf 950352988990685192) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 747672308961034248) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 1098969576328626214) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3244369) (lf 1044942872669356092) (lf 1122313)) (node (lf 16040419495) (lf 9371765728147973521432) (lf 16040419495) (lf 16040419495)) (node (lf 113813078204559) (lf 116011631378500) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114734831) (lf 7010555458514021908492) (lf 17114734831) (lf 17114734831))) (node (node (lf 44533509398537) (lf 3506559) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 7600923349557583544374) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778263) (lf 1099000916034355242) (lf 778263) (lf 778263)) (node (lf 16712114405) (lf 8781388850795878055956) (lf 16712114405) (lf 16712114405))) (node (node (lf 6789122479188201341064) (lf 1080963973643681827) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222010417) (lf 9371864833728054919240) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827023) (lf 1099000917376532542) (lf 1827023) (lf 1827023)) (node (lf 17249067233) (lf 8707628904894762926116) (lf 17249067233) (lf 17249067233))) (node (node (lf 11208532105) (lf 927828389891653648) (lf 11208532105) (lf 11208532105)) (node (lf 99135164195684672269221896) (lf 950349690724188172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 801715504489578504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 1044928579018129450) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 882802288551755824) (lf 1335429)) (node (lf 1044931881714614408) (lf 1080969471201902608) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13893214411) (lf 950349690858405902) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 8560226073697495678984) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2885787659) (lf 3539297) (lf 7674728344649111994430) (lf 2885787659)) (node (lf 1974449) (lf 7822347312344609701912) (lf 1974449) (lf 1974449)) (node (lf 62127843418185) (lf 90166329311268) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 7674728317161321299980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220755) (lf 136350381572112) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 9150512902146787754038) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 1071979318672736304) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 90170691387428) (lf 17114783975) (lf 17114783975))) (node (node (lf 999887088878010510) (lf 1116999922857476160) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1630403) (lf 9371873843126332932172) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1099008066416705644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 1071946878650122276) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 9002947953457562779696) (lf 4630618117)) (node (lf 7315365931) (lf 954876376337989648) (lf 7315365931) (lf 7315365931)) (node (lf 100344827939107644646129676) (lf 122606285127700) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722712141) (lf 765699906978791436) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13758472331) (lf 3309935) (lf 13758472331) (lf 13758472331)) (node (lf 12416606373) (lf 9150404802561591132190) (lf 12416606373) (lf 12416606373)) (node (lf 132506252353743) (lf 1004403883113906214) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347153) (lf 738668408241160206) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080563207) (lf 819744752982736926) (lf 2080563207) (lf 2080563207)) (node (lf 21206925373) (lf 9150485886046581620800) (lf 21206925373) (lf 21206925373)) (node (lf 16711950553) (lf 1071979319209607224) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812229816) (lf 140748898172970) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 319523) (lf 1008919579315667022) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 9150666037728258162766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 765699906710355976) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 1153051257985663012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3490121) (lf 7674728341350577111096) (lf 2617319431)) (node (lf 11879669927) (lf 7084261376612771282968) (lf 11879669927) (lf 11879669927)) (node (lf 1695823) (lf 122606553661476) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 747674507984289804) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13892706439) (lf 3424633) (lf 13892706439) (lf 13892706439)) (node (lf 34638441930803) (lf 7600977379558972555294) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327135043605) (lf 122606955495466) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 1044913185855340558) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 900819991971561526) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292319) (lf 9371900858127027437632) (lf 12819292319) (lf 12819292319)) (node (lf 1827027) (lf 134154579509308) (lf 1827027) (lf 1827027)) (node (lf 14093884494345342271550) (lf 140750240350270) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1499303) (lf 900803493189845008) (lf 1499303) (lf 1499303)) (node (lf 57729259987013) (lf 1004403881100640264) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 765686707470549000) (lf 15369543845) (lf 15369543845)) (node (lf 3473689) (lf 792726996932493354) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 140750642249788) (lf 40133852274697)) (node (lf 12819161231) (lf 7822284261949826400280) (lf 12819161231) (lf 12819161231)) (node (lf 8191291231262545068174) (lf 127557510103144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 8707655913298387664908) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090457605734408) (lf 107212987154448) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9076653869361651826838) (lf 9150449851752004452406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 1004400585250062384) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 8707628896098669903892) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161560200) (lf 1116999922186387510) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115691389089) (lf 9150512912042392404040) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 1004417079266902084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358969537) (lf 792723698397610020) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15637815463) (lf 1116979577059786768) (lf 15637815463) (lf 15637815463)) (node (lf 128107132035271) (lf 1004396184787566604) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642341) (lf 7674674271766769500168) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 140748897353770) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1071953475719888944) (lf 1597575)) (node (lf 1400875) (lf 927851479636181008) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 950356287928270862) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 1153035862943596552) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624254603) (lf 3309923) (lf 8707800055974254477374) (lf 13624254603)) (node (lf 1378131176212152338) (lf 8855392002071987912728) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 62127843418129) (lf 950373881590972452) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 8781587004781436207116) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295441557) (lf 819744752580083736) (lf 14295441557) (lf 14295441557)) (node (lf 16711688377) (lf 9150539923744552026166) (lf 16711688377) (lf 16711688377)) (node (lf 5973385241) (lf 140752455073840) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 792724804620124198) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805829785) (lf 1144021520621748288) (lf 10805829785) (lf 10805829785)) (node (lf 42336097181701) (lf 9371900864724097204300) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876131) (lf 5239505895649074839560) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 8707718976887310499876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 8781713125362212110384) (lf 9463472261)) (node (lf 7315267621) (lf 1144027563506122768) (lf 7315267621) (lf 7315267621)) (node (lf 130305886871749) (lf 1004396185324437524) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177963) (lf 1062937482385784844) (lf 16175177963) (lf 16175177963))) (node (node (lf 17043571204107) (lf 3441009) (lf 17043571204107) (lf 17043571204107)) (node (lf 16443138213) (lf 7600923336363444011038) (lf 16443138213) (lf 16443138213)) (node (lf 8855446076609906966728) (lf 950367284655325222) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419314353) (lf 6494019603950962294798) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893319) (lf 900827138461597726) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956063) (lf 8265060184905422045248) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711884953) (lf 116011630624828) (lf 16711884953) (lf 16711884953)) (node (lf 8523833459) (lf 1098975076840013872) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368227) (lf 1008922875703066708) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 140748226887688) (lf 7315693605) (lf 7315693605)) (node (lf 3326223) (lf 1153018272770555942) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 9002947957855609290808) (lf 9597689991)) (node (lf 12819243175) (lf 9371657641756916432920) (lf 12819243175) (lf 12819243175)) (node (lf 100948774286038799349235726) (lf 116010289201200) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584177088541573198) (lf 765688906493804556) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 26939175854093) (lf 3539321) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772698647) (lf 8855364983772758523934) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 950373881993625642) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306045013) (lf 7674728318260832927758) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88520954929301) (lf 927841584031383587) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325151) (lf 9150666030031676768320) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 17180647484) (lf 6510321749) (lf 6510321749)) (node (lf 141304358887615) (lf 140751448309840) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503646887) (lf 1008889885857349648) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 936823494854443016) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 6789194527430081380360) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 8707655929791062081578) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205143287027277830) (lf 3359063) (lf 1098992666072973372) (lf 9740205143287027277830)) (node (lf 855780697633505422) (lf 9371810764144247308312) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1712209) (lf 130856850292846) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 828739301277106188) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 105557411520528) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 7822320307239519846454) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023641) (lf 122607358148656) (lf 2023641) (lf 2023641)) (node (lf 8121147507) (lf 8707655917696434176020) (lf 8121147507) (lf 8121147507))) (node (node (lf 10738630796) (lf 900825483422728227) (lf 10738630796) (lf 10738630796)) (node (lf 106115288670369) (lf 9150539933640156676168) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457315920) (lf 140752455237700) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249018049) (lf 8560081973902582349860) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416589989) (lf 918834384642424848) (lf 12416589989) (lf 12416589989)) (node (lf 128107668971721) (lf 950360685840629772) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196222757368004680) (lf 882780298319200264) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162411) (lf 8707800044979138199594) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p37216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187439c4795836a0742170c0051b920b8470c82491c010b865f08be505c2204c3ca8da8905722244224795800a37241238e0085c320ac3158795000a37240da825704ba096c6e88e1b1b62178c02d82e10c9a16c42e78e13007a071c0e988a78fee1f9a415c0051b9237641178e009027110c2ae48118792102a407c4410ab91ed62f085fe8f3b0f2c01447978722135c1d347959bce00146e4823b1c011cf629785148e6b1cd427f873c8f27202c3c8c8d1114d103647187b4854323a4469429f8f22003a019c1b705b20a82003c795001d00160198de7226a00cc6f38be11c02090411482431b52376470c83bd1c2600141c880071c3a0b2416282bf1b6a37dc6f8836f037603f42068dd103e209ac136826f1c2e383c6d88e1b05ae1a3414f880f1022204c3c987970f3a2024415879b05260d0c05f80c1001d10360dd82d9053e20443cb87f5228a074470785e31199001e70080331bce090c70c82291bb209046d48be1077a384c00280071bee07b410382b7058637442038df11b6a06dc89f8e1e800f2f8404e81bd00922f9400387930fe6203c2068df1055a0cac70791451ba207640149147873215728a2c1b705ba07440e785e300b6386c13a8db0a2771a342fd440d83761b448a282a0800f00cc6f3836f081900160008005000e00ec6da82c9057a0b0c70e8df11bee170436882a5101e20443c98797118e1fd437087251c2e07c46e882d9039d0ef6024839508960ef409386fb2275451616b82d91c1e09ac6e851439192238c45247a58f4a0a4a8a0c39508960ef21d4c3910b82135c1d4513b872a0ef489483e4a26f10fc2ae4e1f8da203f470f51358ba238641218e009c3f043c15287c717c723844074bdf82b61e9e3d387da919b09cc70d48cb8dc6043c89b88ce914301ac28a4899872a0ef2411c843100322d446647f791c21fca3ccc7990fed1e8e2cb87a311411f36314855c8f4b1fcc470880883d316bc01481e90b5e00a438d87a182960bda367c8e3100100ce0f580328cc703f414f440d90460cda1ebc79d102500ce0ff8df707ae383c6e882dd006638740db840d1b6a080c15f8e171be2178407e829f10221e5c3fa81d087af09646ec80331c3a0afc6f88dd1036e07fc6fb82d9081a36d407e829f10221e5c3fa82031c2e17848a042e18d72387a019cdd1226a00cc1018e16806707fc6fb85e10e4a16d42068db5227617fc1ea913f0dca231c3c987f303fe37dc39285b5081a36d42f0913b0bfe0f5489f86e5119e1e843e688cd0f3a210c4658799104e17ec17082df05ba1b6c01983e507ae384a1f2c39500a2175c1dc43d7881a36d41ea913f0b6a2f8c5ef839100760f941eb83a909ee220c3d2886911d6198c31d8e188cc722bc44c86830bc216d40db8be30ba2193431086270c56165c70d8dd90d9e44943a986630822117a8a0d12504ca36c2019c40d1b6a10940198e13072200ec1d4403383fe37dc16e8e0f081a36d45f0839500a2175c1dd84e50a6214b48a080331c31450634186851c3e386c1bd875f0f1d44fe26a84d71c2644f61ca80510bae0eea89dc1ff1bee1c942da82dd1c1e10346da88a3114a1e4c3cb87f30f92209446486e509aa135c709839500a2175c1de8e010066386411b82591bb100ce700844b1b520cdc0198df70bc206dc17e810b0016074a89acdd1036e10346da81ff1bee080c70b85b50e4a178489d84d509ae384c1ca80510bae0eec1ea85ff226a228a89dc20303fe374470b85e11bee1c940db91350b6a231c3725139836e074289bc7a10f9944d63c987f303a11ffe47087fea26718ac326440d84060af41648e171be238742da840ca2631fd4897c8e31021103636881bb03fe37dc0f582031ba2385c16c87250dc2231c3c987f3101e103400582a2a25b106c228512b8a7a102a894c52f09c9449e3db884191a221023f5c8d10fd544960dc805b03a5448e47487dca24313dc3ef88d91105447e5738a4f01862eda88ed121223e447424b848114754486890911d144a121450f5121a2422dac2438b74a243127c2498b64a23f129424c848d172544765158a310916287288dc0570bc2074a88cc4fb09f2445e052855ca22b16bc334864ca227028c2ae51118e02443e395910d86e6235c46c8834a21715b42c08760a213230c42a51078ada13342968514a20b15b429b87870b11440e2b684af082e11da880c56f21c943fe87d8680881b17840ea4407881a13f420350fd872a111c2eb812707791d763ae878ea1f718b42ae50f9883a157287bc53d02e543d629e8174a1e72234301c8e510e91806301858d0c0143c62088430a1df107c23e50ed837a06fc10c50eb8ae21572277c4f509de1d4a874c56f078e105c2568476a1cf15b425990e5878e11ea871c3c70ada12cc23b50e18ada12e42c250df882e113286ec5710e321da486dc275066143663ee88e90fa105de3a987e3112a23ba0b7c1770a0205ba86bc5dd0c4a197286ac1430339434e2e4861ea1a3190c32585aea19f023c20450cd8a560c0439450cb833e0662864c33b217d431e34586872105431628984ff011e0474861c32102e543062b285190abe15ea85fc139031942f62b0849d086142ee2b284a70a4a15fa85cc5610aca12742bbc5250aed42de04f855c9b4f42dc01a802f1b4d42de725802b1b8d42d62de85c51f65) (ReplayFast.packedGroup 6 0x1d5e2b48756a19b1c0c86650c98ad643222c4c4b50b1147ee0d691faa35706848d54e13899a384a8e7c571239d474e2b691d2875300ec1d450ef8ade43ba1dac39507690eee1ca83ba8207134c081458b8ada162a2c3c56d0b0d16162b6858489cf133427344e3899a138a211c39908450ede1ca83b687730e541dc44778ade11da1e9c39707a511e62b7847888eb15bc23a447b8ade11ea23ec56f08f91da62b887688ec315c43b047658ae21d926e4c0051b91065e2b98196833315cc0cc419b8ae6066a3b1c5710ec51d9e2b88766a48b14d4922516b834245aa92cc7130db1438629a90e0a1ab15cc86a525782920d840cec5730339139629884cd024e139292ac18b0aa6117a2bbc5250aca056c8d7857697bf14948608bdf112d494e3bd922ea4a304cc1735223899a1bdc911524da49a493c3a451fd899a049c8fe524f8c7e47a2926c6450df21d32925c56f078e1452924c06f07361012923c4d71a3149162b684b90b0d218644a8860a2b30f0487883ef22b2216a8d9c325028246ca8a6c5712299490e43a83ec90ab230c278885507e115ee2b2857aa44b056c5f0872a90cb15ac097818c8e6f1bcc39b42a185422192429c8d910a505568d78154a33b191431f85ae8b1319c42c451918eda4642474c3652449239e474856911ce1d4a8c8c5712321453e38886f3233913ae8a784ed09d605da920c7030e5548ee299923aa1cb02a421a45898ae6036487244db8996136a270c5730a72069c2c443b189c246941d8864ca3f315ac8fc48bf8d3e235c46c88bea45314c4914523f837a0b3291ec76b0e1a1cda3cfc00f11121e7a70bc3591c2d459e2b59166a4771bec8cf5239825e056291bc41b0ab948d61ae9224a17f15ac1a090be97cb15c45f2523386aa463243dd1090fad20ee44a887a8f8b20ec3e2523191d22192917c6f30e8d05762f3868082ab057427681548fb71f6c2b38461107621b2916c78123c148962b89224a45747bc4185229899a13928d2c4cd234937c62668df0a44f0cf41b852258eda19bc3b248c19186230270bc2a71c2d488e1d884e0a4431be43a5521f8ae21dac3868762a253133437d912889cb1bc4272521da3de222a40bc81711d2486e4188372a33f13348cf52198ef645fa90bc4b522014856324874a912715ac4494e17861e385a86ec35921ba483a0bbc56902ed48162959204a42747d439451658ad24592908c6db0e8d387e0918028825304a470f520f8ae605240ce520d882e1572905c40f0ab9482605c8184a40f0c2c1c5520582b2480e5f08728a4030a9c178c32d04ae0bbe177851305e146f68de872682ef05dc0c651ff8ae21dc43b151fd8df613928b6c57322d92f961ac8be4a3f714e48ddc141061e46ea8fcc18d1c3b38741b951f7854e0c3c16751f58c0623528f9c4cd225147c6265839d09b147be4748816a3db19d48f442c7858e06028f5c3c110ff23a443f84f6a3d31c4c38b85aea3cf173432651e58aaa45c28f1c4cd023e14cc27251e18ada12f429a8584a3bf1a343954839907620e28eec7d122f205628edc8ed10d7230c43551d980ee056a8ebc6fb0e8d475618e816ea3a71e142c451d18ae60d7c0cc51cf8ede16228e6c527239717e439551c98ada068c8b651c7868a0e1a8e2c4d10ab9470e1aa832f06620acc8b751c180ee0b828dfd0b7005146f627883f0a37704740b851b989e6055a8dac573236946de29084a30af146d61a48198a2cf459c0978897031a1f9641d87e4a3670a9c388835505e5206646c8818a36305648d7c88f0fab23643ea51ad8e1e1c2c2d74e1f823200a2449ce1f03191f76418883711d222543ee8893031a151c2bd5163867a458c8bd50cb8ae604f41ad90caa35715c41a98198a31346243ee46d989a21b628d4c57106be1da28d3c4cd09c946961d584e0a347133427051a1912a224a8cfc11f09c946761888736a337189c35081c6a1b343640ac51998ae20d943b151978c9e1a728cac2fb0e75464e33a867b0b5d46463378760a31f0a9c196518d854e0cba8c5c53f02e1453e2b4914ea31323a4445516b8ae60d3c8b5514f8af6222c47487dd11ce453a8c3c1ad0301454e28f84cb22a546164498895106d44fe2b681ad227d1e2e2b685370f15460e1a3838aa30323a4473517f8c921d228bec71102920a9c18882f2a2f715a4383833d0ea545e60828180a2ef222c8605175823a06028b9c11f030145c62b4870706821d4a8b7c2250b5d45b61ab916b829206628b4c1e505f11e2e0d7878aa2cf14942bd51658ea6458e47388e910620dc28b0c11b022600a28afc56d227d45762b68588a2b70f1c205478b8f16162243ac87522b32394428487791b221da8abc4cb0a3213748aad0f32181454e26e915182b221d447287d2a29f063427a8752a29b0d743b147778e1a15c43bb834b0ec544fe29b913ea29704f40b85149828205c28a2c0c301e91bbe37386ef0b5d1f8e44a87e2a27f1df42c451358e52442e449889511b9387e1b88e1d8fba23a44184e1782821c64179442188421572709c52f09c537c61d584e29ba30c0c295815a9b6b01ec3f9c7f311c21ea25f2c7190ec52f8646e87d9912a1f620e3c5c70c9906d60da81c68f2b0b742f1879483a306d440e882111c222d43f987ed03a2073c2c68001038d233627f910a905322d441448458a76)) (q (ReplayFast.packedGroup 6 0x4ea6473888aa74f46249be53a58c9211329d1c7d5111e43029d0c53b0c2e100a9cfc7470e92190c2e691e8a73b004c048539b814200a28b7c60d0c2a45ba9ccc41701b211f29cbc29526994e5635d8584a72712dc33886caa7231d1c1a3832f05764e029c7d0c1271b4794445538b896211e29aec347065d47fe0228898a28f4d743b887490b9a15c41a58765066247fc31381c10a0a451c8f453898cde1d9a9c3c66f0ec94e1688590c0a7070c7c9c0c29926ff0d1c1c4537d8abe15e29bdd18921814de63bf922ea6ef17c434e53758a2606729b9c0770bf22f829b8c1d70f420bbc1588028a6df0b3c16982a903924d5c014536d86160bc29b5c81b10321f8c85fc8eb217d4da63808728a6cf021c9b2c08d00514d8e30686150b5d4d861a2918ca6bf0764109535d8ee21d1a9adc2bb065d4d6688590cc85e30d1415382f107114d5e05b8184a60f030c9838460a6ab03c49a9c0a903094d461128330a69f030c0c5534d911e1f5444591ef026605640ad810500de0b3c10d829d269707341725349852a0e221a6c34d07114d1e07480e3260e10d29a2c8470fe119e630c87348ce719e433985aea687173c1dc529981864a62944c4d9251210e28fac4d923ea1c9a427c84f11b94c46988818aa6830f3c06b9102a67f46842bd416f864205ba99ec0c31d5d4cee42d8728a6734bcc0c253378a1e102a99ac3c708e94cce2a88434a663020c09f9312a49f1914927532f8e161b62996c04b076d4cae2898170a65302e4014532780964c962e983baa647157c28c8495073a4a1a990c3bb0b9e114298fc19d263b0334069802891870f0446150df8962437a98dc1d900d94c663b593178e1a1d8298ac4fd0a2205ca309c6130b5d465e05e80e3232e11f2989c53f065205ca896c649097602dc896531189e6117a987c483244d4c3636d874aa61709bc1118213039200a2984c65908c6118427993078aa6062a982c3c709894c0e2f8869ea60319ec33a86eea5ff189c32652fd80c6085297dc50f08f94be63b68be4a5ef21ac47687568fb704bc06187db02b14bd68d88578a5e7012c1dc52f18ce211d2977c7d525554bb606a8196a5d7026c05d52e9881e10ba973c4bd25cb14d42c352e38782030c955885307e146e61f983f109ae46e2970c12703094a9e29486db09ce0e6c1f992a707dd077e0ef871b0bdd4b7e0228090a5bb072405d52db817a067296cc05f0121230e06188c2a5af21ac3f052d58e921d1c2ae85cd0c521932969c44901754b4631a92cf815210e2966c4f50e514b2e022803f08a94b2638a82ab0db14b1e2a88750a58b15543a952c384460cc2960d0b7017547968919181217f479485f52bf8a5a47f295ec76f17c94aee2968584a57310743328474a56f1c043a84be1a5362f8492052b580820242959c3bf10fd4ac601f844ea55f19fc23c487587e621d426c4145828a49fa956c0b725394aae3ef886911854aa694d8be121994a561a0929522e14a9e279872502b54a9601f80bb00360242951c7010ea54a8687d84710845490618092408e8b1b6c3a2529f8a5e47f294ec41b089d4a6e099830102b54a661e0845ea37b17e48de529788321572464c14b11914a5647787e303214a4e29b87870b094a4629b877d0b094a3e44c85cf0ba61d2a946d123111615ea945d0f309b14a2642f8878a50f136c301888d0af1490e2b1839d2486136a942c14300514a0e292857ea50314040cb51158a76187488a8408a4ff0aa4081527d8ba60ee293dd1f509b149e620b8474a4ef154c22f52758af243cc26e52738286040a938c4e707ca0b4a937c79f110949b61ef887ea4d7172c1dc47a183ba1e82934d2650e4d498e0ad87d524c5499e885857ea4cb13c41f65263911e15fa92ac88b0afd489e208845ca36f0f7c3955157854e0bba88ac50f0e7143f602783b8a1f310ec2ae48e58cb21172471c5cb076923860e581c911312366016810700f6001c3d548d7878e100a468c041008a138a464c1450051230e2b39254876313341d848b98c4e44523eec5650fb922d62af9156915f0bfc91348ad8ade43e2455c04921f922562b291b68cc706ec331418f8ad6063a0e7c1b7039d15fe2b2857e854706ec15142a583760a920e9c1b703a508860dc8220874b0e441d243a787220e9a22fc56708bd137626584dc89b3132c26c457d8aca15f23a9c5690ea5064e2b58192831715ac0c541918ad606423aac5690ea91d462b487508eb315a43ac44658ace1192231c56708c511762b3845c88c3159c230484f912a213a42bc89510ad1eb646887ac9107238c441400791c6001a44fc8e3119120fe471883e904b238c41247c991c61f223f4c8e30fd1227647188ac90bf230c42f47c391861f0a440c8d91101216e46c88d6905f239442d480391ca200a3cdc82f0f35226e41788b8911320bc4554847905e211a426c889109921c644488708f7b22243de47af91121eba416c8b51059208645a88208f9722d43e543c591c20f1214fc8e1053d221e47088ae8f7323843dc4597913a165a442c89f0b2d220e44d859689ef221427b4881910613da427c88709ed212644084f6878b21241e2484d909a0f12425c84b07891e6e42783c4801f1e6c00752618bc207560db81d4a4bf04e40c6c56b0319497629285798aca15e28d2c52f2349496e0cf813d0331) (q (ReplayFast.packedGroup 6 0x535c1b3856d0a1a15cc27d94b3036605cca18c03f286153b66a88cff047e3262698cd0b1a8a0dbc69854dd8a1615c42b684fb0d465372a75c17d05a533ce6b08cf3045e32b2a6cc50b0ae215b427d86b929b952f60128019072a113405d4d97a97a31b26bdc1f505ed0dae1b594d88b6316c42e285c30b7e35ec6cb804b2281534ea6981b4984b3094614836f184153a61388332a9cf15b42b994e5864206caa71c6d105492fc6a718bfb180608ec5f854e3a9c6323c1208c98a9c708f41238cfea9c352cc0b954df8e721e3aa6ec78f0e861ce2a6bd4d70305536e12c8332a7ef4fdc0da54d99a0634a41b78d3ca9af0d9ca5b54d58f921eaaa67d4cf1ae5534e3d787ee8b43168432654d1858a1d1aa67cd3b06d23582a66c5590cce18caa65d4970d52529a0f3c5a503ce00a2a5ad4b51ac153260618c148b2316441515225825e48921bdc37906f63212a63c2b7065d53166b9838518d9435e22d90d6a987054c6244737863e1cdaa60c4fb057a0afc8d354bf914e52721b5c36b19fe0da467d54bd86d23192a5dc1db042952e636886e0a96f52cc0c254b59a760dbc68f54b38ada15cc08e81b2a96331a4630836f18c952be6aa8d1706de34daa56c057292952ae16e9138a953015c0ea54a78ae215b43c794a58de61d2aa45c56f0ae6522a1b5c36b06da349aa51c56f0ada112426054a18d1a527e2ee85fca93b016ca4a549b80c600a2a4cc05b039d525e2f3856f0ae2189c3508680a92b178c0e954938136036aa48c05b291f17840e9548d85920612a45c09b28f5521e2be857f0a86521aa44c1730365521e274845ea6fb14649be5485854e0ccaa41c7ad101552060e9947f8bfa51f644487fca8f7017c06d54798a724572174c13906824dac1745127806e0e9489380b4a8ef1e0ca2d547580f651ce42387b0a8e306ac0c347378efe1cdaa37c3c10912117aa36c0d924ad519ea338b6b09122e4aa34c49b28d151ae242848b16d151a624784a116c9519e241849516e9519629886f1234519a633483cd08e90ff61fe85cb008a0eea944c51b2511518e290857ea31313a4279857923120632a30ce6d1eee092c80e545f8da200caa2ec0450b960ff41dc545b8c5651662e8864ca8af047c27154558d4e19321c5c31b0715506e291857f28362242a29c5cf0ba61d32a28d45120463e141238e7aa8a351447cd823d1d25514611d82411ca9513ea278f931d1608f480d544fa89e39d411d8e4ea89f091c1208f7ea89b192c3a4543ba8763dcc73482471fed50eea1d8235045e3952a1dd43b1f35512ea258f9104623a22a25c235045e3932a24cfed1cc2091c7b55433a89250cc72f82331c8d50ce11c9432a8933a347ca82311fe1511ea238235048e3dbaa23ce65045e3942a22c23920f5510e3b89348a883148c24d93b8a6930c6c9a4543f83961be41665027889213127cfc01d003e47a27bccf79204e3e7c1218f8ca04f08ec11f90669ef33de48138249202949d628c9274a87b1f1444b53a78a324e9aa1dce93287308c47fb41b18362474aa1bce37045e38d2a1acf911d1208f480c543384963da2885d10b0e5550c60418028a85f14b48ae542da85a12742538a92a85b278424d89d8a857100c1088404a85306840c154278a4615eaa12c4610a8615e2a11c5610af1508606a80cf0051507e1368216a83b149425180770afe46bc94d53ad8726177c42688a90bf9499e09c87030a460d049d791cba71a15ea8d2c5230942499c8e54df18a5e46946f886db020a4eb2a0dc8c10d3550669e4888ca82f076401454158c0e19ac36554138fc221ac3ef856b282521ee29585f900ee056c43d83f2a827030c1e088810a96117aa08c52b02b14dce2959372a81f154422e540d90b621729d6c7032759502e30d840aa813076c2f75407883e00a2a02c47b0a220672a01c52f1be150063148422a7ff14bc20553fd808e012c27151ed8ec647b43b244138a961044209887f110a016442653fb8a4a15ea9fcc1b50bfa4fde44487f0a7eb14042888408a6f74dec92f5385a70a43329f9c78322fd4fc613a819ca7df1c1c17153ed8342060297ac55f0a324bd29f5d34507494fa60a18198a7cf17f403d93e58f5e22a29f1c46d09894bd624e92f4a7c3104423053df8cb21d5a942c1472509239624b8411078223929eec51d0a4e2a12427c84f0e5547ae2b391eaa4270e7490984d88b5316a432652898ac60e7494450d98272436492f53d7a7ae4f7c9ee8fd7048e396a9efc227047a08ec72f53dd845e08c473653d7a7ae3ddc72182351ec94f5e9eb8e4104823da29edc227047e08ec7f853d9845e08cc80e53d7845608a472353a3a74605629e8c52327a14f560278898a7a715142bd53d18a3a14ac54e43ff8ac613721fbc3ff07ee14522f4c5eb0bd214529e5d3cb08ed4f3e2af84dca79b146428f851b150d2efe5508525177d4f2e13e8474a79320bc21a53c7845e08ec7f153c58c9202ea9e1c70727534ea42bc53c18e021c0c50550b9a36242e29dfc13302b14ef61ce84daa7771c043818b20a7731ca4885d10b0af14ede380870314dd4ed6380870316494ece295885b0faa1cac27a8158a76312dc2c553af8a8e15140bb53ad8266481287ac3c7096a102a709c4a70af90ece0478315028243d2092c3b3024a384a9d5c47b09fa16128ffd1ff0805) (ReplayFast.packedGroup 6 0x15c42b68b5d169e120c5a24b43a4ce2d342418b42931353fc65043bd8ae215b42b98c48806715b42b9803329ca00cc0e481cb037a0dac17c850b09f60ef40c28c3706660afca6094852a0e2fb46158cff19ae08b46a8914118662622615c1bd0a1613ec6318ccd19de30fc1218ce7228230ac66e4c63837a142c27d8229046e310c68d8d132282341c615c4d71313262461580290e72026c0f894970501316633586670b5d30de01983bd030a02742b6850d0ae613eca838c37065e463415f9489039206f41b5850b0ae215b42b984fb04121ce40d98083005231264cf898d127a254c9338996986f00cc1de8185039206f419582cf2a0e0dac2b8856d0ae602745f68029133e263449e835512a6499c379899697db15b4286857309f606cc2abc08302e50ef6a59803383960be42ab8c6118d22fb4114824318ba31ec1de8c3718ca060415e82c918c60cbc640826b04e609c43688c5918fe30540199131293930de638836b09f60c3419182c3058a30dc2718c8109ae30aa619cc491ab2135c6a04c2b8ae215b42b98b5716a22b04578926716a92fb66308c6904822fb2563cca106f733841178d4485f30be412c8295052e2b1c1bd8cf3294e0b4ca5994f4983b3554675822f19510dee5638297052a0be413385710ada080c619878f1b3215b42b88295052e2b1c1018c330f1e307417c825906f60dac2b78c2b1b261c946ce8c35857e0cca619c50b09f61ceca538738983b2b1c14a829705f2096428585710ada13ec6698d27045e324469d8203294e537a563c29505f20964a7381ff29e90be617c8ac71a5207cc0ff820d041632f464e8d692a0a2f72563c29705f60dac563837b05f215bc28585710ada13ec60e8d6d1ae6529c3c78739186619645a4861d1422131c2538d6698670bec27d8ac705f20dac6b994a70a1615b42b8878f0e7215bc5a5856d16b2187450b84c70922359a615cb5f0cb22d3260ec2fb1a7a097466c82371ad6525ca6e8d72958f0be4a62437b85f22b1c1bd8c1d070a35ca60ec2f918da0dee1bd8ac785f20dac49d8ac704b232cc6154ac7927630741b585710ade2d3c2b98ac7143652dca644c1d92760dac6598c1d0ae215bc5a7856d16ba0a5c50d8cb3092230a461782371a6230c249dc26512750be619c82f91277096c19842f986d615c414a856f05f22d3c2b68b5d0ae62b1c6cb828909f624ec6198a1b092252c461794b3296e02a404e80f30f8622449be8b5727fa138c22380ba98670dac14a82f9196524ee1b58d97052a0be46598c1c85f30ce417c825706610be614a833906d615cc61982f915620cbc19882ad044630d449d85730ada06cca57493b823a15cc1b5893d1276143427d817302e250c4a5b4c3585720c842b6857329f90be614a83390a1615b4286857305ee0be418782b929f930ce14a833906d646341a083390ade15b45778af30662097412d8c3315ea27ec0618491185e1b0c61a4c33868215bc57786591866030c4fd54b1a992096c62e54af98ca0b7462c50278cb2030c6194d978672087c1984d318ade15b48134cf780de03da659c56f0ae215cc5638b4f0186286a484c2bd065d0daea85836b184a2424a58825929e930966cb8c689213542c1b58c8529620d9c101890929b21d2a484d50b06d652c46428367052e529a47ec74305a50daea6594ef072a007ca79950b299e52d41b594d701520d9c2b7856d0a1a15cc27d81b32966036c0b984e3184a01bc04794af1a62242435b874b297a0b2c0f7835511fa23dc49c828b19f633dc16c8cb291fb15c42b680c312362444486938f11f952f6a8594cf06d60cac15f94ed2a1a32441b78c8ea95f0d9ca8594d7299653bc00c80bb072a53cca6794b50ab211fca5e844d295e1ac4a6e54cba9e6542ca67836b296a535c1b3856f0ada14342b984fb013a0ccc0d994b3016e05cc04784c11a6252f4a57827929961a8ca788214a9df268ca8583672966541ca7749a38386070419949098ade15b448489a3136e0a2ca66c0f7287a518aa5ec64f29e6542ca67836b29ae11fca5e86c7299a0274135821b007e4f12a66d4f3299e193c23f94bd0d8e535c19981c3055e5334012809b0502076c8ce54cd86660ab414e81c32a16533ca4294ef0ade15cc00f80db0c9e15bc2b88573184a0a0422d81cd12c626f44a182e98e0e0ba2a5ec47f29e6542ca6794b529ae156435886110c0e1d2c376950f066653340e194bd0b5d543ea8594cf296a53cc358874b0dda181c308861906d6535c2b7850b0ae215b4286857303820cac0be82cb03e20bd411282710b5e309422d8963137626dc4de9267128553ce1b3950b299e52d4a5384fb0a1615b42b8878f0e7214342b981b329664c4c10482d2a99f542c1b3856d0a1a15cc27d81b3296605cc10082d3052e529ca67825929e55436a868cd704663542a86c22f0492339a62bcc6118d208ec62b550b86420c8ca6b83670ae215b42b981b3058e0604642804705721e3c199874b013a4f1288dc1b722355426284850d2635541e28682ad020554160db802f0b72446ca81c8a703695406a6d832ea9ff342c11d8d44995b347c656823b1ac153f60d98180a9f71f741b954f9844e3262a7bc1b3190953d66348c5d045e315aa79c3670ada14342b984fb296606cc0b9820105a633cca53c743294d53c615f874aa9df)))) (q (q (ReplayFast.packedGroup 6 0xc04447885b0faa543686692230f36504436d85f100de04143a3874b03020df41c18385066251dc10e550b825e1c04a858b2306024dac1a082e3053a4d72a85c70129f2499c445888d111e460430187d529fe0ce41978331253e2c74157822512ea25c42958425052a0c6c9b194f5030a041415e83ff2a0f513c3929238a9eb4e84024803f04394d56082815326a953be295815b0e5601bc2f8821a87631d2c29783b0a0c3418452e8ae515a24d8455a941d13e941869b094f3228e04bc295842529ea2e0c59193b517920c049b58341208a0b8c082829d0636060419784c929de0df483054f5a28e14ac212856129f253d4446888f05f60c0430188532a0a2c0c58e849526460e740a984d90e4a0fcaa79d14729e5541609386fb24e153fe60c8752a9f315849fd54f5825e14ac2b093fb111e1f540ad94f500ee2e2c9338b02a9eb29449338a06a9e72a94556926714d553be24a8499149153b627f8501186d539e1468372a9cb1d2ca2d82cca9c314d4259915aa9bf0cfc47384ed2221533e2b6876f29b922fe45f872aa4570dcc91582e2a2cb448c8c094cea1b30cec09783032512433446988df224620e486c4893867e224c2aa9164a2e304bc181881b23de1f643f188311ba243660c880e306e54116099815921b21f442aa918122e13cfe8228f3f0b0640daa6ec35d25aa14143b154d7a9823d4245ec8bb117a460441787532667151499951078e360f3488348e78e020cfc1b991f91062155447353c986e647e441985470aa64f22a67c33f29974a8c2aa8864a98b408c2c19018a983423c2c1907aa97b03cc3e094b7a24646040c78555254552d61aa9156a96714ac181872aa96317e41469110a44b14ac9124f038b0641747408743157a05f482f905709ae3c0aa57c49f016618ec430c4390d3e218446254a7892e127c50654a39f0248f47ef548b8e061c0457c416f823a05ba761ced91d7608bc76154899fd21c9480354858c761a6aa3cc8e1043951ae648853324fa467aa33c2ad0276040aa2bd0171ef60924816532b89fe4caaa25c13f00d94c6e1e5931aa893070c0df82f4a883405c81084d71df550c61e5806c8b2f102c20285cb11310f5e24f849b090a28e2040c6df0dba0a941eb859680ff01fc0008080a4f71c0449cc6590eae476c9f0472d8ac614742fc839d24f61cb249bc937127200a20b7c08f02dd501e08e832102e14f768ae84ff23314f660c08183008e4e929d3c5350966161a9d2c3312743088c05d52a9824e469a950c659090a1a6a94dc569230221fc2a692a2a52b158c9de40ff828e03fc01452898a564aa25f0c52b17c14a1e09c9294a487146c92141e7837e079a93ad46928cd4966247946aa483157c93a523d844e4f625dfd3d1177d488e29592408f3714ac94d439387261e6a1e2c3930789212e1c9884a909b0e4c4264d698ae235a226fc5d309bd477e29593dc86b30d648c651b586ae46328d1c5190abe4a1a0d2c13d0349459e29684e2a29706b4a3c41b18a7206c28a0c52f244542a615792589ebb1f443ea87a7230220d446f875723be0dca79bc659281e1d526cec47b08f20f3ca034d97833e06020d2c1a523691cf6266873c9b2712241e0845c9ae7157405192a09adb1444280861b0d5a102a1fac19f22950f4e03283f507a535ae2b9855c9ad3133c1cb853f0e1a14526b3cf55046a3cda6accf2f1e9a08dc7ae4d559ffe40cc114907a9a830d1c1c34d3d8152061a69dc52d234533ce059928899df049c0c04ceb8ade322a673d0a720621a248544cdd8ac2510266cc395072e14f42044cd3a896512265ec4f5031932ce14d838e99530714a198249288d32962588c9d872a0e649d24c918a66515a647c57119170e64267855c99031584241841128324df263dc395072e4e82638c53f099e0e5c38881410a2931b69d3818c98c71bcc29f8325247931261819410987f1dcc98b48d7896a235a61bc1d706aa0bda26fc4df0775307637887468c27182c3094c198a8a15548b34b43a9d60e1a17cc2f900662fc41de834716860e241c3874329d52fb65f68c1919ae08ec6454c19845253e25f6ccff191e08bc6664b4396860be46564b4380660be41c18c56958f0ae41974abf8022006c05d43bda9da0ef411d82491a250ef66478243194900ce17c803317e248cc1de4abd8096173c8a043bd85f200cc62b8c3705f20dac0198ac71832023c1de8c3f053a15bc2b694b326ae13044c48bed157a2afc88e8c1d168630ae50a8b3f184312645994c1d8c3208540e682e89833143427d94e102e92b1e2b6857318d90ef617c836b006630fc615832b055a070c61b856d0a1a15cc27d8ac7043a084c0ec8279183a0ef4014804702e653f21dec56f0ae2261c1de899e958f070c019836b05f215bc2b68573007e522c6248029130e263449e89052992124406181b3158e308460c808f29464f6a624c03305f215b42b98c7098570be41b58033187e0abc15681c3186e15b42b98c2b0662312404e822518c600fc0148c71810631b60d98c5698c7087410985ed03b216bc01485c9008e0b4a1dec659132a18641de4c498ae215cc4cf893d0682254a61fcc3700660b2c01982f92966315a61bc03305f2539c62b4c2b993a34f411d8d02957f15bc2b68aef15e6120c5764abd8ade15b42b98abf1586120c55e4bed8ade) (q (ReplayFast.packedGroup 6 0x1f4442c824104862c6c3948c490ac6135c21b85530aa205daabac33f06762c92ab9d11b00ae36d2ab8c2a52262446aab7c2e92ade0c049198af2aadf0ba40c4842524662bccab78b5d2ac30d74ab0556f8e0604bc29583412ac642fc9b590452ad203f442d87d505ce2d44395872902b6446c36e87f5225e0a92468c76d11a155b637c86ed232555ae1aa8284aad31c04097852b2996234c3e8872902b21b6c0829567a6721d2aa65d1232302532aab2c7010c9e1d5c475885b0e521b6c3a386a30e9555860d993d8a95f21ac43c45a7a24606322cfc59f0b4e187aa4dc5e90c3d0ba6a7982e8a8f311f43568476a6b7154421842e99e8e0ba2869c28f295d418e8c0875687f30fec1fc9478a04b0edc1da83e5008a172c10e4f47852a0c6c1c74e79a8a60ed21c7c1af0f0a0e3a174c31b05d10dde73c838306ee4d6c3a34e7983020ae49ae4d418b9a44ca689c63b0d3d340e16083329a03011c9d042e9852a0d9ca968683084a344c4ef849f228e2aa41a3832f053a0a3c059936114d20d041748d03204a340473781cd0992542c9604d1386ce54b434184250e3a4d846a0830112d625b4502834707120cc4197953f0446089415782ad1a261d2c326945b0b8e526c1694d138c761a0c21286db0e860afc73c8d131a224b0401f90d29a83451c9b093b51a8204bc83183672a5a1a0c9e88425068e0e24198832f053a5584ab18a052a7e02cc7a38e6b0e86516ca755563a6d60d0417155618c761094526849f051e02cc45f8e6b0be253d2962c72911a6448c8c092c510c9557e0e482d2aabb0e0c938533989ce47cca9d93388b5b167c2d6864caab74bf4043821ca4e3049c9385381a11a410411d8fb4a2cf14b48d3927d22cd418e09390629cf318ec14780b31cee1d0c73c45a98b3a16a2869c21d26c6434a158c1c3056207a2219c4330a8610e2831c31b27013d1e31d828f20c63d1c1c29012a70310949c050d3843a084c2f690d2a4d70fe493555598636555aa4dc215043a0104a4d5557852a0e1aa94c82b0fde06d2900c3452402471a179c4ff0a020bcaa24c50109fe0bd4a249528aaab0f2c0438408aaa704bc902555183b2085aaa6c12f2a99553e061845eaa9b1c04902554b95460e7454652f58e064bd2aa4c1d90435551e01f93a0aa8b174c025889885db0bb41758514aa8708ec7db5541858a5442a9fc28f140954f627d855caa7717342e784e6aa7314742938b7aaa6f0f2c20554238906508aa7cc13929f20c048d79410aa6b0d048225511a3e6544285fc7df217d54ce180870310b6206486682e30db60a7416755319fee3f8c11d8f72aa5f0f3c23e552d88264c8e18d9322aa530774014551d81ae00a2468c66f11a154162b0857aa913132c1ff84d910fe03f41d1805d0bca042c3e4884aa5fb4bf410e53818df649c297ed2fd01214c8e3c19380a5bb125424e89fca49b522480151b9893a120c51b50b9854e0cb416581851267027496e438d85320e32468d24d0ec115de3c187468827234486588d112662d6453d8413166a15dc57a941d142d15de50b8b35061a109403b85772a0a2d4a2bbc5230ac212542bc888f0faa214c945839d23720fbc39284f30aed104e468893316b2148c53d932315ea0c0420981052172285a209c13306021c0c1ea85230ac215944c789930af6285c445888d111e127485c882f10b615dc91190cd0b6a1b6c8f98b5309961b7426b887f0bbe104c0c280a921794c8e8da88d0a5eb1c045944933926627144e3919f834245ae9f68123264524ce49993ed233e45aa85cc1332171467e0828523024e2a7c18081332172290a8b5d16b024e2c72499d3ed02465474a1489330342244c48a919e926704140d092f512620d2449980fea5eb0c0409992f4aa3b45ac0d0897112ea4c8ea14919f869203fe0cc819b013603fa830c97112ea00a2468d06116b22b14a8e919f2a5a234436d952920c22d64a8e8ac5233e54b446886db166a4c8c08291f691a3148c2b08b350282109494588d116a554b68308b59158a54748cf952b823a549a982c409260a101aa93c53d02820c3ca92c08f02e5467e57a919f166a549436d95272a53478c5a9552795ea467c59a95250db6148c3819323020a549aa92c5230ac24a2c91d8b52a33f1c0c291853d2a4a1b6c8cf8b53023a549e26581390ac215942bd91cb111622345b0912310fe20bc1df874b0c6a06140548a17190212745a584350aa6103c33f818b017a11f2a92c1392476148c2b0856516a615ec265853d0e06222c446888f10fe180c42d83bf09b21c9c1cd952091a314cc08f946b11a2548e18a8172aa4317c4867551da0c22d645628a7b2a3a2bd4a7c888b230254841ac8b60aa431c04a7f951f86724632a8ed06114f62b145ac94f9111e1f5429183012a3748e4a8cc10529f9545e94f9515957a101a8eac1ab023a47529eac5cf27a935ee6bd8386a51712541ce928b0af1544e33f8768a72f11e423e83c70991445e2b89117066149c68d3852f24e14cae2f8939686970d2c19881ab023a0c74995838704ba1da2a88c3e509cd4186a799060aa1f06f4165550d892a2892a79c1ab22e941868308a5d15ca1584212852b0af6223c42d87d529e5542e04681c9042553cea799361156953ce09983012a1941869b094f326c241840978425228e542c5e48b2929f2) (ReplayFast.packedGroup 6 0x1c0496291650db6234c3e888590e961d1ca598dd1189218d43c08105148628940c28563073a0fac9674885884a459c181923314a228a45238a0b0f020e74ac187471cf2416483b887b858a08ec7d34863960e21ec59040c5903242fa040c42501020314428cc6b299d1f0e87281848caf04149a943939e92417c2c19064824b03cc3e28862818b02040978125018a0c0495f83930fa6214432b923315dd195e17d83010fa6127c4d1856d19161c043418535084a0f1c259865715e21f0c3a5958d0fb64f2c20e864c8fb744cc19846578e0214ac153918d06660ce4a7294cb0db61be446987270be247fa1c9c30124662be2062c12501020f54097852b0ad6260c32b8701018a21441e18b47099648cc5778341217e4dac42d888105ce1cac2ef805d03a60e4c3fe43c3893e14d4097852b084a0f1c259958b1e22217436d874b0c6a56348ff85f1244a411445f40c58e020f54097852b0ad6240c47f8a1309961f6c3ea958b110205640ad8a110786236424280c527c11f6e85f87d3a46627ea32bc983024a0204097852b0ad626644ce8b571436132c2b1849f220e1b6c36f86dd0e961d1c31a9151169e1044919948b0ca604140c081850b063c0a329c0c30822127c097852b0ad650443ed87d10fa6194c32b912310fe20bc442818b078610d40bc817b01621e7a781c5350b0e18d42b184cb01522af4781843510b24acca15515196ae441c36d874b0c6a286c24f85630a6a04bc2958425078e12ccac691ff0be248cca45958b244a22fc3ef885d268d441e5ab8a1b093e158c097852b22a604140c280a9220e2d3c208863b246610d4a45933b10b9441e29a83c709664924919948aa08b01bc0748405073610ca788c12f0a56554c394810511ba06143ec815b00de165c025840490a3127c4284983a53e0202428c0c327c10496040852b084a049417d8301253e48b45b08b5315ea463415383390666532ca7288730db60ffc082957d030904960408535025e14ac2b5812510a2132c9168b610e02260c57a8341217e411442d87d511020414866872b02b60efc0c086db0be201bc20585830e8d260e380812f0a56463415383392996234c3e8872902b21b6c082887d861a0b3a428d22d16a504960408425024a13342b68c8b245a45044d1855d16c255a419c834106622bd411282232386108c464910681032144040868310eb1094a6748518102268c1ac856d19161dbcac388d10e8e2cd457a86db087301dc9444081884a459c21c80810602454442880a9030a041443e80b31419214618094a72b22158c180852b0bf20e7443e815307e621d442886db105e1d2c4bfc63508650206a53812f0a5602040828f110c6e2ce4a0887d10faa553231bc5630bf24ef4921860309e223548e64081a94e04bc295818501523c44a06898312fe2ce4380923315d60d0485f956326d64114a65885b01fa0b9c42c90cd0e56178426b80810c6e10caac7c7c101e550361ce872d10f61b6c50d874b0e0218d48e6940d08653c46ac78a12887310948b3852b08720c0478881052b2621f459a8b3915d61e048c6874706721b6ca65887307fd21f62b1812f0a564ef4439887d0f4e055c03b8a1b13f6547ca655593825e14ac5098b3116ae2bc403b918d02ae0ce4a6587d09e230bec2129167030a4cb48a8957d0f0256540a995931e2156562129167265a3854ac9c39d2b2348cc575557d95ea480e15382cb12660cca70ac781254a38528a8d23315e110e62129167025e14ac8a88105030a02a49018439166a2ce43c087010e8e1b6c39488d310b65536a6590bf0672463457544398ac614ac1ce954d0db61d2c3a386350f02285c24c8077087255f40ad554d8a56136443e86030f4e23540ad872900ee1c0450d52038a56284c9018b52a2a310948b3812f2a9a158c8a88b352b22454a8a8c563025e14ac8a893bcaa9b2d4caa695918f024842aa6d54d16ad459e09391668f430c343d0558f9662563c5ab520396622d5c3c080770e021d1c0ad86db2405563e2fc80770e0248928b3c1850a5a4ff48b354e18516239a932ca47145217e424b91cd073a49929f0c65927c221b443587e511da438e0c58555256d1f0e95f852b084a1b6c37c86ed23fe17c49b18727083a235446d90e30c061f0c05e935507fd47fe25983c70a6a47fca70558d8b9e171c20152498a561ca446a88dd0c061f6426c924902b5562e295885b0faa1cac0ad85f100de538243dc49f10f556261ce9570ab0f240448288d1142d21ee1ce887aab0b10343d55583860604bc381833b2b032064abfc83506e50d8e38c83630ed14e2638c836327114b16181852b0e020cfc962557d8f4e218aabdc82f2af3127c05995778c7610d2873c0bd0c9e439aab8c5f921a5215691288550fad23363bc866d096e4ec44668584aadf0a3c07b4c6b8ef24782554c61b0d8d29a61138f9a886f10dc1748a7906d60624212923314d20bfc19d81390366277c0c081830516048c96088e718d60d74554400f801e1f2c08555618e060bfc394461f8b8e187a21bd56f24660ba40c48437084a558221bc4372aea4ed4181812f11ce0dcc5928819106910deaba93b5025e10dc40c90bf11270a2c52648198606216c3ea8819244643346248dd105c60b9c36880fd2ae110deaba93b5060604bc2958425164a532c449956911a6))) (q (ReplayFast.packedGroup 6 0x195e08e818528ce48ec520851d09960dac19086571a560224960485190b642fc9198a048caf1c04488856b064234ac6fa90b70cae281409c90bf1102216c8db465786420504153817305960124a24443785d22852056c1412a45003e174843701022364056800f10ea48b4496892b11a1003e056800f10e904de36d897a801f020400780ad0a4e1dbc09b870305fe0cec3a386db0c6f0a2c4bd42a18df21bb42d74137a57a247c49088d0815b4afc0078081084a04dc15080ad05fe18dc380833f0cae3c0c24f893918d648cc5328a671e9212cc28e88d3117617c4393869f0faf1b6c396c6350e95195e1488f02815b02b419f872d05220dcc4188833230220bc95185450aa255e2056c42515462ab40568a8d0a3a0a4425985f1246629bc9db833b221d0a86040800f257e04dc916878123be2a343a38701067e1b6c1458e1512f504de95f800f0102149c24c813705420bfc31b8701067e3a642b1839d1e060a442fc865711da1b6c3a586350d3e231445e885701ba0fca31bd23314dd0a8631b82a10e5b48cc535813929c118de24c8aa3155a18dc91993b685430a442fc94de826f126429392bf001e02043c0813705f60bfc15084b70e8e1d2436d86350e5a33cc19f8a97018602cc14594bc85431e041ea84250b0a39e4852839d29da299a09bc7810932149c09b87470e921b6c31a872d0e020a846798a968e5b0f54551856310c504de3c084990a4e0f5421284b70b0a13f473c90a52a960cfcab280b3051611ec05e94bc81630dbc14b902e815b2a8c54d8aad0ac6104406182910249003e0408425001e29fc056885114e102b604092bf001e29fc492892911a229dc1ce85632ae229ea007c081124e248c380872d14ea10440618487257e29dc2b1800f14e248b453d865908c255ec433400f8ac614742658487082215ac1e0839d0fae219c434882f0c06220421893bd026a04dc05880ad001d1cb6040842511ca29ec24f92bf14ee23d453884b30be221f436d874b0c6a1cb47a488bb133b0a3c34f487d810214743808929084a1c9c46988d510b63d2430190bf06720ffc530832f020a0acc43e818489670f1c259853523fe100c2e9958d0e9523d604092bf14ee158c472958914f523b628e91f48e5b0ce41a0918d14c118de1ce85630a3a18dc39691cd020a1b6c46a81850e9620bc96848e5884a48b43c084b714e24aec24c8a77073a429499680b31d45236617484370102267446c887511ea23cc46848d9810223644ed89e5067e23944eb922d13c23cfc24286590e021d5c476886b244e13a446088eb10b61ca436d874b0c6a0a349504fa78f321eda472c33f0e02276c7d389e10cb24bdc4724fa793b6120429384110f024afc4ee8563073a1d1c36d84d90e9221e431a885f085d3c4614694849e0748cc53548d9884a3c0ca6780811e06278421289e50e020cfc95f89dd0a3a3c444eb8f4911a6236417d82ff13a60a9ca1f833323fe53942f88f5d8db61c9a46cc3c7096614d44ee851d0e521cac36d85f111b21d2a7a4c701230252dc87387569e2327947888f3f85fe48cc4e94f11867e149ca584f03810210949168781119a12dc4eb89e52576149c19f89dd0ac60e743a38e790db6426c26c8877217e0d544e94e99a466299a70ac2ff18d748cc531499d85d210dc04089d4824b127c05981252af124e624f80c31271195ea5b88730ac6147424c93bd0cae52f24ccc83105160dca150c5270fae0a84394498389b221e4301910911aa49a24bdd10d0e5125e688b8903866223fe318842291b347fc2e78402910b030414f486395462a6caa587d7295e1362426c0c301e51f5e24c84112531020604084250f4f268c2b68c8b11a2533a329c5f9244514b63bc83c386ba4e1a1c9c52d234d02060408303025e10943d38863109a4a7c442849f0522560c1c986db0e9618d49198b2112f225ec26585630dbe1b7446c810518921f5c460869f0e3e0f0c3298b1891b315b46458425030a02a49e48339065e0abc43e4393860604bc44282912b06127c94f842510c648cc590856322a604140c0818511b21d1c3a583931e7e160c105820d2a2d23662b68c8b0dda02a4212887d0c760ce49e44885884a218c9198a0b051a560a43ec331044a088c4d185350ada4e9401f804b10fa108c2ae850326c6102243ec535078e12cc2024863860604bc2958701067e4b148b295690db6234c3e891dd0e8e1d2ca598dd11892160c2f8806f020a101c55e8184909b1e9c91683d5010229449198b2921b20c0c097852b0ad61c0c19d88192b0645c43ef82e705c643240c8805b0da2153c0bc80c301c60a946e88be1102a1f442f0884d10fd1e761cb879c90c30a9c43e47a781020c0c0978425110a1e9c14888e722ce560c91988628f4f22140408303025e14ac21287a70e020cfc47392c522ca3d74ab486db11a62164624874b239a52cc082863514421a5c0c284d7015210ca3d3c885010210948b38303025e14ac31d828d10c2041462487d70f4e442446f926490c306140548a29148e17e424b8563073a2182442c081060604bc212888511b20cfc47392c522ca55a436d87d110b21d1c3a58dd118921e0431a807701de03a421984d716f923662128081110a459c059828b2b0648cc5908b29160e0e743c080771cf2385474c4885810204bc2129167110a) (q (ReplayFast.packedGroup 6 0x46844df4e158fd206d2540c00f150133ce30d878e984702a46404bc1825247ca5dac1dd28612dee0e181c106592c961ac8b0a96371bec3a54b13817a4aba54dc2fb0e552a5e2ba800e90db21b43f2818a94ff14ac1808703109d29d653a84a109122eb253acb7d091e2dc2537c11d28e1299642d872694c3017c01449c1805e06d24dfd3d325452666990844e9317111c9964983867604e48fc46e38dc6450c2fe4979854a44c40e9496d894603da4b5c30f229124e685b8422925b464c3b449298a460cfc380812f22ca306446ac88b11aa05da493c3ab1921248e281855c9243149c2fc83c10996213a47ac35d065d2366257858690371c0c09c82e3103646843f188d891db151c86448e5aac2234c46e91232342236686488d58a8e15ea43ec523277121d643a8493094a2a0a43ac9d70916276a439ca89153212344f0486389da4b32174c67f06c5003e1748437001d215e1ce89208caf0cfc47a46378ede452a21bc1ad22e90ba6007885705d2195c36d91e310c610dc17f8e17163510de21b800f0cae1b6c8f1887310c62dec24c88570c6e2c6c19d813901660a2c39693c890cf047419082ce90c7195c2b186db10e60ba442b8437001e219c17f872510c60e74472896d12d623448698b2290cf0ba421b885710ce0d7446c48678c6e0ba432b85630db621cc21b800f10c60e74ab8886690c721d4580465790e60ba421b8857001e053c21286570e060bfc19d886310fa149c4bd829110a2235243ed23b16f5218e19d82ff0e0614742b1921310c5195e007863711da18dc4398b01086e12644b5896d05d2158c1ce86570bf223445914873801e21cc17d885710fa0bfc047811d21ee04ec09f90c512d625b448782e8924314742b184d8921f0d743b4833104ba4c2a46ac9c1137e23445de486382721c0c2b5851d0ac61ca446988d5224647bc3018863032121ce007887d05d210dc42b835d10e6236619d88d923de266246cc1390e060b8c14e832e90e70d744b6896b011e0474a3390c506420cc43b490f704ba04fc9854867a46a2c8a31bc2e91c2e003a18ac9790ab90ba6433843710ae003c1748b8709320c54aba8b2505fe04e431b86db023a06143a580a90c6a0a2c9e44637964a0bfcaba93b50a4e18da18ac00f084a239418a82fb12410c5643382e9170e003c212831510a22f0218ac1410a4e158c1ce84d9062a180c46a88d90e510ba64338857086e003c17484250e3a1c0419f890f12460bfc58084990a4e04744288b1b0ac60e740c280a9265a21cc26c86db0e4a1d1c3a5878f0d621adc850487390e621e48c0885f26b61d4a491c90f10ae219c21b800f05d2109438e89230db604741b581850e8e1d2c3c786b70d720c8416981c9278a4b0404d89259a5e33e40738c229247215c19f8701001e109442895390e52234c46a885b2302180c85f875316362c042a291f0921f243c17d800f084a248608e891f86aa42e2487c00f11ca215c19f8437051623d638088e709da25ea472c6db10eb04748fb4867801e0ba4212871d10ea1b6c43348e38272239a43ac43710ae003c21288e309da147443a88f529c248ec5e048e390ae10dc00782e9084a1c74471878f0e8e1d2431a887d276a55d404788e505f60bfc5928b23093e0a4408e923b030a43dc0549545117a4c0c9fa48e5aaea4ed4394897b10b60a4459190bf179121d608e887491c7003c29e843710ae21f49da9575011e186c87a88e311ca1ca447ac2ff11db48ec58d48e591a6448c4728b25176a04e4061819091cb216c46990bf296e030c58948e3886e215c43e861b001e023caba93b505d2109438e84d50c6e0bec08e8867030a43dcaa293f490fb003c08e887c91b31bf461b487d801e109443ac18502820c3c15390f70666022c9d04857801e215c29e82e9131a262c212811d247600cc0c2887511a221f43769545011e0c8498290f7262a4d8c28384050aba1074262487da47614f44c6898b0e9642a455e808f06424c1487b93630a0e1f3243ad23b16a21474265811d030a1c745ae88670db6551443a952715e521d6380853d0ad604e485f888110b60efca90872690cf04740c28033247614f43a3874b0f1e1ac455e86b7080e100c04585032581218e17382e30186522242bc2e9131a262c21b800f084a1c745998499023a48ec0198b51073a218c0c2932d10ae1b6c3a3874b0f1e1adc35c906d1aea40a4960823b00923e8242bc00f023a0ba421b898b131a2ccc91d8b5110c606140548b5d073a158c01984990a4e136443c887710be42fc190843115e6050442b4863873a158c46895710825215e207855d0a0a30da428c533023e51ac9fe8184886f003c17484370ae22854487891110a2215c4318a0511a2292408e833b05fe1c0c520851d1222243c047832121ee141c09d813f030a42dc014804905a60a3409b4863801e54ac4284857a476003a1dac5cf0769214621b8a231222243c1748a15001e109491d8a41073a385c50282ff0642234452484c90bf2125c82d88e320ad195e2938982886f003c1748437023a48ec32b853d030a214417f885690a3290428e84cb149a1c042b5871d10a21ca439586db0be21d2c3a38abd24661e3c50286b7027242fc20183bf1101215ea938a048caf10dc007923b14820474526842514460e740c2932d0cae0bec17f92031409) (ReplayFast.packedGroup 6 0x212c588895f12c2136426e803b000d03c607880590aea06240d986490e961b6c9339167133e268c3818523247604748228b57030a430405b80b9111e00a442d87290e4e0bec2f8829701065522078c05913f606242ba81b312a2254c32485232476047457891670abe4304a45888d111e225c301885b0f8a41140c2874b015202dc05c86db00521ca439384d9027e0bec1cd90df15de124406180f100de0fa487b8aea954713344078c9094cf023c87b499d80de05ca4b4c2231c3d212e20b938a90531334334c56f241917de24880c32462448c2aa85512621016699180588bb315bc20b84b10cd2437c3238641238901662ec80590356451c556926726c229aa2ecc57506ce0164a96914726c247742fb9267140e15d41b3952d23ba4bd41a3897112ea04bc291856b04a60ddc1978331163a0ab415782250446132c860888b111e225c891923110fe216c3ea87c5077e0a5441485d91606128c03b88c302ae2c540829355082e061405e847708fa112433e874b0df216ba2ecc97112ea4d8c42581db0b5e434437c81cb075a1762425d50b0436021c83048298e5253bc36d81db20b517de97a852314a22ca4a0e8301171637c45e290c1111e216c86692230db649a22f9c4a300ee498a1ffc0c326110f16409874a80b301648eb86fb04a6557202cc1ab228e01649b0852325a2129c2bf888f10b62234301880311164edc1b3837707fe1ca439385f10bf217cc2fb8829084a0f149338aa324820d1c14a8105066253d40c243c58ac215ac53383050996490426c881d103e00ec3e4810b001605e407d91f7078a21fa414c4a706ce148c414926715460d1c198821f051e4aba414ca67060a157c92084d9103e1a6601d883f07490ffe0d5914700b24d841bb92d10db61d1c3a5837d070a0cc419782ad07fe516c16982f90246322c198945b1346088c3ed80290b8e556a1ffc6350a46129c2bf8891118233ea02cc3ff0df60ffc09380592acd0ffe02c9361025e451c291884b0d32129c85d888b111a223c301885b10a61f54866831b237a0ffc38094cb0e4e0ce42f88331065e20a40c293a529ea01241c282d30e921be43ed48298a46041416082bd02ae1d1c037838504390ffe4d18b0f12fa2c8458383ff020a06141a3829506620cbc157916f29e91a6629193c10d3220a493390c113fe0ddc445888f0936532c42d924106721c9c08283310be2061414a94f49097016429186db1096129c85d888f11221f5446083770e8e1d2c1be86350662516c169810524721c944ce484b8db601649b091470a4620a486083770e8e1d2c447837d070a1f54198945b05a61f6c082817d0b8e541a414ca0324ce291a02cc05904a71bec8fe84fb24c901669b0812f228e016425384a1091e094c36d869924ce280c4fe8a012182484c874888b0c9e02f4891918121c51a6652393851415094e129926713fa28043a3921321d20df486d42538a46291c91290c080b34d848a383670a4615fc445888d111e225c301885b10a61f1402c90cd0636094c8de86990e02532c3948727067217c42f985f713460cbc19882af105225a414a8225051e212c37c82bf297616ba425cd190e96346c87c903690531094097856b0996157c92084d910fe04249aa83a501860304425469996422c1c9208105030a02a414780f3017a030c8748b1884a7148c2bf888f10b6433444686031006222c21293c11416280c39394cb0abe490426c85f90bee0ce40828109074a0cc40c288431056087c05488290fde4abc19b81b50d26094a02cc5230afe22444609361228e4b3436d85230afe2244460888f0faa222c212812f0ad64f04912926714061d2c1bb84cb00b21a6443f81050c9e19641df8185140211242218474a44b4f04447885b14161d1c1809223070a4892938c6fb24e10346068951ca5a3279493389d2909720fc42552cf887a1572966c6db0e8e1d2c1c183850c6a33ee147869f0e4a33e467d90f920211c86287806c80b31b7c265812f0a4615ac91c815723461c84018887f07b20164959d47507491a6631a86990e4a48e408284d7030a112455e9056a44f489c95952c38bfa0e9495dc83f1149489618d9224a567124498352af8abe1364920803b074a0414421882b030a20a43f780a9066e06d412752998186490a689c28f1a2549a618d932aa4cb13349708127101e139a92ec28f2909492608b8144a37b01dc8de5243a60e489e2798462a44b17c49a65213882e12b499a520380ee03d28ffc56f0cd24712681cd03030947de24885610af2222c891923123ed47168e285ae8f8704143e151f98a8e15e28fbc41123eb030c988418b83164c1c2a39231111649728efc7e1224621ac4459424a3bb2c349338ba6a37f141c09f91bea36f013c2025171a58600a28b4c35522d13d767ae8746a2cf1db48bf51658672192c3218991132a43448f4867b0ed1299636d8a64a1db075c109459f8b3e43b28a9c5cf113145462098b40a29308cc79551178db65582887c02f221b16fc0da510783ae55aa26fc04f09bd439e3c78f54a1cb12842bf50d98ede1d1a7a0cf4106de3d524dfc8d3137e2372869c89b0ff9138e271927d234d42861d0926ea1370f04a31888b24624c3a832d33f106d417e964905ba1a21d2a822c11528cd3a662918e989e9304e419d81909d3320c441b89bfa302))))) (q (q (q (ReplayFast.packedGroup 6 0x16f409a83a307dd0e7e96e85230ac215ec447885b111a20bc44591812246280c9dd896712ca2bfc590833f25461d5ca5b85550aa21cfc3a09333018202fc0c690bd0c6a16f409a839f07df1d2c93786db0bba1c9a03ad0af2182222c891918103b22c3c19f92a30aaa0634190812b00ea299c8614075a1820764587888f10b6148c2ba80750fbe477203ac1d900e90a7e14591bc80eb43044478853111a180c44591812246157c29189ff12b6257458784a30e020cfc9518757296e15542fb873f0e82193c05e80c1017e06348c48b09064204d403a83f107de16dc2fa90a080eb053c0378075262a0a7c23d87c707e6042c86750c396de499c57d50af9616499c5cf4af9824e1becab344318ac210c2576c5d105a525e602492ea90af012c947460f8c1e47da0fec05901e2258408e818503fa215c01f890f86ba4e9242bc0331916047442b818490fb13e428390c290af41144d1832106ba4e9419880110092089448782d30df247a20fec961023a03c448f805912c248ec8cb90c1111a20bc4459181224603c45768561023a0614054871d0aea07f48a8878f09361d1c3a486f90c6a1f6c999843506724a8c2a9925f15f107f602c89612476465c860888f10b6223430180f115da1584a45811d030a148c0fe847f07e61b6caa2885710fa1c9c8b782fb0be2023c2cbc53d27ea05ca1f9c74b0d6e1d1a0fec05912c248ec8cb90c1111e214c446882f01e22bb42b0811d030a41144d180331916148c857928f0b2e01bc0b5816903fa45bc24a928b073a0fcc392905683fb2bb48cb90af27424304447885b13460214014809b216e140c4bc840303fa1afc3548280a15f4304447885b111a20bc2b0948b0152148c02592250a7a42ba2cbcaed0ac248ec8cb80a900664a3c2cb9225a2de10c624a839d086235d490545978a7a165c28190b70f3947de30285aea37b0bfc19d8372923f0c3c48f519795e2499c5ab497992f214f48cb4aed968a499c5765197a916148c4bc90af2582140c0478596a15f012c01f8405080e4c5454dc5f1153525e6996916f12f2156c9608049007e42bc2518495141d42be85282e11f5e42041f48249047642ac85786b5207125e62ae85031b1a4bc44bc516f95d6499c59c5165891e28da053c41b014d417e82f86ed0b5e1be482f5135846a3f8a87bc28b01e51f7e2fc87dea1c7129c2bf4aa39546061286fc1850e8e0414867c6db279d3d762488b2e9c3f387c50948e591ca28342538b349c3f12445a34df19a8608bc66f445588a6115420b84c69ae342347fa822d204125e62518489142123ee04180ac91cb128c2508a1690cf070ca8740f1a46603c240dc11d03091f7e38e874f0e021e3c7ae47dd882e11e2371c6db226a15fa078c8fb01e207660ec85df85fe148c09c833b0a831f74a7341d98a46239417f833b10361b4409c87030ad607642bd90c10afe151c2a090c90fbe216c440872b07b616d42ef86e283b30bfc19d87030272222c447912323de216c864819105ce1cac0bc805b0bc225e2078c8fb01e20164291896103b248ec43390c10afe129c509486790ce07625e2c53d219d219e291888f10b6225c3e2811d0e06061482280a9016e02e40198c8b134600a409f8bc510ce14f43ce808521ee0bec39587290be21b6c2058cfb88921d2a5e2c13f0a4617e48d2872705f61b6c3a5881309f2155a433ca0d094e0a3c0798321010602f443341d9823a499c38181390a4615ac4ca899116c248ec5a984cb2182222c44791ef10fe216c1df8185208a02dc05c835d00520cc4197829d055e076439482e30db645943a541d9827e0d7417d808303b205cca2584ff04ea1da24b0c0590aea06240d9495f825e312247dc1890aea01640d980f111f525463e5884289b3157c26c492d882e248c23e48fb823a1c740c29045015202dc05c80332476322c4d1802911f623e44a88a071416280c14690c1112e20e44af874b2152192c496881292bf48ec50190c1112e20e4503828d134600cc37686f9178a24b609f84f90a0a24b419c837305f6155a4a8c71d023a061401980a92476411405b80b91346322c01488fb11f225444b0874b2152192c321895e92c31c7408e8185006602a491d9045016e02e44d18c8b005223ec47c89510dda1be44b08bc58aba10644afd1e912bd2586282895f86ba24b64d1892c92a315d43c78b290e92129c2248d8d102523e62ba874f067e1e3c3a484490886204c2818d8d1ae24f2c47c48fb95ea27ec57884a7051e430444b88910f8a230407b80f3017a030c5778417079e43a48cb85f915d523e64588a07091e2802458c4a709222c52433d31510970764a2540f180b2148c2ba818901e2212c17f833b11ca206c36d829d10ce06ca425c1890aea01640d980f10c921d2c36d89a322ce148c91d811d06d641140c28c8b015202dc05c80291096282c590855f21820a2c44688970c061f1426c839b21be2c64426c4911099212e0a785230e020cfc42588fb11f2280c2af90c1116a222c446888f22464604301885b25461d5c26c87270aaa1cfc3a085dd007616dc0c687a3026a1f3c085484b867e3a640298523109643042bf84a305162bfc1b9813f05f6020c87b484b8e021a0c445888d111e448c8c094b70c06216c9518757017a030c05f87270aaa15143a0864f0bba19740c688b1026a) (ReplayFast.packedGroup 6 0x286448c895b147a15bc21a85d90f1e291428c855f0fae472c91988f892b7294c4ad888b23ca26769198a0892b74304522811f124e256ca318a2687470e8c2b88c8b13461d561ae8755065e265633d956d055e416a426c75b289a47a23aac5711916268c1ae83310ed20894389871723d2434491045d9823e2a8a1ffc35d243d0e8e91983ff0746268c2ef81ab00ea176429f9219232e21342b786691916134433e86770dde416a2ecc9a30aea3cdc5d7856f0cd2322c26884350f1e1d2433e90d0886b105c4d1843487ff48cc1ff44358c9212c421a85d90e96174c8ff43ff8746193c4d185df035601d44ce9219232e0ffc2b78c8b132a1d545ab8b612182129c44888c1051e1a6c33e86770c6a259e377874a8eab1d5444590c112ce2bc42a385450e4f04e43934755a30246c485087550eae129c2aa84f518d926563348503082e0ce41988275132a11da4cecb6315ee2d348f28669111613348608b548747177c0d58cfb074646cc4ce4b118632050461b499da32e486429f8b4f109b2134860899d23122ec45888bad0e0e04e49d78e12933b0cec19f8b20909b222c44b88390f8a213458c8e1f23ca2ee44de84a71339387e4588b1512c62676148837305f6268c8228033023a061405480b901ee46fc4ce4b1986760cfc58c484d912e1f1444590c306760cfc594829110990e8e67d85df035601d491985751e6e2ebc33483a30a061e3c93c8749023a11240c24baf9c3e222c86090bd23122ddc4938baea313030c24890af0afe151c2a184e9031e4b5caa74e1fa186387a79bc33b067e2caa70fcbbb23ca2c5a67dc5df035601d48c483ff169f19a4281899524f1199618c8664932b04740c286f319f525fea74832e87ff465c90c897f0e220c641ff888b21823cdc5a98b57168e387c2a385430cb215fc436c4ed10d90ffe1ff89870ccb05044d183550cca0cc45a782f687ff48c4891814113461244861833906620bdc4ca83ff133e47724cac14106720bdc19889a3132a47763328b4f8446078c8b0818492ff2d3c8608b57168e25fc5784b4f9116225c3e291b123ba2d3c8f28aeea3bb0a3c426c84d0152206a8d8cb6123ca2bd28cbc11f245146262ba8b63169a19a41d192130a0613343c78b3724f22d543a4852108921f5a5a6cb4d09224624860946316aa249c59b5189969a25fc57b888b2a3e430a8b7c5470af921b6061886d08c145462be90c122c943ce33f8a9aa1bf030c24890af0afa0ce44458769224648c4327922692cf2d4c85084a712cd433e8f28966a187124421844ef831e06442aa84eea17b128ca3150af892215f4218888aa1432d5c8f28af09e6f430470f857c9a27148428c8b70997b0f242014b1fa36215fa54dc35d0ed129b6860888b14cf448c8c087550eae155465e49bf848a391a4bfc3410186124494384310a8a259e445857c92cb46c485d49618c260872159c1db04350ac615982b092bb38b40748ec892b712442448a452806289a476c50308ed1f8e383833f0cb2123c3ab88ef23421f8c476857c923f1d5c2788f368fbf1f443ea9123111e1f7a46ac4172a5d177e2ef81890aea451c0d94865a3421f8c3efd3fb0a8e21920bbc525025e0d0438391cb1832151c0bb47d7a18243cc86f45f78b8200c493745df831215d40d9937906ee4fcc9b089a300ea0d1c1978331055a0abc11282230bee2cac5578a531796273c09c8525094e42ec44788970faa1f142ef829500de01dc5c69363043a086c0e494168bef06242ba81b326f24d8412980750bee29b49c78aa08bef149409781890aea06cc1a38331044a0cbc15793f326c2094c4d1807506ee1f5c9fd91cb1116223c44b8a0912ee2c9c89192310faa1f1425385df00de01dc58283ff162e0a549b1856f082e17da3ebc5470a8a157c58f83410e4f1c1c0bb45318a62469a332c0b701724dc22cbcb7b0b2d17de5bd821b043a076c0e593512389177e2ef81568beb34142ae45df820a0614054956e8b2f0cc419782250aa30abc30944358cca0e8a218d2312246030c0c8818f09e649da1f7c12f03210e8e2b784170962248c93c439f8a4626fa0fec10503090636054897e826b306409785230e02532c46a40c18642299a03ac1fd00b203c44b0803315f204740c280a910ae01d41ac89a31916234406081d9026a14f42ba89a30066322c4688af910ae0d74487832f066200fc157822526c64c1209ac5230ac215ec44888c1112e1f14446882f0aea132496e818d086227f4581829101e6213405e8afd06ba19fc09a418d94062bfc58e85f91a25030629185750182430444788971122076442d87c5118227fc58684a7052203dc079884d00de02f4584835d031a19fc1e387690a7a102428986fd153605ca0c6cb0d09922bec2fc869d0c9e04d623d850f0ed1030658585df173501d608e891f15f204740c28857015200cc291871d0aea01d42b0857b111622340ec9181105e030409a878f0e8e1d2437c8635031a0e7c5058a072546126c999439f8a7a148c2b0857b111a20bc24e8435081e157428383212a49063619c87da826b0c84047861b0b2d030629185610af6223441792dd073e03041ce928b0fae10ca060d2dd0a4615842bd888f10b62234417888b2302448c4fe8b0712b22554380833f25461d5ca5b85550aa21cfc3a09333018202fc0c690bd0c6a)) (q (ReplayFast.packedGroup 6 0x1824510852109421a7c46291a121c903fea7980fe9b0719a42ae8a371b06525c32c8d8881ff277490285a7148e243448580ff13e20d049b08a02a40b169c523890d12164de452280ff13e204d4520856d035e1e140c18c8322c7204c3a440ff834250a49f68349017203fa0acc13306020562474c3a313e103c6078917e8ea30bf48b140f1a40a19242d38a47121a242c3c1877b0f02284c5228a410e02148c07889f1033e277447488eb111e15ec2bf854508fe1d2c21a92a322f61d4451b83391406193c2448331065e495c51082250daa096c30786c6a40b1924902874aa68f423c7cd933f84663fda902c6db030204149918a410b4e291c90c93f3148a284c380917513ba0c0c9628c6d240a27c41cf812b0672066291cc9f1033e2772371d25b13e1169e2d391471425169e371890d1216169c522876b12cf4c043a345a78b4e27c44b390dd1405259e2d389f106ca496c4ee8771148214ac371866f148619fc51b848f0afe223c42d864f2ac21b6c3a58635051a506a3b8c1a312cd169e371866f148619fc51b85670ee229043b790e122964af451089dd14060f042fc81330676488c53f88d30a9e169a3b8c6e30cde290c33f8a370a46123c078857f03b2223c50187d51c2e2774181917924711b8e486890b0ee2284c1b18a03267e1dbc3b58a41148a1b8c0ec89f08dc7242c486877114260d8c501933f0ede29043b58a450e060bfc291876d14860d943b4932d0e261c5c06c90d1146e1d2c24786e2a67f242c486939f0ec11dc63b8933f0c861d2299fc771289a4cee8f48760a65b4dd43b4532b8cd2105c28184d309a211d423b867301aa033c32580290172114298dca1311d2216c181852b0e3a1d3c38087290db64c6c0d1878f0e8d4c6e509885b0e020c0c29587290db61f544f8812f12be0cfc082881910c2280a474c85b14260c0c29588e9148e1c0439486db2636284c295814f148206cc8da874b140619243ac9505145923a60a7931b11d206ca991c64926431e043a4531b8f021d243248a2d0aea068c4f8800f24a629128d3c6470b5d139ea9d84e7234e112c29792f29047170441153158b960eea988c42707c60e92411c4d70f2e208c37244a98d0e116c25448cb8da203f4465530f9ea208bc799530b84723caa79ec2491e794c26a5f81b4a60f11f42614c2198422852981cb33091a2d2297bc0e11c714bc6a199447049a08dc72052e7a5ce00e401e8f04a5cf3bb401d8f8ea5bb1b4c36b82d0a5af03f408652d18da20a8a966c5c3007206d2957c5b90369477616c91dca53355b486c529585fa4efa8ecc52923b1021629e879d00520214202435386a6510a947c781276149ee0618af72b1d49de3839562a4df35cc3b0526981fa042a913d22724cb4c1426452639c160fa483b525f804a006405d52438046005c05d52278a7614dc2645225807a20fc31d83a4883b107423e52078d2e0fac5125203890a49ea8ffd48300fd442e291910aa3f3127405991f789d247d6a1e80f2a3bf0d7c3b187650a264fc28eec7f717c652a42ca82a2a3b716dc1f4807f28e60e928d8c17d01fd462602a802b01ba01ea8b7c5b30bc20fac34885fca2cf16dc88d9159874a448641f87f49c2b171470a50db899206bc59a4baf9e2e089c79549bf975e26fa850c35f062b15c418a44ed9ae64dd21f8c4ed09e60fc279bd0db23512b1e4848ac7042931d66398c750ab9176624885d89d6315cc6454e1f8a4615fa67dd23123021182636c52b06061ca21a7c34f240d19b63368c3e986f14dc2c24bb18c560cc25d7cbaf176208ec11e8e8c97632ebc73b824728c12ebe124824b047e39b24dfcbaf137e390c1269460937f090c4df4baf9f0239441208f9485cf1c1c1734b63a462448c8fa44e98ac212742be445d9176231491891a10afa15fc2a184e908b91556251920288c3118c23084f1258d064e2aa854d2242064a436c1a325cd1d66447870102660cf440c446589222bdc445916f10d9063e0c8818f09e613d42a9855508ca476c3ac4af98922430c578888b15f12d5e0d7915c969f068c0cc4b4d87d20e92590c8e5166612945ac4b198cb23ac2277c33f09dd2c463b5867f262d13be8c0912309dd2be60c8818f09da47e257bd23122464a62578c7e123be21ac274846290db15f42bf854310d91d9e0619123246210c419c87670c9e490a551c33f14db124451fc431111646224cac0872635259e3b793dc84a7094c57c44d98a3213624adc5232a71230e28d9294910b219c9b747d786aa4dc2332c48d282518ce24688c28bbf12048ac45d9894e128c5ba4557883218ca2a8c2950efe0e2205fc0bf11090e8e2a883ff0bbe15441d1807522ce293c0d58a19051a155c1ac8a088aaf15c42ec8a452182225c41c8c8b13460cec1b982fb06ba0cc41979045023a0614111899501721da401491bf09fe155a2a8c0750bbe06ac1d187d70cca15bc64585508ccb01d42ef81ab07461f5c47c8b110cc91f8e19f865914cd19962ef81ab074601d43eb8665232e48644ad8a3f12ce1f8c48d8550947f28fc51b938f1401259e5058a03067e1964536455191f214fc4d1811d064a1bcc3a582cf0e72190c2a8495b94a2281c9c78a4291f3268c282850b0e1e1c2c2ae8c8b21a210644b34665a32e286c4828a130a32157c8e589fb0e2219923ebc57514a6) (q (ReplayFast.packedGroup 6 0x1bcc07f8af514d6430444b87c5233e0dcc19c89750646165c42287391606140496d8554a33f281c07f828b15e945f68be919f23ae2c728d8c0750301467e8be91511646462c9178b26a2fb4544591917d16521dac593916380ea467c8b18b1ca33f01d46775191a47629aa8c5c07522c7060407f8af52182223c3ea810512be458a8bed151164603fc57a874f067e1e3c8be8a6b232e2c74860888b09de299c05e864f0a7e1bcc08e832522ea1d2c16987390746516c10181f1050145f607f8af5067e45445918189029e149409787df09ca2c74860855f111a180c8be82fb231604143168a06a31703fca7e517d96461f7c292814f01fe0624a8d5151a2a210dc535515192e225d48c5915121d62ad28a8d1510de62c9c36d80ff15ea25c44ba917ca31745443798b270db603fc57a897112ea068c55a917da58a2ca43b792990ec14596097830311cd458e08e8a6aa2a34364594897112ea1d1c21b877d14d62c9c8a88ee1156945460d190eb83020d6c3ad4ee181fe2bd4181812f11ce0a2c503462d82ae137403b86db108a2c0a211c62d084515463ea957e81ff0d1c07f8ab506ce55640d78b2300ea2c9c770855081ff0d440d0897112ea03fa7fcc50f08093b8618b832715e93b7e29d840a9bb3070c0df82ee969b16dc5a64db186be0cc26d3c19f032d360e0e9947d0bf535ee6bd8ee08eaf1c043ab4d7b9b620fa476f4c3f9ff20fa46ec4a9787d23e82523c0311b4d29167928f39045e3c52521c35f243d290603a800e925b15bc496490b827e4bb20aac1550af519e61918678885f06ac48543ed885e1a141f64a3796822b140078b5e945b27a40078a0e944315c485b89dd0ab9284e11c8f649383170c4e04a03837e070414049f1827646fa4eed0fb08ce108a1abc35722f9259e4b390c720f21a1483d4967a0fa4214348908a921b24349ed923d1fad24367bb8f95045a3da2485c141063a46ec8ea84ff1af5235e05b8182909b425439290888dd3124c57b46ab8d5630fa33ac6e9055e4cba1c6c02d0b6a0fa426b83a7257617fa0b1c16d02c614521c5c38b1f5616f47d0438b8b8a16fc85140f18ae6068c6c1408b8116284c1a3808b142603c41c5808b14260e340458a1301e219d43a28a45109a291c0458a1324ce06844f8484d8116510c50947c3868e4d22078c08b142603c40d5917501e11d6e09191b1030503c63e18745148a1d6c50189dd0116284c486890b0f0a29040788a2d29f2467c4f847c3820a022c50987c327da27c23e1c10503021d14522808b142601d41c64313862606ac8e3475b81164d8450947458e8a48ba3a6c49b0af91d16045877f142519d69b68a02871b06bc52042e386a20e3207fc1812852028e09191b0811703fc46b80a3148e280c19e808a8147243448580a3148a1dac4b393168147028c1718a4301fe280c54b88d71482148c2bd888d111e20bc42d87d503b255844f886db06ca1da433f8a3701e2496c2478a2d0e96277420886350f864a52051c0ff14062a5c46b8a410a0a1c3452285230af6223c42d95610db607644f883650cea1d6c078874b21d64cb4051862901b2108a33ac0ff14061c3452282ff05c6290c46b8a41152e148c2bd888f10b6558436d86fd234a288428784ff121a242c1b2876523da19fc33a874d109a1314ac642e381fe280c54b88d714822434485876d23221c349278a450a4615ec447885b0e8a558207fc2e3148603fc97c8a4681ff547c07f42e386b2291c07f8a9711ae0b8c52040ff91ae03fa54bc8d71482158454b514d896e4a4a3bac70d0eea453246bc8d7148a453e3be922e91af235c54bc0f11459235e46b8a9713e143d694b85ae9e23230478848d78346235a6c1d1cf0ede13e427f850124de065a46bc35b01e24f62371c5370efa185e0d1915c8c130e8c8ba45a786ca496a29cc5390b0d145e09e811d064a462a171c33f13e2495ca3680bd146e454432c848f026f33ec44540ffa466022e52080f1145a1584501870701fe290c04589dd0a4a04cc17e81770af627c444591ef11d20b8a045ca0301e228b42b09175033e04dc4f891b9092a07648e58a21148a145c3bd86170e9243d446b808b22a503fe5018a4101e228b424d856101fe14944ee9175026f067c2be938d13e103fe0788a2d093615849e18579111a223c41787d501fe02a431d933281ff060c0c2810523964a5491c40f18b4e291c0788a4301fe284c1468609148a1c0437189dd0a560c0c6c192330f1e280c3a3833d026d360e07f8a130b4e291c6c18339067e0cf44f88a0302922d3a6c1c609148a03fc50986e313ba0c0c29580f114860a342d38a4722220dcc2fc883514424c6c92246e38b4e291c3048a450e0203c452180ff14260a34371914f035a14e49228587144211fc25785f9146e19646c1869c8dc70ce419f86e2a29f03fc2d380f10c121e3c5238a13148a29043a386db0a460e7cab092331405418e8b181829b07418c45d460981fe284c30489dd2466280c17e81330b4e291c383833d01e2290c1468373106247bc8f282e313e223a614e88c586b60cba34fc5370efa453a304c6f3064a1d2c89f8a410a7e03c452180ff14260a34486890b0c6a182486884d10e161ce42f8869f033e23a234fd13f1482169c52380f11486060c22184491b0619a48b24609948214fc38787390be2) (ReplayFast.packedGroup 6 0x2a442a88631e6a0b240c3486390aa02a44318f290586061a431c6fd115a21544708f2d04063cc42db83e901521c940c382bd03d63c9c4658f1c90ab1f9445688e1046a218c42a8f4a90c71d0c7aa4855846a1bf41018d3d10c63d4c7a782bd058607ac2e083e91e86215479088cb85b21784a5488b9a8fa17fa458c7f7223522b645687e50e86359a456c1272a21218e161820310aa218c3928f35046a3d4a431cf31046a3d3a42acf29046a3d123f2c7e51e6608d47a847e5849a4c2a387c42914391bf637e870f0fca09041158f2a8fcb38ec1148e368e1f1bf47928e39046a3ce237ec6fd0e1e29141148bae8fc32544088470f8dfa3c94789823b1e551bf637e80490176316c62e90b68dfb012405d86fd0452318462f90b68dfb319c63490b689e3135c01d88ca87671bf456e8a350e1e2e9c1d98ba309e21f9454a812f0fc22dbc42a883510b61f544af8dd1020a01bc4318185296631b42f886db0e8e1d2c8f985832a29215651a86fd15ba0a2c8de885490c71c0c42ad233161d1f86097852b060617e4252807710aa4762278c3b3174628d437e8add09e2030c5cb93a716de1c3c5d3828b27b20ce43f09175152913c61d98ba30ada060c0c0804701764b0404d8c1287671c3c5d38a3505161bf456e871d06ce15d4291807521c6129c3c7889709e23d7c41c8a95099246f41d98b0e8e1f1bf456e870f174601d451a81830302011c05d809b013e218c45692c10a06304ca3c80c3172d22b62b794c9172d218e6428c8325811c3e51a86fd15ba1e04916914b16de2a5403b812f1ba21f443a48747224648c43198b97096e161427e8b970b9a1bf456e89b313621bb445c92330e1d206638188188fcb01d40d68ba28fc301dc18184a50bf20dcc41a88530faa0fc61f891d88dfb432c54a8a350a560d9c37e81a3174613c42bf90bb217a12445d38b6f0b122e5a37ec35b27b113c644787d509e2041409387e1173d13c64568b0f111e1f54429885b168a0c0c3f286fd173e13c45b78077094647649538862915b223c3ea885b168a15d4295871d2ac2488c3cd9295283a1b6c2f8806f020a2dbc0c287470e961e3c1f995168fcb15d40a794fc8dfb1c7437e47e1968a14ac38e895f252a2b7458786fd861a1f82278c127111e216c5a28575029e47cc36d90cd18da2c3c37e84f129fa14bc266888b246215cc0a48361249606745cb80bd0922482c22f47e1968a2ea48da8b0f2182223c3ea885b09aa28d4291956102665074911879b252a1b6c5b785f100de041416981852a6623840e4833901764fd404d819c8ebb0cfc533473fa8d60eda387cb97161e11ec05e8f488a7306b429c44618fca23c43f0886b01861964230470b867e299c90d462da56a024401f817e8b2f04a49144137826e4df22c5ccf919ea0b64658457da6b2509a2aad2c71b2504c602a813102ad145e30e8ede89eb1e142c544f38352474a1d0c77f230503fe8fa857c81ef4c0498c40f581ea03dc3868b2701fe18dc59183a1156a48ec8c58b1c874303dc2d380ff81ee03d427f83a1156a03fc0d191ce81ff03d407b870d164e03fc57a8b2307422ad45358a07060614ac38987170dfa144c27f897112ea47f458e90c1111e216c39486db0e8e1d2c3ae90d1033a2c3414580bd23f10e8607a80f70e1a2c9c1d0916316450e8607a80f70e2e142c282897112ea1dbc3a382a1025b1f343a440f7965203d437e850501fe2bd44b8897501ee2ad419f812d07422c9c387870b09ca2c742af90c111164604a7f8a6b140e42bc58a88ad0de6047419285af15da1d2a1d0c0ff15ea04b48c5892923222c72096cb2301fe03d42858505025a06b453583a1161a0204593877d25a90e8607a88f91dc22c9a096cb2301ea142c28284ff22be161c593800f161a4b3c0c140f781ea144c4b8897501ee2c8c0d181970302048c08b931c81ef03d407b8b2711f203d4096851301b20d6c0ce412d81ea142c28285130aba0d6c0ce8331019a23fa07bc57501fe1c743c780f701fe2bd407a86fd0a2613fc70f888f10b61d1c36d8c6d14d6067ca0340f781ee22c450340f781ea03dc586849d140d03de282866881eb03fc57a8a07051603fc57a80f7164e0e84535830322a22c8c291917d156a13d4445888d111e225c918860310b61f5441c87c506e60ce428b8b1d0abe1554581862d0ed2193c2cb80bd025a03cc07a80a900de06140828c492766136c27985f10736118c203846d162904b68be8ab522a22c8c4b8897508fe12740964597963a03fc57a80f7164e0e84535830322a22c8c8be8ab50ae6067486a85010256141c288814728222f7c082806f030a165c85b80b920c118b607f8af501ee2c9c1d08a6b22a21e3c97a85f3a42231b22cbc7690aba42dc42b89dd080915562f9855502564b6a28bc4f5112e1f148a88b23074229ac970929f01522c0c03b896c89eb454459190c1217a2c7494f8b02874345f48658ab4825b22c49958b0c81ef45f455a80f7033e145a07bc71d22fa2ad48a88b2312e625bc535852509ca1bcc58e8a070abe46e4446888f112e180c3ea88390f8a165c17d8845160601dc25183ff1652467c2aa80f7017a02a404a8185020a22d426d862d0b820e8409584f5025a04c40ce879f0672233c9d4873f0dc146e68a890c11645165e8a88b2309ca2c748be8ab5140e)))) (q (q (ReplayFast.packedGroup 6 0x6449b812b191e13de00f802501b630440d28567129e1c1c4a68919127e0f0429084f710fe21ac445946f0a8622524a6c94f034a16ac2d2894b0d022c6249ac935034a0e642678025003e35ac64580db123a0e8ca64493583163ac400f802501b606942488575003216ac2d28c8f129a02444cb89c30d02131c99e8934938712444bb893f00ee36f46df87890d8624f41458db8932f006400f8091191e06942488575074606cc49f8077132e1e249c14997929e06942d585a50d02131c4a586591c35253664781a50aea16ac2d289190d0225341d181b3129e252c32c8c8b1b320e141478d16929b16ac64785a512321a0400f802501b606944bb8935929e252c32c8c7f1915246625d8c7a8aab19642aa434b89ae3c2a189c0331915062e217818b1d6225320c5c313034a009400f818901b6246449a89c90316193c0c4834b036625dea648c8a831704bc061849115e2062a1a5c91908ca24d48a389cf0cb2273414c910702ee25da189c919034a0e54758894d018610dc4e484911922270c9be888b22462bdc861831312ee0d047a489cf0696265a189c64f06c6273c32c833f139a0c4c4cb4b4f892223da171c1a105c5185e3c68b4f0c2d35ce148837299531244247891490a73c4444843ed891e4df44478853111a20bc2af8521078210441ce83ed21353196263899894ff04cc53f49bd9fee408c116908e9377146494549b7834a16ac2d286830cb21a0426290b0936b32a49784987811e187466c496d872a51944a249638a3622024a1c787229524be1ca8399089906960d2898706d70dac645465f80ea45d20d2c1a5136e10be2b68c8a834b10bc36d8253136a0694497936112c64de49c289ba885f0694497936112c64de44dd83010e8e1e144db8c8b06ee197c63241a5a28e26f49bc89bb034a06c44a189b724ce258c1a2c345085d19864b689728cbf01640d089428b27197c2c9866095eb04bc57a47bf8c461efa6b3c5b507d216ea69ec271071131a6207864f272d31860998301282246bca134c5da342509a3d1c1b70bc61e8a09bc48f0cb204da5a7c50106a22d3a2a8c1330aa1304e19e813323b24a6c3e840c58e060cec09c80c49033206441a455180ee14a417e855102b5247e148833d123e486a5d7c30102661c0c19e9580965304bc8f282fd16512e8e2058407075e1e7246dc3c109161964a0792b687e301dc2fc84a5239a236c46e91090fb20fc25cbc9a322e11cee2ae843d25810c5e3888619062e1cea299c1330e06488c936879a86270a6418943f5823e478c299819f058e0fd25a6c75d22ed2ca63e891d8964f3cdc0ce4b2382724dac1734b1d867a479417e921a88c3124c230491fa30248c432c8493123d118619f818e827b04f46d3418f8cb21184061818e962b09a4133819a961f35cc3b44b0d914e446a185c30b2401199633288810a9e4d3a581c0c3091a0f0409792ef23b12bd6294807725c52bb63818f4902721992501c01d0046036c5014add841200124a8c203059922c60188b4c913f047443345df873a177a3f2c62728a91abe223926a8a632544298863512e5172e2e592f28a631abc44f8531045a08dc31a87e51e963ce47a28201040607ac6dd8f4f1e42178402b88b11e9a0fac8b788a311521fdc3d781d505b23d0c15e8eeb156b054c016807c916322ac0c046af8a6208b411b89510c6a25cc0ff8f3889c70edc93e839309c6132426084fd0d5e11f244dc5dd0bfa22c445147bf8d0e178c22d80c70cba226c3df4a6b8096203c9604a4585b244e244fc531045a08dc4a8863512e63ce4100820303d636ec7a788011e41208e3fb88a90f6252a42ff830100f920062f083e9006216f48b3911b0c7651fa3dac03b10451e5e42188010dc116ee01d87968a63254478985311b6e080452245318f6a3ca44a88f130a620f542dd8f3505920afc7748f2b1e4e00b40a9824301fa3c940f58f1d00ae29aa3dac9511e2607fc52245bb92a23c4c2dd8f1d03d629122ddc5bb12a23c4c29883d500ae227c774802d02a601f43d888891e56090c79282031e621c943da4a3581fa477244fc5bb12a23c4c29883d5057a3cac793824305b23c941018f310e4a178445c92608a6325447898635146a36dc522820303d607fc7988f1d1e5216cc2f0889f1e5a175c02883bb09aa2ad479a87250a620af479382d90dca52a4463c7f7118d14c602885d7156a3cd439283bb07ca478c774853102a62a2c1f58f2f088e1f9255ac0510bae0eec26a84df057e3ba4793802d02a603f496b91dd0f8d227e52289511e26080c79881eb1e3a178451a8db700ae07fc794803107d2227c79a82c9057e3ba4793815301fa29ae03e91dd0f51227e1f485b30e4a0e342ff8ee9114a0af444f94b91e4d28d651a8a459e4a090c7954a3592a2080478947e1875200ec26b87e0940f540c0e949dd8bc2016ca40473f87f61cfc04849c18bc2016c6c149b381fa538a4d8c00b021525d642387b100f91f963f28e3b1c6e08dc71f49739e263c6c11b8f1692e315b42b8878e92df170c1f489c10fda1fc440088890dc216542ff496da61e25461249148838f1ad40e348f99c2a2292478c5e11b05215645688550dfa08046db82351b75233e022934290ab215445648cb805610a45a648ad915a3c4c1238f2a915b08d41188f1690c717fc9f2807c90ab) (q (ReplayFast.packedGroup 6 0xedc1058cd0910b0fa4442498399da260c4e4c74319e126ee27c86b92729260e4c18cd4876f33544dd83b7195e097e12f8330938f0f541f483eb19b6262c66f49b780aa038c03d499f8ab6140c2c184c128f213221dbc331099a267c3f787af076e17142df85c30b72336c6728ced19c62af41fe8bf5179e00d402b89b700f601e41ea815309be30f21dbc331076e09944e1c9bb19a90ede66a83b7137708ec66543b7933e0edc66d803d18364c2467489af84ce0cc21dbc3b7135d26de06e80e91836099466543b78fe222243f787af099a012c1db8cdf1376338c1fe9315179e0f54017805706d626da1dbc04b099a1abc2238ce32a8a0edc2f08ced07aa1c942ff49bb899a2af4672804b0bc21a442fe85fb07aa1c949928cec936f265c61e499f933e13342e285bf19b6339455e89af97ea091c66a499f836a00e401a8c3d17ea265e0be8c5a931b00fc26784d3013629824c3c983194608dc6444983849208bc672497d988e054c5ec49779882054c5e8496d89f254f2482c0e51209254e20680b48f7f03843df4905884e24124a7c5e3293a434c32e494d946a1ea24a5c05b08b6251ea4e89458ff61ef4063494184e224fe49f8941128a090c1168e5e928b39941148e8c928324fc122822b04823fc249fc93f1282396c11b8e6c9283093411c8fd6927f39dc7ef8235203924f649e823d048a08ac7b7493d927a39441138e64927b08b411f8e40926f0ecc5a249358d861322497c4a3094e2daa48ec4cd0ab9246e28d91f092332ccc59b80751575245648a849f0936288a48aca1d094e2da2237c56f0a0611bc2ae43b387662ea2488d1110765242e2c184c888ab11542644907805603ac03d47bf80b61efa482c86b07c6210443784a88f7f02543df48f78f1e1cbc3a548eb87d2386246dc3e9074d227e0779206912b0d7c79b48858062459a43ac03123b521ce2e2922482b314ac0ac44f18b8213c2425c083109521ae2de931090d3030c57c48538ac226ea18ec31d113d1f160378a468f13067c48545bb8b8216ea2aac14b0aa91dde05288fe8ebb04cca994745861a22120f4cdd903d110d66528434824b0a3c092469d8022556a2d5c49f24b9169643a88728af304e493b43f987f24092290c52121c915de38d91688aab021c5da442f824e55021f6c49d23ed0bde148898306e6151c41b91a11c2507960f282f686d7054c03e41a580962af422593ff268505c634380f482df120c51d40598a0e1572013d1d10a2646a2012c3650cfe03649964019885e0dac0b78027031205c40d28025003e036c1f68019131a241403a89768033006401293f3017626bc02c818287db0064012842501760fb43c18019004a109405d8c8b030606142bb874900b20b244888bf10186121c35d8c2e87db263403a818282df323c1f6816f004e06240d28025003e036c4bb891487db16ac2d2868102de009c0c481a5004a007c6458c7f0cb2036ca64891a82df323c2aa816f085e271a0b7c5ab0b4a1a042aa816f02e206941f68659085e272a1f6c3ed0e3a25c46454555804e01d40b8416f804e05c402c85550b5616948a386810af205bc0d789ca8af306bc4e3416f82de06922aac5ab0b4a451c3408027031205c40d28025003e1e1464580591396271c06d9027122113de29a8b56804f3ac4013445d90d223ac46d43138e0604cc43f418f861e52d2013c42f034a05c40138947169e063c3c18312831f251c2918c8b0e9245fc6b08d8f0c6a1aec4a08d1f08221584a1182412831009e01381a5129616ac2d28c8f129e1a040b7c65907d9009e0d2842f02e2009c647894b128e123c1ca8c91128a4df4445918124621c744a7878f11b606ac0b7893e804f0694217894b02e21c740c78c8f129e1e3c32c93611916247400c8027004a007c49b830106ee34da0c7c5ab0b4a323c340418b8926063a0b8c42f02e20dac4c6937903150fb66cc8c8a83fb518c3ae888a82e305c40c58eb124a606940fe84910aea0e541cb84c508ba13dc0618941129624f44b683ff05220fb49be894f127e224432c853b080623049bb44f78aea131400f802501b606940fe8491185e322a22ec77f0aea131400f802501b606940fe84910eee1174061894b136e253a22ec4911dcd0b6e29d840883fb241c16d8915034a120c1ca94650ef61d1400c80250e8e1d2436d93c503fa490216dc1a5120e120c2ba839528ca1d141ff891b136e0b6c3bf890485b7120c9be865910a505c60c581a5072a05c475888f728ca1d142af851926f2241490c8ca9122a15e444587e307fe246a0b8c18b126a05c41d190cb02e2323c0d2894f2432252c32c81ab034a12442ba894b08ba0e541cc893d0522324434e869b128a17c431a937d125e114c44b84c701521f1467b8cd882e3432c0d28019004e009400f8171018646cc49b8987127e0b6c27b8c9d129513de29090e3111648c48c084f7191e253a27bc7070aa90b6e2ba9219098d05c600f80252196036c0d28c1518e205c464782db12fa30546388491147e3acc232833f0cb2254c3c480f485b705c400f80252196036c0d284911d5e15d416d8987098d0b6e75984910f1228fc1a0833b133d05c600f80252196036c60a8c710a7e0064013893710d635a44a684f70c320ca40b88eab05b61dec75482c10e6921ae00f80252196036c60a8c71004e) (ReplayFast.packedGroup 6 0xd3436d9289161506c604581a915b21aac59e8785034e2a444348b9f03622d9c17883118f162e72178c70126e60fc458582fb05e106c60d48ad90d562cf43c284f683531a7c0d38a9110d22e7c2958701035206c45cd8781245a022c5b38077069e2cf41888b0b17c20cf460985f10aa20f041449393171d0d3e0d481b10c2e2e6a0d4c1a715220c0c1808b3d16161e140d4834e8363022c4348b9f0e02069c54883f116ce14d42798b3d06220a445d78b0a834f21a45cf81b1167a1dd41888ad9161613840d3833d0efa1e045ce8b9b05fe022c148891f274e2d9c29385f91221247e5cd808b05fe247c5c74869a28e2cf43ba80f115b11dd64b486ab173219b45cf9267173a494c3558b990cda2e7c8f2888b24ce2e740bb8a91173614845b38329218a1bcc422466d8d562e643368a9118f60ffc5ce466d811619b470b8b0a8d5721a45cd8775173a14dc3c38943164a2e7c3868c3701161aac8ca8c62964b250c548886917361dd45ce8311252248b458584b716ce0bf40458b03171d250e4348b9b0eea250c5ce477590d22e6c63f8b9f0eea1de49c48b0a90d321a45ce8c89164a2a42644c869173a31fc5cf877523f62c2a434c869173e022c33692bd161521a61888b0b067e4794418913f1522022c17e8d728eeb022c336c869152219b45ce8c89164a2e6a336c86915220bf419d87751736318c3368b9898c71dcc54888cd171e2c0c5b384bd186d1dd64348a9105fa0cec17b8775173121a631b8b991916318c5ce466da63219b43278869171d322e19d89ad13560bfc17b88d1173531fe63f8a91011647ec585828b11c70bfc4714c8998f62e642968b9f18ff03144b44b2581160a448b28b9f2b062c9263dc92900ea2e7c638c35d27b125a69198b0a8623022c8e48ad905160c4234fc6e317390c4634f8b9d22ca47ec54841e3973a0d54188924903c642e44b4918e98b71ddc2ae4c599c663c2c11c8ef4987b08e47fb4c1b86b619c4a0241558a4a055260ac0570bc24f9a608c4fd09fe17ba586ca69204644d473d47938f260a4a534cb0d1fee09047344399aa620e64534902287334f1c1148f84872f0e5c1cc8475003124364868c11182a08a41218f6e982b3e0411b8f64982324349ed824929452fee156832e97ef181c2d74bf5855e1bb496e86d8979f3a14737823b1c91246e2b1891a977f00f45dac5c526112ea6375874696af1e941db4b4f8f4a44e25a2c39f26d12c66338801918b12c3611582291d252be657c8cff17f608d46664af995f2335c1208bf695f308ac1148c0294c34c740cd4a138a623cca49ec93d14c22be41258a1295f3390c1198e5a95ef0a2407780e312b92bc633f84c68cf719ec38b8a9a954f22ec34d41e3854e078c1774a77855e1b62530c93d1f023f7c1188e768ebb1f543ae810502b113b628284ec948f05241b0931e947f0a843a343939a7643f41c949cf86be0cba4e6c5bd006e0e924e4c201088a27223f9c0790fe652b24a9c9530f55272689e82030815265e1188235192916862cc85a0930700acab94681803247b4340494d80ae446c1f5802d1b69231e5df93d10a32147c553486399d6006240fc81f0d121a546c3481f9b2a1a3c6c2481d85b203d23dac24119711cde1228d4c899f070426884cf0c5617442d746e58bba16d4392913a89e30b641dbc5e322710dae95d85fc85470a8c4cb894c854733541b58ccb139a30f44a683b71912133455e8cdb05460adc1628ccf09e233b2151c9c919aa0dac6658cd106de25342668abd19b60a8c61e850709f233b439b84d70b8229dc3728172854730f41db8c8906d6332c266850709f20c6c66882a3057e33b439b87b519b6135c2e086e502e61d1c3c18a9f051e022a372c94d076e32240de898d041207bc60d8ce3195e1c94a4888c70dc91ed64a68cd506d6332c2668abd13991cde668894d099a1cdc66d8abd0e951cde6768cd506d6332c4e6836b19960edc64481bd129a054c5e7898d1836133426b808b01ce337c0a7844904124a9467183d50e4a1ed2151cc3d199e0a8c18d8cd1129a0edc64481bd02a62f3c4c681ef0412306c6578ce305b25244182c7f5225e198a151cc3d199e03f418d8cd106ce1cdc65782d9060a207440f87f717c61f2415192690b2a00040ea4737999e30f418d894d076e322426685050a0e13e40f781f1179e05cc4318ce3005a260c89e926919b61f3c39b8181034216dc4238a8b14b229041d249cd848633924a6c36b199633541208bf482eb141c27c817302fa05d2431c4cd0a0613e4204840b088e23821b5c9cd179e0edc6448863059230f401681eb03fe080c6578cd119c6015c2f0894d19b60fa41b587a90fee075416c82bf199d253602b83b719120b2461e802d099a44f41ea82bf06d625346674863939a0edc64484cd0a0613e4676886303d607fc1018caf19a2338c2da8725139e238489e840b088a111c66a8ce5049a2fd24e7cce30bc22f3c02b83b71912336c1f485ff11461fdc0ea82d9057a333a431c3b71912218c0ff8cd090c727345e78c3d005a0edc64484cd02a607ac1018caf19c6015c2f085b50e4a0e3466d913d07aa218a4e6c3b7040232224e5c04522a5271e2dc85e10bf9270e1d484990b75260e26689c6876f0edc66889c303e632bc1068ce313962f3c4c185c3005e2c340da49cb9386))) (q (ReplayFast.packedGroup 6 0x15d46c38043041207bc8448fd11b3a3a4c67490810982115c6cc8945812a524402d894499d333a41f08a1c9b3b408c74980df1b333b7440d92d89b2b0afc8244d9387c20e926c3c42b28a1233e35986a52112360c849470f8856408c7498e0b05c615d4467870f2102132435986a50d0642248498d371b0703a41158ff700560fa42db94a1182a22a47e887af231235a61368edc8e1f408c74980e90e1e34de83b83e528a1345e68b849b2a191c3e1f1870e919f3a4c2159023048a423a215c42b1b06233c83b842b1d2635a46c186bb21021ad484489691196038476e825b040234dc7fb4d8388563a4c847820115e5232e1f088ca9ad709a476e4d6988563a4c171857509924204674892f1a2d10ae14b842a919710a42db912688570b8c2ba842b09924202215ce93085625a46b490891c160b8c07583eb1196126c51248cb87d603ac0158b6b016a1a2c3db90931082232c83b85cf25fd25a604b809512d135a62e391331fee08c41018f9a9a6f08c47cd442b9c163a4c171908f0aea132484080eb0856345e51884a1143933ee2e792f299d70fac1f190890b9641da674c42b0852423c467907696b71934315839892d325a476e4af384963e6a540c42b085a42041fd907694f3054c08842e385c633ec14b902314f229a41cc8a8100924e9253cc29714f22b0e0c2945105921d1a53cc29720462b0c8478d611aba29e40e0925f0e8e157419786d50eee46743039392958708fc1228f9b12663a4a540cd5d1ac229e41cc8c350e8d29e6138827318b612dc9d548a7a0ee382c7e888012111064e0c992869127097499f4679914e443a1e1c201040633da196ca8114b10b8e9198cfb15860d6c17183c31126285459f80b31d26186414b8679064653d419682bf0731224e1e1829720460d6c191891e87870a5c1ad925b05c60f0c50a8b3f15e629e45ad830120aa345c06c80cd169202cc2438e93210202ec260803f0092186c10b826d07310f0e811835b20d60f0c449833d051628122f2c5e500ba074a561ccfb052e408c9c88ac3245e33ac1458ce895874e4414b902313e60a2c5614d1f807e061268bd0231dba037c0718e931c1600fc0fc93a104fd2d76aba8b5d06822bca67dcd5d1ac24b5267bd2632111125e92c8b73092e2e42678c497145d33b62098bc695032a045454ceb967e003c5ad4ce9949633960078a2e94fb083c7054a7394e6003c53e4ce393c6003c4ec4cdf93d627dc2fc89f499b708c47494cd994660e745134cd58b6623c2298c5311ea1334611e8f16999f39fc7c382311fcd079638d81e4999b3e5c74782311fe5332e3e6864c8e4f0d04393437f87020dfc7aa4cafa01e08f47c34b278a0e14145934ca98e060bfc3954ca59bc203747634c9d8c4a015c647c5e303a6434c32d4c8b8e4a406a634c01318d10c2e32c830a85370bfc14d4c89867a4f7a63fc28b051a294263dc70305fe25ea3d1c7a30ff931a620d899898c7160c2024c37a6c612e49b38ba2983717140da4c13869a113240cc13310312c8e1a08b228cbb178c32e4bf7872e36725f0c0d918352416018890491b716dc46d49f18d16435a4e6c42d139921ae018886a8d5f012c35745338a5614ca3adcb7b0eb523e601c88f88a9314344f841938a92064a040c14f01010c4e295831293bb16e44ee4af5891a2bd25cfc79d08152e7622d894e97370d948f64b0fa50a2c3a178c2ad24e507765bd82f10c222fda0a5c14b03ba0bd25ccc67f15312e3e17e82f786760bda5b3d0a9167b1dd454d4b25894a4702587c35b16f64c7a585c09f272d2b6625b8a3c955309c4833407f8c024f9403f4a91883a130a4d6c35701e906c617e81b0935712bc93c496984b63fda4b0d44d0e921d1c321956d2675250e37690a8923f41ac1b690549223173c2034895891e468a046c08d042d1e2e3c591a890d329a4811481586ca0a123c5c35f26e91dd633f801923251d4670b80f48d57403c80a82dd1f751a7e10487388cdb07244b0461789f219a22bbc21729a2086a2a8cf010b063bf227bc7af102913ce05e8c6887e322f434d43a1a72e13121a2c14106890d3e828823f1f0d0a6e291829a81ff0a3c07f434d8c82469a1a2c355054e15dc196822520bd0c7e20b867f25f62a6a188c4bb15510c2e2478cfa85e3086ca63821683c7408c1c18f3883630cf4292837106161d420d4d1df1b61069e18881e3135a26ac0d3916b15b1069e1788b9d03622e7c0d38b990352499c1a28b0a835306c40d38b9903c62e7c548817703510bc61788311967a078c3ba8ad9135a26ac87542f1863e0e840f1c1a7173226b44d582f106222cf40d08ad900ea078a188c77515b246d4178430b8a8a4192178c1b1173e2c2c38382f1167a1dd419e8ad906b6496c197808b15220a74145813305fa48aa178cb0b05e206c45cf81a7173205dc0d58a9085e3068456c41b183622b64336914716790a6e87191851ae506c61af81b124b62a420d8c35f036246ac0d08513112a066a0d8c1b121ba2c2a0d8c1b1246a2e6a0d8cb3d14862e7418181a717321c0c8d28b670d0615c40d8808b2176223c42d87d5004a488c3cd84c5214217c403784f9081506c61af85110a1e140c587819c83530c2c58541a783522b643558b3d062206a456c86ab167a06c45cd922d16ce1e140d38a91011601dc18d829b0e8e) (q (ReplayFast.packedGroup 6 0x112c7498a6901da09d476e94910fee20241498273123d00062f086970b6e0f8400046a18bc200062fe88a3114a1fdc41f81d300020e92171c2e30d331d2435081a4872f163484087490216408c0d2842521260e5c34786a1037a010c104908903de3f443db8ff710d218942258b9d20ee3b742db83e100be026ca508029022e229434c8f0e8f6f010c0f78fd1041242240de86cd1d2603b43db8edd08b625123dbc05f014200a415687b384e20cba366cd5d1ac2204a350cd5d1ac2204ca2845e5a57652822c6c7490216408c0d28425088a112483b8e93006e16345348209211207bc7e885e5212609d476e809501be1a84a4845e5821616343a481ef1fa2082484481a508923a4c2229077006e408c212868d0bca3b7404a80df0d4b5274350cfa701691796085858d0e92010c102905503de3f440d28449204629a469e8271246641ac48f82dd01ea27ec25d8d9c8b1b1d240d2844928a10fee2ea8b1885c70824085d023034a1094705810b05c60fec84080ef0b1a3a4c53485e521120fac3408edd04da260c7e84681805602544a991888bcb382c0d2902302160b8c1fd90810b1a3a4c0158a6901de10946ad8d5f0be207c47e880570d02424c35082751dba025405a87b70f661e643d687b90bca073c4838079018e29fc2458489149e4a445244681834a1634749802b01de109434794ad0fea1fdc2068809016a0a4c04a8edd04e2081c48f458d81de1094225907700620f8c2c690890d2e22c42db8875182a20ac7e888a903da180482a884d02a60b24787458d8062081c0f890551fa2015c03d87a90f561fdc41f83a50b1a1704a54909505b236521fdc5d1037a06942128445089241dc7498a69006203a431583fb21261a9413a8edd00aa025405a87b70f6621043dc88b12112179c063845704e61a021fdc1a508923a4c074844520ee00c41fd908903e23f4402b94ad0ff61ebc03c874705923c3c0a9820720a90b8e811908f05c6091474942e3a11e042c7059023137a1b3484080ef05c609bc1398fd11502422488d947d22dd2a068358a811fa10b8e70586cd210203bc34a81a5084a424c3118af3211216cc1f58401114622a43fb8871295a12a41714af381de081c0f88fd1295a232c3fb845b10123b741498271123d1b3670581a5084a111c83b86cd212609bc13a82731fa23b74835888501c64224540c207269241548ab891f05ba27ea366d0770b7a382c0d284250d9a42244f8d26311624aec20046cd8c461a242de81a5084a07c47e894ad0fea227431e410b9c160694085945120463e6c01784250892112c840907701de17141f183a50732211c3d889b700f63b7402b86cc8e1f27c438743fb8d1a360a171cd691fa1069617183fb034a1d2253cc2011f35181601f92c0834b069401f8604939b4e841cc4873973a3b720d2c873139a42040d28d5d1ac229e4203804b258129e614b892e90e721cc0d249cd834a1aec4e685cd0e8d28c696693451acd27366ae8d61199521ce6ae8d610f9a071a0d2c8730349272e35292fe90e70124302cd5d1ac24b021cac0310b6e26dc9f294a0834b382c8118f9b005e35746b08873210203bc30290890d2e0fac2dc8c151fa206fc4e58407072a2af42e781a507921f345d485ae939742248118e0b210203bc1f5892f143a1b2c2418671143d18162e389cb0732490c92f862b0c9a1d1c30282a09397408c84080ef125e33ac50e86190906289c50f83992742011c5f091b113d521ce70590231f3600bc2ba89cb211216e443983d5036a16e401787ef0fe21ebc44489b729423b744e6909290e73e6c2dc8e0b204600bc26486a5212633ec93194a1114622a43fb87af136e0e644398edc9397171c3598b5a8217423c811823f1f3503ee07d810a925f345c467c49d125d05be0b78a30919752b4869865c90e752b4366c26d1fa110ae43987f48853012c9d044018d0a527a1fdc42b080241dc1fd8429253e272a214c40120ee10ac21484f1a53e2382214c40120ee0fec21594511d26173c1ea8f9b1c1608c43f28ff7212618ac12d9133038e3b7434190890b7217748c493e50bf90fee200907708563a4c847842907f65174540908121121a44278820120461b340768a3089e3423c5798e928853423c7498429048a408a214c42b080241dc7498af311c214bc705802b03d607fc954812708523f4482a82bf1e1e1f1c51a904888531354217812720aa29e4787440188560f547498429119e34dc8118245211e232c20090890b6e21a4a2d81ef040a1a947e8905521260614a5082bd114641243fb84f09197408c749908101da21a4104945b21121b2c4658275012a3b7269bc8cf040210a2467c8cf28a1273635293e2919f3a4c579908f1f3635746b0896904623fdc315825b038e3b7484488cf21021aec96a48cf81c2232a214c39b08563a4c705842920465144122908f10d2516c34188cf0c5606f420386050d420e5c51f4429885635746b08429139a174469b86bb199534de1cd8ce98406101a4e6c4291c163a4c21583d5211e16f44e6882b108e22a43d882391fee095c7e88203211217848c485fd1dba1a1413a90928853382c749842b07aa3e6c2e28af3211e25a421490810d7608c47fb825b2266095c76e85c71fa203744c19088885303ac21491268e1f098476e442b885634dc387842b05c6) (ReplayFast.packedGroup 6 0x1f042a38b62821700b408545df8a36177a218c0c308621f0405990f686331c440a0831905e9199629380c315d9159e1e0848d0ace14ac09780c316062bd495587230cc93aae96f92b09d53019488145c38b864c22742c0bb2582026c28381969cf70a341458a4e9b7b19f4a04462d81ce022a00fcdbd003e18b26dec62d1b7a004400e805f13e139de9f581b49cdf124c8a24e179c2e27ea736c49f094a2cb2558c0c315612a567368a7a94bf297c0078a949cdb0c0407a4a2d945a2862732c275033524862b3892094c34fa4530431f817a0c7a4b1c4cb12c5397e381925086c30d8407a4e279c4e2aaa72dc49308610cd61ae83349c4f29740078a928bbf158c2ef4de381d6378a6cfc0e701da367a539c0eb1c4d295e5398a569ca3068c940858699c7338c4e84e319ca238c40758ee49ca3039406e8e9e8d3316cc34c4e498936283a70cc16d260934de69b8e189c8705bc5244e418892132271fcec104623ada70ace151b49236e01888da9c6f1924960413b82764c4a719d27517062e842408bb29c373fac77a84d71fe9386683c8e0107d241b224bd469092d38566eb82311b89384e72b8e8b1b4a22147434dd984563a226dfc143032d36f600d939c88d311a43bb4db9992a33f411e8c009b6f026c969487590ea37846d3ce6d01d640626cec50702e5265e151899718011b9e37387469b33493c3b04d95a426036a6c9cf931d1608c47f74d69915a38ea534c0b722c206020d2c1a514d2378253ccd691b7521a64348a789b0f188c64747218a261c826c1ced9045a3b023d2c7a5295929a653490188e1f1c3c79c4d6b9fda51147444d699c760374756489380ae224a6b3c4c711aa13226b0cdd71c0a08e46d2497d92fa34926afcfe720a208cc7c34915894a24526adc17d0cc134f67cb82331fe534de69b906f07d637fa69bc3e107c6380a61ecc3d2105345e6e28e050466375a540ca8120f533ae27f8ff899b705f42984ca59db238ac1258eb694ff29fc7e54c3d9f2608cc7f74ba99d6e08cc7604b5ba0f63e441258e8895e7350c2ae4a819fda08cc7c84a7f9ec208cc7dc4a7d8bc217ea53ccca51cd929a60728ec68a2b05ac0b0851490eb25a443a43fb837a0fea0b3c167036527c69428196938f4a140ce4939927215724b4c0ef01d23a220d2c1a51c02039c6d6470f8e1e3ab2352c0950d49254e05088a181b6213445049458a0a1d8248fc5050ab9241e21788e0912700ac03d48759b4a03b4002486990d2369406f8dac90d3038c0748e2a909b019c06d4823832a06ca3dbcd571a7e135c623470f81c636ea2e5c23f2105163678b823f1ea10f0e2ee85e31f910e560b48f5086d70fa41ca42e387aa0f8c2e59070834b03bc0718ed48217054c93440018002042c1b582e3040642241008e0b034a10941e18e9312d200ac1318fd100ae1634222908101d60fac05a958500f516360d284250002042c17182011c16080c844826310d23f421e1c2011c161094225820320ee42240f581ff078616dc01888b11fa2415441e882b108e015c2f0882285c73e6c1b5810b000206941718e0b0b1a3fdc66d82631fa23e6c1348edd041e42242f0870f22424492171cf9b021600041b581a505c63f443db90810b1a3fdc66d8057005e109422590770b8a0f8c1d288470f6201ec0728d6a8f6f3e6c1b581a508923a4c2c6943886d70694000810b211e0dac844884d0f6e3a4a439c24b1d2521364498f9b109a0804705484d91263e6c1318fd110e6420442681ff20a921ce212844710d3221483b484d80ae17848b783eb114622a43fb87af29522ad416c8f0f057a41221b5c10b06d600023dbc25d18791636000825d02150dae847820311263e6a171c10b04c60002085c001034a109484982e302160804705858d21121edc7e8836b1d2625a40158885295a41dc3fa8445081a420407580b48d4b00ac06e86a486d7177470584250892112c840907724c61a2c2db836b11611ede00081eb02151636000820302170b8c8498001034a3e6c2c6908902163f443db8edd04b63fdc1188e930892112c387908120ee20ac34583e11152271a3dbcf9b0b1a42240858fd10b720b8c84981a5293a1fd441f870f1d2600d4984470f8b721094224844b210241dc01e8d928217424c2c690891f3616e41718001034a10940858ff704623a4c224844b210241dc01e83e1074a20f4443870e8b1b3e6c17190930002069421281f71fa216347fb82311d261124225908120ee29f4366c5c5007a015c1f19159292916360d280011f3607dc7e89093084a096c76e858d1d2625a401a86a501ba29f22c6c1a50d9a0b8e8498001034a423c171858d1fee08cc53c458d8402423c7cd824b1d26095c7e8825b1dba16fc311839720ee1edc223868721010e5e01e930885c7424c8478001034a109470583970b1a3fdc11c8e93040642242d9868505c6080c844844703d642047e8869987d6226a2c6ce0b211e188c00081a5084a095c7e88699211216cc34282e30f6e3a4c015858d1dba037404a86a48d33080c00043979c163e6c1cb86991fa11ede223825b10e6420234cd093211e08cc7fb802f0b7e16349848edc8b1b096c0004397a11e3e6c119810b1fed0b8e70589f120ed042e12b8001834a1094811810b0e92163484083970d320b8c844869703de08147e8800120ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c58e8373179220641ae921f178d064607a8b5903222ecc4a4894310ae20c489191e51e920c7c5e4494983222ecc5d0800f178e2714379811d064a411440d874b05a62afc2e8804900524bfc0688b0a92872bb45ac419181ea04e45ac833b14920a2c21880c317420644891883110af2d644e2886310ae46f45e34857823a4cc22d3d0cb0b4e53cc56245a79fba169c4fa923b15c645d47ee863715ca4304446882f09aa25241ae867b06624d4408e87551036250c1508adb10ae2abc49995470b5e1d2c0c6839d05a6171c70c8ad0a04f0d6407a4fdd9fba432c57441138236044c00c4fdd9fba45d27f0c6131fea1ce27eec74f06ce06b47ee888d105e222c8c0819f12921e3c57289f5236603d48bd811d10361bcc99880a90e96218c31a8adb155e4cca7eec74f06ce06b40cf8ae50f1e43048cb8ae29c372a245c58b351712459456842278546386c11482271929386e67e822f19190d2ea208e1b045a0d2c8384fd5808e204c9604f31a0a21c948414c8b9e623f5411b8d711916403a7eacfe11faa1c947ee5025a0f63e4411f9018a02b054ca69807ca0272e0c7a88f17047e3ce278ec62f0b5d218e4318f1c83cb218c0f24ee590c63b924cdc863133524564318914961f218c58740d190c60342801c86320b53fe6431942094c3218c5304afb90c62bea67dc86319f529a64318a6893e3218c4f849c790c6271a3aac8630ea93fde43190f49737218c5cd4c1390c6304a61bc863186d077643181dc92c3218c4b0466d90c619b21a2c86306890d36431834c947f218c51f4ff590c646b2523c863148d3fce43191709fc7218c98f4fdf90c64672150c86305413f6643192848b2f218c2cb4bc190c62f022a4c8630a912e5e4318b96810b218c042460f90c6183a7ebc86320bd3f46431956c9f6f218c8e248d190c62342158c86305613ed643194488147218c05148c990c62322309c8630c251d1643187449f63218c9b147d790c61f5a07bc86301ed19ce43186728ddf218c3774fa790c64582094c86302513e1643191e883d3218c0f44f8390c643422d7c8630b5d00a643180289eff01a410d4f6d84524932798d03b1e62404a5c8cb911f6208bc8014b91849208dc7b64b5b96b62e44124824d1c99172e7bf8f930b96406a7bfcf7f0476092481d4f7f9f62090c7bf4f81845a3ee273ad03b2036093473a4f73846e3f627b7cf991f6a090c7c14f6590c614342838067222600a2590c8e5164228527aac53f0e71399e282850b1025395605b80b90331390e6829247188106664319285033132867b882471ccd21ce4398f9b1caa09347db4873994221cc8474ca18492091c7524b919f56091c74e4a2b807204421ebcc9f194215720b7c3d702de28ac2438491174128ae72183d787ae28ac2478493145d28ae1eb8a2b094e2e420b7cbb302de12745c94f53808246da5a2c523067e2d1219ac1c103860cd27a2c96d0b0d3d0e0e081bd27ad13d60d784f49e7b068c0c04f3790c607049cd4f35848e3db23a0c74111953cce17780f49e631c948204385921a0e1433042998f060a64586496f8e4a25ba796c1a303053ca686780f49c230f847084f27a8da06ca75ac2491f0926f675a89bd1fc608dc8214f25864a047437982ce823f324408f84cd0ae217da78ed045023a4d5c994881a9e37060c3a584491e3517de535818489b717dc26d41e586aa07948e1418d830a06343a546f583961bd21a4c86306913c6e2218c748eb719f44d54349869206843ad93ec9e27532c3e8895e95f70c8c57d4f11a5962e8a772c223161d009e1af80269d9f20c441b92312342521a71ac2891c6a339a75dc243045a3fbc7fa87251fcd3ad64de82290486402271cd3471c723edc11b8f729c7308bc124900893370d1c5cb49859336261432c89909c67124c2468b348d231a44818903b0d0e40f2348ce330d221a2c81f4e339c6640ca673cce70d1e1a548594e358d1a1a5c8564e299c52037c0738e809c533b3c0768e289c5f160c49a4d69846e3ad2678ccf11c46093475d4cf18492091c71743818a46123c185925483c70e041c181e317072e0c11d8f3c97073c541218f1a8b1b38e471d823b1c69078e2c681e2869f0d3c80748ad915a50dc6b4492f9dca2aaa467c8cf125e288c6788a48922b4d8c10e869d26c915162a28726919f233c48a8b8309322e82564c49d09462b22780c49115bd366e36d857c8ebb0d043ae90be98a7366c6be84d718a53ba604395369dcf09d48814edf8ac2157c0d34ce599ca27ca557c49d1dbd297e52f8aae89bb147c26e4ee588262a4a770c9e7001e27fa76fc4a715b53ace2e093089d63010c02082d281ff129c07f41218242557a37ac6f505a539262538e489ccb12445a54e5f838648fa530c35114c138ce3429034896b12d42034d99894217e48854b2786460b4a242c35f164d0dfe54d825d1b61078e1bf81e2804f009c7328db081e712140794431890e10c267dc76d1b311a0606e86808e7f011439f4b638602397a24bc4971c652c26269855c880316cc2004b03889633ea336c0170cd913b62b984ec939327244704afb94ee184c39c401981b2006498e4af5892a28320bfc12302fd2bb61458a488e3f430454f417f817205fa388cafb09122c22208c4a3093a2cb2092c1510e3e2202079c28f0166030c20880f3024a) (ReplayFast.packedGroup 6 0x4d142dd4877949240ca30bc61710ed2a4e95a8d1f012118460918117005112de30884b70ce21e049d54a8995122a645498dc2953308fc1218dc4951337ac6e6823b1c0929261248f7c8c232a2425b82710382181c308846f257229241974a8984b62a22549c2491bc12a263c0939294f708ec7d14a738476371a537c23b1f411636537858d04823342537c58d1e72091c78a4a61822e048c79b4a5d857e0cba524c2af0b5d278631280990441271604d8069005126e602b895f9b6a52b2159c607056525764978af70009251e5e98bd10ab917d668385f4928b3434687855c926313e46ce492f95ee367a48dc5e71e39244e3798b2688cf0a9c18782ca8847119c21147c180b6251a319c3d5029e18cc20b84af164a1f0402f8ea88f833aac0484633825e39ec03b863313721f043aa8bba8f832ca49198b168c6739bc3e09123246218ca46cc3291ea9230e1f483e11bed069e0d3808b093a121c5d5487981ce03846d0461781ca185a43bc95d01de29ca42fc49d034d217679d8e3d01be3aba42acc21093a2bd238fc8550e3e2c8242ac855142a127c0c84855893a126c50b471f8e3e1cd49098e4916811cd63488e65142d1c7e0c88b3f24261a4234fcf8515351a4e34984a709462b42349c9eb094227d20b1c16303651a463488b4909262852348c4a7091e2842336c28b051a27d2276c36523322e6c3b2864b09d90c5e3bd83168ccb040c014461795ee257406e8e728bbf0c8c30987348a3713e42688fe089b31a4471a869319cd12462f785ae88cb0a843a543ed8b6e0f842ee92c286ff1f34409945886a716dc1f48c1485ab455426c417f9caa060a0a1c17f14ba050c556893106a629ec4e78db104a627841568a9f05160dfc7728123030905fe0a18aad126205fc53d83ff15560b542cc859d0df2400c86c8a9303221584291857b13c2225c1458839237a3c0a16ac9e11262050c55682d507da06447e890d887db0b543278143155a11945cc42d582862ab41ff8aab05aa1dbc0c8807507da1d2c58d86db153e45e445a43ed85aa1d0c0a18aad07fe2aac3b7819113c201d449883ed1f0a19343b4833914da2a649098a8909463c6a1f6c17f14f6050c55683ff155606444f0828b00ea18ac321862910aa2a4c1f680bd01864e5c54c42d582862ab42b889310ec225140968f8482ff050c8a38aac82870b54248814314ba05fc53d923301ea47942ef883103661df414f8aaa85ab1d3c3a486350e8e1b6c248814314ba185c54482d5152629045558c1d153e0ed42b1839d1236214c6be8d7f10f203142ae885f09324ba216ac61715121d3c3a386db092205fc53d814314ba0cfc1d18191018a0a2c95f914f153e2aac16a851b18f603d230bc4910286297430b83a321c2064230bc491028629745498a41245e2aaa2efc14314ba4794445817f14f61d3c06281d90d3d124624885df09222a4c0a18a5d02fe1d3c0c88561246603d48e585190e3d177e2ba915f0286389a248c4910ade105c2ef88d909f215722efc4910322105c2b785df123a2a7a2efc14314ba05fc53d8b4d2182193c44584ef017a24b2248c14314ba05fc53d8a990922064455189e089232a643a78575248a0314544915f028629740bf8a7b15560b5433280f4828724c40a1819102933cf42ef8f2c828f185c46c41438922051c0a1835b126205247f98123241105260a480f50a0e05fc53d89e10aea15cc3a78a93285a13a4059888b111a460441792d522f61e3c9998635294912461ad89e1033a02f406c8a9909223b3c16a89e101ea05fc53d833d01a60d6c145837305f60bfc9a88331155619d43798bfb1e6e096c758866c8e3f14fc54f469f9556139438f417f92921a7c9bc82d501ea2aac0bf926714b91a7e9bc89490aea0d9c497417f926205fa16ac2d51e0514fe8eb84e50f1d1206a79848116c210dc0c89175033e285c56283a3168248cc2b088c2890310dc42e878f0902047442e878f03223f740c08185074614fc01986f3064a0b4c0e4854925824c4c282869e90bb452c917819110ba21843a390cb10ee45d4919807501ea2ba417f852321961b6c5a2936915b623742b08c5c90ef21dc5e548c3893a3ca243bd0cb15ce475c9198bc3271e03d2430cb4108262d7a42ed0cb0e8e18244fa86db24662b145748ae7051603d4291833d18f51d663ac90c090b31df460e43938de25194a29839282a31c040a840c58322453c0624481838606f408e8325059503164a48a1714a2293c06289130306060424089f50bbf0d6c0514481832203140c08105086e0cfc78989e0818b06440d181ad13ea278419f92c529961b6c3e8895f020a218406280f482a312041ce85630996177c878885910ba47ac43b8151118525267a381908ebb418c96a419183221d744a48ba106ce104c9178bc692931d745d0819106ce1dfc67649438e921d1c2d085a90c5617342d7475d83221d744e281ab23aa29bc0418a6882ff06840bf8a608ebb2a940c89379228e0d249b08bc717922b9407a83770eb9006600c89f0832348cc5ac819115ca0d6c92d8aa514920a2c07a813305fa27141978bfb04a60cc414e8ee5177a048c0c2837f17920cf440bc81710ad0dfe1ad833117f63b9402580b902464d442b9867b004a0a8449c850506fe390a42bc33d27dd064607a819116b22a9417e833b1492)) (q (ReplayFast.packedGroup 6 0x1e0c1518281045234fa140c18507aa1e5c62387b70b7600ec42387b1037a133428184f901160a042028d43131a039c61342818f06012404983d515ea4bac2e889cb184e26dc14081ef17b11e5e0c2878304520a8a3c1c0931265069e0d38d8c8127024c0c28783037a01242248797041207c41018af5013a2b8c1388a5d0e9521164988d4d19fa25f46a9868902851e5e3c18449009206f4269850309f210241008af5013a5554014409385921d2c15e82c305921e0c0de84d10a0613e4224809308123ec44a8862b0b83245415140938a0a0b2416188450f06112415e804d084a0f540de84d3041207bc04382010052024c48a82a314c22bdc5938d051a3233e467a8d0d0b8200dc36887250f2e0e92593c2411a7e355c61385c101be449a57bc5050a0e0bd46068c0517fe2fe45fe8bf318122fac2e082d90e4a27041478a08922b2454600822917f1245611a822b19f91e0e28184f9080a0824201438f964e319a14ccaf7046a2d22141c22f17dd085614a829906360854a3b937e842b0a0ca28831b053218ac3c1864d0506060c2e385a917e206140d5838f03820df410a832f0202087434e891525692a866578db8842b004c05080a52232157428185c7042a4bf413783a12b191e0e3c18cb285330a5414193d70ba22be414c864d1542333411a822b19fa1f32666c299052a0a0c9eb85d10c9a2be46668bf90f993336141829527ae174414c8aa10c9a2be41148c010f992a8614c829505064f5c2e8864d15f20a8c3e6429985060a6254ec3470661296e54e8a5b00ea2a8251aca350f8e042a659c28328a132be5fc823b17dd32966528caf048e09047ba4ca59cd639fc11d8e44994740641238f7c994308ec7254c899fda376480c4bd397a6333262ecc3d1a8a350c3e64bd3994208d41178e52871332ac11d8d1c85070c6c14143798a0a142c60e4283868e0a5462e837907120e1c6448bd30ba2012497f828299130de40be947705a531761bc8c5d052a3224a3b83471685322662e86a3052a0de4644837d17a601241414c89852a1bf262ec74706f31d0c1bc937e987b30843e68d0b04523382610c2a3045234221bcc74318420de49a44c379aba0a8c1178caa98431d0c8c14283a5d60a0a1c2c3850e862f4e14a8bd3070a4f5c1138bed1faa0b4a60ec7cd102619325e9c29527ae0e141138bed1faa0e0c0c04b9b898a2e6a18ec31d14d12f46202820f08052bde57b8e7e9793414411c8e7e955f2abc6f9497587d222c4018897491870fac4619056978f0b243a54bc3a262517a5dec3cb0c212eee4f7848f13e5035e1e780d708ed2ece7978f4d045e3c625d5c5751291061e0268049030d2ea67d48249214d2b8e283850309a62b8a27ec4fd0a0201b25d0d04d20ba09247c441d185ba07441834b919d862ea41248b90973705bc540ca81173608dc1248f6a97373ffc1178faa9733370411b8dcc972335a47614b599d3a08d47ff4b299c7e2ca21f6c03d07d92c9e1178c5494d329a40c14ad99b262b6411a8b2696933d9c72e82471fcd2d16802908b045e3eca59fc0a31e792ca67128e23045e38aa593c22f1c9d2c9631491e70e8d2c863c681af063632ca58dcb9118792c5e4b68584961708dc7524af79cba08bc7224ad99e6a398a4e2ccf11949258e01080150175254e0688952906f0cf41b98831106e46048d093d322f5246e3a48c851fa921ee0c08d01030503de3b580f70e8d1e8e3838c888e9b15843a641d58f4607520a8c13902a10fb634583ec8a37397c28d453fa57e14fa436c1c11dc90d4e01883528eef06fc4e247278382246a37ac3230de9048619081208a9f01246db454d83861b542d7453796064a7c55e45298a6a30da25bc33f08610e4e7ef874881630c5c0ad80b10f024c8c2b6828b0e921aec31f8d1d1272316c586431782b61e04096c58509f24c8c2b687470aba04b43bb89391a05056e3c084b70e8e0ccc15f8297073105461c9854f0a9a1c9a058c78123c205449918575016227ac50e800f24a6289a058c7810162475c04540b1a4a61e0418b91e1264614dc0588cd924224b12058c781062e494c26591e12646135473c853702b605442ba907701620c0c770830d20b102c6504830d016241620adc12f0a521e0417e90bf0726216c3ea83c102b60f641ef83dd19522b6485245378f02478499184d51cf2494c18b815113da27dc1ce830320ee416414b874710f640ba1c9c5690e0e220485f4317a3c205448a58569264615d467189d713a2453429b83170726276c4e9808b07821c1c09c8963217d13863c081519e7a3cb402381a32646457428092eb032d03c679680a9034644144369323141e286450685270f02138494780f1285e27545088a1b02a2022a00bc013002d2bd61518af5045208dc6884af599fa08b46a64017802e00547884aed9d8a377c072901090eb0124021887494e729cc6f24ae58a6a0d5446492c926a249fc61b4ae380da00a2557cdfb046e3752556cd5f155a3d9c1248fe8955b08bc11b8f8a9557261c6468aa59946090c64a4987930e08ec1248d10930f353411f8cfc92bb261c1518d4d046632521d6c441075a3eda43cce291cd63b14070901090bb217443c8e2101da3a9a43cc0e725ed185e30b800512ba21e46d54a9f801e0eca54cc9f90102294a497c61705c221e44978daa9493) (q (ReplayFast.packedGroup 6 0x1d445a8cef01150d260c081831906246a18cc78f190632143ae400b834e277c67180b100160dbc0a14281834e27448a7825313be022c2af85192466472c4e941a791e60d244ea831906b64d4423e8143034e0a344e9833d08ee0a044f191810f46276c06c819d0a02144c3798afa88fb494c1a489d513c611f419e91b513a511f61a489d50632148c74c839f08ee46d44e988af2ac2090c12086db07e648541298be113b2022c64089da88ef0d244ea83191d320d6c1b982ff231a274a233c8f306ca3f443b4436f93be23cc1b789e507fb1dbc4b0436f851a276c4ef83190cb22744385914f1e7e278a005c9df0ada105c257855d0a0649e4881836f04ea09a44eb822709ea002a1b7c9df095e0c644e8874f01620314146929113c60cfc2fc85271e7e444218cc9df11e605220d3c1a72392277a140c88b0d060d9c3a790c1037714fc04541a791e651b492b80d313b602f4066848f026e0c2c045888b0b2e387c4f1414b80be00a20a0c14126260a9c23381ef063100ee0cf81ab02ea06f42ad84d1099a140c045814b02ca06144c681a7037600ec6228c4118a2303c1b785d51582030c5a3847d0cfa19dc2d741bb837a263402181750126134c67e8d5d184e039c6a1899f016e02fe04180288077069c266808b029605940c281bd131a02a4037819f035a053c0ba8093227a0a046828d19183e00ec08887c7017e2b8456684a3299902fe2668093227a05d4682803b072202fc15f8cf4817f06ec07e80be850306f4266814b02ca06144c6819f035a06ac1fe828106de2b045a88075057e3c945aa43fd899a022c0ba892507fa11241218d3487fb13340458175124a024c1fe41a7899a022c0a58165030a06f44c6814f02ea024c89e81a71a56311449287e1084a0ff64cf8d38834f1b6c0a5816502ea069c6208281188d069e266808b029605940c286db037a26340a78175012644f40d382811a0a00ec3f08111084a1f3c42389c31a12267c68e4281899a052c0cf81ad035614141b78ac116a201d45aa82091ea9069e0ba84cd012644f467e8d3f1aba309c3f080e7084a267c6a1417584020ff40ff817507fa11dc1018049037a05f426781a7046e0a8c12b809d04b62b8a0d3c3fd08ee05f410181a7050207fc2668093227a35e469a8d9117ce313c1f481531509133e14081ff099a024c89e8d3f17b225f46a383e9150911de0d38bc703010ff60c28bc7034f0ff435a85050d72140c2ad86bb0d4e11d44dd8281099a024c89e81bd09a207ac2f78c13034d0ff61fe858b08ee06140ff820117aa1334049913d1a560a0410181eb099e34cc65a8d2f1186022c5be849f1109162e0ff820112620a042668093227a2a140a181850406133c04584a51b0200141f48d7488ef08040de855b09a6140c0c28049099e162c37080d108ed1b860f580490402024c0de911d016e24ec57146d184ca0cc22c5cc4d02a60012267c5d10126156c28184490a9e1aec3f2930687370ff40c2428187fa0e6c10085d1037a13442818505030a012410181eb050217bc26785af06660afc2c5428184ba1f9419880b70501162e1fe8185073607ac0248201099a024c89e81bd0ab6140c5d8862704ca2b8c23e93570b161ae4629458b899a024c89e84c3223a35d462684d71b150ff615e94db12110e6ea78950085030994571414b823a24c2049c14b0736002c26683fd058a175c26882c90b160afc30d820309ea1c9c422828101263442140c24305010e6e0a5800b00a2133447081bd05920e6a0a5c14b040e002c028814b099a23840de82c30735162e28184cd09f2002c4e484f50c1a133a0a5c00b099a052c26888e1037a183480144f5899a0a8c57a8abd1229052e0a582bd0016014426688e1037a0e6e26984f9030a4d5c2238ee9005105c6135893e829705c4144800b00a2133447081bd09a6141427c839b15ea1cdc14082431a4a34846008447013a350c014869502963ba430d81f101ea0b6465c439b80160b3c082850502e20a2402884cd11c20e6c0de84d30a06141c27c8abd088a245415184cf0c1a102c77481ef00523cdc17a90e90b161b4489684f505b234841208bfc8da334941208bfe8b171ed45f944f581ea0a34147808b140227ec27a88952a7d0a06005828900a2133447085d7037a1344269850509f234d46918af50e6e302c223809d0052052c774861b03e21c9c662881f103905c600584cd0a0613e40b889c90e9505c6005872d07aa133468c8cf919ea34443688abd122a0a8c26785db0c1a343439285b50bfe450c3704093801618d402884cd11c2175c0de84d109a6141427c8af50e6e2fe4223809d1a1200a40a58ee90c3607c4393858b02e23452005c00b057a0b24161850309f2024c4a882808127141427c800b05860b243cb87390a06100c2048783122a0a8c15e804d0126134c0e5955503de3cdc57b87371086133a39bc7b10e6e33f23d8c241049a34423cbc783122a0a8c00582c90126140c27c8209080a1ec43a547838a0613e43cb800b012605f449986fc8017002c15f81850f060cca421c9cb0bdd1ec6359945a80171ec400581850f060a8c68c82291aad1ec628184f90f2f080c140c2010811002e1ea82811c86310468285bb007620f442187f70f963104088810f001603f467a82b719f225dc10481ef1a1a523c6584281830a) (ReplayFast.packedGroup 6 0x26fc1a381af0aba0cbc00a803f2a8e1cec1d1841717760d2200ac1a1035606bc1448763121a0ef44df822508ba4d7c8768213043a09bc3c183490e764b3c00a84c9029a3ec436b83f6862b0a3c0c981a1035e292c67282890ec60ef40c9920d05121d8c1de89bf062a4b3c1a4431585121d8c1de86970f06172c2f3914721fd064e1448763137e0ef40c98315259e19a41a4832703220a34348432785121d8c4df8193062a0ef44868327259e0d24334809d06ba23d40be920908ba0e8c39a866d1fb20ab47f1432783261e3c3a4419385121d8c48683bd137e02740be845d0aea3cf48c387a309ee050c19380c5051602345628b5f241204bc29587010aaa03d41a08f7904e209cc49692cf0ca62d2c1a4845b08b2064a2aacac5044a232493f802926822d2c2b38b350a6a155457285290da6254a18ac2890ec62434112845d0f6a0d7418a90f324423e123dac28908ba24343c78942893b06bc0d0819100ea27d2046c7c7051226fc48693a12a8e2a2414580ef0692127402587b527ea023410e826b04da0c6c0ce8b5f1682290456247c7851226fc4869547151203bc1a487b52742012c22e92270b06250a3dac289137e2434aa38a89051612743b183bd08ba15743188fb1137e05f45fa449d82fa132486d918700ee050a193c289137e24345288c7f16c206ac0d0894902862ba403a83a31796551c5d383271512127410e80770692187486d46538ca608fc1218f968f071a5434786528ecb000412195428ec7261c5524653a11608ec7d9457d87d2178423e85fe8af3028404d893c8a3f15b4a7b44f7851e0a34051445d837a07044864433920615721a4d02510ee090c11d8faa8377328c73941ad9c662d2c2528b2e826b1d943b186271f09028e09a808b09ca04d40458a19014606b48b941418e961d1c7ef878e826b050440e8134828304d408e814103760bce0d68a1883770a9c187896b06aa0bca078c349086615d407881ba88674c8c0dd8349a27e1ed209ac7b50147094c04584f7143206ec051916d026903c650a80f1145906ee3e78433141e117450c817f0692028c0dd445d943206b43c181a302fd10ce50c8433035a13dc0dd443394321f3c50b81a702fe491450685f90a56286c38081471422122c22e8a651e350d262ba91c9145a457c42c913f09ee022a0bfca1702fe27ec38181a7060204cc50a82530116157c6cc8a0d0692061405490c117be2234447806f105e216c3ea9223219a05642f886db09ae1d2c31a951708fe11242198a0e86932854129808b034e0c04099852b020a4e8a0bfc17f06b2286a0bfc71d142e1d3c3c787010e9e28540d389010e921d1c36d83490ae646d44fd830119ba283c462835b058205fc0c284f710261334045434983660d2209ac9e914361c741d98135142a499c15389fa826b27a438e81a714360ecc50a813506720cba27bca1b0f6a28640d3857d13d206cc1d98a170fa6147c18095350af22c8c8f281510212017446987d1219a194c3cd807b09ee26ca2bec7b51432069c50d85690996068c50a855f2182222c447885b0faa1f1c8da89fb0afa488c29981590f361b6c2f88a0d020a01bc3a583f32a2e06123e3c1a70f6a28640d18a150abe1e3c8da87471b3627ea051c81d0f8e27ec40f89e91202028a40fca19034e0c040998a1b0e0e06240bb8a15145a0ecc9228a17141a24840a38a10903b1f1c3e7ca1922ea06b60cf81ad13d201d450a47c78f6a44fc50a85191436157c4fd90cb239627a23dac1a712021ed48af8a1507fe48cc50d89fb02ee27a4051c35b01451ed68a781b30f6323141ad87b1055a0cc40c2886d0092244a3d8c8c506b60404198812310d9066e1af91d11eca066a094c8d702511e8e3b787488f2f3b642138ed28f0727a45208a188e7303445fb473786ba0cc2396cb450b2e08dc1248f708e3314f4203840b0a1229aa38bc7cd102624e21d9c4e1264615d41d947139a2e2e64124822f1bb50ece0d38a2d01622a641d9470b836622b2370d0811f5e091c75146a78d8621ca34fc1c1044a1a7a33bcf6304923f4a214c4470851079e453908e837f06fc0f38fb68bdf368c11a8dd48b2f34f45a2458b9ab60b4a14cc299199d15fea46874a8823104461544eda606128c7ae44cf899e13b411c824d1fcd13b672e82371791133e7f48e83046a414223ec3e9114a22a441f87af116202cc4494477a1062214838446795622bba1b7c02f26110d8e0d3812f0266279a174caa11b7209041238c8c85032cfc79641a7834e275400589e505021db40a1828d0ed6278c3b789df11e60dbc4e881d913a60d8c174864f13b6123ca0d863506ef3f443a5436f834e275400589e505021db40a1828d0ed6278c3b789df0a4623cc01289db091e15fc447885b06ca1b6cab089d30e32119a1b2c02506ca15c43a586352836193c3b4932d0a0a1c4c38b80cd0aba400ca0040a38306028c0c04281834e275400589e511e60a044f1836f13be2f944e981d913a213b43a4436f8502002c4f288f30aea25843b88ce28503002c4f288f301ed069e005914713c9002e0d389d100162754140836f00ea278c3bf8749074608521b7c00b13aa0d1caab800b06ee2752140c00b13aa3d1c4ef400b86ce069c4e8874f0502278c005857500ea0604082831906920dbc36d874b242a1ae443d86fc86df)))) (q (q (ReplayFast.packedGroup 6 0xbf43c9454d8b9215323f9d08306a641c422381cc8f530b24846473d80ae1fca2c9c3e511c21edc39e41f983f23f2a0e6c06f210607342f083532236086c83887fd07ca22241ea82c50bfa16d484643b987aa0fa41dc9070862301e43d487af0fee1ee4443880d293a00242c982931f960cfc1359066822b0c4430d8d6d2256030408a879c914f0b745ab48a585ba17845a7489584da3f2a43bd23b011506ee0dd94348957022c45a84aa86f30b241bc88738e8651421bfcadf22ca2ee20ddc1bb0476090472643798b9a0dfc1bc8627842a19321bcc2c9088605f41bc446f97da089c7ea437f8e86192402382c9139908561bf8181008e18a44b682150c86189c315863f1a623f5405d92eb123a140c151837b21de2af411384c308de153c1178ca7190e305ca4e87f50d9e27822a7cc951a7e309c6a98bbf197111be0fb81f508110dfe10a86430c52189c315863f1a621f34151837b06fe0e842c18cab045e35721bfc6d1044d0dee28186270a9e024c54842158c8618a4313862b0c7e08542b6846f08ea0dec1bf809302ea447462e447582fa3d121bdc37b0c4e18a410a846f0ada190c315863f257e2af488e85350b0a1c5c47e8503044e082c202437b8c5218ac1eb8df106f61f3210ac6290c4e11d499a8643042a18ac019929f157a1c5c4b6850301262f4411344758c860854314863f0066233c579863f0c86085423a8033119e18ac3e68175187911d623a86430c7e18a42cd82150c5600cc4678c1d07ae08bc15144758c8618fc31482150066233c579446f88f211bc23a486d8a122c243ce48599f5e42041179000908f360c76348438b921534197481f808e02ea1c1c38301ad207614b90128fc306f417c47d3852e26fa3e8c6bf10e51f3e00087cf2012093473447cf846a2c2a0a5c03f0136052a02cc57300b1108e21e842280b301640ce47c79f7a3efc2c18f1e8f6f13fc99b47b5849200bc76a93091f8d1e3683e82491f591e0e7828ef11e1220047854765813a157496788fe8ec73bbc77c822f1e191d1653b85ae8dcf35ac5ac824d046e3982351ca971b91177e32186e70de6177a1f6c3ed1c1e425c1f4909c87db0fb470683eb21310fb61f18e1080cb01940c04213807a4aba032d547084a035c032825d0402082c107821329b2112c224881318fa31dc6378c5507da31ca109c06504b20cbc065c2c10e95019606b80cb00ca404c16480d701961d2c032c09d2a8e0704315844304e6399c109806506f208242e8940900663eda1bccc570aba315462f823b18cd084e0e08610819702740e0861100be018c0e09547050a089406586a30e86112422180d70c960de44b6858716ce2bec18c40cb9212404a064c21318bd0026064800901950c76041831c8e6b1e345d546d79852090c61846d397ce090c5ec469d8d7a131a348cfdb046e4062346c243046e3bca336c2291bb5151677b82291dfd142e80e90830d1a422a1c3cc8b070e3aec7b68f30870f35c41218229200d0d2e1a5908c869b3f6c11a8e72863718c42ae421398f2090c63341e383c64d7206bc295068e0c6c1c3401b83c6085415f82bd01ae1d140f18215057a151418d80d705520aac02485d1003606041be864303d1035e2a281e30ba20d341bc82bd042a06040d7837d016e0afc27384490896110c024842503860a541b3877f0a16176c1098c1d1612024c014805303c2035c3168827066e1edc67e8d43011629d414781908c5b1e6442081d3197e30e41d48cc68427176c10a844312da0af40c081ab034206bc27384490896012418d842506ce14240ed82130cda525c201821b1526017c029862d066e209c3cc884103a630ec66483a9198118b667f8c33185218b46a2466d83b614242ed836728120824156899b00a619b43488add128e2f345eb8be905ba1a3c07a46918d22074c3fa8825066e530c69346919876054c65b421394b6069c0a1828f042519b66b78d29189635945ee857d82a61f82285c1c3055e3e0a1a6c1e3042a151405b80490ba2070c35886a30cda15f4285850928120abc1a6466d8c82141426984d108b200a40f0834c8afb085440985448acf0a8c3db82291c8515160f18385857a0612109cc431a36135c68341e3852a078c1098743137d084e0f187430a8a06ac0d0838306fa0e1404e81e30daa0a545558213017219a41568b970ace51ec03182850d3a17243934567842602e414a854506fa0ab45cb838326bd084e2a28385044a078caa385670b9215342f682950706084a2b3c545052a0e141c194f48a8b0a540f187432025078e1c28545030a04040f14545852a15f42a285668afb0e0ca7541e385f2078c315821503860a541748183030a50a4334913721f20df41c18123172e1554157857d0b8e1c9c2d785ed050a51ec9af457d852a060c1c194f30d39159e19583868aab027494e45478a8e4e022a2c2b90301078e0f185448a8f3dbc124823f2041151614a890d137e0cac5a1449d8b6e15f2248c525163d116628184d109210fde292896486831cd43488190864f10944424315a19e151c2a2421d898e19a426441938c3a33ca0a6c02b00f102361ad8bfb10da0cc200ac2890ec60ef44df8193035e068400a8191029a02341d1855d087a105c7808348829b12745274015832600541c18764802b064c0d0828f062a0a243b1890d077a) (q (ReplayFast.packedGroup 6 0x24fc0218d4d1aa21cea093c009006a407410490830bba08140f790511f9600e476c8127211a1b9445187f729562aa2093c0090412420c102905103de3f2c2ee82c91e160afc8238a4505b20c1201cc00929221fd43fe912f11121b9484682c91e160afc82382d90cc500d600480350402381201acf51001200e412b8fcb0406420c0939071085201442eb8e8d006a0ee40fc40358072049c83884291d1a095c7e5842504b600d20fcc25b1306037476c4127801200e4101908304ae3f2c193800900720a54101908307d216dc0ff82571f96178c23f81bd0c9e24cc746849d08fa1c7479885fd211e535c84686831c5e13143c785d504b609641e3841d1f0a544a01cc00903fe080410181eb20a238148418fcb0786015ca5687fb0ffa1ebc4448039024e41c42db83e90bfe2ad479887a91e15049e00480510bae22641dc8ab5024e3c2a01cc0091fe2080470281eb1f9652b43fa86cf040618942128477088e3a3404b8220806b1a9476c40099aa2353401a8039137e0024702810d807e1cea004c1f91f96002401c89bf006a3e54017810c83f3002401c81f584da2432095c47f29ad00e67ca80391c0a00bc01a800904c2096c7e589b5021b52b43fa87e9079e01ee223804580964baa01cc039041e420a01cc0090416414401a8f9504ca07d4833825b1f9626d43ca809b007e02ec3fa84470fd2084c838403580f6381401a820b00f6381401a81f9001241ec03d8e05006a40744df868f04223e5484185b9007e15e46a68d51072a4b641ea80bb084a1a845359070806b01ec70290511f2a35346a880351e1600e40958045021a06d42e29071041e29ac4df410d801209b47e58f950fce1fdc171404582563e5401a8f0b0072002403d8e0500be41ec327908312ce16e42ee92af0fda1fc416987cb111217f41ea83e120e201142e983bb25be3cdc26a814f01f20432095cf95006a3c2c01c8867001201ec702907b0c9e26d401f814b01f2094484189670b72177495787ed0fe20b4c3e588890bfa0f541f092d920e2053c2e983bb09aa043201ad05100f63814095908306221f9c128807b1c0a0104004805f04da3cdc7e580f90202411c16c83b70fea00d48978590862304ac841807b1c0a00248288f950fee09441368fcb05c71e545544251841e2432095c00900f6381483d8f950be216e42ee868b006a1fc444485fb0bfa3cc4095908c806b017c7ca81b5006a3a340be8a610cc104ae1ea83e109be41c203dc07b203a41ec004812b04b63e5400482611f9600bc7f889b500f20b7c106905080f352b43fd87af0c4a015c03e8079091a1294465412b9f2a00bc83d864f2106259c2dc85dd07d64fe203dc06f00120a24486941f00120a244868895051226fc7ca907b01de00bc6a68d5113720f8c17140099f2a01ec095890d00123814017825103cb407483d8ed901c635346a8831105be41440f28fcb13720fac1f1908305c741c440782e283cb407476c8d4d1aa229ac0f24311a0f61a3c22d80e300aa0c42128ced9025640740048e0501c63e54017805500f62434128814f00f21eac3f48429079f306c83842519db204ac80e80091c0a038c7ca802f00f624340d3842920e2171416f905104a21e4a16fc1531e1605f47a842518256407476c80091c0a01ec486842903cb41c41b581fb21050026095807b001200fc0f2400984a201ec095890d203a117476c864f20f61b1c073845b2a8e1f749918a390012186416f8a3d14d204f403a89ee80133b64095901d20f6039c327807b121a094436395470fba116c9918a390d92014c0318fcb292a1fec30c87bd147a019403a800885bf00fc30d809084a301ec01f812b203a3b64327825120f6039c22d868f1476440423d87dd119e0f3c29c809084a301ec01f812b03cb243404e8d4d1aa24b3c05d412b8c9e1b04702807b051202a476c8f951a96353c105873f03ea083c828907b12ce3f2c8418b9d00b616e431288f113ba3fc412885270e461c941f083db0382200c424908d20e20a5c09582df0ba6079407a473f8d82381403d8ed91f2a083c84181f50b723f2c3e08abf0e7e1eea3e0ced91f9601ec7ca84470f770e5c83846c180de01ec7028ed9052a1b04072907b1f2a00bc3dd81f70d5e3f2c5da90708f773e5476c807b1c0a0a5436080e51ea205f4785907b005e015484185b90f7607cc8288153036a40543f683d507d21f2c8388a2b09aa262a3ddcf95210616e4702802f0f263b62360cf95005e3b6403d908f0d821eec3e0805504ae3f2ca4e87fb0f5e1ef403c8009029e06240d98f508f8300bc02a845708b641ec3618429098e131483883d5084a1faa3ddcf95005e3b6402a807b1fe21f0421287bb08ae116c83d86c3088e131c83883d50fd7171495947bb81323e5401780550f751f0676c8ff101323e540178055101a1eee3e080c71f961eec0fb87eb255e420a406c45708b62e6c361907a8d8310dc0d38f5102fa5304785815320a208340f99083129a3f2a070c1af1ea101ee76c8f951d1a26fc4da80e1101a221c70286c100aa037401a809504ae3f2c3e0949d08ae1fec3d7807b07aa130c21286a4910f26fc107880d936a26fc12b8f95210616e474680350f274c247e540e19db241ec74680e1012a41ec76c894b04ae3f2a03fc0f507d601fc17f830123fe0a4a03fc07f0c02) (ReplayFast.packedGroup 6 0x1e3a03fc003211601ee335846480f3000c845908f031206cc03c90670ebe003480e84f709021aa484186ad20f600e4051827d04f209cc76c8fcb1fe224fc04c817d1e1601ec4a694911c0a1fd43fe81690d9e222411090510b1e0bfc53e407b8006422c03c906704fa3b641398ff10132003401c908f04f23f2c02d81cf0ff61ef406384570fea44bc0c4893f02fa3c2c0d986ad0d5241ec841894d1c0a01ec502808f09060e8c388407b82c205a4001908b0cd609cc49f817d1e16243413c803900f6143c1e982f519220afc1a5808a80f705ac001908b1a9a354428a82ed0e2a411c1fd80fd25a2423203cc1890366003480e908f0072000c845807b00f201fc1b6833f20a219bc0b3816902da02b4505407f81461dcc179407b831206cc01c833b294a0bca03cc079051a0cfc3a88a5080f3385c051403980f2003480e807f1db2038c702800321160254104908300f6423c3568039051e0a2c0f78fcb29221ff444480b509922d041ea84130c0102d604a800d203a01fc76c80e31c0a00e4001908b00f201ec84786ad03de3f2c14782092106037c7468425088e41c42db89c10d421c741ea8af10f1d0256006901d00fe3b6406f8e8d00f2000c8458d4d1aa2243404e84230ab901fe001908b04ea000c845807b00f2423c35693e3001a35346a892cf127d01ee0958079801a407422e8003211635346a8907b01da039c0778e8d1db238147a8809b007e01e421b81a325b243eca3d853504ea19f42388473121a082420185d71f6d01e6006901d051e000c845800d203a41ec0738ed901de381413e8079040a09d44864079a0a2003480e907b1ea203b4746817d211e039c76c845d01de38140a5805f0072000c8458d4d1aa2419c1b680790d52420c338949309da49cc13a827b07aa24347e582dd0bc244e43fe88890c020afc1c34079868211c42ae4039801a407422e800321160a3c01c8275121a24fc04d8f51034205f403c908f20f60e0c1be80ef20a2419c70281ef029651ec7e5867105ba051407a40798006422c236809b29e60684847947b0d5a0e0c702814305be414201cc00d203a35346a88ed901c6039c06f8e0520f60434746402b886e050a006c0032116002612e89ae80070024001800d03d601e2006c003001207ac006802b20390036001800d0012193c0f886c68057003483d868f000600240f781ed03e2075c702905100fe420a001c00d20f600243278fcb00564074347807900723814a5687a50ff61ff443888890006419c1b69051040e420c36381cd07d6227c4a694a1084a101c1d585b50955000e001800d20f63f2c015901d0d1e01e401c8e050f4a0d9c004864f04e23fc449f8c9d12f21d3c03d80c50aea3d44240882280f706f436386070aae1192001c0391c0a3f2c0158079001a41ec80e868f1db22e744a58625000602547f881e51d1900e67e5802b00f24074006907b0d1e002410482052106414405a906700f600e476c407b80f6250205ac36d114d01ee02f864f001a002410486c700f241ec80e868f1a9a026c4bc8199142e0db48338f51032a19a406d4079a03a003483d80090c9e03b407380ef051621d47468ed91c0a3d4404d897900be08240cc86c70e3e14e40d18d9525b100ae03d802b1c0a003483d80090406420c86383eb00f23b645ce894b0b1e000c60a4079801a41ec0158e050012080c84183eb00f601e44c18e8c80f3002403d802b1c0a003483d81ff20a2096c16f8ff1034e01e408e802d1e1501ee0158e05001a41ec00480eb01ca3a3476c8f5102fa096c78581ff1fe200b4828803582a601e2015c20100110036004802b1f9607c484181271c0a00d480e800d01c63b640748e8d12f201ec2129071116216dc1f485e48057049c7028035203a00340748e8d01c63b640048f51295a1fd43e4883f12f201ec0be842520e23c2c23b83a9040e423482882bf0216411a006cf510356049c7028035203a11fc004864f001a028c08781f1016a3f2c74687a500561a0c39e89b9211e535c0a783d503661a74264881508d64e62087c0a30a16285c3b686c4816b00240f8810f1f95003601a901d051a00d480e800d20a20db4833847f1ea2535c84781ab024e381400480b50d7a07c47e594ad00ae1fec3d7810f1d1a05340a782fd06c206ca087c00d20a23d440938e050d5e05f48388f0b0062054c39e40b5806a4074006905106da419c0938e052106086c13b8ed906d641c40b8844724e20fe2006c1271c0a00d4004864f040e07b4841850b1f960d4ca5690710fea1fec20687c90f5e1fcc0e68e8d084a0b0c0158893016a3c2c1ea800d227a135408741ab9ea253cc0938e05006a407400481a1211e0e0c82881ab035e07e40748e8d013601ec4bc82df20e210940a186bd0962420c06d805312e907e60d781ab211e0e0c82894f306ce049c7028035203a069c3d281531f963c2c136817d127d06be847838320a20df4a7981271c0a00d480e8009051e069c0a989091e1506ae01a901d035e423c1be838320a253cc1b381271c0a00243278ed901c6069c0a98f0b059205f48468e8d03560a4c28581f1050906ae04a81271c0a00d480e80e300aa423c40588090f221eb43dc86e52312031c84183d508ae1a720ccc043037a026c4bc81ab242651ec1a881a1033106ae96c81ab0639049e0048035024e))) (q (ReplayFast.packedGroup 6 0x9fe80c8de107c6405a13ecdff085a369213dc03f008626fa13cd02301d23a4a13bd0771c160f8c84042678ed65372128c3cd0eb508d60a98f3902fa3bea109c5010a262bea0d5c01b067208d400d81ab031206cc19f833b06724634505821327b106ae19f833b067245d40c483a303560c3c08e90b88427006c145833916f606241098251074606cc1a28b5c84a3006c0c083190c92485414b82c91705084e12883a30425094600d8339046b46345ae421380360c6414b8f3883f3015c4ba415f82be06120f6c2dd05ae3f020f1c0bf0385006e00d81e30f8507a6160832e838707a40ccc19903863e6a0ccc1992a8507a681181992085079675c82491dc5077e1bc818481af000c84486852125006e1a3934914ba006a00fc28f24f5006e00f80d702fa0e0c167801b0e95075e2fa8947188215f467c41cd8c263fd446c401f8f86007c1c2832e838708fc00141af835e000c77a822d1df506c60d8866d1bd506c611b82431ba506be346854483572cac03a8ab88217042ca6a8ab483433a2c1228e748333090c75a41959d9608dc75f4145828a05b63768746828b3e0c3a4401f86fa035a00cca9d0032007c379816d1cbe05142ef416d8646007a0a2c145003e1bcc169811d0efa04543854145803e1bcc00c864b0c860be422183230a36157206fd0791ffa08bc7d4401f828a037c00f816c82ff05f40d9832111f9031e11380c682e30e3c151416d803250ec22182f9186e15720a2c145287605140878018828b006407880e6822b0d6c19840f19e7a3cb4224844308e9039e08a80190e86192c32180df05f203c42248443183a399c4b682270b0e05f416980e7041a07cc22c40f185f200640a2876f02da48dc9eb80f10e86192c32180df21f2268c198833319a6099415682af0a523fdc0a68171057206120b8c0df05320b4c30883d11096169417e830301ea282455b8633160905b608a814501e200643a1864305f2075c1868e5f05a60b347eb92370e364f5c0b6826505d618441e8806d041e077a0b6c2870f42036a08ac115135e4f5a08ac115135e089a08ac2f910260062078c0f1082e00643a182f9022a2c240b6910304d211bc07380b901a105b617c84171245045620b82f9028a1572078c41705f2248c4d540198032105c4ae80c785f2157200cc0190de626d4191858a803338e406f8019003f1cdc3c7401d8eea038200cc0df0f46007c00e890d136a02dc05c81a3018e2c5400c89850e59007600f8661136a02e405b87a301e2243471c895d01be160c0be81150b0206b400e8b9101ca1c4c105808710ce0b2c1568028803b0be4a4988a1003a3ba496e92971f61007e3a5895d136a0be437c86ed003e12e4922853502fa157453581710832219c2d78fb11979007e48680df136a02e405b843702da068c063801f058e167c00c416d8db610dc3d185751c72037c0b680c5034e198408a8171155a0c0c51e848b144d05c615d833282db10dc71c80df02da05c42d281150cc105c63d1890d0512198408a84a509262ddc5bc8acb0606195a0b6c4370f4638e4486828901be050c70d8661022a12345dc8bb7258a2b7a06fc64901bd05ae21b83290f1d05a6a328d3b0f1d058670a80e5165105360d680a2829702dc05c8018828b0a8c4cb8235050504ae1e68dbc824f15741988503279504562b685831502334c221810d0e2d043e2248443162d04366f883d681cf070c16840e19f0a1da206ac0d50ce6235206fc2971219031e6df826527d102fea2883990c56070405f80c703b628fa063c0c7282a18ac0e08a3e818f1accaa38216817f514422484430c8e19041cc81c1195a50547db40b587123572056c1c10aba09c45714099813202b41f18ddd045237b2056d02f04523fea04cd0390452400203dcb21086e02643bc807a81331d2404c80a309c202c4991857524a601fa04cc4e1119a19bc67d82971405025602d8d8680f315c448f876880730d7c4e34017a08a02fa006ce5704723ee2001c00d000601e4006801706ce10dc0018039211e01ee3c383b2802f000c341800d0072005c0788735211d005e00b80038006422c03d8267203a00342ba80390f460314847878509ed01fe5298a9f13f101ee00687a3001a15d401c80032116031403d833104ba13dc80e407b81c2003203cc779211d005e001866f21150036847800d0efe003484780d706fa419c0d0838320a200e4a7981a7052a40741b38017121a24fc0be80491e16054c702820903de420c7e5827f114a1a5c975809b25b241ec256947a802f00e4006908f01ae06841be90670706414414a901d06ce000c845862f04ea09bc76c8fcb05ba52643fc87f7105a20241498683002a01e400b834280f3292c5028ce505de0aa415581c903960af49ab81e8802f000c845800d04ea3b6484780d706fa419c1b3838320a209bc7e582dd29321fe44108075060d00367a8908f0072000c8458079001a028c4f4866f033e05fc3b58a18801b003422e800321160ddc006901d051a117401c80032116005c062866700f5005e006901d051a01e422e908f0072000c845807f034e169c35686a90ce241ec0cf89ef0912120c4f589ed0a7a023c8968017022901fe006901d08ba000c8458d4d1aa243ec03f807b18fd01fe001908b1a9a35440a781b321f6003480e828d08ba423c0d8807f135a) (q (ReplayFast.packedGroup 6 0x4b02079c30312f5007e00d801f04a62cc200fc01b003e2cdc379801b003e2cdc079898101a70d6c066401f8036007c0c790c1111e1f54079898101a622d436d90cb14e205645759249061a291c091955e81a7006c079810501a62cb4904808c81a7006c0798105003e21546cb8a71031e4304447885b111a20bc8da8aeb219a1b6c26b818c819b0c8c9a88213033a03340698611030a0bc416980491fc503ce09392350252006c00f818f141a2cb4274888d105e15842648b35024e2aec07980b32af2044c07f840f162504a600d801f031e23940938571157626041d18f1b03021b6c08288b51662133409486f70dd64a5c7cf8b3c824f006c55d801f031e049c472814b07463c6c0c083190db61bc408288b51661052e00d8abb003e063c0938b35141a2cb42b084e9111a224441788c101e613dcabc85ab022613cc8fc4127a4a6006c00f891905c5007e8a7801b003e2cb40a58abb086e29c40408b36803f007c20b84af0ada157409385031dce49e200fc01b02962aec5069323166a260408981ad003e2ce414787a30ede18d432586431f0a1d843b3864f154d007e00d814b15764c8c59a8a0d022606b432c801f0cb20a3c93d81830dd222ec0c5869b067218d4126824b066215fca62825d1f2d007e054801e82971b8c00d84e1166a28344c08f2d167e0ce479e80470152068c59b81170ee22ce4380814b165a39b41688e51032e27c4261851121de0a3c31d864f07e10b4605e8ff92406044a0a5c01b1302052a155c35d026b1dbc3d190d90b9a04d20e6c1cd031e094c8659233055507363a781dd0902268c005818f0abe1464860888b05a2047440d9233039a2b4c8e58b0485a304f406782ea8017006c3a7871d00161a0c3c7818f05ea0b4403a917505dd0b4629189eb21c6223c42d87470db60b42005c2ef0e9e002c24042f5a1960bbe00d871d0e9e063c17781b300161e3c28f82f51252069c0a187490306129c7208f5e85eb006c3a7871d00161e3c641818f0d263d7c83184c885df006c38e874f031e0bbc341878f05e90bae05e82ea85eb0bd492b80bd28da0e0408942f58a460bd40d38a6305220bfc41b42f58a460c0c17a82f9851a20da17ac70113fa42ec447885b0be50bbe38e818900361d3c005878f15a2002c0c785230e9e12043a381430db62894181936911ba0e7c8d0833d1c3e03d4a3685d885d70c2c08942ab959a022c57f83150c12217a0eec00b246a494c14f400b831e1c7491a82eb0016432c5468303236a094c5838b810e0604cc860835b17be222c14b9351118a01bc8f7829d055e4d2c0ee400ba46a1c7417590cb236a002c17f830314c5002e0c7871d246a0bac0058253236a15cc29182ab15fe43044478297011a216c145812326d2061436d804b0e960fcc7218be10e2d0aae29182aa801728a400590cb034d002e00582ef067a46d44fe42ef822a088c1ad83030e0215cc1cf8e9906e20dcc636823b0db6485404681c9193610ca005c7011346148c21a8a1d0ac2033c005857b111e216c63686db0e961d1c35b8be0819f04f43c48d97019e3e9a175c01b053e063c17589eb05c606cc14b82ef0e8e1d2c90a91e305161adc1da8ac9159a40a481b84d7023a3bf2177c5230db60b4446e91a1218248ec56642d1aac20b42176c2c920250bae14f818f00ea0b8e17181830302011c14b93a10df90b8e0c08649242a0b2440e42d1a4662aca14fc18f171a0a7c5698a271546044c168888b23ca0b5e9198b0485a343042748b7f10522db214fc29f236a432c58282c785fa2a2a14fcb8d031e46d412990cb160a231c1558a26831f006c59982d7159e063c580833b05a22a1c1638b851446206414f418f80362ccc16b8acf06b2063a16bc2d7134a0b7e01282d9890a1d5485042d785ae46d458042d7970e006c59982d1150e231414e8a2305160ab2168c01b058e2e1459989a521962b3c0c7800f0eaa2da2163c01b16660b1c0c78acf170e432c5438a23118a0a2c14e82ad06ae2c02156c33d05fa04cc40b418f831e2a1c5c38a2305162c74156418f90362e1c1688b850036003c5b48a23051648ec4ad89a510c60474019833f0642020c4989297078a1b6c1508c7b03c2063c58042d1823a206c4d281cd8dea1bcc33a94a5042a0732165c33f1e250b1e4d280f6855b48cc58042a985160a34512411382262dcc154914f16ed0aa600d811316e610dc54182a9159604bc5978303143e26840078b6526462dd414888e707fa2de2154c01b02262dcc21b8a83165e0c0c50f89a109c23cb479e8b3f16ea041419c8d73106a1f540ac91c915f9044e089825316e1044e00d8a1f165e0ab4541811316ee148c1548acb0aca268426590c11116223c42d87d5058e2bf4ab08ca90f361d6418986db0dbe01c45bc93ad094e0a441b242c7855246d456542ad8552432c565411385522b2c4d082ad150604f40898d96855b006c50f84e5165e344c1548acb14862de41ab8afd05fa0aae145883685530aa454182ad16f205dc15542ad80360aa4541812f165e48d45ba83ff16ee01d41818a1f030204141fb42a9855a2de4154865f16ed0ab630488511dbe344c8e582aba4662bf2154c9a101ed0a662838aab04b6265214ad0b7013a024c4ae429385fa20da09cc1390a4a0bf4a7d42878b06382a141c76f0b0909de35886b304ed) (ReplayFast.packedGroup 6 0x56417d829101ee292c2928a4f031651b44fb812f0a810a465278a4b14a602f417c8a3d02b2053c07b818b05220b2c7ab82651e810a460ac80f703160da41658290835302f45258a4f17ca294c0d482f9891e0c2c18341a981b228f207bca0901ee0c440d3818b05fa292c2928a4f05f206a452940f786b60ce40d3818b1412292c52780f713ed0bee5278a4b05f60c141868a0906320d6c4fb831506ba294a18cc1a70316292c2928311004a0be45294311831606cc4fb833b1ead0c360c58355241e06cc4fb8f57067e2f9452942fb891e126c2508a3d05f628ca183c88b25050c160d3818b05fa267217dd0e900150bde14b913285eb09d413493d685e713342ad80931332060c2c18c6485e3154c2a1928d21910bbe2ba80c507fe293a175c437053d05ae29a84028037006c0b541678036059a0a6c01b02990b8e00d841081cf006c0734169803605a20bfc01b02fd064e00d819285b3006c17941ad803606b20a0c01b02810b5e00d870a8147006c05142d18036119a165c01b1e4d0b1e00d8a36855f006c29f42ad80362182154c01b06810a7e00d871e82c7006c0b1429b80362a52149c01b14ad0a4600d90e684cf006c49b424d803623da109c01b12e1077600d94d883b3006c4c841cd8036263a0e4c01b132506ce00d81b2832f006c59d418f80362d020c5c01b143105ee00d8b4a82f3006c5a8415980361e3a0abc01b1589052e00d8b5e828f006c5a941138c92044a019c01b026200cc89b413998222042089c1130afe044c3e940bf8d6202fa089c44b0882111c025896d0226140c26984cd026225740e0809d0e9600a49938087281504c626680932279044e22080f38aba033600d80328163101c00540818d8e1d0c365401f99ee1adc69b400b8102002c0ee801e801702040c780b100162e2c0668b8901e62b4409883a302261dac6414131816203345c4800b171615c413341138162002c5c580cd1712044c2b8876b0eb9044e00d80b1144a02040c780f315a2002c5c580cd17121c340d983a3023e3b7c86f8b11022503ce05880cd1712002c5218b8a819b02c40058b8b134e1d5406680b100162e2c040818f097e125c079848515a201d463940f3819a02c40058b8b01e6428456840f38162002c5c585710102063c03a80f3216e060a066c0b100162e2c06686690ae2157420f80f3004a2b42079c081031e01d4069c181103e060a066c0b1001603cc5c54081803602c400580cd171618dc1ff877102862e2456880d3022602045b5866901e7141487940d3803e0334058800b171618dc0a1877115a20ffc5c48303144a0aa406180d31c3a0fba069c0cd0162007c0058b8b0ee22b4419d9026819b002c00f93230a5a2dbc0669105229a068c0898ad5145210c419d9233160d033600d9323001614b45b78437151a2e34040800b09c22b52058c0b1066a034a058c0f30162034c00f80cd0c6e063c865811f159a14644f590e3111e216c1ff881b15a6558436d87550242243a066c0d307fe03cc05880d3026204e452c82ab01e604cc05880cd13d504e616f80d28263007c17f82c681e748cc0588ab301a600944ab82d8816348cc05889fd0162007c07981d9144e0ffc06940f7851a04e2079c0f3031d02c60c480d3003e0a4409880f7067602c40c7863707fe2a2c8de832d1062448c72d8f49063e044a058c01f01ee0cec5368113053604c40698b11016248ec5bf90c10abe4dec4468553105e1824abc8b6c81ef04c4069923314c6255c31b818f01ee197c5824131803e062409780f3031e2e3c919895701a6007c07b80cd06062c12079c0d3066a0aaa069c00b1452002c00f80f301a62b549198b0706760a340c78139151a1a0c17b829b05f62e3437994a50c12206c08e82d302530854a2c40f3803e002c9198b0701a62b5419d828d086e2a348a78b8d103246f2069c00b003e0a349198b0701a6063c3718b8d0e06002c21b8a8d0dc62e3429589a91e5a2cfc19c8f3d008e068c2b9801f1d0a03cc078930c81a7006c0059233160e26a4341801f0aea432c5468a2905fa04cc2538491020a0614462808d055e02e40e489130f1e1d2400d82150b420a840a040cd831e006c0a7951907ed02c65888a8a8017002c8ba8cef01a62a140668a590162063c9e6855f239631aa058ca59003e02c40a1800b0aea457c1968147034e118408940d3803e034c14680cd001604a48af9233029504a600f80d3051a03340058181020a33bc0c7852524660a4c5598aff12b2255419f812f0fbe219460c855f218222d45a6815711de13ac445888d0ca219543a9817902f613bc30187050262136a069c0cd0162002c0c08105003e2b441658b8922be48cc0c7817701e9033600581810306011c04640b1803e02c40ee400b8016494c00f82a92466006c09481590366002c00f8159031e034c292829312ae0d6c37980cc82b3453c00540d3801604a4531914f001613940948a851256063c9e6855f23961bcc0698a588253007c21b81cc8017007c0c5800b016210dc0d182a9025205644718c6a8253007c0c5800b0162068c15492330251062e00d874f003e062c05881a3086e2e2427b8ad315162c7416b418b803e1d3c14f4159803e296456984370015052e0948ad3163a2c12094c01f22ca2ebc5594127853a0ab207fc56d25aa160c0c18181008e))))) (q (q (q (ReplayFast.packedGroup 6 0x4fe00583e5098203c407b84570c46232c09bcde1045a375a08cc1030d6e1b0c0018137001604f401286c30d6e000c0d083e9027e03a408c8e86827f405c08cc113023104de00181a10b661a0c1ea8025026e17842fe88a30fee446c09ecde1048a369209bcdcf1f7603a472b4119937e2384217821a82070a5c0458025034a03b4025809b026e14dc0de85d70d8e04f41f288e10a5e102c5cf8511079604640818bc10daa2c6209ec113011504de14b821681db03b44b48da681db378470080ed1b4904be795817d1de9049e2c08c62824b3f642a481b28247140c2668abd080504860be84490d6e160c9828abd0e864ce200fc00b1606007c04584491215047e08f86950d0e407a08fd0190d1241f208eca890b960fa47c7410987d2405a00fc277003d03de703907307d24212078cdcf1f8a0fa47e440cfa02e3dcc81640c1856616ba045c4071a6e002a02ec3e30015009602e8181004a022c051c2c12a01022e012805d03020de4176402580ba06040c180470e8e1d2c01286490d724e84237807f857a0cca012c0c10e961d1c02e81830302268c1098fd50a0a1344012815900fe192c59e407f80ba31c2012c0cf0182009402e818303021d2c3a382131faa1334045851d0ab618d405489a30aea10dc1558475018a069c051847f08920a34181923327b201fc8b293c1067227b445f88bd2542337c9d389ee819f01740c181810e961d1c06082131faa134c02389a303363a140788158818301740c1874b042a06044d180cd01823f5202ec05d004a03348a7922f294a1bcc3bd80cf03663c9408e881b064a0b4c10a85d10a36174415e8c1d0309039e11384f5057a159a067c05d0f620092060c4f90a0a2bea03dc8a104b62fc203ac3e90015017602e8437034e1c744d182ab0aea01ec0d1856d00ea002c29a80c10e8e1d2c2c180cf0c96039c60e9237226e061430883cb010e1012073c6431346134c268809301ce088c29440cf818a028c146871d019d030638e89a300ba0aac2ba807b018a028c1468437034e068c06080cf80fe45945d7923313cd030636d805d00ea002c4d182ab0aea01ec06280a3051a10dc0d383030a5603044bd8339065e2fec37682c126ae4d44294407580ea03064d1805d055648cc9e0407593460174155857500f603142fc80a3051a068c0608437034e0c0c29591cd11ba237c3ec883906e60ce495f918d065e022c1b184cb109e31246e883dd020a22fc0c2863500ea1d2a060c5690ad627e203ac5f907aa0afc15d932700ea22fc31a87490b062e8203ac3e307ba34b4427405d80ea067c0d3805d0182002c05191b5278203dc5268a05019e46d400580f7140a0cf409982530116132c181852b0322042436d93692512234c8f7918123d60b9c8bd87410ead04268da8a05067a094c045800b0ae61d2c90a83f3076a28bc1ce835b022a088c5f08d63086503de129808b09960c0c2958565234a157c860888b111a223c417885b0faa31b439585330db6047c07a8155242a041409789fe80bb069c06080f70212069c06080a3060615cc38e87470e96056412991b500ba2934502833d06b6045404682230b1220640928433115e0dcc11d8c9a80bb022c31a80a307aa0484474805c824346d44ff808d0b12048c5008c2303090426060871d02121d1c90a81588213069c06080f787aa1b6c05183030a56094c8da808b27821ca446988dd23de46048d087d921822934502833d0eae4a549448b63021226e202ec1330e061594181852b01163b7c26590c117be3184445888f005a47bc189885b05ca01746548db5223503064d182de80eb268c0d9807519ca0474431813f01ee030400540f780ea1c7467289f303660b644d187552476022c28e871d149a06ac07b923302420bfc50240f7823a48249ab89a310c6411421a8a3907820544502830f054e03da090c5272962064203ac1b3026e01d4291871d05b2268c91d811d01164304447885b0182549c09389e7222e048209bc0750366002c4d180cd2476047440d832101164304445888d246220bc09789ed10c604fc041887d02e6157433483c5252e103c4f782a128de078405e84fc825f1254429839d0db60632093c54902be060a092c04d0092061208fc4cb0a4a15941f483df07d60b5409291a281ef3ed447d40cf918a0a340934025804a033c52989170555033e0128437034e01ec177891703160a349198a09163a05244fb4025933a245c0128a4f031623445298a4b019e069c0bb82fd026627dc4628253053a022c42b921d2181033e48b8025149e23445298a4b219627dc8f2888b218221da012ca4b122e062c34180cf0ae203dc0d38525051a047c50482fd04a6022c860888f112e1f5441c929506e6041419c833b030a19ec9a889f70542121401287170e95047e3418359019d03de525868301ee223441780cf0316432c08f917506b2206c4fb808b07462824054855f0a3228cc178849b2aed03de29090c1025d033e07b81a710ee292c52980f7034e245c5278137147a033c4fb855f0a32472c4ce4137829e27dc09e83f5017a04dc045414f8cb2123c0c5833f14ce2d340fe888b025f022c005874d124e28ca07bca5302b2292c527818b029e03dc0978a3d091e0be494180bd1116495c3f189f6825f05640a780f714a6062c17d812f067e06a44fb412f829e) (ReplayFast.packedGroup 6 0x38e7dc82311cad00d67768f69006a3d82008c073008a173c00884450c9a44cc4708629132e038c2ae4107804a0e8453c80ed8b0650ea071cc0319ae08c464c40c581ca0374744409b805213f45d14011802201140168033084a0f5400c825b013644dc5ec8c010d02309a04dc3d517b6300c3408c28802301cc02285cf005a1f94326913322a64f54470862917a600440098cd3266a00043a1809b0d162b6410682d28137334c0b78cd30aea14d41418587018a068c06d816080e70a5c01640458896173c01682970c4d00b6039802d0a6e0112038cae30ab90116022808b005a171c0128071005a01cc071809b19fe33f460e40e3805a01cc5ec8bdb1839026e0778d451a863072038c025005a1ac4811908101de382a022c025005a01cc224809b019201c480b804500e600b4064901b1eee378422482150c9a173481080e30176011c5188efa81c700b40398cfd00260472064c4490b8e1acc313409b805a01cc22480490ba202ec066809b0d6619341bd90b6813700b403980cd0892012405d802500e233f485b40458d6e0552016c0cd01360114016802508ba01cc2688cfd0da62bd409880e300e20324613820702fa09d442286070d7a0e4a04dc073008a012439d802c808b00b4012800300e62a244868429008a0a3c11f80e300e2404c75b82750ca6188c1368f6100ae323c3a781990d7a160c126404595560ef4486804502123bec04d8a891eee00bc0398025020e1fb43e5874b0222402c934807701d904462f6831b0a990426039802502fa09b438740ed9eee00bc77d81070fda1f2c0fd80031eee16fc017834f01da26c480a4107800644347bb409b80062434039804504de407c01684291eee16fc544802f0212172c9fb8400808b01cc016890d08520114005810915123eec1de8aab0136011c39d409b804a002c03b8efb1eee00bc4868003221e1f9c3f687f70f96044493494412016172436a8727295a407a022ca891f76015c0018f770b7e00bc039802d121a10a480b809d07aa011405d80471df6026c2dd83a70a8e443c80a87e70fde0d3c3fb8be30f5e0aec03e900b020e0a942ca81d28137000c7bb85bf005e54a2022c07302a200b60398025034a026c0a3817d00060114544890d01de09d477d8f77203e09b401685bf1f76042ea8194ac808b01cc012809b028e05f402283d50006024c066811f026e06bc077815f040e07c48078fbb00ae042c55a82bf0f56408441f89c314d6405a0afc073019a01140498a6b0115051e6dd80ef1e71047e0228073004a06944bc827504e209b4001811f01361174112815f040e051c30d86ab296a03d20afc08b02720eb20a3c02501de0a2c103861b0c3a37cca5a82eb053604f204dc04507aa01cc01281a50006406470083491e9a08b40be8fed1e0e09d483e826d1f8e015ca5687fb0ffa1ebc4448ab5080241341039078808b01cc01281a50006002c022822d013635146a18e0106923d347f6897902fa09d42128f0720fa09b41388fc7295a1fd441f85f720da0cbc1d482bf20fd026e0018045045a009407c8073034a03bc2468bd917b62a2404d8dd704ea381c13682710c46373c6fe85e30cba22cc3cc94ab1be6081c2ae84410115011601280f9034a01cc80c827f1bc2128c02280770226050c21b819081f30a3c252901881db08d480740e997b234fc1f48d4680e700940768073026610ec07c80e901e504ee145828f028d01ce03981338afe26fa039c02501f203a443480ed02664f5c5f880728267009407c813301d333f40748c00826700942e8813b15f204cc665410b9df6402c085900e827b0a2c147814a826703e409980ec8277009407680f928b604ce35b827881f321a40768de117b22f6c6d2813d0456000c6eb90f900e711a42ae4071851e0a2c045807300e22f645ed92cf17b2022c07f81768137000c544822d1266375a039c08b00e62f645ed8e0b0d6e2a24024873a80e7022c071800101e21adc001823f045a01cc04d897903e9026e25d826d0292002a039ced31dae211c75b83e9126612ec00540718002038c147828b0116057c0bb8449087a01c436b8c270ab901c604d808b05160a3c000815f02ee10f422481d9017201c4109874b161200a43bb9551058a086a038c08b05160a3c0bb8449000606440ec80e300e2002c2638077027e03440a1817d027501c604d8565039a07240ec847f095a14ec16d817b2aaa0efc3ce949301f206241ab85a701ea050c099807300e24a0c292888b2462118c22f86230a96105443f879f0e0e1c2445b865a82ef489c156415f8116160c387813f001612e44bc941f0df9055601290231c16078c07189791db904762248d31258104661f288e1115644a2081c6851c0e3f34400907281e3046408186b70d8603c408e8151887a0ef4555855c823b040c36180f102321adc4868003077a172c5448aab0852089449c84b5001604741f4823f202d03c608180f12646160c25e800b07ca04fe6dd8f4f07d23d2a084cde10212406a078c1030d5a046409f84470976002c07b80f1087a109435b868302a22f645ed855c82a3000c31194ad0fea22740a78d491a8e15720a7c5b30c7905267f783e91fd504fe08c804902061adc00186ad0d861a0c499813f07aa04dc0a48f811f7505260a4901b203e16cc44d4149845a009407192eb1d81)) (q (ReplayFast.packedGroup 6 0x221476b405b808a001c015800d00362ca2015c045000e004400687c5005a096c13082f517a60094015823101c63fac027d4ad0b8a540a015c0ab1ed200ac7b04045805a01147158261000e00347238e5700ae011471580111d0e17143e282f51d1e178c503404580223a1c0068e470b8a011402d80070f8a00b4027800b07d23a2c2e381f71cae4c24747825d00324bfa027c02d000e0044743800d1c8e171402287c507aa013c0fb8e572a520e94212919b26123a3a027c00700223a1c0068e470b8a1f140da8045005a001c008800d0f8a016c7438e47004a3a2c0278e910b9a031405e87e70fde1fdc415911b1162395c212825704c619343148106809f17140da87e70fee446c72b81f312de39fa022c007002200343e2802d000626d403e809516b60f8c027825b02220112027c003136a03f4075886b108221bc1f184270952013a04ac00d000e00b404a89b5004a037407ec25b1389025607e8011001a000c03e805b000e00b4081800102120f5404a4045938a01544da800304ae097472b895f0089025672389b5000607dc12e825b1cae01144e28057012a10aca56410980b6040c0088454820700344da8003021200b207ec00d000626d4016810301fa04260af802481fb00440068007000626d402d80fd0059040e00680070022000c03e89b5020600b207ec00104ae03f2081c2570211016e006802d006e1a9c02d407d9d0e092c7c7405b801a00dc01680110fa2022a01bc01100b600b2006c011005a003401b805b8d761ad40454037805a0a240e2800d0c6a016c12a88071076001c01b8e5700ae06dc0088e8700620e442e8820303fe3a2c73f8e1322360fa42f085b7084a1fd43fd87fd0c9a20fc3d788890c42236c03e8ab50bfe220c2b186dd09b9016e01b8007005a040c1018011005a009405980ab00b63f1475e8fc904d2096c4588fcd1f7220f431287ff0441016e01280ab029e016c76b8fef04d24214015c625005652b20a7c025016602ac88d88850fea025c76986cf1fd609a483986250441051e7a58f4f110a3c82081c00700370374012400d800e00dc008801b005a000c006808b00e6040c00080fd81fa097412d81091d1e38ac7458e570d0a015404a410984b6009402d80dd10023af2081c011003600340018037000e00b4012825b02be016c06e80b31da6221475e40fd9d0e025e01280dd04b63b4a02dc02501ba096c76b401b840600b2006c02d04060044001805b006e003400388010035016e74382391fd500de0f5802c80373fbc11c8e8a800f369400d8dd7012e3854016820303d607fc7018dcf1be617840038dad04d209947038dfd0c4a0b7489c802b8fea1b3c1104007805a006c70a82031c0607ac6e785e1002237fc0ff8df31b4a00940598dd7012e06e41c88037224a016c3fa912f107e001c0158def28be03f470482c91b6500ae0088dff057a0afc6d983a91c11006e0088dff1b4a00dc016825b1b5a006c12e82571c0e373c1018bb51b89006e0088dff1c0616dc015802d1b4a096c01b8025016629e412b8dcf00361fd441f83a507aa382c016801101162f6c5ec90f91c5d00ae6d28011005a000c13e82571b9e00ac701825d0036040c70387f50c4622740a7402b805a092c1018dc48037096ca488dac802300b40088003004a006c08481511b4a35841258dc503d6097412d8a79028e0a1c01541518212006c016801102a205cc0aa8e891d26160c71d417382a2042400d802d004a0044001815f84ae097412d8a79028e00ac2c18e9282a3009407580dd02a2042400d802d004a096c53c802b0b063b720a8c02501d6004400182390212006c50986e70b061f3a084c01b005a00440018151136a35840f581ff001a133c08482c9057e316451a8fe5047239f20aac003136a07ac0068203004a11fc08880eb04d23a2c74789670d3105460168297003600b401280110006000412b825904ba096c0a3802b02aa054406e80551d1e395c04a86390d0a3a2c101836f1c8d02563118095129e1d3c22b8159098e1c7430e8cd51d15054600d802d0022000c4e28edb1da207fc10181091d9a054476b4155803600b400880031b4a381c6fe824b1b8a07fc10181091be6380c0a8c2bf03da1a147994147822236947038dcf0f7e36b2088c0e501d638aa015ce01018a3b5200dc011005a012c08882970882111c0a3815f02a2002c0aa802b000202dc0be896d0032097412b825904b62b8c02c80790aba06cc286801b02e500ae0aa856d0056027412b825b00e100ae0128713150201dc252802a82a305440afc02d0222111c012815f04b636ec0b0cf4d01ca3ab20afc0110a61054600881110882051c0aa8151088e00b414b8001009602dc00c825d04ae096412d8ae300b201e40d9824d0e3105560e087e112ba15720a8c1470222110402580110ada0a542ae84d312ba0a640e08028828f0444220802d026f033408fc1750ab90446016811103fe49c44704111809602ec04f92eb274200b4012801100061c4c5c880e50a622a040be926b09c62c6c1ea85b3052e04442c184c50742098c33f8a7f02b2178488d871d1171044602593a1002238e2084c0110e95013e12e80459d1e092c7cb40118022011439b401180e60abc0084045802201cc2e7802d038218ac12c825d01c20aba008c0450b9e00441dd804f0309) (q (ReplayFast.packedGroup 6 0x71c488400f88fe0a2414b807902de15d421b92910a6a0a0c2c381a300fa0b1c0078ae7174a2f2c25b8bb6801f05bc2ba843700fa0b1c0a1800f090e2b6c8b28266801f2e4c0078ade80fb127c2498b95151e099c56b9165032d01e623f808908fe01f403c408980fa0a5c36880818b5a16842d483c722024bfc8cd867f0b9e1734ac6816b0a76050203cc0790da226d44ae856f17220394960803f0e2501f612d825d220101e61e3856f00ea080410185930a02456a03ac20119d101ce36184c504b609749cb40619d2e36a474d840700e901763488d5480b709041238f7a80af077c3a340558dde3fd43a240458bd6179c23d401782b2070a00ac0cd121a26fc555874b0de61bb437c8749002e2a24000801508ba15741128a6b054219ec0ac8b19008a015c02a85ca80af117435e860f00ba0d2202ac5f107d20204005843d0eca11a490b404f8172023200bc01504f6005c04681b32025005e48689bf013a11740084015a026033448689bf155611740be82250e961d2437985f726420a8402a85810b0600541e8834928ae013c03085e90b9605ac00b4055819a24344df809d1556404c112845d0c2210dc3a587490dda1bcc2fb93210542160c00a9457009e09ec0488fb1079205aa027c34915120f8c005860d080d0116a2b824328ae08ec7d24031987e08dc0184037880e002c5d4803104921a8a018c8eb214500b6203800b1af60fac1f08dae80571e34856401f87da02c200dcc07048e0f5a00bc3e1001500460448016801b18440c24007a0520fa48184003837a1cbc30982bd0db10006039800700020334008802d0406022c0018175259d000e000800305920af40154003800e00b400880010406022c00d804925d602ec04f83a1086e007c00181eb03fe06042c18e0b001a1e0c0a980d7028500ae0168001000e007c02493a103fe336c167401f800e00b400880010406022c2e880370892189a00dc02d0002001c0088203011604dc04f8422801b413c82588011f8500263a587490e5e28842c18158800300b4004802d001a006c12d8000803700b412b800c800300b400380110036022c0068219005600c412c8001089234c46a093d90e8e160c00f84c5074249949fa83c70ab600f627f819d02c5000601680070022022c0188259000200f4022876909fe499421e8078808b0564398874a807b00c4008808b000600040128583086e00f40a18077001612e443d403d802218ec0a34031802200dc07881e68057373c6d68dc5002237fc01e85c52612381a00dc00d002200b40fb801b1bfe37147038dcf007a171412d807c803700b40fb820d001a001c008829704b2096c00d80c900563e5c8398edb216a414c7e69069005e015416e9503039d00ae10681f704b6006c064800304b2087c05482890c4600ac7c78c93192e093c75b8f871ec23e341c880310b7a201402a85e3295a0b7478b87f50ff21fec0ea817d0f9220843d78eed02a62ad41ec83e706121bfc07d8880805707dc12d801b0192000c0158f210cf252b2015c1f704b6006c06480030b7e00bc01580550a9e4c2410680c90006443c3f787af02fa07dc65d8ef11f862ad41ea855d087a03fc264402b805e3b4c0278ebc803700940b0817d0056000c31585c70c9a109401a80e51d6e006c76d4035a5ce41b47c88fc720fa2ed476a402b8c6a00ac7c8838b0f6a41f2015c0e51d6e3b6c3cb801b9da61b3475e400d800e0044006801b006e011470390730056171c2e2802f0c4e1094224805720f900ae008804520e6006c01b800d000e022c07b84490016189c01a85cd0ec600ac8484045805a097c0228011001a37fc01e85c51b9e016c03ed3091b59016e368802c80af0f8c73b404580360114008808b0b8e00dc00380190c4d011600d8037001a001c008802d0892032431385cd008a41bc02b8f0502fa3d2a02bd075020a4b343f387f722363f140f982d2808b001c006801b005a112406480370c4e17340178045020a015c0159087255e1f9c3fb911b1f9e07cc47e909480af001c01b8449019200441ea80e901fe3902022c00701920044022800b07d23c240be813e808b00440038037006a11240648eeb1e1e160c090922709fe14f40ac91a9036500d62248963157e16b4064804700524bac04f83a10a6a1024281811c80572924966401b801a001c008802d00061c4c2cb8233005e3fac00d802b1fde052420088f9025d00ae5c880030b7e165c0fb930914fd006e01780030b7e09840858a7e801b3e5c0088f8f001a006c01680071b8a00ac54081f714fe015ca4a87fb0f5e0834556803507aa3e6c4b9802d0b06006449a4035956a336c776402b800621ac482883d1d6e1fdc13094ad14fd006e0088f8f001a000c2de8f691b8a00b458d83e90d0a226c7b0840111461ffc13089e1172100360088f8f1b8a001c054802d051218d401b8255100e200c8d08833001a022c7c9847f08920fa42ee8627001617348a08f991e2e05f4776838d09ae1c9470f83751f36160c0bc400d801a03247c8400d8062003475b8261041a3c5c7c3817d006900360728024800f0114003802b001a016c00d8eb680b701f402d802b008a001c008800d0f8a00b4012809701ba095c12c825d0b8a3af47668ed11db6540c3ca407d80b600ac0228007002200b4012809701ba02cc10681f31d7a) (ReplayFast.packedGroup 6 0x3a8401785c2806b0cbc0808025005a000401b82e0805b05940208b0f0365008601880130036061412c832f0202096c12e8297030618c405285590ab607040078583004a00d421981c70fb61ce401085cf008200b417080dd00c100d6009801b0306009401885831e5a1d0c0c28259065e096c12b825d0ab2156c00791370cd248cc15c80351d123b547c8907d20da3f1c0578bb4806b00f4170820f004201141238f631f123ae401a8f9c808b3a0474a8e4d1cb23a84392836903a100f671887c5006e393472c8e2d1d423acc74b4037848e037475c403180360a5c009800f164a10ec370401b84b6096402c801b002600ae0c1881b0365006e12c856d006200ac08f801a8063004c3a381e90309006e009800f0aba006c6a1402b8026007e2c181828027004c0e0809d04ba007c05c802b085210f422487490d86095c12c825b00b200f4584803700522b8c018858300c900f6214856d0ae214242b78213098e09345e2802305b500de00f92cf005500c66b3808728621c849fa8769049900ae00f800f00561d246c68d8f102500ae009801f052e096c12c82570172027412e81c1001e00ac315864b0896110c3a180e102d2399c09b83d70062204c22c820f15c500c66178d77198636242d883968057004c12c874b14ba5294009801f052e084c04e874b04b202e40e0825b138e09743ee8257004a003c015820f0b9208340008ae3174219dc0f2832f00624a5c158803586d20b74168402ba94a004c00f829704261d2c05c800f0056110404e81c1161200a42ae891d05324c92015c25d0056096c12c8257006e082c0328ba102fa00d433b81e5293a1fd4412803106d20cda01bc037000100c684f82491f39008e0d98064803f004c04e801f0e961d24aa38001001e02ec499804b004600dc35f872f0426096412d82251086011449c8c9f04923612011c013013a007c3a4825b04b2095c36180bb009624cc3a595470382089419780d30daa160c7178fb100e6131493283c727ea08642ad85590079007e0099547013a0bdc2e68747003e034c2c18022803f004c17b85cd0e8e027412c85cf0ba218ac0e3825b001e0b8400f84070016009405d8077008e244c0118575086e1dbc728829314be0cf419f923314a9008e00981c1013a0bdc2ce85d10b9a02ec023891301a61d1c2cc825b04ba05043c5817e80270244007801300ea2a04011808b040201f400583e5006101d6009809502fa02440078215038e01d442c87430d72139c55e8079007e082c05d81dd013e04349604079838e037c000807905c2002c1f48c3f045e3e8203ac215038e003c0e2820100fa17446e4800b07ca189c35c90ab07d24292009c091003203340ba8203040201d4409800b0032003c0094095804a0244007809500320714101820103d601d46e4800b00ee025a009c08b002600c60188000812f10946ac8f5b1e46112c0fc8f58812b024400780950176027c63a40958122003c0c38bb28123025404886bb0892189c023817d0ba205c408e409581221aec22486270b9a17440c08747022a160c0bf40918122111c08c8091088e1d2414b895d0cc2160c5cd856f14d502463a4808f0122160c3304091811e00644ae8749052e24d45cd856f0e6e05640c98605244d023e61a874a81173ff4853823720f1008e1018a80804341e47d482471d35004e045874a801f004c010856d08fe003c20b8023023e0062011c25d04b611e2007c00f00160094252801300424c8c21b814300ee11fc9488051091a0a245db817b0606008c12c813505020dfa011c013001e002c00c820303fe080455780011bf217bc1f0844b1be90086007800b004a129425182970321004e0078013052e233a009c00f08fe02440098021062e44740478e5100460342048c47f01a6068c18b808f886e11fc948800f0016009424c84a50512063c5d2814315b645943d38ba681171bec89e40858cd2105c4764051837a070400c400f801e11fc028807500320974042808b011e02440b5840309f613fc29d8813052e1d2454d81588123003c23f805100ea00640e08085011614241e48813252e1192047c08b016e01d400c825d038202e410786150c1a33ac12c825b0ed2271c047840510da1e7420c832f056a16ba047c61b09f614d429e819303661d72045c4f90a062f42042c00f08fe014403a8019038202e405b844b010a134c14c8028810b003c23f805100ea0064089825b04b2112c3a4874b0882097490981c1010a1cbc109855c810b02dc05c89c710da11fc2ae84fb0ada084c20582a90e62023c0d98c2480eb02e405b81bd040601d429b844110da01d408982010f6e07ac0de85170816140429a874b05920afc33284fd04d2099409c876902b20512028c00f08fe02140de817500a2022606683cb246e0032028c0750226175c02881eb040608040de8517081614d40c282c9022e1d2c321808904d2099409c80e102b228fa044c09b0122029a042c00f08fe00640e0818304b6096404492ad030a0cbc080808b012a271c0428b970366021c09390e0812b3d4c08d85010a6a06740d9408b88fe003c044818500324ab40e08bbc8113003c044801904b60ebc21f808a81234464205408b84ae09640e08185044654040808b97010e2b8ca84855c81131d2c0518184801f003c012407d840613c420340798c9a)))) (q (q (ReplayFast.packedGroup 6 0x192431581c1007e0094007828b04221f5c004856d292e0a7c4c4400980020844012828f0516003c7db855d0c1619ec4c68925027a120414d40078002000c04e95471cce110c4b684490c96192431581c1007e0094003828b051e03347db855d161204ac091898d161e06b40bd8157018630b2003c0010006551c221896d0896112400780f30246001c00540038006192400c84490896110c0008209004a003c19980f304a60afc04980e7001604ec003cd051a120f844a24003800200fc0078abf0176027c0018333000e081407982bf0126039c01d8a92800f003c0634003801e1bf2000c00f000e000c0048017003e008400086270b8e173c00985830dfa005c00f800f0006002401080070002189c2e385cf0026160c04e80d28003007c0108743002e1dbc3be856d0012000c0038001004a003c224844b0886004c69d802f0016187c128855d08ea00dc252814d091a0a2c7218bac806f342411d8c9e805f0084004844b0892007c00b856d25ca049c28188128043000c0078014803f1d2400b8009000e1d1c2e6810f0c4d005e0048003000e003c00b81c3016a32b43a385cd1839005e0048003000e003c00b801f0042014432584490896110c009802f02b203343058fb6805f15c433d8fb68043189c2e385cf0026131493292270041007e00480070b36190c31340178006003c555890d077a0c6c0048003001e243404e83bd15561d2c003801f0aba29ac009843d0846499491384ff1536005a00fc24d0cf60d7442140098006001c00789bf27ae18ac004864d0b8e173c009801f24ca489c2629451004313fc8798158803f003c00189bf27ae18ac00380090c9a171c2e78013003e0082004c00f000626fc004800588760012014c5830b190086001800f28a100260078003137e192c9eb8007000200940dd892f04ea09c434f8009087e004c010805b053e05641458733194a0da46f18bce8043003c00189bf001210fc00993d7004a24bc05080210c962fc417480072522015c0c18f2d0b02213403d8ceb2935008620b80098006003c002cbf105d21572001c0050012000c20b802108a2114c25692e1227900860048003082e15bc0108005007a001c2e886430e8606142ae82c30262146c22784af02b1000e00180210012001401e8007005e190c3a18037030606142c182c302b244542634003807a00140048025001e185c01081bd000e060c0c2857f059201342e8803305e6033408b82c3255a000c014815900d6019c0348581024e526c10d4003837a002494b803d001e1d2c91b85d1058618447fa80031efd00860028021030a0af44e74021800a00f43b7802a80130014003800f0012174400dd45b0c9a2be42e087cc801315fc002c00f000a24cc37e800f004a0004002893312f2001c09481b100362bd402480bb013e008401e8583074228840ac8009244d006e00d805d01ca0652002c0cd008e0014224800f0896110c000855d01260a8c610800b0452251c1f18d04808f03340028049000200940078af503621d2c376873b252e29ac023800b003601741f180ce8037090c0778d54800b00f4003801b0e960afc379800511ea0562025c0d5098d001600d874b0592003c0c086db058a1bcc15f86ed019a00f40038025086e1ecc2c18085065e011494b8a6b04d648cc023800b00a6001403b8143051e012c576405380160094252848d0b4a03d421c8bb6809700143e38551146a4032022c55b0262113200dc0cd013a1094024803d037a0004012800f0ba218ac3a1844b0886157400d80591f6e141c28181bf00a6176c03680ad12fe242415b862d104e0cdc14581d71a3100f60de804b00b6012404e89330e92110c3a38225019a0afc150803d12fe011202dc00f1585012e007804b1619011e0de8046809706f4003800f039626f431384490896190c0a2804b0b46002c023cfb1080d001e023800f000e11743a5808f0baa1bb416282250181011e0078007002900be0078132800f003c324802f008e078c35886b700b6001c97093d50309016e00795171606004a023c0cd0c7e1914324878102b6011c9218a3f025a1c5c06489cb0a0a140ca0440478f021d1c0078873005f011c324800f005e1e0435b805b0042001e0008025080e001c145824105c6018202dc02f0d6e033402386490002003c02489331c6e00841518229000d00be02381bd02da3f7c007802e808f06f402340598446006c014404b81320002023c63f0d62181c51f40458bda01c201ec00f0c561d1c150802f83b615da003c407001600bc01e80071bcd00f61f083eb1bc900be203802f0015004e203800b000200f4009804507c637a411d8dca808b29ec815403d880e002c000803d008a0fac5378006808b29cc000403d87c20fa417040378b9e11143264035806a016c6508e70806b3a1c7c7823d202d00c6020826b00c60cbc0808b96805f40c46f483e320550086470890724e1006e0668b0880273ea411d9030801f004c40d801300360084007811505ad003e00d800f0026008466980ed0026006c456802180260e6a00dc013030a09644848013030a096419780cb0026006c0c28259065e040412d825704ba0a5c0c18631014a15642ad81c1001e00c43a18021005a00bc10e90f90762071c9ea821927ea06740b3402f865e0404016803505c2393472c8e2d1d3e) (q (ReplayFast.packedGroup 4 0x12947de9035206e40347648bc32939004e07a814305fa0c040a54009800a1744007800300350016003800f00060ba45f893d7289e18ac00281bb0012004c00b864d0b9e173401a8d3b07c2002c2598c5a802f000c0078f43002600140dd8007289e0ba4079843f006a0f84005808902d5004e004800f000600140dd93d7044618ac7a1800100265144462835b002e192c00c8159003a009c15a802d030900660028003001e06ec0048013002e001ca2782e917e24f5c89b803507c2002c325862b1e8614ec20183c900a9005e467816f01b20202004c00f000600149eb822317e20ba4324831700260d6c5f08432800b000c00780050d6e5142002c003001e4f5c1118f430002001400484c500260d6c06c89c700820612009c00300550026001800f27ae18ac002864d0b9a00a43a340058006003c0024007801e000410480bf0006003c000820927ae18ac0c1818500820de40b285c70c9a0ba47a18057044600c4334800704ea05743b780390365001e007800104124f5c1118f430d3e001c96c827100be036c1408192800f003c000820927ae0a1419582110599000e000800f00060704aa3862b0c96112c2218007041200242fa80cd1f6e15742f685e7131a32c460f8c8d177e3452004c001000e0824001809d2a8e399c22184490c96) (ReplayFast.packedGroup 3 0x3c0018f43002202340c180570b0606ca003c0050006001c03f8184800f088c00380050002010c00780031e860044046818300ae1e040d9400780020014066800f00063d0c003800b0126021c3e6855d28b2106c0064007800e000c012800f00120644251801719120d3412082291cc1005e00383d5000a0004021800f00063d0ca2d8017247631a40084017804a4b6404681b310b900261ea8001000a010c00780031e86009414784a501f20d34111808d002206cc96c885c800f001400081ef040a001c00780031e8600949488009030a10dc1bc82bd158e00cc19982710aaa48cc43c800d04e6021c0058013051e))) (q (ReplayFast.packedGroup 2 0x4a2409e911f1d89002e2838045012619940c080830b0606cc02581588013000400780032a8e02743a5827b057e0b24002845d0f020024041804f0045002633281250301001e001800f011e2432002c7490007003c00180050ba20334003800904461704199923708420afc1f9864c8013001c00280010086) (q (ReplayFast.packedGroup 1 0x1d2c36d8005001e09ec22e82090592175416282bf0dda0024005804f2a8e027413d845d00de009439d832f0cd20044919827104e613640a1801301ea) (ReplayFast.packedGroup 0 0xc0078133019a000400194a48003003c0018015000e000c0009547013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37216 : (runProg 6 (evenMask 217) (s37216,get4 s37216 0) p37216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h64 h72 h78 h84 h87 h90 h93 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7622 u64 64),(R u1 Z3 1)⟩,⟨(R u84 Z1027 84),(R Z4842 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1882,(R Z6066 u94 94),Z1882,Z1882⟩,⟨(R Z2653 u20 20),(R Z6850 u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z167 u20 20),Z3718,(R (R Z7786 u64 64) u94 94),(R Z167 u20 20)⟩,⟨(R u87 Z1197 87),Z5021,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2050,(R Z6288 u16 16),Z2050,Z2050⟩,⟨Z2834,Z6995,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z440 65),(R Z4010 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1423,Z5675,Z1423,Z1423⟩,⟨(R u107 Z2230 107),Z6462,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R Z7237 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z4554,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1669,Z5806,Z1669,Z1669⟩,⟨Z2480,Z6654,Z2480,Z2480⟩,⟨(R u126 Z3304 126),Z7430,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R Z7658 u94 94),(R u65 Z28 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4870 u72 72),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u109 Z1936 109),Z6124,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,(R Z6885 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),Z3774,Z7818,(R u65 Z232 65)⟩,⟨(R (R Z1276 u26 26) u29 29),Z5044,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨Z2066,Z6328,Z2066,Z2066⟩,⟨Z2867,Z7025,Z2867,Z2867⟩⟩,⟨⟨(R u90 Z499 90),Z4076,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5697,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2247 43),(R Z6498 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3056,(R (R Z7311 u16 16) u94 94),Z3056,Z3056⟩⟩,⟨⟨(R u78 Z806 78),Z4594,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1746,Z5828,Z1746,Z1746⟩,⟨(R u113 Z2511 113),Z6719,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,Z7468,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7683,(R u65 Z63 65)⟩,⟨(R u22 Z1109 22),(R Z4889 u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1976,Z6186,Z1976,Z1976⟩,⟨Z2763,Z6933,Z2763,Z2763⟩⟩,⟨⟨Z305,Z3829,Z305,Z305⟩,⟨(R u90 Z1343 90),Z5271,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2097 u72 72),Z6376,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2885,(R Z7098 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z548 107),Z4224,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1591,Z5764,Z1591,Z1591⟩,⟨(R u45 Z2298 45),(R Z6576 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 Z3119 45),(R (R Z7342 u16 16) u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),Z5856,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z6780,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,(R Z7513 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R Z7758 u64 64),(R u65 Z116 65)⟩,⟨(R u87 Z1180 87),Z4992,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2020,(R Z6248 u16 16),Z2020,Z2020⟩,⟨(R Z2812 u23 23),Z6965,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z357,Z3866,Z357,Z357⟩,⟨Z1369,Z5298,Z1369,Z1369⟩,⟨(R Z2202 u110 110),Z6428,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R (R Z2968 u26 26) u62 62),Z7158,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z596,Z4487,Z596,Z596⟩,⟨(R u87 Z1615 87),Z5785,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2331 45),(R (R Z6600 u64 64) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3258 u125 125),(R Z7402 u94 94),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u84 Z972 84),(R Z4747 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1849,Z6006,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z6820 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,Z7576,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R Z7629 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z1031 84),(R Z4846 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1887,Z6082,Z1887,Z1887⟩,⟨Z2662,(R Z6854 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R u84 Z181 84),Z3756,(R (R Z7790 u64 64) u94 94),(R u84 Z181 84)⟩,⟨Z1201,Z5025,Z1201,Z1201⟩,⟨Z2054,Z6298,Z2054,Z2054⟩,⟨Z2844,(R Z7003 u94 94),Z2844,Z2844⟩⟩,⟨⟨Z474,(R Z4024 u72 72),Z474,Z474⟩,⟨(R (R Z1437 u20 20) u26 26),Z5680,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2235 107),Z6470,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3019 43),(R Z7260 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z724,Z4568,Z724,Z724⟩,⟨(R Z1673 u94 94),Z5811,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R Z2484 u110 110),Z6664,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3308,Z7447,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,Z7667,(R u65 Z34 65)⟩,⟨(R u22 Z1097 22),(R Z4875 u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1956,(R Z6136 u94 94),Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6891,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3799,Z7834,Z247⟩,⟨(R u90 Z1283 90),Z5050,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2072,Z6340,Z2072,Z2072⟩,⟨Z2871,(R Z7057 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u90 Z505 90),Z4084,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u84 Z1459 84),Z5704,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u43 Z2251 43),Z6540,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3075 u64 64),(R Z7322 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z813,Z4618,Z813,Z813⟩,⟨Z1756,Z5836,Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6725,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,Z7474,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R (R Z7704 u64 64) u94 94),(R u65 Z67 65)⟩,⟨(R u22 Z1113 22),(R Z4894 u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1985,(R Z6200 u94 94),Z1985,Z1985⟩,⟨(R u126 Z2774 126),Z6938,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z324 u23 23),Z3843,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u90 Z1353 90),Z5277,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2101 u72 72),Z6396,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2890,Z7112,Z2890,Z2890⟩⟩,⟨⟨(R u107 Z557 107),Z4238,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1601 93),Z5769,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2304 45),(R Z6584 u94 94),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R Z7360 u16 16),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4700,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u107 Z1818 107),Z5865,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z6787,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3413,(R Z7534 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R Z7773 u94 94),(R u65 Z126 65)⟩,⟨(R u87 Z1184 87),Z4997,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2026,(R (R Z6260 u16 16) u94 94),Z2026,Z2026⟩,⟨Z2819,(R Z6970 u64 64),Z2819,Z2819⟩⟩,⟨⟨Z365,Z3881,Z365,Z365⟩,⟨Z1386,Z5309,Z1386,Z1386⟩,⟨(R u43 Z2212 43),Z6438,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2976 90),(R Z7175 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z608,Z4492,Z608,Z608⟩,⟨Z1626,Z5791,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6612,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3263 u125 125),(R Z7414 u94 94),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z982,(R Z4774 u72 72),Z982,Z982⟩,⟨Z1853,Z6020,Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6824,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,Z7593,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,Z7646,(R u65 Z19 65)⟩,⟨(R u84 Z1035 84),(R Z4861 u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1892 45),(R Z6105 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2667 84),Z6858,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z189 u72 72),Z3761,(R Z7794 u94 94),(R Z189 u72 72)⟩,⟨Z1221,Z5030,Z1221,Z1221⟩,⟨Z2058,Z6312,Z2058,Z2058⟩,⟨Z2852,(R Z7007 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4032 u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),Z5687,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2239 107),Z6478,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3035 107),(R Z7277 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4574,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5818,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),Z6674,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3317,(R Z7455 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7673,(R u1 Z39 1)⟩,⟨(R u22 Z1101 22),(R Z4879 u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1965,Z6156,Z1965,Z1965⟩,⟨(R u113 Z2726 113),Z6898,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z260,Z3820,(R Z7841 u64 64),Z260⟩,⟨(R u93 Z1292 93),Z5248,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2078,Z6354,Z2078,Z2078⟩,⟨Z2877,(R Z7065 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u43 Z521 43),Z4106,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),Z5755,(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,⟨(R u107 Z2271 107),Z6548,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3091,(R Z7327 u16 16),Z3091,Z3091⟩⟩,⟨⟨Z822,Z4646,Z822,Z822⟩,⟨Z1771,Z5842,Z1771,Z1771⟩,⟨Z2522,Z6742,Z2522,Z2522⟩,⟨Z3359,Z7479,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R Z7737 u94 94),(R u65 Z71 65)⟩,⟨(R u22 Z1119 22),(R Z4900 u72 72),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R Z1993 u110 110),Z6226,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2789,Z6942,Z2789,Z2789⟩⟩,⟨⟨(R u87 Z342 87),Z3854,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5281,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6410,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7137 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z567,Z4474,Z567,Z567⟩,⟨(R u87 Z1606 87),Z5774,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2309 45),(R Z6588 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3232 u64 64),(R (R Z7366 u16 16) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z4734 u72 72),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u107 Z1830 107),Z5982,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),Z6800,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3432,(R (R Z7538 u64 64) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,Z3694,(R Z7778 u94 94),Z146⟩,⟨(R u87 Z1188 87),Z5012,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2038,(R Z6268 u16 16),Z2038,Z2038⟩,⟨(R u87 Z2823 87),Z6975,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z375 u16 16),Z3886,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1408,Z5666,Z1408,Z1408⟩,⟨(R u43 Z2222 43),(R Z6446 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2984 126),(R Z7206 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z614,Z4498,Z614,Z614⟩,⟨(R (R Z1648 u16 16) u64 64),Z5796,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6626 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3294 126),Z7420,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4778 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1862,Z6044,Z1862,Z1862⟩,⟨Z2628,Z6833,Z2628,Z2628⟩,⟨Z3496,(R Z7601 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z7654 u94 94),(R u65 Z23 65)⟩,⟨(R u84 Z1039 84),(R Z4865 u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1924 109),Z6112,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u84 Z2672 84),Z6870,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,Z7798,(R u1 Z206 1)⟩,⟨(R u87 Z1236 87),Z5038,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2062,(R Z6316 u94 94),Z2062,Z2062⟩,⟨(R Z2861 u64 64),(R Z7021 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4040 u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1449,Z5692,Z1449,Z1449⟩,⟨(R u43 Z2243 43),Z6486,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3044 107),(R Z7301 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z773 u77 77),Z4585,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5823,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6708 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3322,(R Z7459 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7677 u64 64),(R u1 Z43 1)⟩,⟨(R u22 Z1105 22),(R Z4884 u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1969,Z6178,Z1969,Z1969⟩,⟨(R u22 Z2747 22),(R Z6920 u16 16),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨(R u78 Z291 78),Z3825,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1336 90),Z5257,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2086,(R Z6366 u94 94),Z2086,Z2086⟩,⟨Z2881,Z7076,Z2881,Z2881⟩⟩,⟨⟨(R u43 Z531 43),Z4208,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1572,Z5760,Z1572,Z1572⟩,⟨(R u107 Z2275 107),(R Z6566 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3102,(R (R Z7334 u16 16) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4662,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z5849,Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R Z6767 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3382,(R Z7492 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R Z7753 u64 64),(R u1 Z92 1)⟩,⟨(R u87 Z1176 87),Z4928,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2002,(R Z6240 u16 16),Z2002,Z2002⟩,⟨Z2795,Z6953,Z2795,Z2795⟩⟩,⟨⟨(R u87 Z346 87),Z3861,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1362,Z5286,Z1362,Z1362⟩,⟨Z2176,Z6420,Z2176,Z2176⟩,⟨(R Z2942 u125 125),(R Z7141 u94 94),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z588 u16 16),Z4479,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1611 93),Z5779,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 Z2319 109),(R Z6596 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,(R Z7377 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z4743 u72 72),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1841,(R Z5994 u94 94),Z1841,Z1841⟩,⟨Z2574,Z6812,Z2574,Z2574⟩,⟨Z3437,Z7571,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3712,(R Z7782 u94 94),(R Z162 u20 20)⟩,⟨(R u87 Z1192 87),Z5016,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2046,(R Z6278 u16 16),Z2046,Z2046⟩,⟨Z2830,Z6980,Z2830,Z2830⟩⟩,⟨⟨Z406,(R Z4001 u72 72),Z406,Z406⟩,⟨Z1412,Z5671,Z1412,Z1412⟩,⟨(R u107 Z2226 107),Z6454,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z7224,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u45 Z631 45),Z4509,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1659,Z5801,Z1659,Z1659⟩,⟨(R Z2457 u16 16),Z6638,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3298,Z7426,Z3298,Z3298⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4783 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1875,Z6054,Z1875,Z1875⟩,⟨Z2645,Z6843,Z2645,Z2645⟩,⟨Z3503,Z7612,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z7623,(R u1 Z4 1)⟩,⟨(R u84 Z1028 84),(R Z4843 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1884,(R Z6068 u94 94),Z1884,Z1884⟩,⟨(R Z2654 u20 20),(R Z6851 u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u84 Z175 84),Z3719,(R Z7787 u94 94),(R u84 Z175 84)⟩,⟨(R u87 Z1198 87),Z5022,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2051,(R (R Z6290 u16 16) u64 64),Z2051,Z2051⟩,⟨Z2840,Z6997,Z2840,Z2840⟩⟩,⟨⟨(R Z455 u77 77),(R Z4011 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1432,Z5676,Z1432,Z1432⟩,⟨(R u107 Z2232 107),Z6464,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),Z7251,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),Z4555,(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1670,Z5807,Z1670,Z1670⟩,⟨Z2481,Z6656,Z2481,Z2481⟩,⟨(R u126 Z3305 126),Z7432,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3598,(R (R Z7659 u64 64) u94 94),(R u65 Z29 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z4871 u72 72),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1939,Z6130,Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z6886,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,Z7819,(R u65 Z233 65)⟩,⟨(R Z1278 u26 26),Z5046,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2067,Z6334,Z2067,Z2067⟩,⟨Z2868,(R Z7026 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4081,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5698,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2248 43),Z6518,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3061,(R Z7314 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z807 78),Z4596,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1749,Z5831,Z1749,Z1749⟩,⟨(R u113 Z2512 113),Z6721,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,Z7469,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R Z7684 u64 64),(R u65 Z64 65)⟩,⟨(R u22 Z1110 22),(R Z4890 u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1979,Z6188,Z1979,Z1979⟩,⟨(R u126 Z2768 126),Z6934,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z309,Z3830,Z309,Z309⟩,⟨(R u90 Z1347 90),Z5272,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2098 u72 72),Z6380,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2886,Z7103,Z2886,Z2886⟩⟩,⟨⟨(R u107 Z551 107),Z4228,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1593 u23 23) u29 29),Z5765,(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u45 Z2299 45),(R Z6578 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3195 126),(R (R Z7344 u16 16) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4684,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1802 43),Z5857,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2531 49),Z6781,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3395,(R Z7522 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R Z7765 u64 64),(R u65 Z117 65)⟩,⟨(R u87 Z1181 87),Z4993,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2021,(R Z6252 u16 16),Z2021,Z2021⟩,⟨(R Z2813 u23 23),Z6966,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z359,Z3868,Z359,Z359⟩,⟨Z1383,Z5299,Z1383,Z1383⟩,⟨(R Z2203 u110 110),Z6430,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z2971 u26 26) u62 62),Z7159,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z597,Z4488,Z597,Z597⟩,⟨(R u87 Z1616 87),Z5787,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2334 45),Z6602,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3260 u125 125),Z7405,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4748 u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1850,Z6007,Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6821,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,(R Z7577 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R Z7634 u94 94),(R u1 Z9 1)⟩,⟨(R u84 Z1032 84),(R Z4848 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1888,Z6086,Z1888,Z1888⟩,⟨(R u84 Z2663 84),(R (R Z6855 u64 64) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z182,Z3758,(R Z7791 u94 94),Z182⟩,⟨(R u22 Z1215 22),Z5026,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2055,Z6300,Z2055,Z2055⟩,⟨Z2846,(R Z7004 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4026 u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1440 90),Z5681,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2236 107),Z6472,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3028 107),(R Z7261 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4570,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1674 u94 94),Z5813,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R Z2485 u110 110),Z6666,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3309,Z7449,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3608,Z7668,(R u1 Z36 1)⟩,⟨(R u22 Z1098 22),(R Z4876 u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1959,Z6140,Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R Z6892 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3800,(R Z7836 u64 64),(R u22 Z250 22)⟩,⟨(R u90 Z1284 90),Z5051,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2075,(R Z6346 u64 64),Z2075,Z2075⟩,⟨Z2872,(R Z7058 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,⟨(R u93 Z1503 93),Z5706,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2252 43),Z6542,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3077 u64 64),(R (R Z7323 u16 16) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z815 78),Z4626,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1768,Z5838,Z1768,Z1768⟩,⟨(R u113 Z2516 113),Z6736,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,Z7475,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,(R Z7734 u94 94),(R u65 Z68 65)⟩,⟨(R u22 Z1114 22),(R Z4895 u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1988,Z6204,Z1988,Z1988⟩,⟨(R u126 Z2777 126),Z6939,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z325 u23 23),Z3845,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5278,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6402,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2891,Z7114,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z558 107),Z4240,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1602 93),Z5770,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2306 45),(R Z6585 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z7363 u16 16) u94 94),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4708,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u107 Z1819 107),Z5870,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6788,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,(R Z7535 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R (R Z7775 u64 64) u94 94),(R u65 Z127 65)⟩,⟨(R u87 Z1185 87),Z4998,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2029,(R Z6262 u16 16),Z2029,Z2029⟩,⟨(R u87 Z2820 87),Z6972,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨Z1398,Z5663,Z1398,Z1398⟩,⟨(R u43 Z2213 43),Z6440,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z2978 126),(R (R Z7179 u16 16) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z609,Z4494,Z609,Z609⟩,⟨Z1627,Z5792,Z1627,Z1627⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6616,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 Z3291 126),Z7417,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4775 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1856,Z6030,Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z6825,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,(R Z7598 u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,Z7648,(R u65 Z20 65)⟩,⟨(R u84 Z1036 84),(R Z4862 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u45 Z1898 45),(R Z6106 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u84 Z2669 84),Z6863,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z194,Z3762,(R (R Z7795 u64 64) u94 94),Z194⟩,⟨(R (R Z1226 u20 20) u23 23),Z5032,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2059,(R Z6313 u94 94),Z2059,Z2059⟩,⟨Z2853,(R (R Z7008 u64 64) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z486 78),(R Z4034 u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1445,Z5688,Z1445,Z1445⟩,⟨(R u107 Z2240 107),Z6480,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),(R Z7294 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z750,Z4575,Z750,Z750⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5819,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6688 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3318,(R Z7456 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7674,(R u1 Z40 1)⟩,⟨(R u22 Z1102 22),(R Z4880 u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1966,Z6160,Z1966,Z1966⟩,⟨(R Z2731 u125 125),(R Z6908 u94 94),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u22 Z263 22),Z3821,Z7843,(R u22 Z263 22)⟩,⟨(R u93 Z1293 93),Z5249,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2080,Z6356,Z2080,Z2080⟩,⟨Z2878,(R (R Z7067 u16 16) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z522 43),Z4108,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),Z5756,(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,⟨(R u107 Z2272 107),Z6550,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3096,(R Z7328 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R Z828 u72 72),Z4648,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1772,Z5843,Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z6755 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,Z7483,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3654,(R Z7738 u94 94),Z88⟩,⟨(R u22 Z1120 22),(R Z4902 u72 72),(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R Z1994 u110 110),(R Z6230 u64 64),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2790,Z6943,Z2790,Z2790⟩⟩,⟨⟨(R u87 Z343 87),Z3858,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5282,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6412,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7138 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z4476,Z579,Z579⟩,⟨Z1608,Z5775,Z1608,Z1608⟩,⟨(R u45 Z2310 45),(R Z6590 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3234 u64 64),(R (R Z7368 u16 16) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z4739 u72 72),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1833,Z5984,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6806,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3433,Z7553,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z152,Z3707,(R Z7779 u94 94),Z152⟩,⟨(R u87 Z1189 87),Z5013,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2041,(R Z6270 u16 16),Z2041,Z2041⟩,⟨Z2827,Z6976,Z2827,Z2827⟩⟩,⟨⟨(R Z377 u16 16),(R Z3974 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1409,Z5667,Z1409,Z1409⟩,⟨(R u43 Z2223 43),(R Z6448 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z7215,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z615,Z4499,Z615,Z615⟩,⟨(R (R Z1650 u16 16) u64 64),Z5797,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6628 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3295,(R Z7422 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4779 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1863,Z6046,Z1863,Z1863⟩,⟨Z2633,(R Z6839 u94 94),Z2633,Z2633⟩,⟨Z3498,(R Z7602 u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R Z7655 u94 94),(R u65 Z24 65)⟩,⟨(R u84 Z1040 84),(R Z4867 u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1925 109),Z6118,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2673 84),Z6871,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,(R Z7802 u64 64),(R u65 Z221 65)⟩,⟨(R u84 Z1245 84),Z5041,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2063,Z6318,Z2063,Z2063⟩,⟨(R Z2864 u64 64),Z7022,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4048 u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5693,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2244 43),Z6488,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3045 107),(R Z7303 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z774 u77 77),Z4586,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1731,Z5824,Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R Z6710 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3323,(R (R Z7460 u64 64) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7678,(R u1 Z44 1)⟩,⟨(R u22 Z1106 22),(R Z4885 u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1972,Z6180,Z1972,Z1972⟩,⟨(R u22 Z2750 22),(R (R Z6923 u16 16) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3826,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1337 90),Z5268,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2087,(R Z6368 u94 94),Z2087,Z2087⟩,⟨Z2882,Z7078,Z2882,Z2882⟩⟩,⟨⟨(R u107 Z542 107),Z4214,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1578,Z5761,Z1578,Z1578⟩,⟨(R u107 Z2276 107),(R Z6568 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3103,(R Z7337 u16 16),Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4664,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,Z5851,Z1781,Z1781⟩,⟨(R u49 Z2527 49),(R (R Z6770 u16 16) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3385,(R Z7503 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z7754,(R u1 Z100 1)⟩,⟨(R u87 Z1177 87),Z4931,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2006,(R Z6242 u16 16),Z2006,Z2006⟩,⟨(R Z2809 u23 23),Z6959,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z348 u72 72),Z3862,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1363,Z5288,Z1363,Z1363⟩,⟨Z2177,Z6422,Z2177,Z2177⟩,⟨Z2946,(R Z7142 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),Z4481,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5780,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u109 Z2322 109),(R (R Z6597 u64 64) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3242,(R Z7383 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z4744 u72 72),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1843,(R Z5996 u94 94),Z1843,Z1843⟩,⟨Z2575,Z6814,Z2575,Z2575⟩,⟨Z3439,Z7572,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3713,(R Z7783 u94 94),(R Z164 u20 20)⟩,⟨(R u87 Z1193 87),Z5017,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,(R Z6280 u16 16),Z2047,Z2047⟩,⟨(R u87 Z2831 87),(R Z6981 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4003 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5672,Z1413,Z1413⟩,⟨(R u107 Z2227 107),Z6456,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7229 u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4511,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1660,Z5802,Z1660,Z1660⟩,⟨(R (R Z2458 u16 16) u64 64),Z6648,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u126 Z3301 126),Z7427,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4839 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1876,Z6056,Z1876,Z1876⟩,⟨(R Z2650 u20 20),Z6844,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3505,(R Z7617 u64 64),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,Z7627,(R u1 Z5 1)⟩,⟨(R u84 Z1029 84),(R Z4844 u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1885,Z6074,Z1885,Z1885⟩,⟨Z2660,(R Z6852 u94 94),Z2660,Z2660⟩⟩,⟨⟨Z176,Z3721,(R Z7788 u94 94),Z176⟩,⟨(R u87 Z1199 87),Z5023,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2052,(R (R Z6292 u16 16) u64 64),Z2052,Z2052⟩,⟨Z2841,(R Z7001 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z459,(R Z4012 u72 72),Z459,Z459⟩,⟨(R (R Z1434 u20 20) u26 26),Z5677,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2233 107),Z6466,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3011 43),(R Z7258 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4562,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1671,Z5808,Z1671,Z1671⟩,⟨(R Z2482 u110 110),Z6658,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u126 Z3306 126),(R Z7433 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3599,Z7661,(R u65 Z30 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z4872 u72 72),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1943,Z6132,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6888,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R Z7822 u64 64),(R u65 Z239 65)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5047,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2068,Z6336,Z2068,Z2068⟩,⟨Z2869,(R Z7033 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z503 78),Z4082,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1455 90),Z5701,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2249 43),(R Z6534 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3067,(R Z7320 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z809,Z4602,Z809,Z809⟩,⟨Z1754,Z5832,Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z6722 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,Z7470,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R Z7687 u64 64),(R u65 Z65 65)⟩,⟨(R u22 Z1111 22),(R Z4891 u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1981,Z6194,Z1981,Z1981⟩,⟨(R u126 Z2771 126),Z6936,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z315,Z3831,Z315,Z315⟩,⟨(R u90 Z1348 90),Z5273,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2099 u72 72),Z6386,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2888,Z7108,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z554 107),Z4232,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1599 93),Z5767,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2300 45),(R Z6580 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R Z7353 u16 16) u94 94),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z883,Z4694,Z883,Z883⟩,⟨Z1807,Z5859,Z1807,Z1807⟩,⟨(R u49 Z2532 49),(R Z6784 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3399,(R Z7532 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R Z7768 u64 64),(R u65 Z118 65)⟩,⟨(R u87 Z1182 87),Z4995,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2022,(R Z6256 u16 16),Z2022,Z2022⟩,⟨Z2816,Z6967,Z2816,Z2816⟩⟩,⟨⟨Z360,Z3875,Z360,Z360⟩,⟨Z1384,Z5303,Z1384,Z1384⟩,⟨(R Z2204 u110 110),Z6434,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R (R Z2972 u26 26) u62 62),Z7160,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z602,Z4489,Z602,Z602⟩,⟨(R u87 Z1618 87),Z5789,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6604,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3261 u125 125),Z7411,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4750 u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1851,Z6008,Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z6822,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3467,(R Z7579 u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z7637,(R u1 Z12 1)⟩,⟨(R u84 Z1033 84),(R Z4859 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1889,Z6094,Z1889,Z1889⟩,⟨(R u84 Z2664 84),Z6856,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 Z183 84),Z3759,(R Z7792 u94 94),(R u84 Z183 84)⟩,⟨(R u22 Z1216 22),Z5028,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2056,Z6302,Z2056,Z2056⟩,⟨Z2847,(R Z7005 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R Z483 u26 26),(R Z4028 u72 72),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5683,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2237 107),Z6474,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3031 107),(R Z7262 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4572,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1675 u94 94),Z5815,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2490 49),(R Z6670 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3310,(R Z7453 u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,Z7669,(R u1 Z37 1)⟩,⟨(R u22 Z1099 22),(R Z4877 u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1962,Z6146,Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z6895,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z251,Z3811,Z7837,Z251⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5053,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2076,(R Z6348 u64 64),Z2076,Z2076⟩,⟨Z2874,(R (R Z7059 u16 16) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u43 Z516 43),Z4088,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),Z5753,(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R u107 Z2269 107),Z6543,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3078 u64 64),(R Z7325 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z816 78),Z4628,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1769,Z5839,Z1769,Z1769⟩,⟨(R u113 Z2517 113),(R Z6739 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,Z7476,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R Z7735 u94 94),(R u65 Z69 65)⟩,⟨(R u22 Z1115 22),(R Z4897 u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z1990 u110 110),Z6210,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2783 u86 86),Z6940,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z340 87),Z3847,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5279,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6404,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2892,(R Z7128 u94 94),Z2892,Z2892⟩⟩,⟨⟨Z559,Z4244,Z559,Z559⟩,⟨(R u87 Z1603 87),Z5771,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2307 45),(R Z6586 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7364 u16 16) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z936,Z4712,Z936,Z936⟩,⟨(R u107 Z1827 107),Z5976,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),Z6789,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3418,(R Z7536 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3688,(R Z7776 u94 94),Z139⟩,⟨(R u87 Z1186 87),Z4999,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(R Z6264 u16 16),Z2032,Z2032⟩,⟨Z2821,(R Z6973 u94 94),Z2821,Z2821⟩⟩,⟨⟨Z369,Z3884,Z369,Z369⟩,⟨Z1399,Z5664,Z1399,Z1399⟩,⟨(R u43 Z2214 43),Z6442,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7193 u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z610,Z4496,Z610,Z610⟩,⟨Z1630,Z5793,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6620,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3292 126),Z7418,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4776 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1858,(R Z6040 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R Z6828 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,(R Z7599 u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R Z7652 u94 94),(R u65 Z21 65)⟩,⟨(R u84 Z1037 84),(R Z4863 u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u45 Z1905 45),(R Z6108 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u84 Z2670 84),(R Z6868 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R (R Z7796 u64 64) u94 94),(R u1 Z195 1)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5035,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2060,(R Z6314 u94 94),Z2060,Z2060⟩,⟨Z2856,Z7010,Z2856,Z2856⟩⟩,⟨⟨(R u90 Z488 90),(R Z4036 u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u84 Z1447 84),Z5689,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2241 107),Z6482,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),(R Z7295 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z758,Z4576,Z758,Z758⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5820,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),Z6690,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,(R Z7457 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7675,(R u1 Z41 1)⟩,⟨(R u22 Z1103 22),(R Z4882 u72 72),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1967,(R Z6168 u64 64),Z1967,Z1967⟩,⟨Z2734,(R Z6917 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z269 u14 14),Z3823,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1299 93),Z5254,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2081,Z6362,Z2081,Z2081⟩,⟨Z2879,Z7069,Z2879,Z2879⟩⟩,⟨⟨(R u43 Z525 43),Z4112,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R u93 (R Z1518 u77 77) 93) u125 125),Z5757,(R (R u93 (R Z1518 u77 77) 93) u125 125),(R (R u93 (R Z1518 u77 77) 93) u125 125)⟩,⟨(R u107 Z2273 107),Z6554,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3100,(R Z7330 u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4652,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,Z5846,Z1778,Z1778⟩,⟨(R u49 Z2524 49),Z6758,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,Z7484,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R (R Z7740 u64 64) u94 94),(R u1 Z89 1)⟩,⟨(R u22 Z1121 22),Z4925,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨(R Z1995 u110 110),(R Z6234 u16 16),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2792,(R Z6945 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z344,Z3859,Z344,Z344⟩,⟨Z1360,Z5284,Z1360,Z1360⟩,⟨Z2155,(R Z6414 u94 94),Z2155,Z2155⟩,⟨(R u113 Z2928 113),(R Z7139 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4477,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 (R u87 Z1609 87) 93),Z5776,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,⟨(R u45 Z2311 45),(R Z6592 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3235 u64 64),(R (R (R Z7369 u16 16) u64 64) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4741 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,Z5990,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6808,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3434,Z7568,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z154,Z3708,(R Z7780 u94 94),Z154⟩,⟨(R u87 Z1190 87),Z5014,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,(R Z6272 u16 16),Z2043,Z2043⟩,⟨(R u87 Z2828 87),Z6977,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z378 u16 16),(R Z3976 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1410,Z5668,Z1410,Z1410⟩,⟨(R u43 Z2224 43),Z6450,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2987 90),(R Z7218 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z616,Z4500,Z616,Z616⟩,⟨(R (R Z1651 u16 16) u64 64),Z5798,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2435,Z6630,Z2435,Z2435⟩,⟨Z3296,Z7424,Z3296,Z3296⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4780 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1867,Z6050,Z1867,Z1867⟩,⟨Z2636,Z6841,Z2636,Z2636⟩,⟨Z3500,(R Z7603 u94 94),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R Z7656 u94 94),(R u65 Z26 65)⟩,⟨(R u84 Z1041 84),(R Z4868 u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1930 109),Z6120,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u84 Z2674 84),Z6872,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3771,Z7803,(R u65 Z226 65)⟩,⟨Z1254,Z5042,Z1254,Z1254⟩,⟨Z2064,Z6320,Z2064,Z2064⟩,⟨(R Z2865 u64 64),Z7023,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4056,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1451 90),Z5694,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2245 43),(R Z6490 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3052,(R Z7307 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z776 u77 77),Z4587,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1742,Z5825,Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R Z6712 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3324,Z7462,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7679,(R u1 Z45 1)⟩,⟨(R u22 Z1107 22),(R Z4886 u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1973,Z6182,Z1973,Z1973⟩,⟨(R Z2755 u62 62),(R Z6926 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z300,Z3827,Z300,Z300⟩,⟨(R u90 Z1341 90),Z5269,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2092,Z6372,Z2092,Z2092⟩,⟨Z2883,(R Z7086 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z545 107),Z4216,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1579,Z5762,Z1579,Z1579⟩,⟨(R u107 Z2277 107),(R Z6572 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3104,(R Z7339 u16 16),Z3104,Z3104⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4672,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z5853,Z1782,Z1782⟩,⟨(R u49 Z2528 49),(R Z6773 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3388,Z7506,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3674,Z7755,(R u1 Z104 1)⟩,⟨(R u87 Z1178 87),Z4933,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2017,(R Z6244 u16 16),Z2017,Z2017⟩,⟨(R Z2810 u23 23),Z6961,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z354,Z3863,Z354,Z354⟩,⟨Z1365,Z5291,Z1365,Z1365⟩,⟨Z2178,Z6424,Z2178,Z2178⟩,⟨Z2949,(R (R Z7144 u64 64) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R Z591 u16 16),Z4483,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5782,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R Z6598 u64 64) u94 94),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,⟨Z3244,(R Z7384 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R u84 Z970 84),(R Z4745 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1844,Z6000,Z1844,Z1844⟩,⟨(R u49 Z2576 49),(R Z6817 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,Z7573,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3715,(R Z7784 u94 94),(R Z165 u20 20)⟩,⟨(R u87 Z1194 87),Z5018,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2048,(R Z6282 u16 16),Z2048,Z2048⟩,⟨(R u87 Z2832 87),(R Z6983 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4004 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,Z5673,Z1419,Z1419⟩,⟨(R u107 Z2228 107),(R Z6458 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,Z7232,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z708 78),Z4512,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1661,Z5803,Z1661,Z1661⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6650 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u126 Z3302 126),Z7428,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4840 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1879,Z6058,Z1879,Z1879⟩,⟨(R Z2651 u20 20),(R Z6848 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3506,Z7618,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3533,Z7628,(R u1 Z6 1)⟩,⟨(R u84 Z1030 84),(R Z4845 u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1886,Z6078,Z1886,Z1886⟩,⟨(R u84 Z2661 84),(R Z6853 u94 94),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3722,(R Z7789 u94 94),(R u84 Z177 84)⟩,⟨(R u87 Z1200 87),Z5024,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2053,Z6294,Z2053,Z2053⟩,⟨Z2843,(R Z7002 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z463,(R Z4020 u72 72),Z463,Z463⟩,⟨(R (R Z1435 u20 20) u26 26),Z5679,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2234 107),Z6468,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3018 43),(R Z7259 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4564,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R Z1672 u94 94),Z5810,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2483 u110 110),Z6662,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3307,(R Z7444 u94 94),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3601,Z7663,(R u65 Z32 65)⟩,⟨(R u22 Z1096 22),(R Z4873 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1955,(R Z6134 u94 94),Z1955,Z1955⟩,⟨(R u113 Z2708 113),Z6889,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3795,Z7833,(R Z244 u77 77)⟩,⟨(R u93 (R u90 Z1281 90) 93),Z5048,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2069,Z6338,Z2069,Z2069⟩,⟨Z2870,(R Z7056 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4083,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u84 Z1457 84),Z5702,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u43 Z2250 43),(R Z6536 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3073 u64 64),(R Z7321 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z810,Z4606,Z810,Z810⟩,⟨Z1755,Z5834,Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z6724,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,(R Z7473 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7701 u94 94),(R u65 Z66 65)⟩,⟨(R u22 Z1112 22),(R Z4893 u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1982,(R Z6198 u94 94),Z1982,Z1982⟩,⟨Z2772,(R Z6937 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R Z323 u23 23),Z3842,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1349 90),Z5276,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2100 u72 72),Z6394,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2889,(R Z7109 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z556 107),Z4236,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5768,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 Z2301 45),(R Z6582 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R Z7358 u16 16),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4696,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u107 Z1815 107),Z5863,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z6786,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3412,(R Z7533 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R Z7772 u94 94),(R u65 Z125 65)⟩,⟨(R u87 Z1183 87),Z4996,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2025,(R (R Z6258 u16 16) u94 94),Z2025,Z2025⟩,⟨(R u87 Z2817 87),Z6968,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z363,Z3880,Z363,Z363⟩,⟨Z1385,Z5307,Z1385,Z1385⟩,⟨(R Z2206 u110 110),Z6436,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 Z2973 126),(R Z7162 u64 64),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z603,Z4491,Z603,Z603⟩,⟨Z1625,Z5790,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6608,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3262,Z7413,Z3262,Z3262⟩⟩,⟨⟨(R u87 Z981 87),(R Z4772 u72 72),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1852,Z6014,Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z6823,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,(R Z7588 u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R Z7643 u94 94),(R u1 Z18 1)⟩,⟨(R u84 Z1034 84),(R Z4860 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1890,Z6102,Z1890,Z1890⟩,⟨Z2666,Z6857,Z2666,Z2666⟩⟩,⟨⟨(R u84 Z187 84),Z3760,(R (R Z7793 u64 64) u94 94),(R u84 Z187 84)⟩,⟨(R u22 Z1217 22),Z5029,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2057,Z6304,Z2057,Z2057⟩,⟨Z2850,(R Z7006 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4030 u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5686,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2238 107),Z6476,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3033 107),(R (R Z7264 u64 64) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4573,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1677 u94 94),Z5817,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2491 49),(R Z6672 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3315,(R Z7454 u94 94),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7672 u64 64),(R u1 Z38 1)⟩,⟨(R u22 Z1100 22),(R Z4878 u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1964,Z6148,Z1964,Z1964⟩,⟨(R u113 Z2720 113),Z6897,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3818,(R Z7839 u64 64),(R u22 Z259 22)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5055,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2077,Z6350,Z2077,Z2077⟩,⟨Z2876,(R Z7062 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z519 43),Z4096,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),Z5754,(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,⟨(R u107 Z2270 107),Z6546,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3089,(R Z7326 u16 16),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z819 78),Z4632,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1770,Z5840,Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z6741,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,(R Z7478 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7736 u94 94),(R u65 Z70 65)⟩,⟨(R u22 Z1116 22),(R Z4898 u72 72),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨(R Z1991 u110 110),Z6218,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2787,Z6941,Z2787,Z2787⟩⟩,⟨⟨Z341,Z3848,Z341,Z341⟩,⟨(R (R u90 Z1356 90) u94 94),Z5280,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6406,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2898 49),Z7131,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨Z1604,Z5773,Z1604,Z1604⟩,⟨(R u45 Z2308 45),(R Z6587 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3211,(R (R Z7365 u16 16) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4728,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u107 Z1828 107),Z5978,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),(R Z6797 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3420,(R Z7537 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R Z7777 u94 94),Z141⟩,⟨(R u87 Z1187 87),Z5001,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2035,(R Z6266 u16 16),Z2035,Z2035⟩,⟨(R u87 Z2822 87),Z6974,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z372,Z3885,Z372,Z372⟩,⟨Z1407,Z5665,Z1407,Z1407⟩,⟨(R u43 Z2221 43),Z6444,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z2983 126),Z7199,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z612,Z4497,Z612,Z612⟩,⟨Z1636,Z5795,Z1636,Z1636⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6624,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3293 126),Z7419,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4777 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1859,Z6042,Z1859,Z1859⟩,⟨Z2626,(R Z6830 u94 94),Z2626,Z2626⟩,⟨Z3495,(R Z7600 u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7653 u94 94),(R u65 Z22 65)⟩,⟨(R u84 Z1038 84),(R Z4864 u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 Z1918 109),Z6110,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2671,Z6869,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z200 1),Z3764,Z7797,(R u1 Z200 1)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5036,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨Z2061,(R Z6315 u94 94),Z2061,Z2061⟩,⟨Z2859,Z7016,Z2859,Z2859⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4038 u72 72),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u84 Z1448 84),Z5690,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2242,Z6484,Z2242,Z2242⟩,⟨(R u107 Z3042 107),(R (R Z7298 u16 16) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z772 u77 77),Z4580,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5822,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z6696,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3320,(R Z7458 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7676,(R u1 Z42 1)⟩,⟨(R u22 Z1104 22),(R Z4883 u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1968,(R Z6172 u16 16),Z1968,Z1968⟩,⟨Z2737,(R Z6919 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R u78 Z282 78),Z3824,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1335 90),Z5255,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2083,Z6364,Z2083,Z2083⟩,⟨Z2880,(R Z7073 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u43 Z530 43),Z4206,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62),Z5758,(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62),(R (R (R (R Z1542 u14 14) u26 26) u29 29) u62 62)⟩,⟨(R u107 Z2274 107),Z6560,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3101,(R (R Z7331 u16 16) u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,Z5847,Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z6766 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,(R Z7485 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,Z7748,(R u1 Z91 1)⟩,⟨(R u87 Z1175 87),Z4927,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1996,(R Z6236 u16 16),Z1996,Z1996⟩,⟨Z2793,(R Z6950 u94 94),Z2793,Z2793⟩⟩,⟨⟨(R u87 Z345 87),Z3860,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1361,Z5285,Z1361,Z1361⟩,⟨Z2175,(R Z6416 u94 94),Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R Z7140 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4478,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1610 93),Z5778,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 Z2318 109),(R Z6594 u94 94),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3236 u64 64),(R (R Z7376 u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z4742 u72 72),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1840,Z5992,Z1840,Z1840⟩,⟨(R u113 Z2558 113),(R Z6809 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3436,(R Z7569 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z159,Z3710,(R (R Z7781 u64 64) u94 94),Z159⟩,⟨(R u87 Z1191 87),Z5015,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2044,(R Z6274 u16 16),Z2044,Z2044⟩,⟨(R u87 Z2829 87),Z6978,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z379 u16 16),(R Z3984 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1411,Z5669,Z1411,Z1411⟩,⟨(R u43 Z2225 43),Z6452,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2989 126),Z7223,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z617,Z4504,Z617,Z617⟩,⟨Z1657,Z5799,Z1657,Z1657⟩,⟨(R Z2456 u64 64),Z6632,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3297,(R Z7425 u94 94),Z3297,Z3297⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4781 u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1869,Z6052,Z1869,Z1869⟩,⟨Z2639,Z6842,Z2639,Z2639⟩,⟨Z3501,(R (R Z7604 u64 64) u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R Z7657 u94 94),(R u65 Z27 65)⟩,⟨Z1042,(R Z4869 u72 72),Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z6122,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,(R Z6873 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z227 65),Z3773,Z7804,(R u65 Z227 65)⟩,⟨(R (R Z1275 u26 26) u29 29),Z5043,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2065,Z6326,Z2065,Z2065⟩,⟨(R Z2866 u64 64),Z7024,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),Z4074,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1452 90),Z5695,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2246 43),(R Z6492 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3054,(R Z7308 u16 16),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z804 78),Z4588,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1744,Z5827,Z1744,Z1744⟩,⟨(R u113 Z2510 113),Z6713,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,Z7464,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7682,(R u65 Z62 65)⟩,⟨(R u22 Z1108 22),(R Z4888 u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1975,Z6184,Z1975,Z1975⟩,⟨(R u126 Z2762 126),(R Z6928 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z302,Z3828,Z302,Z302⟩,⟨(R u90 Z1342 90),Z5270,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2096,Z6374,Z2096,Z2096⟩,⟨Z2884,Z7095,Z2884,Z2884⟩⟩,⟨⟨(R u107 Z547 107),Z4220,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1582,Z5763,Z1582,Z1582⟩,⟨(R u107 Z2278 107),(R Z6574 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3117 45),(R Z7341 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4674,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,Z5854,Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3390,(R Z7511 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,Z7757,(R u65 Z115 65)⟩,⟨(R u87 Z1179 87),Z4936,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2018,(R Z6246 u16 16),Z2018,Z2018⟩,⟨(R Z2811 u23 23),(R Z6962 u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z356,Z3864,Z356,Z356⟩,⟨Z1368,Z5294,Z1368,Z1368⟩,⟨Z2201,Z6426,Z2201,Z2201⟩,⟨Z2960,Z7152,Z2960,Z2960⟩⟩,⟨⟨Z592,Z4485,Z592,Z592⟩,⟨(R u93 Z1614 93),Z5783,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2330 45),(R (R Z6599 u64 64) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3246,(R (R Z7387 u16 16) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u84 Z971 84),(R Z4746 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1847,Z6005,Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z6819,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3463,Z7574,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3716,(R Z7785 u94 94),(R Z166 u20 20)⟩,⟨(R u87 Z1195 87),Z5020,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2049,(R Z6284 u16 16),Z2049,Z2049⟩,⟨(R u87 Z2833 87),(R Z6992 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4009 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1420,Z5674,Z1420,Z1420⟩,⟨(R u107 Z2229 107),(R Z6460 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3002 43),Z7234,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z4553,(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1668,Z5804,Z1668,Z1668⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6652 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u126 Z3303 126),Z7429,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4841 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1880,Z6062,Z1880,Z1880⟩,⟨(R Z2652 u20 20),(R Z6849 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3517,Z7619,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37216 ok37216)
