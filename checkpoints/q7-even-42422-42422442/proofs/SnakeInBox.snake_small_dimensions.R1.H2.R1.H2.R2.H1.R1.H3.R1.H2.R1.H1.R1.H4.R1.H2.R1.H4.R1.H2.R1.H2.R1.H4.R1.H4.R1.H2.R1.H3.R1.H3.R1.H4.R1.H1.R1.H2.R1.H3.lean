import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s29294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 1008919572671741980) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015911309471) (lf 6494019600652427411464) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577798375) (lf 8781496947082539794470) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812916909) (lf 100067638165556) (lf 130304812916909) (lf 130304812916909)) (node (lf 8634004080183119200394) (lf 6567806579146423091212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718443) (lf 9003083061446384140336) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854089) (lf 12080930868) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369121227842846736) (lf 1004399483322499084) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 974919) (lf 8707709957593427836942) (lf 974919) (lf 974919)) (lf 2089207)) (node (node (lf 10671579283) (lf 1135023662652096528) (lf 10671579283) (lf 10671579283)) (node (lf 16577388711) (lf 1044951124644003900) (lf 16577388711) (lf 16577388711)) (node (lf 14832804045) (lf 9002758795676143108132) (lf 14832804045) (lf 14832804045)) (lf 141304358985919))) (node (node (node (lf 1335435) (lf 3506485) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 123155906297886) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1614019) (lf 7010564463514253410312) (lf 1614019) (lf 1614019)) (node (lf 1621353596925313064) (lf 9002803834970951778346) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10403029131) (lf 3244399) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 138550679928886) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 7010564465713276665868) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958121) (lf 9003074055346641010738) (lf 1958121) (lf 1958121))) (node (node (lf 46731190542357) (lf 83564762955792) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929061900174174208146) (lf 1004393987374891044) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002143725928598) (lf 6272640663966070390804) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2105561)) (node (node (lf 999903581552459926) (lf 113259898847256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105016045559963) (lf 1153049062116687976) (lf 105016045559963) (lf 105016045559963)) (node (lf 876645) (lf 9002803831672416895012) (lf 876645) (lf 876645)) (lf 2105599))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 13422362664) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 9003074032256896827400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792478797) (lf 9445615764733333897258) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81000834017453136196747268) (lf 3506557) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318524510375) (lf 113263388508236) (lf 97318524510375) (lf 97318524510375)) (node (lf 1843407) (lf 9445615748240659480588) (lf 1843407) (lf 1843407)) (node (lf 1990771) (lf 8781713131959281877052) (lf 1990771) (lf 1990771))) (node (node (lf 7822230218758660702340) (lf 139646432673808) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058227) (lf 1004399485067329574) (lf 12685058227) (lf 12685058227)) (node (lf 1007709) (lf 8707655917696434176020) (lf 1007709) (lf 1007709)) (lf 9372081034555501134010)) (node (node (lf 352291) (lf 112155286634524) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 6936615357632695353352) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 9445588739837034741796) (lf 1990819) (lf 1990819)) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 113261241024556) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512009) (lf 6493992581253686394892) (lf 13490512009) (lf 13490512009)) (node (lf 16980484269) (lf 8707709976285125509168) (lf 16980484269) (lf 16980484269))) (node (node (lf 43433863667727) (lf 1597456) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 950349690455752712) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 9445471634152094990350) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549875)) (node (node (lf 12282224791) (lf 1135002771930857488) (lf 12282224791) (lf 12282224791)) (node (lf 134702322458773) (lf 950362887279837232) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 9002893894868871446548) (lf 1663131) (lf 1663131)) (lf 139104664395965)) (node (node (lf 1026919682631049378) (lf 12214255644) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 138551150198964) (lf 6936714436824497684488) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638241445) (lf 9002776811174164250662) (lf 15638241445) (lf 15638241445)) (lf 3293461)))) (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 819741997224230942) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551866527) (lf 8781415865796572561416) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911047) (lf 9445615762534310641702) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187370117) (lf 3178857) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884109) (lf 113261777895476) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 8707628891700623392780) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 8560136024794692288562) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 12483584058) (lf 3288473613) (lf 3288473613)) (node (lf 32439284441139) (lf 1153044109549633548) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777863) (lf 9445615749340171108366) (lf 1777863) (lf 1777863)) (lf 16577880247)) (node (node (lf 12550627467) (lf 10200776728) (lf 12550627467) (lf 12550627467)) (node (lf 1499317) (lf 1098994320172548156) (lf 1499317) (lf 1499317)) (node (lf 794719) (lf 7231889378995314442276) (lf 794719) (lf 794719)) (lf 9445881521099734106334))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 819750793317302312) (lf 102816082665643) (lf 102816082665643)) (node (lf 46734412161093) (lf 7010609499510527197192) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449976939) (lf 8707664936990316838954) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 61027123601455) (lf 113262180548666) (lf 61027123601455) (lf 61027123601455)) (node (lf 12322848423038629232654) (lf 7010609501709550452748) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1958065) (lf 8560145037491505184828) (lf 1958065) (lf 1958065))) (node (node (lf 83417800140907063963435012) (lf 1134990677302771728) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661834773) (lf 950357388916310052) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288969) (lf 8781397857995132813332) (lf 6510288969) (lf 6510288969)) (lf 8523849851)) (node (node (lf 2080612377) (lf 139648178307096) (lf 2080612377) (lf 2080612377)) (node (lf 138001394393267) (lf 5239505895649074839560) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 8560090981101837107236) (lf 1892581) (lf 1892581)) (lf 17249050849))) (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416811) (lf 15033172008) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512007) (lf 6493893502061884063756) (lf 13490512007) (lf 13490512007)) (node (lf 13429720636300764741676) (lf 9445777894319919530026) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 94567463469188) (lf 3408255) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015240155303) (lf 139651667968076) (lf 105015240155303) (lf 105015240155303)) (node (lf 1843401) (lf 8781713105571002810380) (lf 1843401) (lf 1843401)) (node (lf 16846332147) (lf 9445831947411052724284) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080579607) (lf 10603446288) (lf 2080579607) (lf 2080579607)) (node (lf 103915996995749) (lf 1044957720237375526) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825608356753915930) (lf 7010564470111323176980) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70926889558077)) (node (node (lf 1400995) (lf 139646432772124) (lf 1400995) (lf 1400995)) (node (lf 33539064438813) (lf 6272559592575707807752) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 8781695104366632828964) (lf 7852597349) (lf 7852597349)) (lf 3178765))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 139649520484396) (lf 59927477723149) (lf 59927477723149)) (node (lf 119310502109321) (lf 8707601870102859120652) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307497500845) (lf 8707718983484380266544) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955783) (lf 286748) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781442908838841073806) (lf 1004399483054063624) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007206549) (lf 6494019603950962294798) (lf 134705007206549) (lf 134705007206549)) (lf 16980549845)) (node (node (lf 1677893641) (lf 1144014369366392848) (lf 1677893641) (lf 1677893641)) (node (lf 30239992635415) (lf 1044957720908464176) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321741) (lf 8781713109969049321492) (lf 6510321741) (lf 6510321741)) (lf 9445872513899808129212)) (node (node (lf 1368103) (lf 13690830876) (lf 1368103) (lf 1368103)) (node (lf 34638576148527) (lf 8781388844198808289288) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443547845) (lf 8560081975002093977638) (lf 16443547845) (lf 16443547845)) (lf 3408159)))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 95668115193886) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551768223) (lf 7010555456314998652936) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076870068535266164902) (lf 9445795906519405789222) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803497552822404) (lf 3342697) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 139650057355316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124504285601103884) (lf 6936768482219049484300) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040714415) (lf 9445579740334361378866) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (node (lf 92487031319406406267060242) (lf 1071979316391034894) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 2023635) (lf 6567779561946705330196) (lf 2023635) (lf 2023635)) (lf 2023669)) (node (node (lf 85837127663780156267462668) (lf 1143997876691861528) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 1153024867290570812) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 9445498667844487168036) (lf 1843423) (lf 1843423)) (lf 9408965512754617893054))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 1144009971319816232) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681115943859833552900) (lf 8781496930589865377800) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846266603) (lf 8707709972986590625834) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 139650460008506) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893165199) (lf 8781496932788888633356) (lf 13893165199) (lf 13893165199)) (node (lf 2105581) (lf 8560172059089269456956) (lf 2105581) (lf 2105581))) (node (node (lf 117108257235091) (lf 94560953008144) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412501) (lf 1044951123033391140) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777877) (lf 7231889370199221420052) (lf 1777877) (lf 1777877)) (lf 16980599027)) (node (node (lf 6509813785) (lf 86864103194652) (lf 6509813785) (lf 6509813785)) (node (lf 102816351084699) (lf 6936606350433440595976) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 7010609514903689986084) (lf 1876131) (lf 1876131)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3440973) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898317) (lf 1008916274136809512) (lf 33538124898317) (lf 33538124898317)) (node (lf 1646665) (lf 6124985642184786214924) (lf 1646665) (lf 1646665)) (node (lf 16980484331) (lf 7231925414389403238448) (lf 16980484331) (lf 16980484331))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105904807) (lf 139651802185806) (lf 105015105904807) (lf 105015105904807)) (node (lf 1745107) (lf 6124985643284297842702) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 9003083092232709718120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 123151745089552) (lf 3691241495) (lf 3691241495)) (node (lf 12685058213) (lf 950362886877184042) (lf 12685058213) (lf 12685058213)) (node (lf 2056413) (lf 7010609506107596963860) (lf 2056413) (lf 2056413)) (lf 114852675792889672658419772)) (node (node (lf 88255274378863047984037892) (lf 954857684640038940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 8707529810309797806088) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693637) (lf 9003074047650059616292) (lf 7315693637) (lf 7315693637)) (lf 3293453))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 102266258800686) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 6494001588452941152268) (lf 15638012041) (lf 15638012041)) (node (lf 69826438324303) (lf 9002893910262034235440) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 927837190347636870) (lf 10940039198) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 26941189365801) (lf 1044951121154342920) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002018649834406036) (lf 7010555459613533536270) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443416757)) (node (node (lf 10268876937) (lf 13825064976) (lf 10268876937) (lf 10268876937)) (node (lf 11437512784544503578646) (lf 950362887414054962) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389369941) (lf 9445831925420820168724) (lf 8389369941) (lf 8389369941)) (lf 70927023792239)) (node (node (lf 88859811084653856798556166) (lf 16912449564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705583) (lf 6494001586253917896712) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 7010564480006927826982) (lf 1892455) (lf 1892455)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 1204359) (lf 1204359)) (node (lf 10920688686960707141640) (lf 109961766567966) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1144019321196232862) (lf 8781442887394336833544) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1621353597059760200) (lf 6936768498711723900970) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1006739467) (lf 3309933) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 109963377180726) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480325) (lf 8707655913298387664908) (lf 15906480325) (lf 15906480325)) (node (lf 16040960233) (lf 9445588747533616136242) (lf 16040960233) (lf 16040960233))) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 950357387842568212) (lf 133603213631667) (lf 133603213631667)) (node (lf 1826967) (lf 8560027921910960783380) (lf 1826967) (lf 1826967)) (lf 16443580633)) (node (node (lf 86441664369572064459407374) (lf 100065759117336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576115755) (lf 1153037515835310142) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 7231916400593078714404) (lf 1843297) (lf 1843297)) (lf 211114890592352))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695816810658) (lf 12214255656) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8412670172896167502018) (lf 8781505937789120135176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846250155) (lf 8560145027595900534826) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 61027123585063) (lf 116561655005256) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092016033906830) (lf 9445588726642895208460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248886961) (lf 8707908141265799938108) (lf 17248886961) (lf 17248886961))) (node (node (lf 117110136283269) (lf 112155286536208) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 1071972720797663268) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777865) (lf 9445498659048394145812) (lf 1777865) (lf 1777865)) (lf 17114816747)) (node (node (lf 6509797393) (lf 95660598951964) (lf 6509797393) (lf 6509797393)) (node (lf 9224227824150620029082) (lf 8707493781512778776584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 8781496945983028166692) (lf 1990891) (lf 1990891)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532535098123534344) (lf 8707529812508821061644) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16980484325) (lf 9445534703238575964208) (lf 16980484325) (lf 16980484325))) (node (node (lf 43431850270727) (lf 4496523280) (lf 43431850270727) (lf 43431850270727)) (node (lf 131404458746027) (lf 138553498501216) (lf 131404458746027) (lf 131404458746027)) (node (lf 1744981) (lf 6272631653468280750094) (lf 1744981) (lf 1744981)) (node (lf 68727329300565) (lf 9445831973799331790956) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282175639) (lf 819750793317302288) (lf 12282175639) (lf 12282175639)) (node (lf 16443154597) (lf 1062965521945559082) (lf 16443154597) (lf 16443154597)) (node (lf 1728715) (lf 9002857866071852417044) (lf 1728715) (lf 1728715)) (lf 114852675792886373586534460)) (node (node (lf 125906229502117) (lf 927837185984806940) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021045) (lf 6125057697579801018376) (lf 139100906021045) (lf 139100906021045)) (node (lf 6778560549) (lf 6494019617145101828134) (lf 6778560549) (lf 6778560549)) (lf 3293455))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511141) (lf 116559910174766) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 8560036924712169029644) (lf 5302231115) (lf 5302231115)) (node (lf 13503584176538450182190) (lf 9003056039848619868208) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9346855575561) (lf 1597480) (lf 9346855575561) (lf 9346855575561)) (node (lf 11215841098488869093392) (lf 950349690724188172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 729159) (lf 6936777490517815869454) (lf 729159) (lf 729159)) (lf 134705544077493)) (node (node (lf 1269787) (lf 17046683664) (lf 1269787) (lf 1269787)) (node (lf 12282388631) (lf 1153044112099770418) (lf 12282388631) (lf 12282388631)) (node (lf 8389369885) (lf 6936723459416915230756) (lf 8389369885) (lf 8389369885)) (lf 115457138711704186097745982)) (node (node (lf 127005875298439) (lf 954875276826345500) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216672799) (lf 8560036922513145774088) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449927719) (lf 7010609516003201613862) (lf 7449927719) (lf 7449927719)) (lf 3326245))))) (node (node (node (node (node (lf 90117) (lf 3424553) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 1135023662652096540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200551866551) (lf 6936741458422261956616) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638257863) (lf 9002857875967457067046) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605869320014209030) (lf 3228003) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915460010125) (lf 102266661453876) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 6936741460621285212172) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 9445804919216218685488) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473615) (lf 13087703092) (lf 3288473615) (lf 3288473615)) (node (lf 1369121227708629008) (lf 950362884863918092) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 974871) (lf 8781496933888400261134) (lf 974871) (lf 974871)) (lf 2023655)) (node (node (lf 10671579275) (lf 1135030259721961488) (lf 10671579275) (lf 10671579275)) (node (lf 105015642841255) (lf 1044957721713770556) (lf 105015642841255) (lf 105015642841255)) (node (lf 16980353237) (lf 9445480653445977653284) (lf 16980353237) (lf 16980353237)) (lf 141304358887615))) (node (node (node (lf 1597579) (lf 3522869) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 138549069316126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630403) (lf 8560090965708674318344) (lf 1630403) (lf 1630403)) (node (lf 1908967) (lf 9445525692740786323498) (lf 1908967) (lf 1908967))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 139650191573046) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 8560090967907697573900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040927409) (lf 9445795913116475555890) (lf 16040927409) (lf 16040927409))) (node (node (lf 46730922074117) (lf 83565568262160) (lf 46730922074117) (lf 46730922074117)) (node (lf 8929061901273685835922) (lf 950352990869733412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288981) (lf 6494001592850987663380) (lf 6510288981) (lf 6510288981)) (lf 1908953)) (node (node (lf 999903581552459918) (lf 116558433779736) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 138001528627387) (lf 1153049062921994344) (lf 138001528627387) (lf 138001528627387)) (node (lf 876647) (lf 9445525689442251440164) (lf 876647) (lf 876647)) (lf 17249067233))) (node (node (node (lf 10000343173) (lf 3342661) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 13690830888) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302198343) (lf 9445795890026731372552) (lf 5302198343) (lf 5302198343)) (node (lf 68726792233005) (lf 8707908131370195288106) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017453136398098436) (lf 3539325) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015240155307) (lf 116561923440716) (lf 105015240155307) (lf 105015240155307)) (node (lf 15101173961) (lf 8707908114877520871436) (lf 15101173961) (lf 15101173961)) (node (lf 7852679219) (lf 9003074060844199149628) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087049461892) (lf 86864103194640) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170917) (lf 950362886608748582) (lf 12148170917) (lf 12148170917)) (node (lf 1007691) (lf 9002803822876323872788) (lf 1007691) (lf 1007691)) (lf 2072701)) (node (node (lf 417827) (lf 113254932480028) (lf 417827) (lf 417827)) (node (lf 33539064504365) (lf 9445372551661757775880) (lf 33539064504365) (lf 33539064504365)) (node (lf 8929278100447367282850) (lf 8707745998485074772004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211529))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11208302727) (lf 11208302727)) (node (lf 33538124849165) (lf 116559775957036) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 6936714439023520940044) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 8781496952580097933360) (lf 15906480301) (lf 15906480301))) (node (node (lf 81604190059559036492267526) (lf 10939990040) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 1004392885984198664) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726246480931749908) (lf 6494001589552452780046) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443662549)) (node (node (lf 12282159239) (lf 1144009971319816208) (lf 12282159239) (lf 12282159239)) (node (lf 9002857884217955877012) (lf 1004406082808283184) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056347) (lf 9445615752638705991700) (lf 2056347) (lf 2056347)) (lf 9445872513900345131228)) (node (node (lf 1026915284114751620) (lf 12482723868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 138551150198956) (lf 7231862342004387381256) (lf 138551150198956) (lf 138551150198956)) (node (lf 16443613413) (lf 9445498668943998795814) (lf 16443613413) (lf 16443613413)) (lf 3408153)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 10603528222) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015642808479) (lf 9002776794681489833992) (lf 105015642808479) (lf 105015642808479)) (node (lf 16040911015) (lf 8781695105466144456742) (lf 16040911015) (lf 16040911015))) (node (node (lf 83572078723204) (lf 3211625) (lf 83572078723204) (lf 83572078723204)) (node (lf 6936768500368374268044) (lf 116560312827956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124504285601153092) (lf 9002776796880513089548) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911023) (lf 8707709977384637136946) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 13087752250) (lf 3288473609) (lf 3288473609)) (node (lf 92484965266054652776169490) (lf 950352989393338382) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2023641) (lf 9445795893325266255886) (lf 2023641) (lf 2023641)) (lf 17114783975)) (node (node (lf 1946329101) (lf 86871619387416) (lf 1946329101) (lf 1946329101)) (node (lf 1499289) (lf 1099000917242314812) (lf 1499289) (lf 1499289)) (node (lf 778319) (lf 8560054952304818077732) (lf 778319) (lf 778319)) (lf 9445881521099733975230))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 96218878664843) (lf 11677319208) (lf 96218878664843) (lf 96218878664843)) (node (lf 55531042086981) (lf 7231970428395444469768) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742763) (lf 7010609518202224869418) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3506547) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060943) (lf 116560715481146) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879339945998) (lf 7231970430594467725324) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248919785) (lf 8707718990081450033212) (lf 17248919785) (lf 17248919785))) (node (node (lf 83418980840614172431630340) (lf 1143997876691730448) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299827) (lf 950362886474530852) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973286937) (lf 9002758786880050085908) (lf 5973286937) (lf 5973286937)) (lf 8389615675)) (node (node (lf 2080612369) (lf 7822320290746845429784) (lf 2080612369) (lf 2080612369)) (node (lf 105015911276715) (lf 6051162634893771505672) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925349) (lf 8707664933691781955620) (lf 1925349) (lf 1925349)) (lf 17249050849))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898341) (lf 16912449576) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503843527) (lf 6567680478356856487948) (lf 15503843527) (lf 15503843527)) (node (lf 13429788191944845393964) (lf 8781713122063677227050) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 112159649513604) (lf 3441023) (lf 112159649513604) (lf 112159649513604)) (node (lf 97318524477583) (lf 116562057658446) (lf 97318524477583) (lf 97318524477583)) (node (lf 123159128408264) (lf 9003074034455920082956) (lf 123159128408264) (lf 123159128408264)) (node (lf 16443662515) (lf 9445777905315035807806) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 1144001175226662928) (lf 3691192343) (lf 3691192343)) (node (lf 134702859460787) (lf 1153044111294464038) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827037) (lf 8707664924895688933396) (lf 1827037) (lf 1827037)) (lf 70926889492541)) (node (node (lf 1466531) (lf 810742494416699420) (lf 1466531) (lf 1466531)) (node (lf 68723570860077) (lf 6493920521460625080328) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 9003056033251550101540) (lf 7047258181) (lf 7047258181)) (lf 3195149))) (node (node (node (lf 13355835527) (lf 3473751) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 7527172396562072010796) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 8781388846397831544844) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127393965) (lf 8781505959779352690736) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113811198828687) (lf 1335324) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 846751502306869256) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704470204565) (lf 6936741461720796839950) (lf 134704470204565) (lf 134704470204565)) (lf 16980549813)) (node (node (lf 10330573011789929414664) (lf 12482723856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638307581975) (lf 1062965522348212272) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389402717) (lf 9003074038853966594068) (lf 8389402717) (lf 8389402717)) (lf 9335178535360133824700)) (node (node (lf 30239724216359) (lf 13825064988) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148511) (lf 9002749773083725561864) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443547813) (lf 8781442903887011250214) (lf 16443547813) (lf 16443547813)) (lf 3473695)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 98966650126366) (lf 57727649128485) (lf 57727649128485)) (node (lf 860289795624386718) (lf 7231916385199915925512) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1908841) (lf 9003083055948826001446) (lf 1908841) (lf 1908841))) (node (node (lf 109961364447366) (lf 3178861) (lf 109961364447366) (lf 109961364447366)) (node (lf 8707709974640019669132) (lf 7822338320538517733428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980293) (lf 7010555458514021908492) (lf 13758980293) (lf 13758980293)) (node (lf 140203773485231) (lf 7231979458684443410482) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (node (lf 102816619602099) (lf 1153044109683851278) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728663) (lf 6936714443421567451156) (lf 1728663) (lf 1728663)) (lf 2105591)) (node (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (node (lf 34638710399027) (lf 1153044112770859068) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827023) (lf 6567833613938326896676) (lf 1827023) (lf 1827023)) (lf 2105473))) (node (node (node (lf 4630585349) (lf 3326269) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 12080021544) (lf 102816082649227) (lf 102816082649227)) (node (lf 117111747322053) (lf 9002857859474782650376) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726091) (lf 8781496949281563050026) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637770743823) (lf 9298113878533520130106) (lf 34637770743823) (lf 34637770743823)) (node (lf 16040714383) (lf 9002857861673805905932) (lf 16040714383) (lf 16040714383)) (node (lf 17248919729) (lf 8707746011679214305340) (lf 17248919729) (lf 17248919729))) (node (node (lf 117110136283283) (lf 95660598853648) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 1044957720103157796) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564368537) (lf 8560054943508725055508) (lf 14564368537) (lf 14564368537)) (lf 16980599019)) (node (node (lf 6509813777) (lf 783713199668314140) (lf 6509813777) (lf 6509813777)) (node (lf 138001260109995) (lf 7010393326728413020168) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 7231970443788607258660) (lf 1925351) (lf 1925351)) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723179) (lf 1144024264971190312) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259970569) (lf 6493920523659648335884) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726093) (lf 8560090987698906873904) (lf 15906726093) (lf 15906726093))) (node (node (lf 112161729912964) (lf 3178881) (lf 112161729912964) (lf 112161729912964)) (node (lf 96218744414351) (lf 123159530176596) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 6936642382528994508814) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 9445804950002544263272) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 138546786926608) (lf 10268893331) (lf 10268893331)) (node (lf 12685058197) (lf 950363986388828202) (lf 12685058197) (lf 12685058197)) (node (lf 1810587) (lf 7231970434992514236436) (lf 1810587) (lf 1810587)) (lf 114852675792889672658288700)) (node (node (lf 88255274414891845003001860) (lf 837765192095219740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570810909) (lf 8781316786604770230280) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 9445795905419894161444) (lf 7315693605) (lf 7315693605)) (lf 3326221))) (node (node (node (lf 22541129293831) (lf 3539291) (lf 22541129293831) (lf 22541129293831)) (node (lf 130303739125925) (lf 109962840309806) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 6567788564747913576460) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438291535) (lf 9445615768031868780592) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927837191354310794) (lf 13087522846) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 26941189365777) (lf 1044957718224109576) (lf 26941189365777) (lf 26941189365777)) (node (lf 9002984002601856041108) (lf 7231916388498450808846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664461525)) (node (node (lf 14563877013) (lf 14227767312) (lf 14563877013) (lf 14563877013)) (node (lf 11437512784544503480342) (lf 1044951123972915250) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241820701) (lf 6272640672762163413028) (lf 6241820701) (lf 6241820701)) (lf 70927023726655)) (node (node (lf 88859811120682653817520134) (lf 17046683676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705567) (lf 6567788562548890320904) (lf 69823216705567) (lf 69823216705567)) (node (lf 7449944167) (lf 8560090982201348735014) (lf 7449944167) (lf 7449944167)) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 1335431) (lf 1335431)) (node (lf 10920940892388331929636) (lf 112160789856286) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1144019320927797406) (lf 9002803816279254106120) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1621353597059760168) (lf 7010555475006696325162) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 2885787659) (lf 3342701) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994347) (lf 112162400469046) (lf 34637904994347) (lf 34637904994347)) (node (lf 13758931085) (lf 9002803818478277361676) (lf 13758931085) (lf 13758931085)) (node (lf 17248936173) (lf 8781695112063214223410) (lf 17248936173) (lf 17248936173))) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 950362885400789012) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023623) (lf 8707601874500905631764) (lf 2023623) (lf 2023623)) (lf 2007273)) (node (node (lf 105014032031887) (lf 102264782405656) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665754) (lf 1153044112905076798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695256) (lf 8560081973902582349860) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 17249067261))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 1144014369366392872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7822338331541218279556) (lf 8707908112678497615880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772246187) (lf 8707718980185845383210) (lf 15772246187) (lf 15772246187))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049777679) (lf 123158724870216) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214409) (lf 8707745985290935238668) (lf 13893214409) (lf 13893214409)) (node (lf 1908913) (lf 8781695117560772362300) (lf 1908913) (lf 1908913))) (node (node (lf 810731505810817156) (lf 113254932381712) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363716799950764785700) (lf 1153037514090479652) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14564270233) (lf 6567833605142233874452) (lf 14564270233) (lf 14564270233)) (lf 17114816699)) (node (node (lf 6509764625) (lf 98959536488476) (lf 6509764625) (lf 6509764625)) (node (lf 9224227824150619963546) (lf 8781280757807751200776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 9002857874867945439268) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3490127) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 102266124582956) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 9445399575458545303564) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 7010609521500759752752) (lf 15906676941) (lf 15906676941))) (node (node (lf 25840603766799) (lf 286736) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 139653010145376) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 6567779558648170446862) (lf 64327135043605) (lf 64327135043605)) (lf 68727329300533)) (node (node (lf 10671546515) (lf 837765192095219728) (lf 10671546515) (lf 10671546515)) (node (lf 16443154581) (lf 1071972721200316458) (lf 16443154581) (lf 16443154581)) (node (lf 2056403) (lf 9445579723841686962196) (lf 2056403) (lf 2056403)) (lf 139105067245757)) (node (node (lf 125905692565637) (lf 1008901980485435420) (lf 125905692565637) (lf 125905692565637)) (node (lf 139100906021037) (lf 6272631650169745866760) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906709733) (lf 6567806593440074252326) (lf 15906709733) (lf 15906709733)) (lf 3375377))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 123156980039726) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214411) (lf 9002758782482003574796) (lf 13893214411) (lf 13893214411)) (node (lf 13503516619794991923246) (lf 9445777897618454413360) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140973581) (lf 837765192699297838) (lf 1140973581) (lf 1140973581)) (node (lf 1369121227842879528) (lf 1004392886252634124) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 974937) (lf 7010609502809062080526) (lf 974937) (lf 974937)) (lf 9298262528114529304756)) (node (node (lf 2080612379) (lf 1008916274136809488) (lf 2080612379) (lf 2080612379)) (node (lf 16577388723) (lf 1004407183125233724) (lf 16577388723) (lf 16577388723)) (node (lf 15101305045) (lf 7010510435711887654948) (lf 15101305045) (lf 15101305045)) (lf 115457138711701987074490430)) (node (node (lf 819750800901554310) (lf 1008918473160097820) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69823216607263) (lf 8707610875103090622472) (lf 69823216607263) (lf 69823216607263)) (node (lf 7986798631) (lf 7231970444888118886438) (lf 7986798631) (lf 7986798631)) (lf 3162407))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 1135030259721961500) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911243935) (lf 7010528434717234380808) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257831) (lf 9445579733737291612198) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605869320014209028) (lf 3309923) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130304812884133) (lf 109963242962996) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 7010528436916257636364) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 9445831940813982957616) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957193) (lf 12215148598) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 1004406080392364044) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038938879508502) (lf 9445579720543152078862) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2023607)) (node (node (lf 12550660251) (lf 1144052852273938448) (lf 12550660251) (lf 12550660251)) (node (lf 9076653868811560468630) (lf 1062965523153518652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 6494019616045590200356) (lf 16980353229) (lf 16980353229)) (lf 140204578824383))) (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 139648580960286) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663171) (lf 9002812823478508863496) (lf 1663171) (lf 1663171)) (node (lf 1908965) (lf 6936777505910978658346) (lf 1908965) (lf 1908965))) (node (node (lf 13624254603) (lf 3309935) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 109963645616186) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 8781451896792614846476) (lf 1695823) (lf 1695823)) (node (lf 2105583) (lf 9445831941913494585394) (lf 2105583) (lf 2105583))) (node (node (lf 46732801155093) (lf 10200743952) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 950356289404665892) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 6936723450620822208532) (lf 5973385289) (lf 5973385289)) (lf 1153056760913527000)) (node (node (lf 999903581552427150) (lf 123155503644696) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399648939) (lf 1153052361456877678) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 6936777502612443775012) (lf 942187) (lf 942187)) (lf 17249067233))) (node (node (node (lf 11074084997) (lf 3375433) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350187) (lf 13825065000) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893181639) (lf 9445804897225986129928) (lf 13893181639) (lf 13893181639)) (node (lf 13429788191944845590604) (lf 8781695107665167712298) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 123158993305676) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679561) (lf 9003056020057410568204) (lf 1679561) (lf 1679561)) (node (lf 111830139851395719213236274) (lf 9445795918614033694780) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 954862087250813060) (lf 783713199668314128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170901) (lf 1004406082137194534) (lf 12148170901) (lf 12148170901)) (node (lf 614427) (lf 9445525680646158417940) (lf 614427) (lf 614427)) (lf 70926889607277)) (node (node (lf 1351843) (lf 123151745089564) (lf 1351843) (lf 1351843)) (node (lf 33539064504349) (lf 6051198663690790535176) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 8781532974780047196196) (lf 1876069) (lf 1876069)) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 123156845821996) (lf 59927477723173) (lf 59927477723173)) (node (lf 15638012101) (lf 7010501415318493364236) (lf 15638012101) (lf 15638012101)) (node (lf 139104127590605) (lf 9002857881465015205936) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911371) (lf 13087473688) (lf 96217938911371) (lf 96217938911371)) (node (lf 7010555477762724118670) (lf 950352988990685192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307415701) (lf 6936723447322287325198) (lf 119311307415701) (lf 119311307415701)) (lf 16443662517)) (node (node (lf 6715326495144419672198) (lf 12080021520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 1004407182319927344) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 8781695095570539806740) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513900345131196)) (node (node (lf 1026919682161262724) (lf 954865381221548060) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 138551150149804) (lf 8560027915313891016712) (lf 138551150149804) (lf 138551150149804)) (node (lf 15906676933) (lf 6567833615037838524454) (lf 15906676933) (lf 15906676933)) (lf 3490077)))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 1144001175226744862) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551833775) (lf 6567833598545164107784) (lf 140200551833775) (lf 140200551833775)) (node (lf 16577781927) (lf 9003056034351061729318) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 3228009) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486564) (lf 123157382692916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249052438445024641036) (lf 9445498654650347634700) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17114718415) (lf 8781496953679609561138) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035244958226898321416) (lf 13691805772) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 92487031301390908245950482) (lf 1004399483456716814) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777815) (lf 6125057704176870785044) (lf 1777815) (lf 1777815)) (lf 17114783927)) (node (node (lf 4093878293) (lf 10200875032) (lf 4093878293) (lf 4093878293)) (node (lf 1482905) (lf 1153024867290472508) (lf 1482905) (lf 1482905)) (node (lf 1040479) (lf 8707628904894762926116) (lf 1040479) (lf 1040479)) (lf 9445881521099197104318))) (node (node (node (lf 872488965) (lf 3440955) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 1008901980485435432) (lf 129204361732267) (lf 129204361732267)) (node (lf 97926681079912863791333380) (lf 8560136001704948105224) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 7231970447087142141994) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 34637770743847) (lf 123157785346106) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322920488879339913230) (lf 8560136003903971360780) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1941737) (lf 8781505966376422457404) (lf 1941737) (lf 1941737))) (node (node (lf 83418980840616371454885892) (lf 86863432089616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 29140480991253) (lf 1004406082002976804) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272277) (lf 9445480644649884631060) (lf 15101272277) (lf 15101272277)) (lf 8523833403)) (node (node (lf 6509813789) (lf 8265042148516679974936) (lf 6509813789) (lf 6509813789)) (node (lf 105015911211163) (lf 6124949611188743929864) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990885) (lf 9002812838871671652388) (lf 1990885) (lf 1990885)) (lf 2105569))) (node (node (node (lf 13221601413) (lf 3375437) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 17046683688) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503777927) (lf 6936615359831718608908) (lf 15503777927) (lf 15503777927)) (node (lf 110016824868412175078228012) (lf 9445795908718429044778) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918828891447050372) (lf 3473791) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221927) (lf 123159127523406) (lf 131403519221927) (lf 131403519221927)) (node (lf 696403) (lf 9445795892225754628108) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 9445804930211334963268) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 95660598951952) (lf 2080563219) (lf 2080563219)) (node (lf 134702322573477) (lf 950356289807319082) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 9002812830075578630164) (lf 1810643) (lf 1810643)) (lf 68727329366077)) (node (node (lf 1351717) (lf 11543085084) (lf 1351717) (lf 1351717)) (node (lf 68723570860061) (lf 6567707497755597504520) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 9445777891021384646692) (lf 7047258149) (lf 7047258149)) (lf 3244301))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292621) (lf 98967723868206) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143177) (lf 9002749775282748817420) (lf 15638143177) (lf 15638143177)) (node (lf 9298226494919463764140) (lf 9445588746434104508464) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206178758790) (lf 548892) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 950362884595482632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406084) (lf 8560054940210190172174) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443547861)) (node (node (lf 10268893333) (lf 13422362640) (lf 10268893333) (lf 10268893333)) (node (lf 11437260579116744491030) (lf 1062972119417978928) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321693) (lf 9445795896623801139220) (lf 6510321693) (lf 6510321693)) (lf 9445872510601273245884)) (node (node (lf 88858040197222780681601030) (lf 14227767324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 9445471630853560107016) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369543845) (lf 9002803832771928522790) (lf 15369543845) (lf 15369543845)) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 100066161770526) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144019321196298414) (lf 8560081958509419560968) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731273269289) (lf 9445831935316424818726) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 109961364447364) (lf 3195245) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709976289488437388) (lf 9298113875234985246772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980237) (lf 7231916387398939181068) (lf 13758980237) (lf 13758980237)) (node (lf 140203773452463) (lf 8560145031993947045938) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 133603213615283) (lf 950349691261059092) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827015) (lf 7010501419716539875348) (lf 1827015) (lf 1827015)) (lf 2023657)) (node (node (lf 2080595983) (lf 95667712540696) (lf 2080595983) (lf 2080595983)) (node (lf 34638710399019) (lf 1044957721847988286) (lf 34638710399019) (lf 34638710399019)) (node (lf 2089183) (lf 6936768495413189017636) (lf 2089183) (lf 2089183)) (lf 70927023841377))) (node (node (node (lf 1409392645) (lf 3162431) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 900818886352863272) (lf 129205167055019) (lf 129205167055019)) (node (lf 125908377247941) (lf 9445579717244617195528) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726059) (lf 9002857878166480322602) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 61027123585067) (lf 112163608428616) (lf 61027123585067) (lf 61027123585067)) (node (lf 113813078204559) (lf 9445579719443640451084) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941681) (lf 8781532987974186729532) (lf 1941681) (lf 1941681))) (node (node (lf 117108257235077) (lf 229392) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325524299813) (lf 1062965521542905892) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843417) (lf 8707628896098669903892) (lf 1843417) (lf 1843417)) (lf 16980598971)) (node (node (lf 1946361873) (lf 10603446300) (lf 1946361873) (lf 1946361873)) (node (lf 7010609527555859234970) (lf 7231754255613330292744) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 8560136017098110894116) (lf 1990887) (lf 1990887)) (lf 3227907))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 954875276826345512) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532535098123534404) (lf 6936642381429482881036) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726061) (lf 8781451916583824146480) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 3211649) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 138552693194836) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990867) (lf 8781316789903305113614) (lf 1990867) (lf 1990867)) (node (lf 68727329415253) (lf 9445831971600308535400) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671562903) (lf 139646432772112) (lf 10671562903) (lf 10671562903)) (node (lf 16443220149) (lf 950367284923760682) (lf 16443220149) (lf 16443220149)) (node (lf 2056415) (lf 8560136008302017871892) (lf 2056415) (lf 2056415)) (lf 114852675792889672121417788)) (node (node (lf 88255274414894044026257412) (lf 11677319196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570745373) (lf 9002677715489687502856) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 9445804912619148918820) (lf 7852564549) (lf 7852564549)) (lf 3162383))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884139) (lf 112161863598126) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262138234951729288) (lf 6936723446222775697420) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826438291503) (lf 8707908134668730171440) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927837191354310790) (lf 98966985670696) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 26941189333009) (lf 1153037512211431432) (lf 26941189333009) (lf 26941189333009)) (node (lf 9003002017000365523092) (lf 8707655914397899292686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461493)) (node (node (lf 14563877001) (lf 15033171984) (lf 14563877001) (lf 14563877001)) (node (lf 12819292339) (lf 1044957721042681906) (lf 12819292339) (lf 12819292339)) (node (lf 8389369933) (lf 6494001601647080685604) (lf 8389369933) (lf 8389369933)) (lf 115457138711704186634747998)) (node (node (lf 88859811120685952352403462) (lf 918844280247222300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638307647519) (lf 6936723444023752441864) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047274535) (lf 8781451911086266007590) (lf 7047274535) (lf 7047274535)) (lf 3260709)))) (node (node (node (node (lf 1597575) (lf 3227955) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 113260301500446) (lf 32438747504683) (lf 32438747504683)) (node (lf 9371806279240076607646) (lf 9445525674049088651272) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13282128667113555558440) (lf 8560081977201117233194) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2885804043) (lf 3162479) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349391) (lf 116560447045686) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832738445) (lf 9445525676248111906828) (lf 14832738445) (lf 14832738445)) (node (lf 1958125) (lf 9003056040948131495986) (lf 1958125) (lf 1958125))) (node (node (lf 46730922074131) (lf 16913031292) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929061901273753084066) (lf 1004406080929234964) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1630359) (lf 9002749779680795328532) (lf 1630359) (lf 1630359)) (lf 2007257)) (node (node (lf 105014031999119) (lf 109961363914776) (lf 105014031999119) (lf 105014031999119)) (node (lf 105016045559987) (lf 1099005866588143720) (lf 105016045559987) (lf 105016045559987)) (node (lf 1153045214564942040) (lf 8707655926492527198244) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 17249067261))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 12482723880) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412634141899923931268) (lf 9003056017858387312648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234301610) (lf 9445588743135569625130) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61027123585039) (lf 138551887888456) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695949) (lf 8781532961585907662860) (lf 1695949) (lf 1695949)) (node (lf 2105521) (lf 9003056046445689634876) (lf 2105521) (lf 2105521))) (node (node (lf 954846693886673028) (lf 123151744991248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716799950764785684) (lf 1153044111160246308) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777817) (lf 6936768486617095995412) (lf 1777817) (lf 1777817)) (lf 16846315707)) (node (node (lf 303139) (lf 327708) (lf 303139) (lf 303139)) (node (lf 9224218816401005428890) (lf 9445363544462503018504) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925283) (lf 9445579732637779984420) (lf 1925283) (lf 1925283)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (node (lf 33538393350157) (lf 109962706092076) (lf 33538393350157) (lf 33538393350157)) (node (lf 110514274869385) (lf 6125057699778824273932) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 7231970450385677025328) (lf 15906676909) (lf 15906676909))) (node (node (lf 43432789811215) (lf 1335312) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015105872015) (lf 139654889193596) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632900) (lf 6936714440123032567822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329169461)) (node (node (lf 12282159251) (lf 11677319184) (lf 12282159251) (lf 12282159251)) (node (lf 103915996881045) (lf 1098994318964588586) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728667) (lf 9445588731040941719572) (lf 1728667) (lf 1728667)) (lf 141304224719037)) (node (node (lf 125906229436549) (lf 837768490630152220) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100905971885) (lf 6493992579054663139336) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443580645) (lf 6936741474914936373286) (lf 16443580645) (lf 16443580645)) (lf 3227925))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577765) (lf 138550143057966) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 9445480640251838119948) (lf 15772262603) (lf 15772262603)) (node (lf 13503584176538449985582) (lf 9003074054247129382960) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 26939175854093) (lf 11678277678) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215841098488869093392) (lf 950352989259120652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 729111) (lf 7231970431693979353102) (lf 729111) (lf 729111)) (lf 8523800631)) (node (node (lf 3959660571) (lf 1135017065582231568) (lf 3959660571) (lf 3959660571)) (node (lf 12819292327) (lf 950367286131720252) (lf 12819292327) (lf 12819292327)) (node (lf 15101305037) (lf 8560036937906308562980) (lf 15101305037) (lf 15101305037)) (lf 115457101795695841518534718)) (node (node (lf 1035927981531652258) (lf 1135019264605519900) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11732696719070564040734) (lf 9002758780282980319240) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6912794663) (lf 8560136018197622521894) (lf 6912794663) (lf 6912794663)) (lf 3211559))))) (node (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 783713199668396062) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866543) (lf 8707628889501600137224) (lf 140200551866543) (lf 140200551866543)) (node (lf 16577847527) (lf 9445588740936546369574) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187370119) (lf 3342691) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 112162266251316) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 7231889365801174908940) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 7010609522600271380530) (lf 17114718439) (lf 17114718439))) (node (node (lf 26939175837705) (lf 13087719478) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879694508) (lf 1062965519932293132) (lf 11879694508) (lf 11879694508)) (node (lf 1777875) (lf 8560145012202737745934) (lf 1777875) (lf 1777875)) (lf 17114783987)) (node (node (lf 12550627475) (lf 83565568294936) (lf 12550627475) (lf 12550627475)) (node (lf 12282405017) (lf 1062972120223285308) (lf 12282405017) (lf 12282405017)) (node (lf 1135030266232471756) (lf 6936741473815424745508) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 140204310388927))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 11543085096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1613893) (lf 9445534681248343408648) (lf 1613893) (lf 1613893)) (node (lf 1908937) (lf 8560090984400371990570) (lf 1908937) (lf 1908937))) (node (node (lf 11476787339) (lf 3342703) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 112162668904506) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920488879339946054) (lf 9445534683447366664204) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248936113) (lf 7231979464182001549372) (lf 17248936113) (lf 17248936113))) (node (node (lf 46732801187861) (lf 1008889885857349648) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834789) (lf 1004399484933111844) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973385241) (lf 8560036929110215540756) (lf 5973385241) (lf 5973385241)) (lf 2056315)) (node (node (lf 8191210140077751713934) (lf 138548666662936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399648923) (lf 1153055659186454644) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 7010564478907416199204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105597))) (node (node (node (lf 13221568645) (lf 3408201) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 14227767336) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503794375) (lf 9445831918823750402056) (lf 15503794375) (lf 15503794375)) (node (lf 13429788191944845590572) (lf 9003056036550084984874) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403519221931) (lf 138552156323916) (lf 131403519221931) (lf 131403519221931)) (node (lf 1843405) (lf 9445777877827245113356) (lf 1843405) (lf 1843405)) (node (lf 16577896691) (lf 9445804925813288452156) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 819741997224149008) (lf 1237015) (lf 1237015)) (node (lf 16443154611) (lf 1004407181648838694) (lf 16443154611) (lf 16443154611)) (node (lf 1007643) (lf 6936777493816350752788) (lf 1007643) (lf 1007643)) (lf 70926889558125)) (node (node (lf 1368227) (lf 138546786926620) (lf 1368227) (lf 1368227)) (node (lf 68723570860085) (lf 6124985639985762959368) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 8707908128071660404772) (lf 7315726437) (lf 7315726437)) (lf 3326217))) (node (node (node (lf 10134610055) (lf 3539285) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 138550008840236) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495625) (lf 8560027917512914272268) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 9445579739234849751088) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 89620801110044) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 950356287525617672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771093) (lf 8707610878401625505806) (lf 134704738771093) (lf 134704738771093)) (lf 16980549861)) (node (node (lf 1253401) (lf 12214255632) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 1044951123838697520) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 9445777882225291624468) (lf 6510321749) (lf 6510321749)) (lf 9445872513900345000124)) (node (node (lf 8412526040113556504708) (lf 13422362652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 8707601867903835865096) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 6936768496512700645414) (lf 15906676901) (lf 15906676901)) (lf 3522845)))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 94568603549726) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551833759) (lf 6936768480020026228744) (lf 140200551833759) (lf 140200551833759)) (node (lf 15503777959) (lf 9445777892120896274470) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960357789828) (lf 3309929) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707655931444491223180) (lf 138550545711156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124496039062568972) (lf 6567833600744187363340) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718383) (lf 9002857882564526833714) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 1004407180038225934) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728711) (lf 6493992585651732906004) (lf 1728711) (lf 1728711)) (lf 16577781943)) (node (node (lf 33537050976269) (lf 1008889885857480728) (lf 33537050976269) (lf 33537050976269)) (node (lf 12215287960) (lf 1153037515701092412) (lf 12215287960) (lf 12215287960)) (node (lf 778271) (lf 8781415881189735350308) (lf 778271) (lf 778271)) (lf 9445881518900173848766))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431499) (lf 1135002771930857512) (lf 102815948431499) (lf 102815948431499)) (node (lf 97926681115941660810297348) (lf 8707709954294892953608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 8560136020396645777450) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 138550948364346) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893197967) (lf 8707709956493916209164) (lf 13893197967) (lf 13893197967)) (node (lf 15906709681) (lf 9445588753031174275132) (lf 15906709681) (lf 15906709681))) (node (node (lf 83418980840616371656237060) (lf 2684583952) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987412517) (lf 1004407181514620964) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368585) (lf 6936741465019331723284) (lf 14564368585) (lf 14564368585)) (lf 17114833147)) (node (node (lf 2080579601) (lf 7822338305145354944536) (lf 2080579601) (lf 2080579601)) (node (lf 138001528610987) (lf 6493884492663606050824) (lf 138001528610987) (lf 138001528610987)) (node (lf 1876163) (lf 9445534696641506197540) (lf 1876163) (lf 1876163)) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3391821) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 954873077803057192) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486430125394151096454) (lf 9445372553860781031436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944442740780) (lf 6936777509209513541680) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 112161729912970) (lf 3506559) (lf 112161729912970) (lf 112161729912970)) (node (lf 105015240155279) (lf 138552290541646) (lf 105015240155279) (lf 105015240155279)) (node (lf 942163) (lf 9445831921022773657612) (lf 942163) (lf 942163)) (node (lf 16846315699) (lf 9445795942803289505896) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 327696) (lf 3691175955) (lf 3691175955)) (node (lf 134702322573461) (lf 950357389318963242) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810635) (lf 9445534687845413175316) (lf 1810635) (lf 1810635)) (lf 114852675792889672658419804)) (node (node (lf 29140078370853) (lf 918828887084204060) (lf 29140078370853) (lf 29140078370853)) (node (lf 33538661785629) (lf 6936642379230459625480) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852630117) (lf 8781713118765142343716) (lf 7852630117) (lf 7852630117)) (lf 3260685))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059301) (lf 100067235512366) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270217) (lf 9445471633052583362572) (lf 14564270217) (lf 14564270217)) (node (lf 1957999) (lf 8707746005082144538672) (lf 1957999) (lf 1957999))) (node (node (lf 927828394254614662) (lf 1597468) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1450033) (lf 1004406080123928584) (lf 1450033) (lf 1450033)) (node (lf 8117540287063797563540) (lf 6936768483318561112078) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443547829)) (node (node (lf 10268893321) (lf 13690830864) (lf 10268893321) (lf 10268893321)) (node (lf 11437512784544503578662) (lf 1071979318672736304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820749) (lf 9445804903823055896596) (lf 6241820749) (lf 6241820749)) (lf 2089087)) (node (node (lf 88859811120685952419553314) (lf 15033171996) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576082975) (lf 6272640657369000624136) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003074085041038983332) (lf 6936777503711955402790) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 102265185058846) (lf 57727649128457) (lf 57727649128457)) (node (lf 1144019321196298398) (lf 8707655911099364409352) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 57731139051561) (lf 6567833617236861780010) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 8560081960708442816524) (lf 14832738501) (lf 14832738501)) (node (lf 9372022478413690945710) (lf 8707718984583891894322) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (node (lf 102816619585683) (lf 950352989795991572) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023647) (lf 7231862348601457147924) (lf 2023647) (lf 2023647)) (lf 2105589)) (node (node (lf 4228112399) (lf 98966247473176) (lf 4228112399) (lf 4228112399)) (node (lf 33539064487979) (lf 1071979319612260414) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826975) (lf 7010555471708161441828) (lf 1826975) (lf 1826975)) (lf 211114890608736))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 954862082686615592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 117111747289221) (lf 7231979435594699227144) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943787) (lf 9445579735936314867754) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810447) (lf 113263120072776) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 8707718963693170966540) (lf 131405532684431) (lf 131405532684431)) (node (lf 2105577) (lf 9445615774628938547260) (lf 2105577) (lf 2105577))) (node (node (lf 117110136316053) (lf 109955994845200) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325524299797) (lf 1062972118612672548) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101272217) (lf 8781415872393642328084) (lf 15101272217) (lf 15101272217)) (lf 17114816755)) (node (node (lf 6509797401) (lf 927828389891653660) (lf 6509797401) (lf 6509797401)) (node (lf 9224227824150620029098) (lf 8559919828922833928200) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 8707709969688055742500) (lf 1892547) (lf 1892547)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350181) (lf 98967589650476) (lf 33538393350181) (lf 33538393350181)) (node (lf 12101460469257547055112) (lf 8559955859918876213260) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104127639725) (lf 9002812845468741419056) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43431850270731) (lf 3244417) (lf 43431850270731) (lf 43431850270731)) (node (lf 105015105904783) (lf 139652204838996) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728659) (lf 6125057700878335901710) (lf 1728659) (lf 1728659)) (node (lf 68727329415221) (lf 9445804952201567518828) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10268893319) (lf 11543085072) (lf 10268893319) (lf 10268893319)) (node (lf 12148056213) (lf 1044951123436044330) (lf 12148056213) (lf 12148056213)) (node (lf 1826971) (lf 8707709960891962720276) (lf 1826971) (lf 1826971)) (lf 114852565098911132447113276)) (node (node (lf 99517413499013) (lf 918829986595848220) (lf 99517413499013) (lf 99517413499013)) (node (lf 11658900734476825231388) (lf 9445399573259522048008) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7852564517) (lf 9445831934216913190948) (lf 7852564517) (lf 7852564517)) (lf 3211535))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125901) (lf 113261375242286) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 7231871351402665394188) (lf 1663051) (lf 1663051)) (node (lf 69826438094895) (lf 8781695110963702595632) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600842271574514024582) (lf 1335336) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941055115281) (lf 1153044109281198088) (lf 26941055115281) (lf 26941055115281)) (node (lf 729171) (lf 9445525677347623534606) (lf 729171) (lf 729171)) (lf 139104664330421)) (node (node (lf 972861642219094152) (lf 16912449552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12282388647) (lf 1153037515030003762) (lf 12282388647) (lf 12282388647)) (node (lf 6241755165) (lf 6567788577942053109796) (lf 6241755165) (lf 6241755165)) (lf 115457138711704186634616894)) (node (node (lf 127005875364007) (lf 927853678659469340) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672815) (lf 7231871349203642138632) (lf 69823216672815) (lf 69823216672815)) (node (lf 7986864231) (lf 9445534697741017825318) (lf 7986864231) (lf 7986864231)) (lf 3309861)))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 116558836432926) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 565315) (lf 6936777487219280986120) (lf 565315) (lf 565315)) (node (lf 1621353597059530792) (lf 8707655929791062081578) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 9597722763) (lf 3211631) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060971) (lf 123157516910646) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906480269) (lf 6936777489418304241676) (lf 15906480269) (lf 15906480269)) (node (lf 16040960177) (lf 9445777898717966041138) (lf 16040960177) (lf 16040960177))) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 1153044110086504468) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023575) (lf 9445471637450629873684) (lf 2023575) (lf 2023575)) (lf 2105577)) (node (node (lf 999886538786652302) (lf 112160387203096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105016045559979) (lf 1099005867393450088) (lf 105016045559979) (lf 105016045559979)) (node (lf 843877) (lf 8781442902787499622436) (lf 843877) (lf 843877)) (lf 141304359002337))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 900822184887795752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8412670170696942895236) (lf 9445777875628221857800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 8707746001783609655338) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136398098442) (lf 3441021) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 91277957943850287122137102) (lf 139651399532616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695945) (lf 9002893890470824935436) (lf 1695945) (lf 1695945)) (node (lf 1153052362330144944) (lf 9445777904215524180028) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 954862087250813074) (lf 138546786828304) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11363716799950764670996) (lf 950352991003951142) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 761931) (lf 8560081965106489327636) (lf 761931) (lf 761931)) (lf 16846250171)) (node (node (lf 319523) (lf 109955994943516) (lf 319523) (lf 319523)) (node (lf 9224227823600260169882) (lf 6493893499862860808200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 8707718976887310499876) (lf 1990851) (lf 1990851)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 59927477755949) (lf 112161729380396) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638012103) (lf 6272631652368769122316) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 8560136023695180660784) (lf 16980484301) (lf 16980484301))) (node (node (lf 43433863553039) (lf 548880) (lf 43433863553039) (lf 43433863553039)) (node (lf 131404458746023) (lf 1004379691844468744) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762089264516544363790356) (lf 8781388847497343172622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 112434676543674628493180980)) (node (node (lf 10671546503) (lf 1008901980485435408) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460773) (lf 1153037514493132842) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056395) (lf 8781532965983954173972) (lf 2056395) (lf 2056395)) (lf 139104664527037)) (node (node (lf 810742502000967812) (lf 12080021532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 103916332548268) (lf 6567779555349635563528) (lf 103916332548268) (lf 103916332548268)) (node (lf 15638241477) (lf 8560054953404329705510) (lf 15638241477) (lf 15638241477)) (lf 3277077))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 139649654702126) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772278987) (lf 6494019602851450667020) (lf 15772278987) (lf 15772278987)) (node (lf 13503584176538181550126) (lf 9445795912016963928112) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140973577) (lf 13087653934) (lf 1140973577) (lf 1140973577)) (node (lf 1369121227842879504) (lf 950356287794053132) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 680007) (lf 8560136005003482988558) (lf 680007) (lf 680007)) (lf 2023667)) (node (node (lf 3959676955) (lf 1135019264605519888) (lf 3959676955) (lf 3959676955)) (node (lf 12282290327) (lf 1004410481660166204) (lf 12282290327) (lf 12282290327)) (node (lf 16980386013) (lf 8781397866791225835556) (lf 16980386013) (lf 16980386013)) (lf 141304358985967)) (node (node (lf 1035923583015338118) (lf 1144026463994478620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 105015911309487) (lf 9445480638052814864392) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040927463) (lf 8707709970787567370278) (lf 16040927463) (lf 16040927463)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p29294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133426f500f8b2e15fc807459d8b22167280dc44308b11f6e42a87da89fb14c427e47b9801621d43dc50198bb6170a7c7c5951f1d405e28e8176a02b3e6c7fd501390fe2192808c591201f14dc2ce4855918e2152806c73507b21bac3b3500b808203227d8c1c91f613fce1fb8ff2a0131c947e38f989f9f165480444fd89a23f3a1b9c4fd09f60dca219c4d1086540263ce868f0f19401e2c2865f0ec5401638186230e49400e31286590d7d338e6ec8ce3056e37aa800c735081216543cd87010f153cf626885830dee3cf27ffc4090b2a3e427e7c6e91f9d3ff62cb8f909dc7165c7714ffb94ca3fe60dc89569fef1e9c7d44ff58b0a1da27f9c1eb06e53fc6466880f9152203a278c4d109e104ce09c813300513fbe2cb8161030a069a23dc47b0ac915862b084a29fdb0f1c3a943b98aa2154c1dc4f9f8b2e3e7a7c7c4031f1d3ece2a9854b1f653fae45e882a9fd3133421484dc9fcf1ca47d24fe580820332412c8c710491a4e3498fe09fc7110c434c8c710d214127f0c7070e16170a7efc8cd10b322a442c4fdd8dee160c3b34fdb86120eda7ecc59708123b8a7ebc57f0b3913c609b84f09fab14a42cd4faf9f5e1dda7e9c6510e661d8a7e8c5e103c13f3e2c184f09ee713447b947ed90721fb27d7cfaf0b353f3619a8dae904f22cc4134fcb8e061bfc2e14fc98e721cdc2e14fc789aa1cdc36847e189a21f827e2c2b71cc53f0e2ca873b08121e427e0c4d10b0213c2276c4d109e110ce21984ec9f7f1344276487d90fe21f2224c59508221a3c3c7409582be112429040938126003404a4fbd8afe1d9a7ccc6251f311a5634986950b853eee37286ef0b853ede3d087010b2a1b84373872f1f6d3ee618983b49f6f1e247dac6810d0e170a7d9c161034120a641c88289f6318d411d4faf90ee3eb646388c49f571cd47d4c5850cbe1da27d3c1850b2e3b8c1dc815b02c20c7a7d2c58d0dfa0fe43bb4f9b8b223e6a45dc8bd11753e8e45f8fa109c121864308753116622fa42fc85f108f22f44234fa1916621827cfc40102c23b8a7cec8bd11911f8e42f88bd0fc53e6e29a8f949f331c042ca86230b861ce434087889f2f1b8437385c29f2b15fc3d4859c9f271ca43a94f9182aa3b8a780c1830341074601f81d08ff7028c16a8f008f831fec45a87c09f1f1cec7c6c70d0f1517262e4861a9ea3071c3078f509ee3071c7c683810a42183c7b84f8d838e07f47a7c7031e9d3e2e2dc85bd022e0c827c4c5bd0b66018c0ff4f87845a170a7c2c0a301913e0e0de8399049e3c9a7abc7730cf13cc679887f09e1f028c78740d383963d5a067c0cf001e034a7c0c62d056e02741114f7f859618147994f7d80ce14827bdc1b913113de60d589889eef24bc0db89509eeb027415782229ee715ec2784f7180de07fa7b7c41f091210c27b6c8050fdd3dae0e583470d960c7a420c87510813da679587ee9ecf059c1c74f65809204ea7b1c62b0c993d8630085c29ebf09b411e4f5d813603027adc41f09b610ba7acc1cb0b6616e4101801906453d5e00b801f040616d41914f558c52191a7a9c09901fa02ea7a8c06f04013d3e30785209de30144778488d916222320c3c189030e00a23e5c8b70f953d3640487b701e91ebe3d7800a9e970b4c034823b0b66080a7a4c2a905f53d1e3fd88b510260be23d9c7b300153d162f9861a9e8718e42b24f419162225a180cf230601110621084a108813cfe20f85d509b610c279ec52f09e122be1a88282903722d440d412d8dbe04b43b6c7bb115d1d963b285510ed93cee08480ba9e7301ac2904f378842110279ac06f0a4122b645188ac85070714025828303bd3bfe31581c10136122477f4f3380d207fa798c8b710293cbe0fd81fd002e16cc11f4f2d8bd607141ac81e09dff3bfc111489b8032050a3dec7bd11353cae45a87fa9e53026c2448eff04491ffe0e280530bda07923d8c7b10ff51ede3db87fe910f3c9c315880d0b4e1ef444344b7884601ac25b8609089d3c9e31582208c6318c431985649e4b0bec791c7fb116a204a790c09b048e087a403c8b7100d3c660e282c11e42078c2d485ab1e313c86006800f03fe16cc11d430b821e0c2a78fc8050f913c7621080530bda10f278dc42100a617b421f47e18a6213ca3ddc7bb0fc1201645a88049e3307fc00b823a9e2f030444c87d190ea1f4278ac7cd1e2722c441f4f118d960c82787c2c3046d3c360e280530bda078a785c27b1e13012c0644f07912e1fce45887f29e0b174c01d81d49e0718ec056823c8f631ec4444861a91071edc44185a69e0318dc11d4eff8c923bf640288b5112503d60e0805b055e07c2079c0f3002e03d261cc0590bea07c2604cc091872304415a8c1898730a7c14d8c389813300460482a918093bee0538635047d212e454884a97cb08341028be497d7164429a87ad0b392f5677d8bd5065a2faa77dc331065e2f1277cc0a304da032277bc63904753bd639f873d0b853bce0c180289de3108427585e90881188645e885e8c3f18842cf861e90b711e424647bf8f7e216a777c73b0f193bb639a876a9dd718dc11f43b782fa0f141cd43b5876e158c1da4ee98c56191a773c5f30c5a19ea772c15b0302069a333c2e10405195e32b86670b853b8e0c281a09dc3028405285649dbf044c18f4edd837a074276dc0490195) (ReplayFast.packedGroup 6 0x28c11d509980c6295a84bc4250ac942563478eee9fdb1b747f650938bfe3f22848cfc90f11423e02581e68c5f18bc2e14fed8e563fb2846c86f108210b211ac2350775422e42187f8a113179421e5087889e1482842c0dd2075420e26e9033092142062b7885b2066137283fc6dd024e0f4c6ac507d8bd210e283dc65f0cb210f283cc09f019141de39d8790a0eb11e443550738dfe1b42838c50b0a3e05da837c5ef20db013421d506b809a41a62f4843e9eab110c7aa50158ace148c2149014a0cf069c073c0e501ce00a2333c0690ccd41963cd872f20c71c043c4431986321b42830c6fd1ff1417e2f68f36a0bb103c0d0505b829605aa82cc04d0879415e04f80cca0ab147c0d050538abe128a828c70d081e1e42827c05f011941262049048a09b0234825c0190275412639d878a8a8b21643f5448d8a8a12323bac0490191150e2a18774a08f3b8406645058a0a212c22c504590ea222a821c3b30ac941060c281a6a07f007c09d485f90be137281ed005204e1d9a81dc443095140e6023843a82c711f42b2415d82c6057281bcfdf094d40d621484df091640ce4298862a0630354255502f895a3f7c3bc501589be188443c859aa00715bc214902f09bd3fee0ad80289ff31ca43bb4ff3833e061420a4fef90e6186a7eac5e908793f1e22184ac9e633b7479883029f5f11e42544f998b9a3b727bcc15b02313dd6397878c9edf177c21e4f5f80a617b40f34f578e5e1e227aac479094d3d2e7df84ed027210f24e6c0510879208641089cc9e5f010c02384ee9e53058c793c0650a413c8621a8fbe9e1f15447df4f05809e13ca0aec15d00513bfe24584a710aa2132443c1c1110d30e62e88f2897cb1bf47f948c78f423e6245ec5f31ead22de12a8efe916b06bc7bc48b38f4e400a0e8c5d903a102562cb80949163072479748ab83923d2a454c5c71ea9229e1368f0e914707247af489d837e3dd244ac5d11edd22461058be48617070c1854885841e30e2440c1c11e4121fe0e08f26907306f478241ed837e07b2333c1c70ccd0c460e18310861b070c186430f83860c3a0f8c1bf03e107d60df81f483df06fc0f742238382088a10fc1c1043d08960e082248443070411042278382089a216c41f085910be20f842e8863107c21841d5837a0752254c58b0951138626684e089bb133426e44e3899a138a2cdc5890b351dde2c687768333163c0cc47798b1a1de23bac58d0ee91df62c6877c895b162c25644a78b16129a255c58b0955074e0de81d2906320e441848239072208a436c87f10d91f9643f87e4801722c400547dd91621f723d9c8b70f6520f645b883c8fe322dc3f84875916e2252429c8a910a5200e4598802903f22cc40f47b5917a1ed2427c8bd109d21ae463886a906f20dc4534873906e2242421c83710851f6643a87d88f8b21d43e247df91461f7a2d3c8b50b4d1ebe45a87ae90e322d444e4835916a20d23eac8b50fa91b1645586c48b4f22042d3486f910a169a2a4c8730a9121b6438854890d721b42a447b590de1522282c86b0a09002e3da800a9f4717d40f9c1bf03e53e462c48fd486f30d1c365811506f20c7a219c52f0b0210ca7c0c15503411dee2c6877a9e03165c7804f3f807a3cfa7bfc1c11f013cce0e38f328ff707243fd4efb83923bea788c1cb1e213bde0e48ef69ddf16547774eeb83923baa0f3c1c503cd07960e281e48873108421c443f884210fa368c4d50da1046626b811883c307140f041e3838a078a0efc1c503bd08060e382008407071c1014237839208da0ffc1c703fd07f60e381fc83f7071c0fd44f589a213d2277c4d109dd13ce26884f289031094240443b884210ea21ec4210879113e211844e847f072411f4239839208e211ec1c9047908ee0e4823a8973164c25c47918b2a1e423c4c5950f111e362ca878c8643072c190432383960c8a18fc1cb063d0c6e0e5831a863b072c18e4edf83963b7a0d2c5970349067e2cb819e8343165c0d0478b8b2a1e2a3c7c5950f1d3d062008fee9e331c1c7e34f03838e3dfa772c1c91e0529a61358f1894cf165c77241a78b2e069a532c4470a41298e7cf838e94c300640a04a5f8a721e9c52ec6270e49296e0c284050347165c0d14a578082022a507c593088a14824c9cbb118ea083c6564957841e35e2410c8211ff22994432c57b17d51d4e36e8752904320842648ffa907f3d0441f482194c6289c80a8a5d104221945334753899a15e41e9875290cb15e42928beb0afa130452f895714c210a403c80b5108f110c42d8457108e213a410ca65036e264c5328a5d202a299c4108525099a15e40d68a0f10ca296c1e6872b071a40c452b87538ea6049c7d14a5983d63812432c5970b123ffc7c88f9f14d20f9c52c87290dfa3eba410ca670f2a29a41c68a57024e40c41e984cd0a4a15e4270886510fe208419e81ad141e3ffc1c58a5b06122962818c6dd071a295a817c85f08a940b62c88f90a0570d4c1c74fd1838a3f42814c4610125409e39987310b8540962a985630ed521264598848a047170c7cb86ff0e49408632c90208fcf20e43f350218ca2170a7e7c72f08223f3a7cac5911f292316463858d118a1dda7ebc5911fad2076458881c9f3b1cb42c683ed0dfa1dda415cf9d1055407e39683ed1fb53e362cb840f1f19407642a884489bf)) (q (ReplayFast.packedGroup 6 0xc3e361830e95f7470c5808b0504ae2bea8e1d1c3164e097459651c384b2098c5b151c18bc246fe02281e2a37b1fdc3e2807ca2af091c8ab4a6b891229aa8ddc1ad12692cce0d989ee95e72bbc1088b2c95c72b8c579821116652b8e1098ae2a373182c10051b788e2023a8dacefd1dd146be2c891af036346d44f781b1131146d60d481ad13492da6358872495d32c9c574821516d146ce3028200a36306b456d51af8b22165c8d6ca21136a06dc4c551ab955a06b44f151a9943e10a450c51a7835625e28d1c5950b2e468c8c691a5961a28928d1c5950b2e285455191a187e62a5a45bc5d1116d467e302919d80c608028cdc62b044546664ea8a7b035a28428cbc597232e0fec1f88a16a32f16542cb8a2507de2ac2571c21715c5465630581fca31f01a40fd4b9794ee03744ae4b498c52192253fca7b0f2a29fa5a2cb2d16c608145a24b418c0a463a590c06303fd2c4603181fa900f201c17f4b0f8c0a07fa51dca3b161e2c841098b48961f08341028b3294772c9c5b48209168128362aa854b21a926c62c98597136226e407089c2941303e402b807c86df0dbc50683f514750dbe1fd83f714110aa65888b0f05520dba587cb0f16c92c465888b97054e2dba8c9c5291571431e86380baa323155c2aa85950b2e105c20d82290779463e0ff801d0b8546361fc83ed142d462e2ca859714e228441f98a7e968f01648bc4b0d87d62ac21b7c297057a0ae4586836f16812c3e14b82ab054a2c3c1b78b46a313182c0ff5187837228820f9c05903e546162c98597013e45928c1c62d0445460602f80f0a2ff17cc30e517d86fa106a8bdc05b057645e2514c6290e96191a503ca29140e0fe451851798bf207c28bbca0b149206cc4a75175813e03ba8b9c925129206a449a5171941606b4524516f814e3baa8b6ca4b079a28f28b5c1f122d318748b3c8731001459602f80eea2c7182c799436f8b26165c053806901ed0db61b7850306d9458629c853d0121457e05382d3047502f601c842d1e2a02f28aec0311db9456e2e9915322b33c1c32451558be645528abc09b229d45562e690ed22a700dc76e515188ce3c728a7c62d053e0bf440382229e47016c791514d85b608ea791c5f505460bf479181f08b3f167c2d18648a297210c3e3514981360a6411151478cee1de28a2c6cb063d43fe02090fea28714c42c186e91f7d11ae23585df008e10fa841c525210545062ed85e30e4944fe294856b0b3544f646688cf10b221f425384f90b3544ee6488d9504ce398289cc239047e028c14a5137808e177c235843ca26b09c402580d0a267160c2c28f369aeb17942f4876497e32fc4109820d042e2f625f8cd75042a08245f84d759aea2f72898cda304c63272897cda104c6326a896c011019544ae8958e2f1b6a090c72f512ba256091412b8d8aa257366c1258e1ca25318dc84d51278d1a132a5f9d127042a08245f951279be6081c61151258086024288bd125222e320c1278c62a22f095488b5125995e36dc1268e30a247448c12882631b19448e644824b18d14486104820d1b2932168908c851c76094465b4c8584a609a464251219d5638ac12a8ca8a23f006c00e8fe09cd339a488f8dbf04be36c288fc25704b63aaa734cd971cd2099472d511d8bce078a88dc2d503f944662f581e0a22f099c6c351158096077a411c01301910cfe4338823067d444e1978d70a223368c63782611ba5443e31b82389aeb083c6ba510d803e050a885cee11de60322884c5e703c1441e0248142a20b15dc05c81908ccf182c33351038af614b42ce5101809a43fe04f80caa1fb028c06550fb89661afa87cc04f00a613ba87bc5510aa60eea87ac00d019540de7a782028c6718cc24041a387ee068a779c049009a13ba0d1c677088611e481b877c82bf43940d281a302be3bca879cfe10f1d42d602590b4a1e3027c07846938f161a4c3c650ef8b5a0c72876c61d21d721cc3fc50e98e5a0512873c18503451476286851d08e943960c0815b03410dc61958370a1c7422c2164f7983023de2870c58521bf19ac3b450dd8c3a01fc86dc7c5111d20ae80f882b1f39436602080caa1af11e4255503188f240c286ac6610ed1434e0938d58a1a308a41da4ffb82be3fea867c547032135261938d489fc7162c7f150cd8d1e1afa282c58b08861412865c6610ec9432618483eb078e3a1a2a2c5450331420e2b784292105431e3f987cca183430486490c71c32098c63f50c98486096412b8c82a18f092c1268c90a18343046ca8c6104a23612860d0c118be09746c350c58486096c12b8e30a187092c1278e60a183091c1228c6294c3003453050bf809e17ac0f350bd8cc20a3285dc0511e6d11b62b784e088bf11b422f85208c03180c3008520a173159c27050a3a04e177485150b78382090c0e850ab8496095c7114fcda15642dc7e68e90a16f0cac1978dbca157375c8558ec8828b05142cd50b58bce0a1c0f3441d8b2e165420e50b38852137a858c00f047542be04e829d043d42b613b8fb0a1570c9c75250a984520eea853c2310b8520a641488d0900f201c40a46f58dea1d92852c7bd0c912316347878e828b231443b413f828a004409f50358a4a40d2455c0a71155428e2ed8764a14303ac25c509f8e521d4a41dc5a71075427631b82d5047515162a284aca137) (ReplayFast.packedGroup 6 0x44ec93f44f18a6613c208cc09f011600a45bc818102312dde31c823c8a8b15145bb44ab90aa3eb425542bf83d60afa956c68d20c947668ec86faa5570d648fe52a98426454a953c05b054607c2952c063012144ee952913b04ae0964657513ba54a3264131913aa54b0994133825b192149fe952927f18c209a489d527f84be49fa952cd9d18d209746db52a39e9e421a3cfc72f0afe1e7c3b352a18c7208e21eec3dd23c14a7e2c1872f0ec54a76088813aa537134426a86fa895b05547f99294895712b425585010a854a663808beb0aa21aa43c452979f1e1c3411f86390f114a560aa81a4a5271cec3c4529193be2a340d68a12885f049421743a58022003c1d2826f047a16e4190528f805a171c244928d88a610b243fc25310fd4a2e1d58eeaa40309cc900528980ce01ac29081730a62298292ec5350f46167231dc63b047524161c58904a4b73edc92d521795aa1e5456b50b9957a1e5455f4f218dda14c479050b38a4642e218cc70906313d6629290b282b706040ad43838c76485a069c38305a20eac0698f59047d442e268910a83471bf40d14fa7a4ba3e9a61cc1c118714a1e23e863ca50b1d3460d50778d961bea203c40720ed4a0e34791d2a5030a44909828aa4ff0984631527d8bc61bea2a3c7351fed151626b84d5063d140e3bc877b0a8e140c2808544a4f31e847c74fc18f2a269a437c5311f811b6629192788dab1b5436c886e87df0fbc54b509789a6425a93dc2511c4549e636990b8a44b1ac4912527787862aba93ac56b1f2549ce335876a88f7164c23d4437886e13ba938c44b0c2149be41e888aa4db06b44755105879e4412902c569240949ae78c8fb4a4d30f24410452f8026009409d44f589da13d42978f1c8e0f1c1c3c54b0da3422c345515267809e050a275c05109d5499641b8800a4c7013c0ef52618dee3dca92fc20b168d49760e581c90769496e3ce872f200d21ee425887a88af110c22b5259880e3bba176c069040108ce11982eca4af17942f18fbea4ab1e2c3c4868f0825494e0d689e690c315c44304f7d80d63df24c0c05f005125f64c0897d085225fa928c49b20d91be637c843509e9493e2e681d4a49b17640ea40ed80d203b2925cef30195227e41e889ea49320dc3fc524784520a3a8d0c3f92341491623c8a88a487327460e80f919ed1c3e3878a64a48309c48ff44038e1a100c83b523f8bca10e274cc4171abb3a646ae832d1b8148f64668859210948ee31d8480a10b11e48425095880e1e9484a5239880e42527b9c52d1ee543563d590d4a46f14b47798fd4a46b1e947c747cb8f961f0a462c70d081a2312919c70d0f1121860928860a463090c6de445588f21152917c04b23f948b67a78200a45700340665229813e2de602f80ec963f2cf458f832d16f1417e029905ea44f18d411f52258d3a1e22911cd75087148861ab921f809e079290ec04f2401486e04f80ec8227044c190521983f607f40368f4e9fab14b47b98fd50ea1485e056823ea42b095c6e9453f8c6a08f2248c1c503920a2a247c48f0a7e12427b7c4651edd0d160898345063d484e2f381e4a4230374254520f80be022a906c5eb04f64712905c26d23fd48262f4804d1e6d481e386878ea40b11e433b913d0ef5480e33b80df21ad48062f381e6a3ff028c06645418c860f442a051fd8bd607928fdce371c46095c6c851f9888e18428fbc6550b85449e89386be828b1ca40a251f58bca42ea8f9c063011d47c61da837705cd38ee006800f01d938a66ce86c51c3d0e561ca8e3b1d2e0e5c7554395872a38c41c98e28872b0e641ca8e8aa3df15a47c84e7ba3de39ec3568e7ea3df1adc3588e74a3db333c1978ca6a3d7141c2898176a3d3326c26d8c528233054c08c4d999cba36641328e6ea02f397473284db1a793fae284901690bf017c020808e873723247f5839a88ab13342b787b4810b217c22a40838106000404251e38ef63f7c86b5197880a3b8a8c5c16108160692859c56f21652d060e38b40a2b7099c8ad4f23841a3c8a801c525200545268cb918aa187091c8a4415b82b6067a362c2432185133e26786c48b3716548f145678ace166a275c5e909d5446e305911aa26b028c89a51e7808a077a82ec16120b907460de81d0914f07244534895807222523a8c52d0ea142fe1b090be87b31cd41ec8fdc8e0f1c2c3838fc91f6a1e32253c443094d3bfe23c8efea3cb06140cf503b88f240ea8f1c4d3084614f43808520a3c31bac3b248618dba21842704c158a5a15ec7df4bf98ac61da2448cbf1182a22446be821117f1477e1938bf2a3bb073488b826522450eb61d68564a3b71cd43b44c1597e230546cd82071bd1476629884eea3af14f426984230e0a056429051d582aa1482451c0a31145474e3d090628b37148c2cd47598cde184c35f47518af613ba275c4eb087d15063a885410eb1453605386372299472600b80c895e72bcc5b14b6d801a005c0664b37a3922cdc12b826516d92cde593825f166d2e2e5268a0b07f228e2220c04d0bca11025bfc68b0d0a170a58ecb1d1716136c5bf51af871a46ba856c0a3215947460e581c90779473e36885c2a39b18f42e14885837e2212574c06301152b8e5718ae8a39743ac30d51c9970e2d8c12d8b2ca23b012c88e51c78bc2471602581e2a3870df4582c60503f9))) (q (q (ReplayFast.packedGroup 6 0x428e851876887730ee43b4539b8b063efa8fbc65d23ed4e661658f32a72f20dc406435d809e0d740ef53958a6a1e8c392539384d646fa861c62b21854e4624d80caa71f00e4060416b8a4a05ac7ac538da56e4e2e9558724a713303c9c3c103178143d604f90f521e144ee0a1800d227548ae02f8d4701e1407604f922b21e112a6221842908f2115c80e84a8a1671b748594d759aea10848a14d758a6235d2877d0ef03c94e165f0820b1af14e0e6ad8169186911ee2c2847aa40b0fdc90250478aca125482351db8d6a476a9c0c6f11ee54dfe06a8f40a6fb05548cb537b8dfa1dea71cc5252101341e207920699db33b414e82a71c7133b6683829b19d94a8e79a92a2810b1494214844301094de61628236869f1b2c1a753778aa218f21afc35f22312f960a58be4a09b010c8265375813e3b6a946c0332519424e38092e521261e2a82ac68f0822112482a878ca6e7154492e53719bce33bc1578e18a6df05bc98a84c9210d4db62148846a6d716548ca921926d3156c8314d7b842635ea9b3c1eb26cd416e1be9194a07b014421d47e38a56416c3f18f589aeb450c37485831aea40f282ac56320a93d5e0fe91950e163d5a9b3c3e91be14d96416882706d94d8e0da8972a6c3442488c876482d71f8c0b5535f8aa21672441c7932021207602b845300fe436c30f4311873a0d0418e40098382089c404881d11060024188535d89363dba9adc49b019d4d662ef9058a6af0b348c453558a420e0491651678be618744448f2b0562221207ac5f5041e18748b380f48f5f070404e80570f5d4d4e2998fbea6a3083c2fa84530ba245a44424f5b807a3d6a8b5c06102de022a41fc2090bea016c8b54645907e1912187c10f061d020642187c7010110be445888f085e1f14040534f8bea1ec29a6c04721114d2e28d8724a6931c9438286ff063d27e69a389f8935f122426d89aea68f02dc4b953458b7219b29a1c4db007a04b608786c3066204b2976c66125d94cf616580eca117422c0e8502fa67a3d623bcc677205d159e3968778895712ac2b350098e024022816c53d0e021e8497887248233017c02081188a87101481644a79f2219dc43b88551f5a150c25353418b0a19ac976533f8242137a99ec85d10aa3d527a5c57b0a5a1bc460a921f1e95410e1d89042a01b15fc806533b8e024122437c6f110dd41062029040811b01040469339802e032a3bec6770ef94cde2bb80b510b54cd638087a3209113b62b1819e826704cc276521f8bbe1c9289ec569227943de24d9100869b17ac90f83b521ee0d3436587ff23b14cce2f5921ea663253451681b913714a362e5928ca65f061439d840907754b6e2fc862d05624b6a3d8c7b103e131166228ed308a63b32996c6610f4e4bb2995cec71c6e0ac4702532992ea1e544bc42bf85ea0afa993d0c105162082992c0e705ae4392991c06905a607ea990c59b123d4c7e05080caa63b1354190531b82aa067a054c0a901e14c6678a80c0a62f03fc07d8bae817b114c05e531582ae3c9a989c20102de3d3a624c2551b092efe5df810518914c465388a1107d629ba362d311218a1b1470c53119b2a36dc1248d86a61f1a8c978530d8306067a985d2191c091bd632c86f4896f14f438081550b2e1e8c808854d0aa2154c2909063096e067a984c6a125e14c1e2e18ef50dca0c54839530382e24c0a982c03103e63da476e53038086483a7b8d21906fe3dc2980c5d304ce454a97fc2a50cf54bf60aa91e4a5f7010c0a152f98c8632ba97bc50b0b390e6e184839b1f392e665cc92191c0d44f633b8479227a451a1eec6610f4e0f7297ac56320b9058e0b185c2a5e701bc0ff52f1918e1cdc8e944ab895621da977cec51b7a093c71b52ed8e6a0f6c3b44fd58cb6170a797c57b1e5e3f52975c0c5018e00a2974c1610341423620f908ca5cf0bec40b87b722f53d367a6889ca5cb1c043c752e385a6181479951cd89a613542ac855b239928a601d833314514b86286837f230d20e613288388e1f056429d870e9453174c51452df84f20d440f042258c5608928c3cf51040201b42904a2984ca28a478381d49fe73fcc20d4e8f819202840cf4dad8356279a6a6cd4d1ab3356459989349ab306ac0d689749a9b26d48c389489a8f005c007808e9a2334447478d47066a0c9c6a64d1d831606346314d119a2234746dd83311b49347619483371b5934466888d13065634726a3ce8f1a8e0cbc6ac4e8f86720ccc1968e8ea247005c007808aa22f445c891826904a6317a6b1c03f0076358a77cc0411df111ce0ba847301254b76400880d25b707c40028222a5b3158c0d352d780be43c296ac0eb23154b4e4d292d183722492967c24f1ec51db64b281b9151904ae08784db0d8604ac3b686dea59b0dd418d52cb821e04a2964d2c92596347c1948daea5970ccc1938d4ea59336f46ad832d1d214b1e61a84531d6d4b1622384749dbf17a482c434f869e3b7a961c019003e03c2869c6dd21a54b0690c81fd0c0a2b8a95fc7ff03ca178423a52bd814e08fa8a5c5cb08a6020c8a5842ca577484c14881dea573011495bc5e103c908de0538236a56b135c2688142a56705fc0a883eb03314ac6397879d1f19487e1b0921ea55f015c01680f900fd49fe2e58885085a20f43fe442f8bb21fc441e842f03a544ee00780f096f3) (ReplayFast.packedGroup 6 0x4ee6932804700c6119c04747bb8b9a08249e2412f83a6090401d846b16ae173419c81d50fee21043fa87df24ca136c79f8f5b08a2120c268812f12e511ae93281d3048213442358b55007e17649dc8b170e362d7426d8973067207543fb88410f763cfc7ad848308a204be0498d4702ce04bc05a90d915f94ee6932817108e2024a97dc4d109ae05c4021813ca4ff11440495265a4fe49945a6527f95ca0bbc9e0927f16ae1a8457282ef278249fc5ab8b5b25f604049dc8b0aa7832b940188211061e1fdc3e282ef03a607349e18b0b278e0a3c9e0869d27714f1e572821100620c3c3fb87c527862c2c9e38b570d424ee65ab8ae527722d6a9e3c21100620c3c3fb87c527862c2c3fc88730b9a45fc5ad87eb167e4f162fa861ca783074c12081cd15fa0a3c34e915516b549fe0e981cd24a249fc14753b98062084418787f1102a1fbc79581d30482497c7a48b3f16a60b748e152fb8062084418787f1102a1fbc79581d30482497c59f860505fa0a5c1558f331615497e152925ea4cb4994572527f89a211442298b55093248fa932c0310d762d5c10a830f0ff221cc35d8b570d6a2d642e986a91e8a2d6a187c1d304823b742eb85cd16ba1c6c5ab41d3861e1af40e9525189a2494236fc4d109ae0d4c97d430f861e074c36f86d30a0e14445af8725200a1abc3128b590e8e1a8c48d91cc8dbf0c3c36981d30ab614442a685070dbe1d8a456c45324fd1b7e3578724861f074c35a830e8c5f0d549dc430f96ba20849328b5116b2099c57e830f06aa4f042ae85130c5e35340209079033d18be5728b170a26141c0bb816925a626221f1cd4701910c3e1aa850707ca1d747eb41d3969a4f1c0e98b5d06aa4ee45ac825b1041074e5a6882104b2096c57e8b5903a6084c102821116ae2cfc57281c70c0a467c59089810c5e0df417541d3861e074a1a0c4db162d0c3e192833927822c5a0e9c4d108822d549e285d7278e074c3f787f5103622b436f874307c60d041a98b4f061e2c5a36fc4d108822d549e4834106a62d3c58b86c309b61b7a9e4c4d108822d541f1d3c1162e136c545430f861e0e441f153c796a2095c410462f89aa134c2ed862ea78b134401f803716aa110457e525188a2114c9288b54a787015c080807ea783012495a53b98ebe4ee24c0c04109a6135c04f8980a4cb09941258b588cf717e48bd92650cf54efe1228cae98d331a49df8c7f04a632429dfc26904aa3862634cc991c3e09447304c5f98be096413082471b19317e62f8c690486322262fc24904b6317a9dec25904c22cd29ddcf1d26663efa876d0ed1db94ee62f1929aa76f385476a820f188d3fa62928fe8896b164c28784b50ac94ed655e842915a90ebe3de864c875b0ebc1d64f61996236e41338ec08e131c247b05395934a487e4ba81b513dd47a68f48c94a0fb10e483e921e8fd7027c25980690fd541162e385f31152411430e527f806649fa8a5c0332295438e01f90e2941300b45044d758f4e35d29a1c5d5268502162b78084a67f149c99f4f2f8a5a3cba92dd36724b54b3e2e992cea553096495452998f464a6261cc255187110c62ec8430869709241a5500d8f52403282dc70127290b7e16f905a861f0cc4187431186ea0c4241cc33310713d6e2ea8f5a874b0114952434986920e92945c2d925154ece02292aaa47709ec8e3511d850e4472056c0ad247518ee056863a9e4316047905367897a05fa93ac2f3104148de1698f330b66457a8f8c3ff23e140d62b79034987318ac61c51d78f2a49d27f6c5711fd943562bf90d49e6b15ec91b4431807e10c220ec41d040601b479a51ad808241e218cc73d063145be0208f84a1c7176487181d0a2c7018c9ab515d809e0d5c0ef4a0585c2458a1d3c5d31db90d2e14e809d2335045e1a583a7022e3c424c1c983037606d45024983930606dc49f5097865a0cc46eb44378b0210da7e1c5970aca144c0d04f7783c2077c2d5800f047925562e9915c8c8b17443228430811314ec044817692473ddc491495392aa25443ca89529e770b6c8b7490f83163cea485cf6b1f3e3c420d8c1b1235913be14b81fd26cd0d867df836109dd23ce2c1909691cb3f0c28f8fd882ff05fc48788f282ff23bc470817f1216475c0da88e4a5c3147c97053218e021e84949491f8a7211d248ec91d0f2a247a959c7010f4241228ebc023003a4bf49be80f0a22f06e44b950bf83d60bc46ec4027884200540138751182a1bdc09d49119c6e399c1248ec4921f23840d588ee921b1d4485f8c14920705840d24831881e3e340b092d88fd70b8407847e9a3ba445a0bfc17f0a93238448c81b911dd13fe2b1876282ff243c9d888e10b22475c483858b02fe23cc0aa88ef26423e6c0be872d123a15e4263890d08f22fac2bd8911099a1524418901f071a240a0bfc17f1f3624720bfc59123ae241c06e92b30fd621643f4817f0e56131c48684790aea13fa9d8c8e511de06d447052558e0249529d7c57b20214eb6426885d09164eae3a384dca423212c22b44ff8b161ed427f9210a7531c043d08448a12f1cd484b53a782aa166a9d2c53309dd425e2cb8185212d4e8e3a8835b1829406e2ad85550a4114a6294901aa74318a42e986471e0e45725fcc63522bd19fe2a98bf887731cd41dc467d8cfa168c33f539fa36228929cec1b912f1)) (q (ReplayFast.packedGroup 6 0xa0e0038b23025e0d4457281d3169a1564268854d0bc21c6c95b8b5d05063f443ff9221001a2bf41428b5509462c5c5ac848909b62954549820b06622cfc5a7837723650c3e0038b23025e0d4457281d3169a1564268854d061e178438d92b716ba0a0c7e887ff244200ac57e8241050a2d542518b17020e2d6424484db135e3cfc5498843023e1f4c061430f800e2c8c0978ae503a62d345ab8217031e2bf41858241050a2d642e3830d16aa114c947848910822264447859f0c390c360038b2309a2417c2628f1a86172d5c0c78007164604bc1a88ae50a1e141c7af8b5508ea114c186862f243a2d741858b16861b2d5457e81d3169a15642a68b5909460984535430b95ca001c591812f06a23d7c5aa845303a62d3410b84d109b6293a0c7c007164622bc097c007164604bc1ab8007164604bc5a8835916ba0d0c5a78b17031a074c5a68b51031e001c591911d16b2097c3a685cf025e0c94268934307ae2d54419905f0f7a120c327427da4be0a941058f46831f074c5a68b5115fa097409780071646063c0eb8820831f134426b827d027a2d4457e8b17031e04bc0038b2309a20d645ae830b16aa3c6c23384d1000e2c8c5a88b1715fa063c0978343169e0d645ae830b16aa417c241803503a62d3412e832515ca041c06187cd0fba05a4965430b89b627b213ec1d3169a2d4457e825d025e0c940038b230a26141c0b3827d162e00d40c78343169e4b2c3ef87cf1ea62c2c0bb803503a62d340038b23038a134c26b805f0052025c487427d825e001c1ab8b22825f15742ad84d509ae04bc1dd83bd06ea0c7a097cb5109aa135c1908b4f04fa2d4c1c9830b025e2b940038b230096074c5a692b716ae0c3c10b9251147d0c2e26b8007164613449338afd16a2135426b8321169e09f45a98393162e063c19489dc84fb135426b8321169e2d440e98b4d000e2c8c13e830b15fa0df459f830d008a013c5728b170416063c19489ba861b074c00392bb16450c2e5a7812f15ca001c59190b516b2012c1b281d3169a4adc1be8b57167e085c2e3925100b217d48b48fa284fb135426b8321169e2d4418684d509ae0c845a7827d15fa04bc57280071646012c0e98b4d256e2d5c10b830a861f1344287850708ea126c82f412f96a2001c59190b5061a2d645a880071646156c268854d276604bc3ff8b5d0ed62c5c5aa874d09b62a5213ec1d3000e2c8c058827d15ca011495d427d8162135426b8321169e2d440e98007164609f459f830d061e013c940915c861f074c5a68b5104ba02c458b818f139626ec9408217001a46cc5ab427d96a2135426b8321169e0c340e98b4d041609f4185cb5700e2001c591850f0a0e1ffc5aa847508a628d213ec007164613442f0827d0e3648845aa8a3706822d7213ec0070ffe2c8a0e9c00716460c2c13c855d0ab6135426b81d306860c8418f83750775074e0038b23061609f45ac827916a209ec57e81d315ca156c2a6830f06ae0d6458b8b5d0ed6063c3a68105127d0c3e0038b23061609e45a88b4f061a09f45ac827b15fa15642a687ff16aa128c2448a86861b001c591832906562c5c9998b5c8617001c5918f2d16ba0c2c003915d16450c2e0038b230aba156c2688b171e1a2d5426d830b16ae17848e38fd125be2bf41a18b51169e0ef40c7934313ca0f2c4e8430b962e001c5918f0d16aa136c0e985130a0e05dc287850703a6184c23a8ae516aa114c26881691355074e0038b23008a15742ad84d10a9a4aac5ae812f162e074c8df91e71e1a179c1a8834316aa2d643b58b51169e0ef426d874d268649a455941d3800e2c8c0978b17008a4aac5ae855b09a2153413d827904fa2bf45a88b590ed61d340c78a0309b62d542338f1a825f011426884d706ae05c40a04007800e2c5c97d9264800f11ac5ab85cd24ca074c0e6855d09a6135c289803b025e2d740038b0b033e0c2c5a685c90426040c020830f0fde1fe4795887302522cfc0e380630052351c4a18451032e45fc5a982df16b50c2e01d846b16ae17341858b3f041217d48e5830e8617074c1829265000e2c2c8b18b1116b60df45a982bd16a649948b18b5b025e2d7401d846b16ae17340e982410aba156c1b28377169e0efc087832d03aa1fbc40d887106160c341c985a516a222f41aa8b5f0eba0f82094c5f5254d001e932805f08d62d5c0038129042608240458b4d167e0b2c3fac38b162104a601d830f0fee21043fa87df000e4ee45aa9265025e2d7402f846b16ae1734045808f02ce1144216812913022bf40c5848916b218bc5a8833313764b2c1a38b4e825300ec18787f50fbe04bc5ae81cb169e043c19688f502520d540c68b50800f4ee45aa81cd03a649940978b5d00822bf4003848916b218bc35a828a800f00ec0e99265001e4f1418787f70fa21fd43ef804115fa062c2a693b9048215644858451018603040848007169a024c4e0816709460a045a8833302514f162358b5724ca1574289821304122d3459f82cb267a2c441be81a092174ee45aa81d3025e2d7401d846b16ae173412084d7085a438c420821304121fdc5a68b3f03aa4cf4192832d12162d3a9e0c05f011d4ee6932812f16ba1344023846720d11726145862f051d04be0e98241007611ac5ab85cd067207543fc8873025e2d549dc8b3f08d62d5c2fa82090b91) (ReplayFast.packedGroup 6 0x49651a812513113d1e5418a8f079a277a796cc351b7a085475f4e8f996a3b1412a8e369d1b3e5c3b24e8993523f044d24e57a42e2b4a71eca4d0f2a292270fcb5b220d2ede5db8205040e387a1dec553077931b66368e3d04ae09646594e3da25e3992636cdbb1b4209746364e298672395a52fc6590cbe450c7e5805114be4222712c0590bea437270fcc0f049630026f7ce33055633aa6f1c73507792076019881c9bb3376471b825d1919376612382451969367630282ec85373674703829b1bc5367614c82a11c7932668fd8c992462399a64cd0ab048a368a362c6c519323674122825f1b1936766ce82531b09326636290c504ca38a2644c0a31fc9320e051823c98ff14249a54c6986b24d8262fc56f1fd131260e48b7f1dd52ede5db8ddd0486379a5dbc257049637625d7cbaf2262095c12e8c6e975f32d46de82591ccd2dfe348817f16fd11562c5845497032e04106820b176d2e065d6821718f12d7e5d78c71041e325a5aecc6916ba2d7c12393be96bf2d74718825d19112d7612f82610492320a5adc01f002203425acc2a31bb92d5e00c800d02852d567ab90be96a701048d68e8e8473317c11c8b5304ce31225a9cc61049e31fa5a8c01f002203225a7c00f22192d3617b8c60967f188c7cb4b318bd6423a2a5c54b0aaa1d8a177c2ef2222096c12c8ccc8d8f1cdc363879096473d3c5904b17803e44b2585d10302852bf62b1855321bd2bc639a8ae58b0a49ca3c5c7010f152ace7c085532021281e380831d0f150dbe1b78a06952b16a42d990f28f0b157c3c284b8862b0c54368477981be1de2549d2c3227518ee7db8a5c87df1cbc3cd8768849b05540bb423998be367470f824d1931062611d863b047206242b243e9a6220fbc1f483f5142d0fbe1f78a1494bb14e438087a114b929be60a89cd1ee529ae16d805f09661f0252ac5d1007210b23e0c0a701e11a9e3c886a70f1501f603e87c1168d293e2e682151db928fe31682b1044527469298a1893571b84368494383924a2c8e749078a621482482c7690b0a032a40dd0ff18691ce614686c510411a5639b87390d2a43ca2efcc33186a1d1c617433b9d5e0cec74844ef8e6e1ce47da90f2883b00fc79843b7801a412a19dc3991c6d0c763d09373147e177c397873b07c213bc1db89ab079a0cec1c58a9f063a06b450a431d8ab6165429e870102aa1484482838b120e1cec39b831d0e5e158c2a884492012231c7a88a3914de243c7c087390e76156c2ca8785083a250c196881b1aaa37f40b882071859250e6dc8d7905760ac466e92bd1b0d206e1968215041234940b88bf4883b3a244e88da4867728fc2ef853d0e021cbc39d83e109de0edc4d583cd0e6e1ce4393855b0b2a0d94184831d149e4e9c0aa894307ce1e142088fdb1d1a10744168def103e206c47e9009118e28ac3698e8904120cea527d3731a99243e999890e8f9f1f3c5fa4a3f89de154492e876c8bbf28fc2b19373149e177c4cc4a4fa6e628fc2778563036206dc82e8a9e947f0d941c74a37a20604fa51ac127023e268a501c00f207d27768b981b50356262a4d5c4ef0e76154492e8aad106706e44b5477f8a621dfa3c0c1ad15591dfe2ee86ed0e4913be4ef83b70e76278c1e3877f131223bc475872f07c21cdc39c855b0aa21654380853d137a1e044d588c720120e2c4f083091d1213bc3c788330b521bec4e88da521f24aaa4e8c209042637bc72782c91ee120ce2e191870bd637bc1048da489df27844de873b13c61e14343868f09de27523c0c77f1312277c1db873b13c61cbc1f085630f0226ac1c5883293571cec39b838b063920ce4f090c91f0226d23bfc55124ba059c2b181b120ba0e3a092c12513d9177e82e81b0876f0edc39789f0876f27742ef81550ac620cc4e8872f0e762abc1e283e10bbe1dfc39b87390e4e341c18e8aa106123a3450183e708220edc4d58a7c9407177c4a189dc8bbf277439785510bbe2b64808872f0bbe1e8c56c49e5835625da2efc72f035a288a2eec5df0bba3efa4eec9dd0e5e269a3bfc9dd0f0a1cbc2b189a70efe3e04511477f8e5e1dfc0d68ad88eff27743bf872f0aa240444d349dd836e1cbc9b98ad893a31cbc54749cb8022023a4ddc38b036110767a7841c935f430441047b180b617d415187b09357206c9b247cf8f9e37f2333c6671c09250e2b18f80921f1ffc2f591d89217013c95b48f5855e0adc70048338f02068240dc2bb056233e495e8e248fbf303c1078e5e8f9f08546bc45c99bf2396c102820d041636c475492b91851169626b931c8a0f101483344d385a608da0f7c2a503dd11ae15582fc84eb09d441043d78212030a1c9c27310410d4631484890c910c3e0e484d509a60c3a1a0cb2b04262e02195c32b04260844578432b95c2085c5984321911a1862187c635203104a61068128861b0a54410430b81fa3c8a141c37d05ba463a0f7c5f903dd074e316812f0be620340c7c8370cf104be14f9182800f001c591812f0506063c1a892b8831f001c5918283008a04bc0e98b4d0ab2135426884d70a9a2d5c1868b55031e2bf49d98b5d0dbe0d4458b921309b62d64251848914aa2a4c1068331167e2d3c1bb831e850704bc0e98b4d000e2c8c5728351061e059c1418b570616085c0c7828515fa2d6408383210ffe2d52190c4892295)))) (q (q (q (ReplayFast.packedGroup 6 0x25b44b784fb8dba317a10cc21909f63e6c90f46db8db6253c03d896c8db701dc03a8a408daf04846ad469584521f0227dc21909f606d44ba44fb89f606d44b244fb90ca1a5427d872910c24d8a34ac1b512ed13ee0da897886db3e7c1f0421984323e6c4d2882106da2b6c546882b155a13ec5468ad3024e0f6c39a86610f4e151c76287651ab62b143738b4f21763adc24490dd196913ee48c891514bd0cf633b80df23c5086e41589668433086410d833d09f519d6395875289f72a344d28adb155a20ac1b6c38b153d0cf610c821b14424df44d2421b867a086c1f0838b134e265c43289a3027e049486987171ab5086e10d833d86da4bfc9828309067a219427d83e71f02154c5f544fb8e5215e42c6815509f62a045418a8b20c205f426688c90f6a2fac2a9857d033e2a1c075924489f719d454b84fb153919d6830882b11922aac45d86dd0c810cf65578675151d0c265488add15462ac4184886515ae3fb445f881f067919d64158aa08c8315e47c9436d86da150c5098a23144a219450f909f0a4a169e2648a1886db269c4cb89a910ca268c84f85250992267210cc21906da0e2c4d2436d87160db227dd09f1fda13ec93288b88867037c81d436d843626a44c583e10e0a14d40b0899b132a0fc42c884c70f5a267c7578b8f124a263405a91fb05ea32d473388a70d524caa10dc38b1f3e262a10cd2f715b229ec51089a5153e2b6c546857907ee418446488bb1f261b7456986d70db61b4c3948755119a203c42c88cb104e200c2198ac50c8225d44158aad02aa479406a83f71226245c52482f503d60afc1b68675065e169c10c821b111201e430c443392ea12f42198acd0d2a2aea982ca15142e28944158a12a5ff266c4cb8999105626a297dd2b918694bde97b8a151422288c5128a130dfa15e41fb8ff9119222ec7c986dd10ca287a97bd251134e265c4ca8999135215e437e83f71ff2232445d8f930dba21944d152518f5a440c92852f5816a290a979c2051b79199e76386671a094ba672c832d1b454b9e60780f919dd141e0c2850690470084411510b819e160488550c58b0a128a826d039207a093208dc11b00e2093279ad0c52021123e429848e9e5f41347974ef38a5a15ec77980cb14063cd2970c04d27214b7e2fc92fea553081c982439b8e5a0e6a095c03d02554a7e2e38b488b5f144c9704423884616ba527c031149d29562448a54862b1cf418a49ab8dfe26aa925c573267d491e2e692a8826b14cc09a5167809a4d72832c6870d021a340bf85c2973741943408687255a05fc7cb4b9997362e62217c03b085d43561079166a0131e8480445d585464b9a1cdc3ed073504ae2ea812a907f173441f50ab83924c92430c52710c135566aa818b195942862bd852d052a0a3480cc0a324953f4e07e8bc29ee7104434943af875e1fe21a9c3531ee53ed618292469ee70d547b946958cee42aa23fc683046211fa2dfc4b10a4116be2d785bf21411096211842520311a4e34a869294bf1ba427e85830f4e3f4c39a8a5f0ec510de3d08701086e1bc43718fb51fa9403681390d48f370c7494146ed8dd214c438090650f364a7c34c8724886f14c437686250e4904d609a84368a5f0b5434b402789fa1ea48078027201a14bc318413182621052099c5310de204ca902c1850b2e4812896c67722594b6634691d2a40b1c14902416389a23c842c08ef502c504c6098813501cd4a06382853109a24a02318c4fd0dd2160c2688597030a1cd43b1863114bd4a067b88384a4e744e439c47e98fd22082782cf5f1e09499e18e8f8d071d12a629284a8a4cb3eb47fc50758b1641d236cc6210db2401a929c7030dfe47da850cb7f084a42840bf525182aa1eb48088553033e1304264922b952648ac12652318a9a1564251521d8aba069a041c61f21b6020a90bc67709551436286851f0e49125624a80cea40b3d040548520a3f714847a792f2a153061420290a8a28f03ac8474455a28e115446451d988164ba28e7c7d901c5432e1ed90caa307110c42a8faea007110c80146a78e1a103c97a86a6847708ec00781e2a2e7017c3e051699bb2399a7e2ccef1f8a3862777c4091ddd452e2a7863ca2771e3c3c6851f25b144c60208d47019544be1c5817f0a7a1e8438085950c4e1c6c463900909aa443418d512d81be0afa88bc495093a1592888c28d1eae0a42886c01902a6421a879c28d245e0a4286fcfc920c543760248904867b049c36e833ca19315740cf50c58aa6067a85fc57f20ca1e6c39786eb20b61a643b150558f4a415285ac55125ed42ae06f8fc6a11f0554820447f88fe18f244dc0431136023a845d0fd0519422687f824c97771a745dd5067801a4ce23b3c6fd24091c1e2a7855f0ecd13be2778706a0bb409c7d4504b881e13bc7c6503fa22e27b27eac31d23a5194e3298fd495e30f6c5785019897205fa7f4c49b05293f967e5852099871a3c208878c896b0d8425a474f8e9e330c6da826918cd330e132826719591d3e6618dc704c63ae21b0cf1d06c1143e1c0837f25450dc639486fd02a20fe47d288c9119622ec413874f06e21d5225ad0f9277647f427a424d8a6e0932054c06b0a1e159425a80a89fb7422c2184fc19212246c1e688ea9f6f0c7c6884fa3a1820a2c513495792ae2f827abc04b256d28d60e581c51a21) (ReplayFast.packedGroup 6 0x457a112c6bb0d52089476340bd8b8e122405e42259d7e17cc2e38c35044a3adc78e8dbd1e5a099c8e58954844b17cc2e38453251e21044478618843f179482c408d844a399c046893d043e32d449d821f196a0894733808d127a30d40808d05013e032c0258dbd0422271210fc2251cce0234084893c811b0894733881b011a087c0678cb5125a24e44989169175e09840228ec5240218d42f3866d099241ec1ec893712823ada10fc4c9011a261c496808d044a206c10f8860930f44c465a421f845202c410f828b007246a2496c2251cce02344968cb5127743fc7b3492d844a0424733408d844a399c61a808d019e32d40838931175e098476284c9126e3c7479a408d986a24ec65a84c904820894733881b072213044c38d050202023414b82291c6e201c857408d811a24b24c3c2251cce130440d809f0196003402590f101de36f42a18211130d276e0858e66928310a44b9493b986a0894733881b020e00b410f84c910c324e4112881b1242130434e892d1d8e3bbc430421f84820e4414b82291c6e026c10f8f1f017524860588ec5052a122484f4225844a033c65a86b51d8a248441082551c6e24d4162893381f63412490c225060d2186499893b0cee2502112c305124227ec49e89db10c208949228cb521fe341406f84bf1401491690f86b51d89487e2448a8188ce3ada112c921127a21844e2830510360e445c78b93150244c465a86bb0d6a3afc112826b1b7a14f41c58209261521864e2830513b6487c4308cb4a43f30d4182826d04f638dc6de8f2d040e1a8c7028ec723860ad475749218992248440d8391226232d490f86b50449487e4908093060a206c260892d22e64bf2490c4c90d6a487c65a827b124226e635d8f2c92430c1449789b9137e248468291010d7628da90fcc3510360e44112826b0d763cb4082892e930f24bc4c38077137d478e1048ebea353454475b510b8e2a461a112ce371d8a0904058809b0526089478e880b1d6e1f44244938ea1bb24e44e0807913e9434e7638a6b1a09433e04c80f9017542ee5028e04a13f3c7475b467b9c0a18a433d45fd953e29ec0f58a4880bb17f402e81f0a07304a47024fed8c42317a569cac515a610a455d4861820a30d240dc861103627ba7c5c4110d1e44ea490cc3501be03e465a827b09821aec79689c290371324881808d1242206c7c58e66924324e449b897308523adc8269039207a4e0c4904f8b8992440c4f689e913ce10a475b89bd0d7640e478e8f2c90370424085881a9ecf040c6824f358d5a28da776cf231c092a067768093186a2a04528c07514a13c16020920e9ddb024c4c789ad1869356634687850f1131c64f189f307da2782046cd0512fe023449a4b9781be27aa51bd2c71d7d023607f80fb186a023465a497f82aa3cd245fc639257921864da89ef10c20e2c45f897f0a6a4d7c94149ff924a267403c898c81b727fc5cb80db01c225c24ffc949143a037c508497f946e25fa496c9ff12592c36106820504163afc97d8dbc950325ec03d895094a301dc52849ad924e01e44d649ff81e634144ecc9d91276038449949d981b603744ec492d936626dc49680f313fd28de20b8b0d1d5d27fe06f8d0492ff289420b8a15231a3aba333c299053a0a7c33349179f161592489c941016e27fa461c9d513c60fc44f948bf87d2104c75748b58db62492453c9b510c322d449a481b903632d21c1c3831e85207e78f812e901f02cc05c897e900718e43a0476b8aee15e456346d7a352286a10cc2411dda1dac5bb86c4826b0b148c5411f823e200c3a9813502ce2a34881813f0dae2a2a08fc219026a059c3a98803023e356c51b811f1ab6090452481cf22ba36f2401c1350f5a487a3a9c13502ce086412083df0ea615cc3bbcf9f03611d4e7b381348ae709047cd83e48a83446478281de861316b49a241e787ee418209ac7531a9a08641208135019e1d4c56280b9134a0c240f3854107be1e9c65a454182aa25d405c82411ffa4df47cf91e507ce29ec54f82f30dfa0cf456680e914920c1c0fd84ed83d631c20f3c219048204d40678753158a02e456c83e50c8632d43588cae826b1d4c6a681e70ea626941848219026a2a345698127048225d405987a70a8225d405985730e6a3ff47cf83e7153e1bf4276885d10ce3eb43f390cf0eed15061ef8cb50a82356a276d0070da6200c27041358ea6269409a8219048214cc0f38155123224544ba84ed01661e9c31883df1969079e3a98d4d06121d4c56c8a8d03ce2b4c84f88038a4a131455d41e78ea6269409a853302aa086412083e5151a25d40598f2103ce13b44018c6289db165c885907909d9200e0e78a488ea708647cd824107ca090426387ad019e121c65a464198c60cbc64f458f950e10a45424487816602e44b7430984320c242438ada8a832d4488344879f36121c548817b15ba15e44328ad7024e1b740c887e7118615042638ac8890f02cc4bc430995b628944d4848707163e6c18444878a86494210cc2190352121c6ac8218890f3e6c243821889c730d40838cb4890f121c0d58964890f1d4c1c5880302f6163c4d385790e521eb488189a3024a133484f86dd0a4a19044ce88b91182130c43587e52026267c0c8848709c5200e1c589a88ea7469c3d681ab12ce25dc26484c71fce2324881862112e6)) (q (ReplayFast.packedGroup 6 0x186a02ecdbd007e3b14733825b0ba6184c3e48e05040a0e9c8718fdb0fde1fe42928f2b0f7a2d24763805d051a289a02ec071171a2e440518a6b1a0a0a8c02d92a700ba07b42fd8459108a21a41b583691d5e4a2c74847c980c63c523e2c29903e10f66910886e86a32d2494f85d10b9e3afc75b8ec900a611948fe86f120d10c86963928d24de45fa111c93513b630d205dc6a10c9218a4763408d84461ad405d83d9008a088c2f381e3011a114405d83d922a23adc11187c5196a0d4475f85cb1cce09041398320811b088c05d83d9008a179c0f1822307b21f1465a82731c6e026c12083511d7e399c04685990d3a3b1c14f812f101a20dc77384a509951f1614380ce8c330e2c8d943d99b7a023405d8223213e32d473386ad1d7e084c084892e817702ec35a8222844b00c48638a4e817730d473382250c3232d408387c506a23afc11185e7017624c434e8dd91d8e18d41ec866d1d6e417c7af83571e7902ee083802d0446090413980bb1c6e1f2404d88050d3a24b23e2cc351cce186465a8223044a3c7475b83511d7e1a741ec8ec68177090413980bb013638da30cc225223a088a1a8c6ad0445089661a8e671b7a08441128cb5020e24ba112cc350446033c120822508a236f473386ad1d7e2504527422584461ab481c8ebe84470d441118cb51d8a089435d8ebf0b8e1f146de804522a23adc24489390f96114452a8a01108209544478e3714d238142fa86188f97023c02f89328f8b02341a882250d763afc1118cb51d8a099c3e28451243e119c5008eb68f8b166435d8ebf171e2e4c3548ec70f8a08240498e0502ea05bc0318f4f04022c849cc918b1a991f162f985c723964c023d7c4891d6e11ae2328f1c844b08941118cb5186a00b41a88ec508d6341407c88d91272122475b8f0d0ffe090413583570686433c71b8d5b1d221f2408787ae88d7089461a83510d523b1c2358ebf137a083c702828314d20b2c03481fb1d5e38dc1bb82b506760ed44e947bb8482078a235c6bb06a108961118cb506a23b141128351044632d47628451130e210c75b435188d630d47338223196a3b143dd829522a23adc06183508f7711ac61a8223196a3b147338261011a166449889cf01fa122490f8d051d6e132c89b90fa88d7088c65a8ec51cce09840168107127224c4244892105223adc22884651d7e171c10b8e250f96381425f86bf1a0a01a416a87c08447088c76280cf04f636f42358f671e3d11ae067827b1b7a09b471b8241186a26e44aa87ef100a11ac6828f7f13f511ae067824104f636f44aa87f910e6174c880888d1d6d088e23580411cce3b140468599019e032c051828d0cf6088a235cec51cce30d423591351c6e244402580cb013e3414080834b053a201a235cc351d8a399c6de825b042225543fc88730fee1f1401880cf051a028c065804d08d63b1c3508ebf258e1eec9e18e050fd63412235cc3504b608444aa87f1102a1fe443987ef1e56174c92f846b1c0a34149718ebf258e45fa857c213053217342fa87bb1112222c79587f103e2000476e509f9b7a399c0208599215e47fc84f50af8b3209dc84fce3712761ab475f85cd0426427c228846722fe3adc44587f1216d427e14f86ad1d7e084c265934d094a3adc7739249216d416601985cb2786436c8bf49418b9a08444a050399b7a173461a8e67042200c434e8ec7043e3adc963917f1112222c4478f2b0fe21f140e893c3048232646828bf924be38127b3c041171e2e4c35d8ebf041238148b5909900c605d4047922d08c23cd61c085209e3f01049058e37049e174c31586bb1d7e3c7c22884671d6e1aa40e88ec70ff221cc8bf4f1f8d763afc020920b1c6e1aa476385f310be023c68280631e9a381233dc041171e2e4c9208e370cf63afc1068e0500c621868b5808f08c211bc9aa467b8c5611c478a84cb10be018c35084a51a0a3814763834b272e4b7a111c599019b399c02092411c6e244433d845108e2033475f8d05013a040c111467b8082490471b8e671d8a132c25288611a0a19ec1a58ebf0d7e202434486910f6e2c8481c467ba3823c54350827100c63b1c995867a9e2b01048db40cd9d8a3afc2e38e670096027c06682711c6e18ac7768e050fd61afa776c2990bea187443992dc88d70404235488d8d761aa475f8ec708a645fa111d14f1d8e3bb417e88171026223440282230b42168c30e4eed853a0a6485d8d048f9700b486787cb2785261e61a802d08a236f413389871cce041c10889550fee1f443e280bb000a01fa4c3cdbd04ce11442328ebf1e5a1aa48aa8ec6864338dc04d869d1d8e17cc09783211011030e228921f0ba2295413080c31082271407e8899013634144c38e36940329544208899253e27ee3548ec692831fe44398940938b00e498c842c930f11c45358ebf253e3b1a4a0d17f12771a7476340c3807209842448a551e2a030a421cdbd186a00e42448a5504ce438c4218f2d040e1f4c70290cf1e06341249bcdbd0bb200e40e8924703aa081475f8e05233e0ddc38d8fcc925b04bc76343519d8a17447338261007202342cc84cb10c2341407e8f530fa61ef41a88ec70d421a243488ebf16423bb2430c0452781206e3508ec687b3085c08391571c6e18d401684530b9645fc712888b111e38143f887c5248e4abc6de8d0504e6) (ReplayFast.packedGroup 6 0x12ee302872322150ff66f7829f053a340a0cbce2f053e3aea061c30d137a030c1fe81971bce448472f8b6116c607c20cbc3fd00c61414186804101862d845b1873901460724045808f0a7612ec0bf802902a63d3c59082d305a2065a282c84107fb030c60780c30e7236544de82071bce085472f87cb16c618142d792e3032f33bc0cb8e5a8187030c1fe8241061a45bc39c441f84b63ae21fec0c30e7226f440f883b0fd608443e58b370c0a16bc12092371cd233740cbc1a5032d06f63218984818726f418680c3037a0ff420f842d861a120c24d84311b6e36e466e8db30fa617442168b48886308147008dff19ca1f4c2cf842d8f7a040c40c82fe883f1f2435f43fd837a208418680c3018e1ce4051805f10be12ec0bf87c1215603ba0dec05d061a030c4de8739103e20ec971814f17c233740808934829f4b8c3098483037a08446178c3115d62f0431485d30c920aac3e58893112e22643de849b185220d44388f13103230ac3b98431083e00fc33e867905fe10b406c80d701ba17dc29287b907fa053c28240c38186210639c830d0146436241ec06300822182061c9bd018636e41088c30907720ec5f082171b6920ee10982111859030e02e883b061a1afc8b3883d1b6e2f846d98cdd0c52174408082ab05fe205443a80c30c8d20f602e830d0d7e26f440f8739014608443e58c290ee620f40654197832e26d241ec605001a46cc0ff88c513e520ee4de881f0e720c3405182d301da4c8c03481ff02c216cc11f84011dc5207e9c28211040a2fd2403c2a522f11fde3f8881502060bf23f5cbe104b630ba3e9c2a5055633923e8d1670f9230ac0e887f1102a3d2461487cb85a2470a361c98115d917ee2e9915912a9173e0cb894889a7134c8af80ed030a3d0a2cfc5d3169110f6228843c88e7114c82c40ed85a603b2186cb7906190e960e48ef516ed0da692f82a51e4906fe0df8d788447409c48241bf9bce096c6ff40c38e8e1c6c6dd408d82023cc202ec05d0d520232060c2c70c6e0da2046c08d0d6a0172046cec700ba02342418ec50c52030412080c3037e38dc0e08255049e32d46de923b241a479c8df8ebf1d923c342e285f304463ada0dfc2411d8a18a424183a52382479c8df8a691e1a3afc2e285eb1c0a3adc2f98ec9037e088e20f915d0686088c6ad43a59d8a36f41338ef91969030e06082411d8e3b14314805d011a120c61a83a5018638dc0e08255196a012c91d8ebf0b8e17cc7868eb7258e00cc846920d03be3b241a186c31d21030e61a8ec500ba02342418a691c0a030c75f85c7041e3c3419043a59d8a03046de8267196a174c763808d0906030c75f8f2d09360c8661a83211d6d03067638ec500ba023424180c31d7e4a7c4498897100a3c4c1d280c1186a11cc702859f1c6e3dfc51f8d05013632d413d91ac8b3f4e4c13585eb0bda3b2475b8f3f22ba356a239c045171e2e4c53480631c6e3dfc68293990596483c04784599622056429d8f4e81830e94763808d09064a7c44c87d1112e3c4c4498f2b00ba2e3c5c9928d1d6e0304702820f110a45ec14b932b05723414249849704d63abc1d6823681830174046848314d23c3471b827b196a026c01680c0874b3b1c0468483253e22643e888970fe6224c4028f2b00ba36f45278c35074a38dc7bf8d0508e632d422c8e0504124b6a239c0371eb9116616583d780be43c425d885e874b0234241929f112e1fcc6de8a4f186a22643e888931e5601741d28e0504124c048bd8cb51a0a09b48d643a59b7a293c61a805d011a120c1608f8916220da465a8037249e030404c8d0506ee4c0c964436984da426a111ce911e7e1b0c41d41f188e611c478a80930e2a4c52061c6bb00b902ee444888b1e5620f40f880010859017611180bb00ba179c02287bb00ba24ec02e80bb0bce088c022808d093e32d424c8eb70072399c24180c31c6e09cc0f140c38136207c06040bb80ba023424f8baf196a126475b80390446399c24189370fee1f441eb405d9d8a02ec75f85c71cce0174111808d090602fc65a82610186116476383a51c0a08342fa83691c6e29ac1858d04874b018c8dc838b07491166762808d0446017405d80bf196a030c73382611d7e120c94f87bd10320dac702820d054a0bea1b5c04523e5030e1118e6701862a0205fcec51d7e1afc05f836a874f17ac5bf436b8b8e399c241836b1c0a08342fa83691c6e09c4513436b808a2e3c5c980632372023c045815908c211bc79a40bf848245bc48840bb8d423b1c7628e67017632d4111805d23820904022808d090611c49e08d05013203f405f87d30f7a4ecc5a485cf1d9102ee350805d0446470413882411d8a3b1c71b8223011a120c238849b10be3adc68285d11efe3bf405d43698c560a6485292dc83db1144047405d9d8a399c6de825b011a120c02e8cb5052a00dc1b48e0503da3afc109924722b61fdc314862b0fa23b1c71b80c1012e42721b4c0371cce096c2e98223011a120c10283a70fde1fdc3fc88050fa21ef4861836883db088c2388dbd006e399c12d85d3011a120c0318605233e07fc14b837d06ee3abc74881ed259207543f787f70ff220143e887bd1f060da67a98b4921a638da0f6c171224901767628e671b7a096c2e98223011a120c24d8eb7007e017475f8213074e1fe43de88730b3e))) (q (q (ReplayFast.packedGroup 6 0x217c25f92d68c8f463c683933c85730ae415a8ddc8c2318a432388a90ba636d225cc4b9123e132a223cfcb0c22111c446c44b099520fe91c8b770f191fa66dc82bb19b9168e63a82671af111ae65882bb1899080e14987e881eb03d47008ddd056e339207ac0f511ea0ac468140f59c660aec67540bd9b66093c71640979af2093c6ee4039812e02f42bf87690e621cbc39a8765111a00e426485a30982131c07a83a71e3a3974101804b2555080e7308c9111b2122479d846a81eb397c39c830d1b2a2dec29782db1dbe0a5c8988de719de39746078453107d025e05e888d1cc200e42d18e5f0992131c04b868f20b6080c78e80f5276639746488c0f0912114c4fa446b93ee275c49c80df19dd080e343868f1cbe1ce41868b7b2252028c91a90a1019641b400680411cba080c607889108a626fa04bc0bd0b4613040bf84c70992223472f8e61007201744778f1d1cba11ac14b868b0d0a025c64888d909120b6c6f78938812f39842e38dbb0096033c89a80cb0482386404b919b101a294c3de8e650e8e3ba2235c88d017a168c26484c700ba00e426088ef1e3a397429a8e5f1cc203d464888d9091218dc4fa869708a611ac80240f59e3a397429a8e610b8e012c89a80cb1c32005c04f8cef2262295460781ff08a603d46f348ef9cc2397c2e38739061a365429780cf2262379c5f88241181e17d402c89c3138226fc4e489c725523b9c3a281a28bff14b425a45a38d4200e205ec05d1b7600e405e868b0d221a3c342817f1d1a218205ec88d1cc236ec01c85a30d021a34343817f1d1a17fc477892b1922236405e85ed00a61ffc83292ab16f902f64468e5f00721a343808e611cba27144e984c519de02f46078045012614f49c5492b80ba29fc732874713e123be44685a3007217fc72f8b7b24f246546f39121137917fe01c86811b761a340bf8625212617fc477892b11b123be343868d02fe18943408a7f16b23d5a2ffcdbb0d0e1a340bf86251f921c043408739061a028c38d89428b472234730803900ba23bc43087650dd617fc72f85a3137a2e4491791fd0ffe389464880451cba3be467745a38bfe397c3b286e90e861ce45bd8b890a8e182c3448de72242168a2ffc7650dd617fc5c48b909df3303c05ec09901f202f24e2c0390d1a05fc38086870d0222347308e5f0b8e36ec89389d308a229744ed8cef1f76446402980990482397424489c49dcf44849a74ee3840e303a748d2e7192139a6087800a8b47398439c830d1b2a44a490485d3048239740e887f90f7a21cc32385a30d42397c30e8451099538965028a6b1bce083c6074def81f633ba5c8cb910ec9223644687651b761b9c01c86e116fe2d22011c02326ce032a6ddc1c503921ce267cc6eb23f92e4639c90f326c12e260e486371d192df61a18f1896f71ce431b927296bb122463a4b59868649aa495c92b0475223601c805d16b2131c5a486910d161a140bf89bd16ba1a8426489f1111a236416a82db139e24d2446ca7f226222325aec739061a0b5405190d9103d2d66430868f169327544de82f512692c7658e8205041a36d258ecd79042637f21d3c1c5074d258693a82f71455257e4b189610f2a257a4edd2ab14b924ae346817f038a189427786871f921c6c4ed926b003e08bc1a192cc925314e452a80531639249e49589290f2a249a58ec539258a011452a4aeb906a10a472b4a81959a2b443ca8ace94ff07147dd922e94ab4aac8024a539f7643ca528c271225128068d18b7a93f73fec0d3491da65225da303c6070d2d246648e891893b71a340bf86870d023f844a184ee93a703cc8248f3a939f274c07e89ce93a732b41068c74939f33fc1068ce493733c4c7ad4991932233ac14c8ce493230a745ac498797820a74601497d99ba33e41968cd28cfb0ecc36783228a5f18dc305852e88d74ecc60740c3808a2ba201ec359121d00e602e80c3038a1afc2f086230072131c25e817f12f900e602e80c30cfa398473186290d7e11ac72e85e10e36488401e8e651a7a32443a38038825b1d941ac8984807b459c72e85e1244234f401e85d100963d5c95583431cca04b472749858ffe16143b28769245e414a33ec67d0186071402e86bf098e12f42f0817f0c4625f6978905d10c125060258053094524ee3928705071d019e07780671e7119f633e86be881b103490349378a12142c308909081db029c076467d818619f4499d2b9126311c4496c38d012520d685c8aba8c8b2b1c5648795158902164f489e713d602144f64039891200e426d86448cfb189c06185e100ba19f478e871b0e4648843b284f3125a25cc4988b1d106a24cc105894e9267380c6fd84db1a4924b678e871b0eca24b2498cc2b0bee25f241ac71b0e4613cc4b9883509760e2c45a492d82162ec46178c2b0bee12245634921976230bc2448c2a918b23145d880fd178123661488b5d104123160808107189922660838c308cfb1afc33e84712261223e04780930a7a4c52446c88d0bee085c75e488d8bee1d1c10b8eb890e30e2425d486193de27c43ca89f2908b085c1058dfc80cf019c077412d89b61d1c096484388a64112420c84114a201dc3ca8a529083263c3ca8990906b2e245be84db16351f4e40292da8cfb030c02580cb013e141449a45f7985e1d1c619459f94fe29f2282c10b270d) (ReplayFast.packedGroup 6 0xabe67c8764855b07840ef85ab216106f629885391e3503d62a8905280cb03d4156806504d60c1c16182c5058e44ec6a6406587c60ab40de86a90d7613140328fd4837b0ab415780f500361aa435d870d037a353477790631faa18e41c69123047d0ab615780f5003621841b3826b1042247418380b305860b1c6588ca90ee60ab21b3c2af10c227dc00d891d06ce1aec262870d012605c4224436790c2191405a8c750d762952157c0f50eca0abc1358c68855f0f8c3b280f503921aa45cd801b01ea19fc157830508d61aec3868d4d06420d9c98184499aaa112469282091a2511ae50683050cfe1d944ea86bb0e1a1c4438e8d4d126a27bc0dd8989071605bc7c089e11fe610540f5805f0d2a2d0c2df44499a3a062c1048c7486cf1c34235867d033e062c8b580431a490abe410830705860b1c1b38f610ee60abc4f941a782aa069a157c979055b06e456d40f587c6006c10180f5055a011402f808f13b603d400d8203055a0114907805f011e128c157830507162474430801b098a19140dc80b50a350ab635488b701ea0abc00d820311fe0ab46a6819d0d7611242cd93b091ff0c140e288ff261e112245bc4a3055e0c1400d8861123a1aa42cf878500ea3a241c581050372146e2fe8c748947006c101876527661aa4251450983162f3a251c01b04061d9499985eb055e0c1421180f50f0a128c37589850ffe0794006800f01e21aec28484bf21b9128e35d8d55041e31d40c58d2488eb165402289db111d11260e28fd5068607641ac8937201103d6157830508461aa407a442393aa0c8653d81b912b90abe00d8203060e353415783210d1e3f3c2088a94864303044fb42af860e006c10181c51a9a108c7868297116e0abc16780eb0642011487280e68643080c0e288211a9a108c7868297116e26b4190892d198611247b985510abe142c28d85e1094611d4265492d90c224740598caf17624d4403c8a7f0c4e20d2190c0c104050abe10182af237e479c2f585d8855f0c1c4108d4d1f160a5c1018f0d135a0304430891d016632bc5d893510d7629fa060cc690ec9006e00d82af1c0a03047638ec5014609b40678f090192120c6de804d0082174c61a820706420252157c01b014609b406080cf1e12032402082af0d761c3418382c3152924165168a2f0f2a28c2157cfa91f562dda00dc01b04f6012c83c89051c0a38dc68282af04f63c3475b923b1d7e033c7848483115a30d42628d46920b006c13d863d8096483483c81df0bb31d9418382b9088f3e2c6a642b990c20e3404bce89036a247200dc6a9012e006c9958e051b7a28ac052c209012b1aec75f401b812e0c1c35d801b1faa474c380932125ca4da42b180a5098a12fc29c8a5d07121bc4209838d241202548788a570a3a067a052cfd500ca0e3415c4065925a1c3200dc01b0b3e270c4fb401b84821d0c50687650dd2006c26292090bb2010447780cb088e0294399863c80371d9437386e90e8641ac2ec80411a8e023c0498023120a006c03080650a7a156c3998fe487c726f452481b9129d025e182829710421aec06784c5093602f404b804107c52fc6305911b03fe2e4600b8f8f1dd52df66018c2f04aa2ec25bdc38123f52d7602091f296b301a43e04a95a5ca27da3c2cc030f0a30c2529cdb9049e38ca4e3cf17253d250e4208ebb19fe0af4754492b9126225c40287f3115224ac6c38e2f042a0742495c92b149e36e47bf8cdc92573aec7bf8cfe915324ac618484380d243c22ecc70d108617647598eb5274230aa2ecc70d03a217643fc87bd1152271c75c84531285271e3088ee91c65025e5298097138e250c2298c2e938f4d444e38be0817b02f47594a7f9d7238bc12a8cac94ab318c1048cac94a725ec75c49f79c7a292a4fac5f51271275e5f08c2f138f093c60149c5857a0acc71948fd9c5e0ad475448a9985e30c44548c2c908736dc6dc8db517c2210c6d944478eca1b9c21280f511fa111a4e1c70d11de03d24e0ce2b1b62093c7554447888e3a324dfc0fb020a2f02235c46b18e922fe0228b2100c6458452a45098a1222fc5ae8dfe935b3acc65582551c5922fe2848921041e3ae42448cac916f37746ff8c75116e37ea450c53d071d2106420821518622f0415e8c28908336e466e82bd1b6120fe49389531082292a3f4c8b103f607f411892930b52447a3e7c5f50b9a186c87591528e1b1c343e7467d8fd2082475d82bb19fd168e99088bf20c50d9e6d88eab03eb099c65441bd84060a5c16282c305820c14410874f0b4617d44d682091b6e36e466e8c631b6218a402d87730cf222843db81f506ca0d9c6d2867d0c8a02dc0de467d907e1e3400f867c935b4b943228953149602dc97c45a38b4637fa4c7c40d05922a541004097812e37fa4bdcdb5049e38ba386c70d0412083c5f049439d823ae46db8e31185e37fc2e690d49273173410a91cb149d24ae6018f7f1781249e495892700f642e44bd492b80f201d485c89ac920f300c61882b717811e161588bf485731e144a882b9131d1e164c681bb129d1c366da8c2d040e37f2385c4d1120d14267588c2b041e37ea15cc1bb14910ab628482b91c020ab471945099c563ab41588df882bb23d40e393690b2a1c2c919870d02ba1e1428491fa8e173d440fe870b1ab123d69b48595240e1e3c285921891df)) (q (ReplayFast.packedGroup 6 0x2c840ff8bb117c22bbc6188aed185a003400b806f00da4a5c0eb87f90f7a184494f85f7090624842f48f370e0a1c2a066c15d015e06f400d82c10b6607e415e8423001e033411f44238716022a15ec15d015e09b435d81bd0482006c53482c117622f845778c3115da30b434a81d70ff21ef430887430b3e27dc1be884083af02bc00d8a6905824c041be8f71108219f20dec01b015e0b048c78b1103f61fa45778c3115da2f0403692190cfa0af47f98c2882bb006c05782c1060d03367a089ba817b011403180c30e1e023a057c6a902ba0c14066801b017a080c35d8b85170e3b040de8c2f015e38c400d8423056a0a0c75541bd80c6030c0228459011d05763548307019a38c4760862d1042006c05e82030d763ae4657809b052e0b241658d4d0c7a32146808193185e22f402b80f9239e2292066c6a9019904b68b0938a819b191c06686bb003602f41018305015e3ccc8c7812d12520e2c41f86a71a9904b600d80cd060a02f410186bb0c8e02bc8c7867f055e38ec0b08283034102be101801b084a04b42ac90630e023f542af856303ae02bc0ae938b13b606f407a84ca8ab301c41b3891c825b01c400d8765141a4aac096800d00a607fc307871d097215647b84647819a006c05e8203060a22fc066830504821aec00d80bd040630b45d886471e66463c2d4864f24422f3c0c58d4d1a0e2182327c01b019a0c1405e820304821aec6168bb10c8e3ccc8c78c0301362bb46188aef0eca4ccc5e78d4d006a062c0b089c71e9e06f44904647986222a4483880d12ba1ef44ea80b5253d033635d8821017a006c1018f0d135a29fc31e80cd08a60c1c6a682c90596165c7c586470b5e0692323c5a903c20d643b28929106918f6061838d23cd1766851902722963a3205ec5d9017a1aa4182827b1b6e09045c28b8700363b0435d8eb90be624e4617909916ba116622c8b20817b192c00d93570bb21aec00d863d1d72033c24188211d824d6c26280bd060e38c4316829705922d744e0864f185d176635486bb003617641658069013e23bc8c7921b0c8e3c2c0b086c300ea0f8c3ef8ebb042a36e23efc37d11fa08546c382b51b611b0e00d82cb1086164c8c78f33038e1b0c6018c311e9e19f415a837d185119f62cf871d0ec9176635d801b0bb209ec182867d0fea426233ec67d00351a5600d81fb1a0e353233ec2410cfa1a548338483093613143ef87eb1d7638cc75a85c70c5624ac32447eb8c52206415b8cff0fd6337240ccd871c5e1fae10a85fa8fbf2574515807914e51a56120867d03f607fc2f880750d2a3aec49c8db88d2b090434a8cff1272337234ac9c5056e0df4715407592ba28ac03a838b132919f66018c2d115230c4483862b101a17cc3de88370c2219e43a1876f0b3d176635d801b1042033c9ad83070906131414b82c916ba17644bd8a53017a27044eb86290c9f4a3444f88bc8bb348342ec91148c9700348e44639856a167a2ead2f11239168632585a10c9d146e4628e9086030a94180925e8a13028c1388f088a0b4d9c82e430386064e221b4c789250e3f82181c50501fe33ba0f9c7eb181d04a639790e0819b2ec412a8c0281233dec9ca4039806246f44aa401b803600e47028e671d8a024475f86bf0bea171c10687b10c36341444488731e56201440c81f3025229ac0668e37218632d20f9ce67041a17d461a851b03e622141b282970cce38dc528914d196a090408383028123399c762862701220da461a86a10a110da6313809109460da440d409197262e3c102820b161a36f461a838d008a1c8c38a80910b37018479340cd817e0332094ce67041a3b146de825b144e0a345358d0505463c94094451b986a3b142e38e671b7a096c0188a4f144e3cc43fc8295020221cc682861d21ee4b1a284cec51cce128c5138ec708e2175468293c110be011414a44a38482098412d8cb5238e36f2235c99126e110c602291fc807300e41f141bf8216253a064c241019102563ef820d041630b201cc01b007202540df8dff08622fd49d9876508d6380a218c01b037e379c6ff88450c4e1c6c3b284311c0506fe04a801b037e011415784a311b2142410689330d7e3ae453593b3139e3af43a389768a1323640df8045055e398464889331cbe1afc7128cef276639943a380fb12ed128e04a801b037e01141578039094608342848eb9276611ac75e450992623d5a251ce6127663994235c74708932b64216c1b912ed06fe01c842d037e3984607820f1cbe189c38d8e650eca10c63a3897700f22af2216c04b055e10b4106820b185a3d5c1c692ab0bee260c4d3442d981e083c72f8f570c4e0e3436d899d00f222d20dfc20d04162ec461685e12442142204ac01b061a1ce405180951bce06fc6bc881f163a01040658483098a4f043508430812b006c5a2830d224201940208095040a2d8472f80a58e2a189c4474095861a1ce405180650082032412080cb224236546da84c527821a842164065903e3b8c6ca401b814a019400d8cb51c0a3b1404a84491b79025613387cf0129112665a805d129e02cc513830504d61aa49958a2a814b006c0328cb51c0a02942248c35014a01148b5804500ba062c6a68d5b26060d5c0b8929d033d112602e8cb5041e3afc2f092210891029670280a51b7911260c58d5a86cf26fc62680ff1761) (q (ReplayFast.packedGroup 6 0x16cc33643fd87160fc2157c2af17610fc6031853d262508ee31a82730bce08ea1b5cc0304862f8204acdb3012a39721b4c58f15150d4634e801a869738b469784db1c690cee29c92c481230cec04842ff98ea32b45d888ad1955078e02281e4803b006c34e801c817f14c43718724812b090c716403d8b460b5c972401d803a0b3405f803d003609cc2f381e3008a02541f1425980220c6a05fc2cd003a02fc1f1412da6fa3532095cb2b16c20964581408d808a04b201ec08d007a04ac380936908e904ae046803d0256007400d82ff00be246402291b706090cee0dd9394860b01142f381c503c64584929938a807b04ac00e808d00360b3404a803c85ff11ac174859e812f025c430403d8bce07144fb90630aa21cdc47c90df126e00f4802412b80360234095804505150a9e022911d25760e34907428b8bce19840f14095812a0a9c6f3412b803a0234166801b223a1984410828b0cbe07146ba905f0e86179c0f19109009e0c9437589bd0686121c09542fb82aa3532166c6ad003504ae5d88cab18aa32cc64f816902550af681389aa854f025415342b3913232c2157c24718050a9e4228bf48527315465584db19650a2e04a89931bba091c6f3408d803a02341498fa3145611ac14588ef037e1e12149c01d00361ab405f428b9bce38641588e62811b007404682e7051627dc2089176851700740468fa30036053e32f8661019d02fe58e8de72242397a046c01d011a0a2c03282e90036198c87f406580ca207c6f3408d803a0ba441090c1235a01945db8d7880bb03ac6a6401d8d6a006e00d80bf00ba00745348e67011a182c50282d5029e446c59081ff1a0a2944462801712ba3bac1538f4122fa3aba046cec514d2399c76386bf25c6128c6828821055609c465a80fd05fe205443a835109061eba02ec01d00ba02fc00d8dbd1d8a174c733825b011a20841498294811b182c50282d51a0a2c8461a821100620232149cec51cce096c2e982930d7e4b8c8b387c91a0a3adc61a810108390a4e7338211042630d43e48ebe80bb1aa402e41f384ce32d202ec01d003602fc6de81f31d8a3b1c31482c100ba093c410826d196a253c05a915a849f090418341f3803a006c05f82c117262e3c0f98f2d16422c44306837f23f605d4237809283e70b045c98b8f0c0a2c142d7872316f50306001812e817f007471b8ec5003607cc0608e6712222084148824f140a341414e834b100a204c17d82ff020230d435080bf0cf5093e00e801b018224444108b93171e1afc43891108183007471b801b0182182c1668a0503fa341416f83771d5e0cec1da82b314e1030600e8e3700363b1c060824f1a0a007476382b706420172127ce37231e0a0c1bb8eaf06760ed415a8a70818307cc00e801b059610941648e371d8a2e4c5c781c7060a20840608255196a012c8e28f090c96033c0ef85a90b5616b40508201131e12748238fb90e8107ce00e8ec51c6e18ac00d8dbd049e2084149828d057a007471b8ec51b7a093c410828d0526174c315801b06d207cc3248483055d0da600e8ec5049e088a15ecdbd0c16458c16681ff186a0af43518f2c857b17ec2419066855f38dc7628dbd049e20841498b93171e419c58781fb06fa0ddc41e833b076a3cb451e4223860a20820f9cec71d8a093c4498897100a1fcc7bf8d051e063afc4778a4f1869075e1c581fa829f0b545f840af8b6616ec86f407587fa3f12011c83b1b2a303c10a8e5e803b006c011860b140a007434781fd1062353200ec01b0046281403a860b015e236416a8b2103fe146c00e8b89123902be00d80230c1602bc16a852f03fe12f483340cd9cba114c72f40af80ea1ce4025801b0046281430581c7015e2c840ff8017003a419c25e86970b56088c066859f130e303a057c01b0046281430580af0bd6053c0dec06301860e2c100414f8eca01d4181891c815f008c025801b140a01d40e381e516fe46bc26a814f107a0c0a011c07500361afc01188d9061a178497181bd084a006c03a88d9061a4b8c30281c703ae146c48e80af055e003458741d788e20daa057c91d018208b47464023815e008c00d80750d7e071c9718425261106f697184250c0a071c7e484ef24660b44582415d87e22b6a057c0750d7e1894011801b0c0a071c05780cd02ba419c587415d8046006c03a86bf015e4b8c21287c90c0a071c06680cf045a170c181814f923a1b843b240cd8a0a13144fb80cd123902be28480a30f92303c0f98be118621f440a79067019646cc02487cb06ee2f3c6148c1f065a1dcc1c48a90804701d435f801b0e72012c2f080af004618140e38fc906d248cc83391b2815f01d435f801b0e72012c95b80af01db0e246ce40af80ea1afc00d87390bc21f2430281c7084a0c0c05740cd80f220d2057c5d9123901d635480751d82006c0578a691b6e0b0418382410d763ae42f98939185e06f40318f891a9a108c00782bc80eb1aa40ae80af00360b04066807103ae03b403a42bd9f3e08fa03ac07103ae02bc35d801b14d20b0403a83e306fa250a0ebc0af0d76006c53482c11162463c0fd81fd0fd2003403681d70b3e27dc7f9894283af006c2d48f5125da3eac2a7913309710336057815d00360b040de80cd01db03b479985b31f3e4af2066c15d015e09b435d81bd0482006c53482c1019a) (ReplayFast.packedGroup 6 0x15bc16642b38f5a0254159870124ba15443508788811b10a429280b5011a4cdc07f836da30621321a9c72b02fa21aa16ecbbb177102567cd8095054e1eb416e8ac906a60db48d38a2486db2a4400e897f202203542bd8ad7024e132455f8f5910ba215481d836b89822b4216ec36b012a0d4c15387ad03ee0b741aad10306a90b76264876b099a0db439483f1129225944b6817b024e3d6442e84c105b90fc626080b509b20e6436e81ab143a286436b8e38873306ac509436d93ca288a1b5c35307c21eb41b5897f2022150c26484c10af648aa1b5c35306da0e3a1b2c1b513390d4e1c6835283ef07dc4b7435387120a9c04a876b06a613241b28925133e02d44ce899f124a268c2928429131a01e442384c113410d961a99363054e1b6c09081b512de25b43f1896686ab25cc1a8c1ab143d0d0623c844310d22134245433b9432317c50f40959f360252176c525011902564f98935012a0bb44f8898909821ca419d87ad13d60e344ef84c913ce421442b8621220613ec4f6433b936a1324260838b071a279c4f589e107c2068c2a189d4861f3f4c5de409585da24d43d69103099213044f689e713d6149c03b8094860b08245ff42ed854e27a216ed07512e10b362218efe857b06d44f442b386aa416a153c57d17d50a2e0da896c84e70e3408f41f78356286a0e9c1ab129d06be0d79317177d06be085810302122ea20b5c07b02d5065e5b593bd160d053e0a7810902162eca0a7cc93020a304204bc097234a2a8a03ac07512f104ae0d789a680eb01d44a44097a342025a00ec01d12f103368a690e6812f463450a4095811a03ec254408d8ade4db203ac3f312d501763dc86730da900f64f881ab144500760da89a88037269c0da89f0802b06ac505400980361ad400e8075002a006c004805d231e00f41c593270eee3bea02ecf330c1a01a4587808c802b002400e807505a60054993803d9e0a0e2c78281c7130246141f840158036002400e807505a60a9a004c01d00ea281403481c700123ccc8c78b0f0b5216dc00a805d004627dc01e904b24364c9a02ec01d00ea2814004918f012e006c00e807504e600540348009161e463c7998a050b3e27dc494883505060e2460487ff032e033200ac01d00ea00240348b0f038e006c00a911d215a008c3308d751042110404a90f1097e290200ac01d00ea006c00a93270cc22fe200ac01d00ea00248c7801b071219848844009803a01d450281c700360b4c16e8009223a0054206805d152a24640118627106a04ac410836b00f21752095c01b00ea007416e8009223a0054502840d00ba2a5401186270e0a24640fb81c70cc647dc10f837707161c6c39181d31e1e1b4202ec01b029e002200ac01b0012447400e807505ba0b4c03481c705da46cc2d485b700461a4c4fb8d750cc21104410809506762902004c05d0712017400e8075140a1034169932703ee0054382891905ba2a541b28297038e006c88492130ffe090433191f7009e19143608377071604ac05f8e570516386472d8c911cc6397c7278e5d013618b41cc85f308560022145c2b31239074e49382a9185504ae313871b0e46249c2798aeb1855005600d812b002a0a2a095c01b0bce00740e3837707120af432b910880bb006c03a801d05a64c9c2f382dd052e281403481c705da46cc2db8693059a2a54494805d071a249c6078c310256074a02ec01b003a01d403491b305a64c9c17689292212198c02e84ca859b01d400e82d3264e0bb403491b300361984884865f071a24a40d880eb09950ace15981d3020e085c65641d3985a2ec46018c2901361dcc0e94197842e065a157c01100923eda154caeb0c8909ce1398bf882570abc607407580361ad403a409786fa23d203ac01d00ea025c590860d0c1e182c0318b0f16220b341c5808d0126295c8918539264e4a5c1be89f70b3e0aa40958164859b025c00d82cd0cc20c1a166c01d00ea018c04b801b16220e2c2518a5722464c9c3308fb080eb006c35a8074847716a420e407586a210941668097003a071c00d830525e208ec28d8459215a01d4515423b86a200740e384250036025c166830525e24c844ae8075047622c4011838b12450c16182851b215a1ab403a845912090c1621281c712a6257c03a863504762bcc01186050bb62c3c5828b41061e1c2400b806d23f608fc38c8318859b006c32f8661019e006c3308097060e006c04b801d0a360b3458781ff0c1611aa166c661001a005c1458fb1264d025e00d86b5012d05961bf8f3482570d045b04097859a007400d844700c611d421284b902560c144fb8165012e1416031838b0a7a08042d49005071a4a6c1f84097803a0b3422384b90256025a0b2cb8316c6084c596412b8036197c33080cf003600742238475084a19443308821038e19647e584a3264e04ac57d82d107fa198403180932246022c81485390a7e004429090e706fe059225cc47500c616549b4840d25ca1c04168808d264e0fc452b44a3818601141c6921288eb018c16a91b90716295c0619326888f0b3400d8447223a008c23a89f71f1645da23ac2cd06a20c0c235409586d644ac2298094888f0b341a8851b08d6111c28d891c88d7007400d865f0cc2253c01191091e1a0e243758f510e0e12e222cc51b223a008a1b5c36b181d108e0319160883b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0654683c515590f0e1e783c313c50aee15d8d73056e335a15dc2bb05623362353cb3d1746085457b46958172047a33ecbbd18de0854663467593aa27cc1fd89b48c9f09a473f45b796f23e14362456d8b024d4a28ac5ab047d0a5614a85148a4714cc3ff90f923fa4d4a276c3f706790c3e921830f0202041c6274383870608fa14ac4ed128a0fdc14a451592d2252c1fa896289fb14e433944f5878216da276c3f90529138660e8103178505ae0a5816a84b3096487744df89f63afa255c021002607140e484910196198c146448d8e963102221ce1b1cd60adc678442d86523962215c35709e910860fe8b05243216a4381929b0e490e1624c8fe8867f16b418f43178d9a0d12183c1fd03f616d4178c019063d0a564ac83fb128d0a4627d811e84372f941fb882920c107661e9811e836f2c449604191862e0e12098cdb1065a3a1a074c295052207647c340cf8032272a05cc1b90172033c10d900112f1033e0db8155026225ac7ec8190817304c4210842d017206e43c9896b11ba145205cc1b9036e04c44b58155232e06dc2168131084225ac0748973071a2594093838b067e14ec3c9815512ba02e436980cf097e25c2067c52308da217442a86772062479205cc95d12ce120c80290cb03fa2084067894f060e02e417884ec867f13144b740e9867e110c0db8131084210b44b5879302aa165c2b6853d071a2374470896d12e62594214812709be2174431886723ca3e7c8cb885510a61f9c06a903b12e203a4215882107b64cb433090cb0cb2153423f86e7167e3e5c81b8fcb24e110ae05c848d22090cfe81f896f085a10843c981b7026225ac39a90070da63eac1e0934110420e34221856d12ca049c4a784e1039e0cfa210c1b9084210ac21688f311ba297a210c1b90841129e12080ce88431dbc210442d8ede0642215c1b90435108633e842112e6259425f812712da405425e896e8843064410d867d036e4df44b8897312ba19dc210896f0ece12ac9bf8966884325c44ae867712e625940938735036e0e2c4b386fd07ee1dec46487a70db106469ce81910f2a10b20c8c1b9032206dc9be821b826225aa0c8c979036e06444bb895d0716259c37e83f71ff2233c43e913f097e25b20c8c13112d606dc2b68ffd1f3e0f9c4bb895d12e2259c394913d0dfa25bc25384c512d904c621581310b32086c1c8867d0c9e1bb40c84131836e06442cc821b0cea1e4c1c8838d0c9e19842c1815509fa1ba48a1838b0ec610842b18f810262067a0c8c1b90b32086c1c8867d0c9e1e4c0db81910abf14f45cd8701255a157c3924477a05e1d6480141918cfa05f40db856d0b1206441c5897312f225944b384cd0e5a407c41784c510da25bc25f847912e106462cc821b0cea0e4433e864f0cc205f40db856d0b12110c4b9897912ca25b4266872d078a049c1c58967203e20b44178fa10fca21b426f8f59032211dc213896f0162431233ac39107be49a427d453f8a7e3fc431e421b837206dc0aa8597043625cc34a838d0d81086e34a852311ba238435381b7071a259410d86750c7625da353c42b0cfa06dc0aa85970d4e1a540dc86c1872225944b383c5105625e43cd87a10dda1c044ae8425129e0f8452c46a78cfa1a5410d81b9088625944b689730cea049c4bb901524b625ba351cf012302069234ac38b036d086e2cc81b90eda086c4bc4693a1160a5233ec38d036d19ee2cb918f21924862339c70314c9196634486831d19195e1e784fa8c9f0f8427d8f470c930f4c323c3c5155d18f637e83f70ef918c64cd83cd134d184656a83cd1555183655283cd157917fe56383cd154d102654b83cd1541033620480cc8bf70f541e48aae8bef465458286be8bb713ec1ea8820819b2394066932e86a715e41a945d984121f3a121c243215d17562bd85fe8b7709044b045b789461d4a239c21708e516be2e3917e88ff1cfc23f45a785a62d622d1c2cb108502fe37f80be8b1f128c7dc45198a3216ba2bec4a30de912862518fdc86c7128c1b143e589460f921efc4a307bd0f8625183e0843f128410f4573812a1e7a2b0c1612409157e311912e8ab3025480644d789ae443229fc3f722591456479863081531454054452f97022d7a075c20d0f61039e075817f01cd08d639f82348013002473344fb8f26002225cc5530ac1128e1c6841c88eb2fec3a38bfc88d7350473784db1cf9116693688f0888f0fac4f144438a46464a215c1b911b91096268853123f5107604a83f3a72a06de0db92d1131106de0db81bb12690fc637883998a621c921aacad9144606cc4bb433b812a3532159c09503610a9e2c086f883ef06d44cb40958676025415987ad07e20fcc0fb83550732130409382a71faa19bc0d584c912e240bc4b642a7898228747ea866f205e169a0fbc2b307e20fcc19d82a703ed0fce04a87ad1ffe403c1f043f1867627741f98821012a0acc18e82a70f5a4cd41f883e087e70acc2b943998732259219dcf9b06750fc62bf86610ec6418c5cd86a90042004c0e281c901960a3a19dc9350f5a0a9c04a82b307c24cec260909501e627a419d89d9114e440c264853713da279c3809299085241f45a48cf286770254260817f05660f8484a87ad26760c7447389b7136614d4503906301be0e74337900921ae1b4c21b88570c42132419d42cd8852) (ReplayFast.packedGroup 6 0x27061bb8306937f1c747b849b78a7a05da4d9c31d1f1926b68f28d4c8a8b1be425189ad0a8926be6d18e85065e39624d6cb3b065e2e9a4d5c39d07c1269e9748d44932719841f04981812e3a624acc98106750bae4ac82ea9323010c0b8808a8e7b20b431188190da21cf41f0498386fa0e3a383c7071b5e260c752498f8a6214f409f4987812a26ea4c2d37d07e52606330809513020fca4c1c3391a9d26069be83e092f706b450e49698946025453181b092c7360468683311aed25865ea8bde92bf05541f9495986fa0ba241dce151b060cbc6fb46518ca220ea4a9c6350cd91be604a84a30df22a322b8c5711f250b367aa82cd10ae1d1c7f646f989461be44a980b913bd1be60c986f892ab11e481a863f08ed1be625186f892a7128c50946318c6226222fdd22102ed0f2e2fd83ca92a327bc55683cd15b1250e4a189f0929717447b143bb9bc60eec2009144928f1fac0cf444d889a2512360c0b90d820a424a2c81b0e15250e05c8ad88bb7218405c85db15b10f2e4f183cb13e10d5e1ab83431ef124de27d8b8e9267329c62d8331199d24c66a28e5906623a12120c24119051bd612086f4819b0904066430984820c22410c24122291506120854082ff05fc41045b7848216da497d0d1104112ae2558820907f20fc41046938d2620821c2c385104108ee120823a925b090482b45db8482176a495cfb5104124a6120900a855b090415648238482208a325c2410c95249e1208b6c92470904644492184824712094c1291041134e12084d2892b090424a49198482498a3bac2410ee90e9612083a488ff11fc41045598ab2208248bd0a1104120b64168820922342a4410490d84823ec2484d1111041241e8798820920b438441049018482387a47fc24116b523f6120890c91f3090459848f584823c220c4c241031123ce12091ac91e309045a848eb84822d4a473c24126f123961208f7691c709048ae48e1848245ba40cc81910410d76120835c918f090480e435f84820d7a462c24126c122fe12091be916f4d0441048b584823f42458c241223108de1208236915b09048ff48ab8482471a454d191104122965068820913f09048874899848241e2442c24123cd220e120910890eb090445547fb84821fea438c2411e1921ae1208ee490d3090477b4285850a2082143c28710410a06140882084f309e44104289851220821edc3db104109c6138882084f709ec410427f84fe208213bc2771041031e063882084df09bc410426b84d62082136c26d104108b61168820846308c4410422b84562082062c0c51041078612081e083bf09040ef46558caa2082331c663104119b6120866c81a30904068423d848208f2147c28f104119a633488208cbb197441041db83b620821f2c24107c90f7e12083de845308a4410422f845e20823c1cae5104119ae335882081d303a441041698082012461781691aad1de627d8e368a0334143c18cfa867b0cf4280877890cf4c3401442198432028c14648459bf230a47538ea926a23aaa420c841108a39d2420c24504be390a235c84108d6097412f8cbb1996136c62c446b88d609a48f4484584a63872421c951017224ba3e9cf2b0fa5210680b829304c2355c75984db1d851b5627d8ec482ff05fc36a40e982fe03a241fc17f25d519660bf8658907705fc81143a582fe0e92418c17f13f520be0bf90de8ab305fc2ac443782fe10da416c17f24a504ce0bf813282c705fc0b1482b82fe3a32414c17f167d207e0bf926a8ca705fc329481b82fe3f2a31dc17f0c75141e0bf850689df05fc277481982fe47da3fac17f20411fae0bf8ffa8fd305fc85547e782fe40b23f2c17f20111f8e0bf93088fbf05fc983411982fe04620c3c17f030d057e0bf815e8fa305fc81347cf82fe3eea3e4c17f1f2d1ee60bf88c68f6305fc7f047af82fe3bd22e1c17f0b8500a60bf802882d704840b5441f8f5e36d420f8e5e8f5f1ebc12b82651ce91ebe6e3825f1b351e7e1e889f08ec71d8c7cf91448f13178c83b4785937a02548b8477d8b4a245a3b1d0e5073a3de20f9c1f31b7a31bc1348dd283e71d8c0f98ec48ec709941318ccc8eb313a42c34753964a4ef457c473f812a3ef237dc7010e0a1052330c6611041116637d84590e7302e4475445988b21bea39bc5d91bed1c2685e88208df7245437d87a30e111cae57e88208e331ad410146fb9202245404a81c9039623ac37d88f10e121e4c34a83d3078a246c48481851bc51c2648091030e111bee4758901122a025401280130df628d45858f9b0f26076448d46fb922a1bec38c891511d624042bd86e91236220c0ec471991d606a4471470f8196080a384c095038a009400981cb02861bec6884707a12e444c68f46c5a5921c5c68844918392071424889ae851b0a3436288208df717042d88f9b0df51bfe578882089db1bf427646f98b324a4237ac73525411bb67118e83056a39b22a4c6ed22d105fe0bf854887bb0f7441046f384ca368a376cdd924f632720bfc4c102fd1b666c98da10662343a234c4691222388c1298e7e8bbb2aac5528429154d05162b5814488d32444122825f1c99117622e84690a41160e97785831ba6094c6c845838496099472644358b061bcc2ee84350bdd074e0e98a0a8daf01bc0b246d58392429a366cf0710711b0e61f82071c1d)) (q (ReplayFast.packedGroup 6 0xe2c04a87771325010e25183730c2601b44c7804280db128c140828506e601bc38e806c80df22440b8838e80db18bc1b9865d0cc619844ac84a308b2025438b806d0b2a13bc3ab841307460e8496c8759086e15945a7863280db0dcc38b862f0cc6198404a87590cc20f842518459105a00041b98285012a0e3c4fb878502da3ff459e837e8087128c22c882d0c262da2000c37312b20a1414482810946116403686130182010c0378891028200041c786d902e6253c3f2841b06de053a000c095071600040b081b080030dcc142806d0c260a04021806f1122173432e866304ea0a240c785f11272186c44580010fe247d44e684e522a6134456f8672831f0a1403686130502010c03780950182198414484a308b21be440c8f1909fa1ac441d85d923d901be4ac818f03ae0dcc0c7817302da010c060806d05120a04251845900d201bc0d781b7070207e480d86d1103106de4ac8281094611640fe91950cf61f9c2f8841b052a253c49c82131821063e1b984a3076e128c4c18043018201b44ac827505021be48c481ff0be224e4604818f18360cbc606418f812a2564109933080870dcc021817115d20dcc0b8804300da09d414486f90282084c0c7832f0d3a06dc2fa85d9194a320431682431e9a11448278c4a836f37d46ed81b718e5063e036814106e6030432e866304ea0a2434e818f1bc231ec70981b78136139c923418f842617340c781d122a632fc64589cd08a2090a0c7c5f523950506060806d0b9a09d414482810df205040db832f1c42326c740818f1bd906de2e68de51caa323c70b818f84121f4c3f7915282830304036861306e619743318661050a0a0425184590df2025434d881f135e191441683990e4a47d429c8aeb0e79030638b82b3031e0dcc3318ef100da17341448281018206dc3fc88730caa2564140861b0be217cc0a0831916de164c34b40c18566063c1b986631de201b42e6827505120aa430785f10c16186c444888b100a1fc48a98edd190e030465e460f8566128c1b9895908b2206437181ff03fa0e2c5304141894618bc4ac85950281139e7b6812e8553063c03685cd03a21fe44398f45031e07443fc887305660dcc03685cd0946116430d85f11032187c22886630caa19844ac80950dc60c642ca85930d2e0aa45d24319894618bc4ac814183fe07f40a086d680031734444888b1e561fc40e891531dba06dc63b8c87000217d43e242b3831e01b43308289012a1c5c159859513ee2d2c2ec8b088567063c18c82b31325108e70385d919710ace33083730946139c38b871d0c5e1974331895904ea116404a875914560acc815816d06fe0a6c4e289f686ff14844ac83a10746025405489ac856728ac04a838b24f227dc15983a305350c660c783730cc63bc403685cd05120a040db87f910e6186c2f985f50d3a37aa0dbc1d122a632520c7c4a309ce0dcc317806d0c26256413a82850502063c4488a3b0e3a05c41c78f291321063e109871d1ee206dc2aa855706fa0efc8a48b6480db0dcc4ac82750502063c18c806d084618bc1bf89be88471be4307832f16ea2dcc7298f710422108c611460f973a39e45cf82111ee230f4211c043084501b60c7831912b209d414086f900da183c1978e471cf21a74768829f1455183e036818f063209d414482811d3a328c7298e270bae00dc04d8edd0fde2014097869d1d35139e22c882c8283006400684e70a7a0502036c18f063201b41b9437f8b2e16542aa855722fa0efc8a48b9480db18bc32e866112b2128c22c80950a1601b40ff81fb0b6a183c1be837f24fa1c5c38589c51019142e28585171ee101b6036806f0cc225642518459012a1b2440c927d03f2139c38b870b26d620364fb8ba28d93018c034866104ea0a24140863f012a1b2434e86b1244a27dc73d8ed3198e392418791568633128c22c8605103219844ac81fd0e360c641f042b387c20acc0c28401077d1cf6738832f1ca119e633084a308b21c6c39e418f84ea0a2414086ad031e325c4128c78831f19844ac8275050218fc04a86791bd2387434e8e7b013639dc15885f90c5a28fc2cf880d0ede063a33cc2750cf22096102882512b228aa33cc65d0cc2256413a84a308b202546ef869d0d62026c7058e0f053e18b4097859f101a20bc3b788370be219e23abc7a10ead209614c82a50d3a39123abc6610ead0dce33083730f420cec3abd33b07c11cde39b82091a7e0cb472947379bca0cb469144fd912227da236c46d18b6359c2ec8d2c88db0cb465387371d3d0dce4e184a30cc213f493e86c906761b4c331895904ea0a14140863f0df202541f08185077e0f9c200871706e621845a489a686e71be4251809507821a5405c876b0c8a395c56c8adb153e049c39487571172230441290130bfa0dcc23644fd8676165c4e1862f0cba198c32a84a308b202543718819139605544a284fd1119272e4ac86610676128c1c7859702c24a0420083e087f7256433a8661012a0fec4e3c9c714450fee330809512b2167c1fd91b0938f28843ca8a24938b1e8427749c38df20a04142837913860cec36cc53d0cc20f8425184590fca20b44ac83c10db22d2480287930d29247617a891c938719844b483e08db3197440c87af0da10de636c8311862234ec1978d4286230cb4714411786f21b2c08b83110341) (ReplayFast.packedGroup 6 0x235c78984f507a6334c6808c4d19fa049c44a44f593d627a44f682cd13cd13960958743086e1e6c26080db1faa1a04079808d0f46281c22c84c90682131c29a809525320c3427280b101460eac76d87e5259225f4369829905361d2c1e9908313d910de04a843725320a3221bc459012a4a643f188d9245e416a095c535086e04ac22c844b007904ae21b87a307f60e340958a22886f13241a084c709821e8c29a84b7086e0fec00d443788b202347ea844b024a19bc56a8acf157a40bc563435386b21f3c010801303921c3a1a0c4c70f461c042bd877f1e9629bc22c8436829b1b742b8414980be00a2036c14d00da05220a6c9492376052604a81470ede13d449e41478b821e4c8818973099a05344bb84c712de163426084c912e225b40b68479059a14943b8867712ba0d040a38149129224d42ee885506a640ec4b580d5208117762ba93ac8683149426685751fc60d0442e93aa829305440a48967071624920a6c4c712de236c46e80950b321e4c46f874309920edc6ba8799098225b4369897302da234c46a89710a4a317c84084cd0faa21744318855109640ec7aa845700ae02643b88677005a1ecc071814d1fc5156e1cb85dc8a9b156c2a685eb25361c5c3b4461f871a0fca30dc04f2569183e2ae85131a9a0fcc0cf88eb23d6027c3ba458b8b16203c4fe460989f63b222f8cfb70119177e1b18d110119175639191d5071d170607b8d4c826f04dc9d2426398d6099465840819b7e32dc1318eaa8067114c94680330101163e3c790b50f19162e40780b7127d15be6648ec104c6373a1a5c719264d095612a834a89031304079433f83be0784008833e86d3127c25342dd921a003c90042358012193c64e41f78d761ab4186408d8ade02342608a88811b13240468a6d12ca037c2638a8713be1eb4542903b10ae213c99b910306d10236046879312ca08d44ef80b9036a1db44cb87a50f56150c0fb423592ca284c0d589de83ef277c7a3811e811b277c3b684c1099202342a989df12ca40440fb408d9512131c54389df12ca2a1411a90110af602345454235950a2a244ef8965098e2a1c05a85770df2265c03b852b03560bb44238a131516109c268857b1de63cbc3a88bbd1762280c11a8f47022a198411185d5084508d637c8bb1098e164484a8405152208d45d984810ee6159416e87350e962a3a2b7c76d13bd15865bf86be8abf085459d4557814e243228ec6890d061f22285c0ad0c660a32277c4c7094d13a64938a5689cf15fc8ed42898b820a22121c1c7048505163ca8144855f012c15744e5a2720a32269c3cf0f3d10d63328434860f1b3c183447f807e49321bdc65508fd08e611c828e862f0dec18b448d83961b2c2e1444b8e5e1e743c58b9b0fca418c38087250d321d941ce84a306ea157c1c743418b160d02221c0a709a510961068eec8847025448b42af864a0aba20dc2db13a50e8691f905f20da0c321b6c4290742041c080836d10b50ef643183bd24210fee26380950dd60f741db8765094e1ad424843bd90c6214c42e8855085215bc42d80f920750ede29a80950e7e1d9480287310fe90ea63e88768874312a407e82ec81d3206411180e8873315441de437f8a5a15ec26380950d62132435e8361051a245c80c8b7886332b7418c89f286e72e5c4ea436f827a0d8a1a7c3d5079e2a3a0ecc32503b10c660ec8a9084874b0c12143158db627fa183c3b310050bf61ff858e85670acc5928b3504be2caa159c2b304ae09945b542b3970a096c5b042a98bbe0aa42468c4685531d243a68c42853727a41e98ac68533279c1e98abc852b279c0ec8abc85131f3c18a428585120a541428bdc852b096c12f8be08513305c5f38257185d0a161328c0e850327744534275817226f2121c09f00d200a20fec4530c3907e664682491999075e98d8d4c81131474044418f830a0f7a0c4c6e70dc21d843ae875b06be08e438d8aff1602128c22c86bf0c6e2dfc0c44141886e297208ac3c315060f244ef4113953e02e44f040f792ea01b605c89348087016401c40078f5e05fc1df40018002075c251806d228a045400f8019000e116432e80430cc2271436588190f121ab432a895904ea0a141408095060e1e1451d89450e2e182422580f70226167c1fd8443031e33b2089c09502824662003c0070cc200040eb84a30ec60f82003c6610caa00040eb86cb0946116432e8043138a001c3c485310c5e25641a7811309d215844c341d78d5a128c4c986b108b225a441681b78716053a0c7c20d1af505ce6e084231d95053e450872482830a6c37640438cc226ac000400787521d02000c0430002256413a8285000e053c2cb85950aaa155c8be83bf22922cba003c141008600041b98275050a0a24251845909aa001c36f8ae115f22064083860b0c0a2ce4195915682db25cc4b6842912dd053e021837312b2128c4c78f708283010c0008959050a0a045928b270282368c3908f708283010c0a0860b00020a141408b27164a0dcc4ac84a31ee2142c8c4851902e6109453041418502000414282751b0a010c1b9865d0cc225646cf8b27164a128c22c80951ee205cc4c189c50c72365a021c04300020dcc3308275050a0a2414083e1072219e46cd8d7d18ce362c14c81091102201440982fd112205c44b440c18f624a4a021c04300db))) (q (q (ReplayFast.packedGroup 6 0xb1c161808103ba27ca040c4b704461ad40f980810ee6098c2b74355890e24d405b89e8834f1ad40d3425584aa088a1a0c38707e50c9e0a3897885ff08244a74255881a496415e83ca834f12dc11183f303e6080c6a682c3058a3e2c0d3423381b6039a0eec6b5096e088c19381f281cf095411980e70786154c1db40e78466132435e80e7044621c40e685e10ae217ac2f384c704aa129c15e85b1096e0a5c1c7835703ba14d4392851f0a0e0f2c2808c71068224d44f489f1016e0bfa1a0c2c105923212073c6b5046615c411984c70446095425384b704060b0c04082c5039a16ac073800f14b608f2073c25505860b1453382c1058e08cc2638223094e0af40e685b1096e039c1e58c7109921402119c34107e5039e0c2840501ce08cc418434189d209542cb82bd039a16b42d484b7044605542ed854704ea0e3404681cf165636f435986b90e261c5c3908db5230e17bc1a0845d06a9151e15e822309a615061c6808c89d30fcc111825509cf0554272c53d071a238c4428176878705540cf82cf1f0103960c180e5033d0d560b880cf0be10d4e27281cc84ab353426086bd0d761ad42638255057a07342d484b704460a5c1a984e710e2238c1aa808d067e22140ef84d3001a003c10080ef108a2e2c26984e90a820f0c1078bcf0662307a1e1c4a71d7e0f0c75c4541894e38146ff83c38e8e0f0a274cebd1866083c70144e78b5a17bc26484c7220640f421d85df00220c7c1aac38d05010d4e0e685b10b5616a411185eb0f9e02341c784e7039e153a12ac6b504aa0e3c1aa87ad2206131c0e686ef0c4a0b0c25b84c906a641bc1014353858609541c783550f5a14d41a184b706a6105a1aac1b104ab07341aa825509cb088c32d84a686ab09541118355071a20821aac25505860af425b822306aa1af42c1435589de13ec1c6808d07a20d5212ac2c3039a12dc12a86af0bc2080a12ac2cf05920b0c15e84b704460a5c1c6853d0e320234438888311621504442891909a6353426387ad1d1e13041e182ff090e27e412a86dd1d850bfe657864305fd0f0e2c58add159e288c62680dd028d0ede35e9010857b073425b87a70b5216b42d887f50b5620aa12ac25513f1069e4bf81a70cfe176a055c23d0156069c6a64265857a0232125c539049507361e1838d0399092e39291f90f9d07361f984b70786151c2638223039a253c52183b7149602dc321838d0d6a131c65784e909920c5461741cd8786139435a838d096e151c0e68223049609948ee82c10a9a15c626480928a9b1eb426383410e9e189c38d83150a020aa44f84265898e12dc11184e90d76132418a89d7185a0b041a0424b8446092c13284c9062a024c60382c10d762fec1048c3a89cb0f0c25b822309ca131c3d68547099215344388921117e23f41c6831506b21ad41548977158e02dc9da8bb48a9b088c25b854d0992151c26384f50ae209a4128838d062a024c5f3895317b515c61c684c9062a024c5d544f5898e13d22a6c38d0a9a132418a809317c115362638871124222fc3dd88fd009e132418a8bcf18562ec41ac8501098e30cc26d89f88a8f1eb435a91e0876f1eb447b854714961bac1db454787aa26f2272c61f078712dc111808d03c20e3c2a781cf09ce153426983c30a8e129c35a8d4d09ca080a273c08d096e088c26387ad094e15c449a89e9016e318c26984e7078515c61e7848718c5153e1f187ad0446131c25384b7129e26f40d58a0b0d6a25fc16282028a9b13ec35e8dbc8a03121c18a8bb083eb153c9bb4081810207d4134826518c907d60fa8db089eb129c11144e5858a423a25bc33b04460f7c0c784a3086f47649be838e882737346c1820f17d9102675183311ad901b60368978836f116440d81b684eb09d452443278f2648e4347820305863dd42c783268683255c10a820917e90c9e1e584fa857b0f4493b414182820af458c833316510af619483271629074e0e989bc85130d642a6416d812a15fc1f7414196e22cac1968b1a81b70af43d184c901b626cc25b838e81b7036c15e879b0f46281c209812b87160a0206dc141057a1e6c144812b098e13043d187010a6a025495980f301b6132483e816d19f9050615e845902820d021a9c3990b390af615e857306a50af6375835285131e8c3808535012a102439d93210d0e1a0414482bd025614d422c808d08960f4c4bb4409857a14d42048459011a112c3244409881210dc85f891a886f1d0c7e04409857a04ac29a844b078f25ac1e6897685130a242ce855323a21f3c3dc905a857b24d4095c4c90f4610dc25b812b24cd05ae1e383d313c504ae26384c9068204ac3a18437256612dc9d487010f4614d483e84c10ede0e2418a8093057a18c427284f50c2210248b6816b0c1913962ff89e8857b02542cc8c3518561e5c46b87f309ca2ec428082bd133d140605a84f593d60dcc4f684a913cd139619284a708fe2f841438359055110de0958743086e0d4e3d1853506a64d7c8e943538d0e1a0427286a1098e02541a9905a89cb1a0434384c70f461c0429a80950d321a7c8a0866d20b612ac3728818886f3f5434e879b0982036c7ea866f01e61e8c50383e7011a04ac3a18701099214d4263834120fa02543b7843709ca142428084f5009e4e32280c5011a12313c6858489053513d604a85990f2e) (ReplayFast.packedGroup 6 0x50c0d780f101de101487241f581521be449981091261061e05482f707ca09e463f84a3025a116429e87e5115e1be40c3893312620424036418787ca09e400084a3115e013c0b892bf00da02a404a84cb21f606ba096c4a308b214f43f280a9200a0bdc1f2826f04f21ffc457800107c20e2c04a89f710c204b42a8855320e60efc0c3814f0d7e0b7c0fa85870c8a1f840b883b90a5d07d605483e504f2000435f809510c227dc25187ff07c21be42b684bd098a395c0368835024e01e40fa8607080a35320fac09513ee128c2d58685244207942cf8045123a2f2a0c3c4a308b217842e186a103e904b617b84a308b214f43f2809510c202a480283e504f200041f086f90a46395c093812d0bc24adc31387af106a41cc2e1837b030e191423b8a80830f11f44a0412d8946148c17b84590a7a1f9404a89f7015240141f2826f04f21ffc457800107c20e2c0a786bf025a48840278b5702e216ac0c382010a5e0d7432284bd01ea01b430383bf05c606ba1aec09507722182096c0a905ee0f9413c838b0946053c28b85110df2116429e87e5012a21842918e57024e27dc3ff88af07c241c41fe812d0c8a0d741dcc0b500d90d768f4835d041a3142096c4a3008a07942d5800104f202a435f8095097a04b430343a3876e025a19fc9f313c20fe44da433181521be420993b7065e2fca17bc3a3012a353404a82750df2073c05483df0e6a401c25184590a7a112c1c5817d00da129c1aa82f718c20cfc48c83308747128c22c853d089602a4802838b00020f6c2a5833b02aa0e8c1dc8415033e0204251845901520b5c17186bf11661c548e6825d0a410ee6054833b00020e8c7c043b798e202e40898adb07da2ab21d1c55309fd0dfe1228c0680d301a490d43798eea05da120c86b0efa09021abca030ada2d3a1a7cfef25b90c9e2c985be86230de41888963041a0c9a188c311042608141ab416398a20ce463d40a98f4e0f844b487a709460f043c980a907c20cec0aa8fd90d2902a63d0809513de1e9c3c980a9136a06cc2e040a982aa0f847cf9197012a044c0aa83e1030a165c4f989ef13e2128c22c86f9078227540f388c9119e22ec43e814d23ae27b4369834f26360e741d19073015227a489f876713ce12fc4f540a982c6160479085b3015225121afc0b913d90cc66478c9b0662314a1aecca318ae0cc4662415d94f6057455643579a4e37cc1988e0c86a702541ef839f069f35347fe83f286930d241a78ea1065a35aa1a7c339065e352a1a4cdd11a360cc46d543279b9634641988da886270e343cd42fd81b62ab2177c98901722692088d10702223b6c23d8a9283d709d42fe80b903d50b1e26d897284bb01ac22f84b1089d091e18b907083f325845ea8c2506722f320f5c9e103d627520efc2ef03f2098412e82471d8a393437c835f1db2077c02783490811077e130825d1d8a128c0ef41f983f2333412f8cb506be1be425181df06ba0d2449942c3a5ea253a15ec34f09a6277a140c0a7013e08e212ac6e70e361c5c37086eb08b2088a127d289210d08ce3f4815a839b07343ae875f06b6116437086e70e36088e0408560839b02541f081a7825a0fca0bec081049d052e482866b01e90486819924a81ef07140e4828c81cf036c050c5c1004e0282055c027050102861408f9b0b3224d4193897703b20e344b2402781ee3e6c0508327126a02e44bb81d912ca0e3449a80f7004e25cc050897912ee02e419381d912ca0e244b386fd099a249429381210296131c26084c912de25c44b68f591fc62172050c0db01ed009e07b802701b625e2013c76f01ee15ec49a802712d602ac07386f109e22492013c0f7004e02840be4027828e1dbc49a80b901ee259408f83d3004e25da073c1670f5a039a0bec93501721dbc0a3897703b2259407b813586fe440a073cf9b126a05f449289790e5a1634193806d072225dc1e38579171a039c4b38f9d1192188445d87b50eaa131c881896f12e6121492540e7926a16641938391078e0e2408f40a1894614b437b9261273604e405040ab828e1dbc4b283c50d290286264907b034d020611180810142179c0e683891105028607380a10446020409a88e5070e04d407380a1058a0b0c11181cd046616ac055413581ce0284162908f026a08cc6a641358716039e09a823301cd069e3d58764826b0284162918b0501039e05080e7034e06c2073c1350361028635480810446095407384a711ea131c05083c31a99039e12a80e70d7a088c25b8e8f09f60e2c119425581ce1af411184b704aa099474784c909f5099626284a684ab024c18a8c3516fa13bc27d40e78d7a020425b822304aa039c132876506b22312132c22309a60f2c17e808c84c7353427383f283bb012c496408184c602043d0831281030d5c0ee835301010776131838b03ba12dc16382230b0613ec13182bd01ce1a3c92c838d04c90c4e1c580e6858f0c4c04080a3058e098c111877506ae073407385ab114641c420343578716098a189c081014624a4111426387e6077627a8080834f4ea407340818d7a12dc38c82c105860b1c11181a7098e098c24384b703ba0d5c1ea83c9079e023435a80e705860b1c25b808115ba2ac418983b886af32d46318ca918ea32c435a86bb0ee61d3c1048a4c84c7069c26384b7044624d44f480b70e32)) (q (ReplayFast.packedGroup 6 0x4101830d170a2e1c01b80f985822c4435e86d5099213042878175012500de0008db71d7232bc01b830d1bfe45ec3fe87f102fa3e6203fc0011d7232bc6db807f185e011c23391f31bfe03ec17f407f800236dc186807f0f861fc40be8a4e80ff00046db8215195e28240b380f900ae00dc03f84510629065e22884ea831f0d0c4e0407d84160164152807c8313000410b82111d7222ac6db41878d763ae20b9c0010416085c6ff92e31d7105ae000830d098e1aac27d8bae815302a47a340bb8bea02ec30e416383ae0fca037c163000201ba0b1c17d0002058c14680950bde028c1598b3701ee1dd425388f1092a177c24e8173043227141838565076205ac1c4824082c71aec00088ab0c4e0a340518929050a058c0c1c38b0629058e00088ab051a028c0b185df11e218942538623074a0acc59b816b0762445a0b9c375075605ae19185b90479058e0008049115616da0a7c14f1c9a09a4646414f84a2094c666414990aa177209dc7eb23c904b609d856d028504667b68220822f010404f814881a34c7c87f931a8003000420e40a982d6191c4f8409589360134456406f82fa0c32036cf9b02fa01bc3d6808d098e14d404a806d09b202a4277830d061218d493e866d18da450436e80d1062e134c2c5864081a301bc04a84ef061a131c05486350cda0234036830909b249f463686dd0bca134c2c58292815301b426c806f098e0254993828d08820c2493e80d080db01bc2638459012a02a4184823b00da17942e18635264e132410f406d898e02a4184806f0f5a0254036932701a2440c93e40d181a2131c60a89010f5a14d404a85df0d5a4d22068c4c711fd01b626380a9061201bc3d6808d0a6a025431a866d0bc6450460a8705158601b40688c6d022e0c5c9a38c630672315208bc4c71586023404a8973016e1902068c095055e028c26380d0815301bc04a84ef061901be3d68535116a22c4392851f0e0a13941c7406d87a22b52035c0950afe0ea2021c1df046900e635a80078f3a1d92000c33b0002045c003400587163daa000c007000214f425184312666025417d81768003001c38d838b0a7a02a437c84a3012a04b4037806b00da04641ed8001163e10842368d8303d63532000c11900d602540008d4d0152128c1e0933b0d2900060b8812d02320f6c003838b0e3601bc035806d0002059c054809502c600146378bed082635340828842800b00145de8cc713ea31f2002c0430bb2053c7088bff000a041410a80388087383c7678c3f020a081c021414f8bb2053a0b1c0070e360e2c29e80a9094610848c786a713622c4a0a7c16317fd0466003838b0e3604b4037806b00da128c22c814f023210520b1c1050449053e003871b071614f405484a3012a053c1f48a07076d053e0b981e9173101b600080a90df2128c1e081cd1256020414786bf219a0b644c0869518e23572035c06f025a0004003871b09461164054806b1256020414786bf045a1a2c3e483e080d702546a6806b015214f4251838b0b2e10840aa806f025a000400386f9012a0f841c8933b00da27dc430859f0172044c0f58ad915b61ca429f8acd1ffa0e7c0a78171097a191405a8c5118ba0cb4639414f82ee12fc275883500f22eb45fb8bfb18722fba035c12d000e0e2c251845907b62e6c19d841502aa4a540d0833b02aa165c00387110a7a15740c1852100d6044619380f080df0cec096827f000e1c6c388838b0a7a02a425180950782165c0aa811107b64cec9be91e5084201bc5a4869511de13f2037c09500dd0446096827f0002053c003871b01521afc0aa838b000e14f4251845907c21ba43ad86e70dc214745bf84151f021a8c0d28f010aba04440bb414f800e128c22c811997360f82037c2750b2e128c22c86f9112201bc02081191ef21cdc98d8b250306166c014412d800e0f943af817d025a0d4c11c412d800e0f943af84a308b204b40b8833b031e4c6c12a8118825b04b400383e50eb61d8429e80951a9a165c0aa8ee106f104b61f2817d000e0254307875f0ea6065c133825b0311001e19d814f030e04b417b83e500020f84054838b0a7a128c22c86f9012a061499d816306921c1c802862513ee218403687af0172044c8398ad915b6001c2e18745080a0dec2cf853f1599058e05482f707c24cec03681550b2e053c096838b0a7a128c9be91e502c61514300871504ba17520b1c59705ee02a429e84a3071610841f0933b029e0f94000809513ee189c0b881f4829f0bdc1f080a90716128c04a814f0e0201b413c89f710c2058c25f8d4d03720614089843715b22b6c56683210e5214fa0b1c2f701520e2c251814f0e02025413c886113ee04b40c3870300da0f9400086f9106a01e4137834903f24674188827f010235340dc81eb15b2258c3a38163031634aa137c0951a9a02a40b882790716128c0a787010a7a0bdc096806d0a2e0f9400083e1012a061421b842104dd09e629e80a907160bdc09681870946053c28b83e10df2025438381711a9a061421b8421066209d2137c9f709fa02040fac861106a02e40f5807908ea2b62096c12d030f0bdc1f0839d1ffa0cea096c2f707ca09e425188af0a7a11643f2812d030e242c0fa806c830f04b425184590a7a1f9417b83e504f21ffc45783e1030e15b425e806d03ea013c0b8835716ae) (ReplayFast.packedGroup 6 0x37fc01a805f005a39840178e31053e18b446c8031008a002c9e08f1508a2119c75c8eb30b9602ec212848303b900de000802d005e23645c28b87107900d6000802d005e23645c28b87039a00046808e611c620a7c316800b0cde07a42fc82e9006e3d32017c001005a3984018803504e232bc01d8d0101fa00ba01dc001008a4aac76193c1241e11bc23381711d66355c2798109058d00de2dd894c806b00040168e61005e04240818caf11e63402017c00b129d00b6000802d185e0004005803102fa09ec6578105129d00b6000800b0062011401d8caf005a340407d894e805b4f044de894f058606e42618a4880170004005817d006e3404018826b1c620adc01d8caf01f62574016805b1bfe0b2401385cf1d5500b6000800b006e3404018803b195e03ec0be826b1c620adc7bf880b0fb20264071819301ce3532005c001006e34040188e61001600b461780570202085c0c488df1d7209c448485e1244238c41a18d57038202747bf8e8b005e01fa016c0010062398401680c3012637fc1068068805b00c40058509000205d4018800b009645ac73080370cde2e145c3802d1d7208346ff806316460bac916402d800200c4005804b170a2e1c052400b800200c40168c2f008a00dc6808e61195e03f401f807303c6488419283431aae3a2c0c5810f038600d407e88df01323d4c3e687dd00164b2c02a8167011501ce0008031006e34047308caf01fa00b4617803f0b52178475c8f23037a37fa01fc001276632bc45f88e310e222142358973054e0d52016c001006e34047308caf01fa2364155803100ae085c105802d1d7237fc2f086050f96488401f87bb03c200348d98387015500fe0008d57006e3404657809900620714337895d045208b42e1803f06860ddc12c403f80023aac46f8e8b0386043c3d987d701c6064c03a86c71e3100de0008031006e30bc01f80731cc205cc46c40738d76000401b8c2f006200fc657802d1d72083c6ff82cb14d24e64141818f1c6216a47558e8b076a0e540e0862d0136488415a895b044e23ec6ab807300ff39a4404403f800200fc01d8e60807f000410b820b1d7237fc0768f56806f000401881c500be01140478037013e045c01d8e61007e01a62388eb8807f0004022920f02a6017c047853b170a2e1c1068dff050648b48728165088a459201dc17d04f500de0008caf00620114907805f011e14ec5c28b8708e2118475c80371cc223641068dff02ca4c8a01bc00100622e145c3817d04d638c404d803705964e6405e918e806f0004018817d04d638c402f8045011e119c75984511bfe28fc9d9930310123b0c4dc8d56806300046db8031006e00ec617805f007e07c4186403f80022e145c38f151d7208240e6403b80020854108820701f100de0008037061a0a3473080f700622e145c380cd007637fc034803f022e30bc0858026807f169c257806921ca034c0cd8f79093a4dd201dc001019a00ec01b830d006201fc617803f245101fe0008037061a39846db925f1ed201fa01fc001006e00ec066803101ee3984186803f1d560a041468b85170e4b5c257819b093a436201fc00107ce00fc617811721ca48a2066c001007600dc186828d1cc203dc018829705a60b5c1148dff1d5600fc617811721ca3c940008e61019a07bc50581ab088d033617c894912d6205c1f587b703dd00fe085827c807700040188037061a0a34730803b05a637fc4798c2f02160c0201dc0011b6e00c418681f51d6600fc140828d1cc22e145c3823710d2192c90d81851f3e445c43a892d124637fc0b48c2f021601f201bc001006200ec61781f903be32bc1018037030e041400088e7195e1af436a8ec50902131c0a380cd090e244a01bc0010bf217cc01b41878002061c000803b185e24e46db419b814e066c1d6838283bf00040fc803b185e00c46db81fd00fe09b43f78e310fa637fc2d180010d7a077a0fec0010d7a1b5426384c1118d07e60008db7052e00ec6178031059637fc5a387fd0fe20b14101807f03ea200441b88731c6218b42fc82cf1d5607e476288bd030d07e60008eb30d723ae42e681fc83eb126c026892c807700046db80312606355c01d817d03ea11442388eb90b9a17cc87641f58002017c42f81f184060b1435e87c103bf130436a40f99cc200de75c8f031bfd00c60008d01006203e46178db7006e077c00080311cc2340407c8c2f006e0a3404a8eb308e63ae438d806e83bf0004730810104220aac03f87f1102a0be203fc001149e074403f8eb881f300046db80311cc2077c0318dff040a015440387fd0fe200dc020828d014603e20efc001006e0104018828d0146340473082ab01ee36dc0148f151d72084c9708eb311e21fdc0e840f98b6e00040e892e11d6500c600080371a0236dc5c28b87006230bc0be826d1c623dfc40487b701f2073641e8dfe81f300045c28b8722f608240f88eb88063000401b8d011b6e05f4000826d1c623dfc40487f3149e3ae401881d100ff459c7594031800209b47188f7f10121fcc5278eb9006203e40ea85d700fd03e600082071bfe2e145c384bb06ee3a2c197807f8e363b0a01bc0011a020c3435d800104060c346db8b85170e3ae401b8215041230bc07c8dfe806f000403f8eb31d7217cc6db85cd195e00dc6178453255e1f1c439861c806f)))) (q (q (q (ReplayFast.packedGroup 6 0x2c605882388177015405d40c38dea42b417184a6817702ec06180d303a1030e0619214817700240618e7e807302ec0944001800200e2184c0010695010e000804285130004144430780021822181c00109bd0c0600091e081ef000407b41418002050217fc0010e190ace00082b2829700040a542fb8002177a0fbc00103ed0aa600082a885f3000428542f780020e82142c001050903a600080e885d700041cc42e380023fd2167c001126d0b2e00087788593000451b42c580022442161c0010d810b0600087088577000425541f3800207ca15bc001083d0ad600086c48563000424842af800211a2155c0010b050a9e00085b68013000400442a5800224ba151c0010cad0a860008692853f00041c2429180020a4214ec0010cb10a4e00084fa80470004011428f8002146a146c00106050a0e000836685030004500427f8002152213ec001121109e6000890684df00046f1426980022eba133c001105509760008c9884b700042e44259800241fa12ac00111b1094e000867e84a300046ba424380022312120c001069908ee00092c884730004186423780023eaa11ac0012445089e00091f0844b00046cc4221800222a210fc001114908660008b36841f00047e6420b80024c9a104c0011f51081e0008fa6840700047fb41fd800235e20fcc001168507d60008dfc83e3000465541ef80023ada0f4c0011cb9078e000876483c3000473141df80023b1a0eec0011a2507560008b2a83a300046de41cd8002080a0e1c001051907060008c54837f000458d41bd8002354a0d0c0011a79066e0008b60831f00045c9418b8002356a0c4c001179d061e0008aec830b00045c74183800230b20c0c0011cbd05d60008de682e700046ca416d80022ec20b4c00117e9058e0008d24829f000464841478002303a0a1c00119fd04f60008e2e8263000471b4129800233ba08bc0011969043e0008ebe8213000470240fd800230d207cc0011a0903b60008e6681c710b46a240d384b6002a066c0cd06fe305a066c25304be3002061c25f0de502f6000814f1d1d02ee67a825319d102ae55d80b913cd026605c8acc80b7197c000828d02fa016a047c001051a127c993407580fe353202dc001011e19ac812807500b6080c06380c5098e177c0e58098814b000405281311aa1023e38b808e814b029468a83291b4d02961998d48811f131c000866b0e5601d410180c7018a023c04ccd4d0fd60682047c00123c2116203acf9b097a0004335828d0d520004335808f0e560a3403a82cf02c501d6000808f025201d420c8099013b29ec05c89d481330004047812900ea105420c866b0406126c02d80c7051a120c3a1809d014a0adc158809909f613141be80ab017633445148ce68177000427d88ef03062fec5148bc681570aec477818317b102660008203017602ac04c824319c102ae6b180aa817738441218d0a815700042e992cf112e1fcc0ea837525910296000849b0cd6120c3a180a51d9a375476b8ec71ade1b344a540a58936031c33584830e86131435d80a51b8a37246e7894b0c56224c44b88051e264a345f493c116ba337c44e8d7e814b000427d8743014a02ac6b440a5a59e225c3f988391aca357c52781d117a608245ae8d28813b000402d866b09061d0c3bc809d1a6e363c72588390ff21ef42d0409d80021de433582030936016c063828d09061d0c04e84c50d7602946c58d891b1a171c314864d112e3c4c9468bdb27822d7415d40a58e86029469a80ab86660f7403440a58ba618a43268a29112e34cc69887f303a2293c1048bc916ba348204ecd911a72390472688390ba218a41d740999baa360c1588d90811f023c04c409b942e0f144da40998f523532047c00100ea19ac14680010f52161433583ef07e60e2c38b8415204a0f0a03ac6ff0e2e22da039c0010e6a06141dd405b800219ac101805b00ea000422c883f018e050c37480730f0501d6000807500b619ac10180c7051a187c0b6835b0dfe4094047813d09364e8a047c3871f020f0c20a407f8e72245203acf9b1a9901ce399855502863d94299843502ae11343e84033841e00ca02dcf9b00b501a64ef80b91519016e02d8d4d00020064335820302b612f4878405b8cd6016a032c0010e361c7c3b2405b80020a346a6815b059e439202ac001007e129c5d7403f8002198c24f8bae8077000427d86b709c6002201bc6a5000200dc343868f01b613ec004803b0d42137a01dc001042e083461a8b211c0900de000868f01b613ec35280090076341401b80010d1e0a8c14e8e051c6e17dc5c891888077000406d80090d1a1a3c27d8a0501e600ec7028c35007e1e1c207841b0ef2042c333894c807f000434784fb1d5e0a84998403b8002017c96b87c111b100de081894c806b00048f18dbc8063000427d92f3001100be00091211cbe08146da402d80020192003c001000d002e016800b01cd00b62e0800b8002002c760802d0d4a1b52016c001005a39840188001005a39840058ec1006a12cc0174035800200d4020802d01ee002c76080371a02017c08b90ff25ae45d40c084c305c63e048274037800200b40818e60806b00040168e6100163b0465788d901fa29ac6804031821630ba017c1031a0100b6000800b0d523b02005c001005e30bc0168e61001606fa017c001006e) (ReplayFast.packedGroup 6 0x198c32f82bd02d5007e0018005003e07da014c18b06720c1a00fc0030c460014040808d08b200a4021801f00620f3c1e98009089100c61498030803f010c31393590c46189404684590b2214d403685590076013c03580670536007c561406b85322ae400fc127003d019e31393590a6a01b401d804f08b2189431185590b22010c046806715aa0f4c00f812520ce44c430c802c803f07740d081bf042208140c4816309760e2c00f4067824e10a40de8d17066a1c6c6b0404f969e3b6a021c62726b2184c0468a4114860f8c29a806d0076291c09390030982291201dc57b182a1ab480c827880630b3c018818f02121c6c25d8377041d00a625380030c4e279c01b89bd005201e4050402980061ab422c80050006188c00489f10c4e44c438d82a8803f0104952400981021984160822d04cd000e001806d0102001405d829300860af404682a3006e26f40e7865f094e0d545a680a0800700140408459003e19844168663000602a4114820b001214d43928029162e3dac1758bea8053020434e82268013007c33080370012218400180a90cc618fc046829b13de27c44f9856900520e2c4f08371130a26d2014c0370012007c3308861000602a4114865d0caa020401d807c8013007c330808d00060f4c2244003803e0014040804f00120c0c14981d1042600a409880030d3a077a027c01f0cba198422c882d0a6a1c9494d808109821644002804f275e49f42da936f0b22008c0e98155049a25fc264824e809f0014040804f0ae2008a027c0e7137a06d44c6401f800a0204046823903861afc021822b05b2007c14984c70992108c76d90d90046038c0e94043800a020422c81c30d7e1a2c3428267057a08a4054403b800a023422c868b16fe02fc09f823b091a00ae0e580d2800717347a28889111620143f8812f00063e62014c5cd04ee045c92385d90ff2042443982d51e8a077a00fc10f03a2173404080ed03861afc16a82db021203ac07c4005800a0204021802900761afc22c868b0d0a099c0278255009600dc04687ff03ca1714033802b00860204002803b0d7e1a2c01484590d0a099c027827904aa012c0f285ad0ffe171403380a900d60e442868297011a06140a9801f0a0e26ec077838e803f010c040800500761afc345802908b21a14133804f04f2095402581e50b5a1ffc2e28067015201ac286801f0e0a0ffc0c8401f852e02040218005005200ec35f84590d161a14133804f04f2095402581e50b8a1ffc03380a90722054c0c285ad00d61a44046838f003e1014077c0ef22ed054e73f8e2302a63a120c2ce491d9e3b540a9c87f0e9a46d2077c20d042e38545ff833702e234b200fc38f0152007c00c808105ca4df4077406b85be0a941bb82f10401019e12a8297052606140c7800900160b2c18181ef0c56019c084883d05c203f407c821702022072033c5f5041a0d3a027c22904e20b5416d80a905260024181811702120c2c07c403b809e00a400280430102116431192b90ffe3d5c13e890b045a08a413380a9052600ec0f7818b0e360b1c183404f800a010c04084590a62013c312862304fa1ffc485822d09e61b8c2e1404f88b214c401480050086020435f80bf0d22088c1d38f2103b617b42798c7f127605c495f84ca8053131c29a80290af6132425a4029898e16440028043010200dc22c80292572011435f868b0d0a13241339131012614149e0838b04aa25fc11482d9012e02a412d81d28053131c29a8591000a010c04084590992019c30d813f169e2d5c02780cb005209540a9822d045213040358521033a180c26b40678a6a0014021808100ce01ac13c827d20e224ea083c079055101ae002804308b208b41148271103618940ce4067899214d400280430102023422c8067045a08a41158271033a1894311806b0b8602a426a80e7051e041c16b80e39566038a0cec08108b21afc34582db01ce099c054828e80cf09e413e8724800b010c33081b708b220b400285350d5a1c9493e85b50cba4a6c04084c1072613242c89213001a003c22785210a321a7417482e7033a019a0dbd1030009041e2c8828f0982019a071c315024a0622041c2eb0b3900160218661006e02340028293005721841e98ad9017206b44e34005800a00aa03ec227071d00ae04880370141001602180832426013c02280110102023403e8005021600aa002cd4501c60cdc0028e8480fb2f5c1718337000a311a015c53d02ce010c3308459105a19741c980830152484c0278045005600443ff8655011a1ab434e838b036e4a6c8a2824105d6088448785b5230e3fac48f8299188a01f470784531c11020e90980450ffe0a1c0408009022e03f408383f302ce1ab407e83030592085c0414043910601b40408243057a0a4c410804285c7309c5eb832901f9038e071800883970cd41998d7081a7375c0e883371a3d00de0e580d31faa1a7401b41cb88b2072c22580a92566036c6a640d381b6034c9598d4c81a711640e5844b0f42034c2ca808108420c7406d80a924aa0a4c0f5810881a7036c1c580d28397036c29e87a124ce06c2003c6611736001a0acca5d0d0e1a043e7402598423a4c74a8ca11be23a5c244802480b305640a9831e806727a405c8ac4804b016401940138e5e072c0098025038a11641c686eb09420dba069c9b30361)) (q (ReplayFast.packedGroup 6 0xf2c2638292810f208c15d40718386082c2dc85bd0b6603f432a406f838608e403788e1050901be11c806f012a070a037c06f00e2009404380b304ca08e2059c09308a61c6c15b4087844a097c11282571b85015e0d68a9e80631324049402582fa00c41b48024806302bc14680250062012c44c4031815e0a1408581c3004a043c3fd81e1012a07a40b980a3050a0864159800b094e12543ba849d088606840948057010e00c415b8023085e16ba043c0250c96043c1428219056602bc302801500f214648d980930702117a012c0af004a042c06280ae804b05b404380b3016e002c4f484990d5a1ac401240d1898a024a012c4c5098e00940494031828e00c40c040c5820a053a043c14704c205b203ac359085501261698041835e02ba01dc15501dd007e1c6801e801300240248041025a00ec068815511d602042cb8041098e031403a853d07ae4c6c077813b02be157437d859a8077002409681550092010435880f702224364263803b00d7131442f403b82aa005405780ef010e024c35b803b02050126004806b009226dc0aa812d8f5a3532035c0af00121eb46a6807502aa044406584c500d6024a088c017013e03ba081c1810206050a018c45303d100be017803103e9043e016801481df056c433403d807a02be07385c080ff00040778411006e132403f86270f422974380853926d6056437780af049503be08784c9122a03ba087c59900fe03be01b8a5d0dde2712067c2a70541028607380ef012502760e381c50113224400a4059898e0fca012c2930591001e0038f9b07e5001e7cd83dd006e028400a853d0f4e19840f186e10006023410f80250112024c03c809d000e01941c5805902824864067405980b205da067c2ff23be2f7c1948bc4800f00943308089013a00541ee80370142024c03c87a703c61ba43708003011a13ac5ab814b00ca0e2c1a281fb05fe477c5f180071a9902763d3866103c61ba41ee8d47019e226c3d3866107ba000c046821f0a7a1e9c0f182530e220e2c0b78f6b028235342cd8111033d02261ee803701421e9c04e402587ba1e9c33081e30dce4ccc0f2843100ca00943ff8088804b14f43d3866103c64ccc1ee84310dce0794008838b1ed6019410f828900063dc400a8167006e0284374808d08b2094c0498f1b029601e4265829d05c61afc149810f04de0e8c20a8c37180a156c01240f981f2132404ec09d1a9903e605088dd0c75027604e838b0121027603f84bf01f204b4001809d01be18ec08b867702260fdc00a853f057e1c9c40882030f7e435c019412d8c4e14e437583010afa401432840078066001c049412592860764034411793e602e456d410f82fa09aa071c7930cc2094a03dc4c30125009e3c981d88003036c000806d05de06ec0134001802a02ac00080e30722024c4a8829300da4ea43d082ef03d601ea07ec653094d004e43d8528800f2b4c214835e8003036c9588fcf0f3a1cbc0718391002602740899063000e2e6c44f821d00022d5400a40f9813227aa077c0790029038e95982fd256602fe05c89e280f701ec0848b1101f902ae1c48036812f232c4138be50029024e4b689e70126131c55a80b501de038c55c8dad1432025c14b80ab150a049c05f899d201e25fc14c84c1152643d40e040ab817e02aa077c0ef012616643c980f9150a1ea414a40f9812e024c07c80ef157e2adc3d48abd0e520e2454c853f148103e6260809281c703bc0718abd13ce024c2cc80f90f260764542838d06c903e6881809281c7024c6d68a1901c61eac80740ef81b6024a04bc0971f36024a075c7a907f6000a04bca73012e279c075828b133903ae3c980e5871a000a04bca73012e2864049905513ce024c04b8a1901ca150c306859904e503964b680e3933a02fe0da89e681570e344ce40979b5a25b2049cabb0156274203ec0731e2101b61c68036802b0f8c4de894f036a263429b80151f2a292a00ac9bd129e005426384c91482290c4c6806d0f26440c4bf84c1148e03545228525085240ec23c814880db26f44c6806d0ede16640ec838d146501b606d8a4c80d709d403c86b70076060a033d2ab0086019c3a68183041a05a2033cbfd041a30f2021d285028d00fe0208045047100ee03c86bd08a200fc03c86bd08a2165c106804303f200ec0b4404388a21af439080790b2e010c0c38f710e261c84228859700ce257c7a740678b2e14648c392d52545010e109803b23e601140ea403f8b2e066c0a3803b8126184c38983fd111e0114018c02f02ea084c0fe401f8102007c11480030d62070a00fc0030f5a1e9c0408031007600c400f80030f4e02a43d68081006e1c5c1c5817105f645dc20b8097050216941fe825a807702a438f802322ed00c6002801f00061ac40aa80e50a7a020411c803121fe3b6c0bb40318102070c11c815501ca00dc00187a701521e4c34a808d2636462c0d2817905a200c486c802c8063272451e839b1471007e00180098f5a0fca002c0030f5a0fcc00180810cc608e406381c30f5a00141198d4c800b000c04086630472031c0e1822907160c6c14f8717025a0bea001c081011a116400280030c4a188c00f84c7007600fc0e180a30086002411480a91a9a00c413a4043807e070c26380bb074a0a4c10182bc807f131c331865f007e0af4149403b8472) (ReplayFast.packedGroup 6 0x2641c68a8d00ae00dc061831303b2006a02bc001064100ae02b80eb01ce00aa075c0eb071a037c0dc8acc81d7000453b40e3893210f2070ca7b000227ba05fc9e9000229d2059c0bf016606d44f140b381c22ab405980db156102ce4cd80e1155a130455484c7154e02fc1c58a97016629c41c680de80c7018c0f640e19066278a06fc7ad000502fe0738aad01be02fc50b40df81ce46aa05ec0bd0049034e1c680a8805b030c01640838392020a067c525077901962bb8064819b00dc15a40c5819a0092061c0eb000d03060088232817b01c41e540b988a210e205bc451087d02ae228843a812712fc04940a188ca024a034c4670125016e22d80928067189c049402788c6024a00ec4130d8608541824001803a0e2c01381b10002009e26080270066015e04389a080670e2c00e4001803a0004958801d068202e402b80b900d20f141484001804e02e4566801d00660e24382816105860004207831d0f2214e450784b300b500ce00d803701723d041c484b300d2100c0ec40278156009c05e83e70142045c0578037017200742008aad0e5a0cf401980df0cee159c05b88cc817b009c6a680bd1206007205ec02701420a5c25280f3022e19dc05c801d015e037c01b8f9f155a05743968567067a233401980b790b23f1c06840ab804e26ec00e40a18156007202bcf9f1559009e01380af01be02d400a82f5099202bc0508093021a1f6c81d402781ce131c00e81b50716267a00ec05701b600740138057015e131c29b8f950ed602dc54d8aa32406215c43280bd153902de02b8027015e131c05b8ac9012e14fc00a40b780ae131c00e85371f2a1dac01380af016602dc56b80c1017a215a060c433006102f605a884f10b602ee2148030816f14dc7ca8599220604d43c983188167025c9018fdf0c79015e02b80998172353202bc057006e007451080b70165015e0bd8057006e00740d6802707ea03840a881990fda234404c806d15b5026633b937a804f009c04984bf005600c4013c02701320dac06d8099804e026405bc06d00390266228939f0002045a013c027013102ce003838d024902663b78d4d017200dc003801b03b202341c6801c80572b3404c897a804f039c3b784c1098e2b0400e85370b320a5c05a81ab1f2a287400d84ad21ea00ac09a9103004e0232015c5371f2a006c26384c115821144565904d085207c40c687ad1eb23304431874b091d007600e802b017600da015c01d006e00ac26084c7133226a44cf89a1012e068c01840978e5201fe038801a805700ac00ec0b700fe00742648000803b025c00e407f812e02dc03f8116812f025c0598007003502ce05b8097022602cc1774097812e130405d89a0812f02dc04b899905de131c4cf84ed01cd025e05b80b9012e2a7c05dc1b501cd025e1fb86770dfa025c3bd40b78362036c29a87ad0b3a15fc00d80b7035228540598a24816f06c429a80db0f5a16742bf801b220613042638999131626a44cf89a113460fd40bd872908a902ce10d801481633f5c00d409b87aa009204ac63f0161021e0da80ae80fb21040058181049204f2039d31b05dd01c67cd800680930124044405b8a26487201ec5e7117d006e4f884490036016c56e89f10982131c3d68acf0ed62b1c2648093015e01c453e8081000601cc56a93b505ee0db4739401b806e00c44f88793006e016c01e8add09822b3c0388a7d0102000c0398ad5098e2b1c05780b512aa0bb408d801a80e7131c29a857b27021bc4264813914de0d8492b80ce80e3131c56380af2406215c42793370992440c9da4065816a048442d405b93e2036c224402b81b600da014c03701a600ac0144055821603fc67b400780b601543d380650d7e01c403980070dd6116437086e704f2028c04a8c4880b71e9c039800700e21bac04686e904da09ec02d8037162e441c11d807d1a9901ce02a87a700e21bac001803700e602f415681f280e723e406182aa80ab1e9c03886eb000600dc330805500e602ec16e827e80e705f433040558cc21e9c01b911d02fa0152038c7a703c6198432f84a70f4e078c330817d0f4e078c3308037017609fc30f800305b900de04d807300e2021c07187930c3e000c01b83f3071610547c0409b8c3e01cc04680af0526026c59983c50f0101ce0388087000e1e4c11b8b170c3e19840f18459012a01cc6a64095846e19840f186e10dce001c118822f226a09b40bf882921b2022430586be810f01c430f845904a21e4c001808d015e0a4c1e780870412129c4ea835513da27a407c82f3012608d4214817d1929021e149861f00e21cd408a408586660ca46c98bdf0202336a041c635047e243432e80c080e301c401b8389010601fc0d8408380da01c615c80710526023456c83d310c101c603889c701722182038c1ad10c100b60e1820b012a021c0388003005a206c3ef80850c4614d439283470105025632d84a70cb9021630f8002805b000c1c683f30416000c0e180950cc6419c016838d052e0e2400a8a57010a1ab444840858416070c04a866320ce295c00a853509822c5c043882d064a02bc10091b3237216d480283f1064613243698edf014202145f18bdb0ab62f7a042c085182630646068c0108fe18b41cb8118810b084c04281b50c6100b61c68389002a295c01191b30059025610584a704ba))) (q (q (ReplayFast.packedGroup 6 0x127c14b849d001a006c25e80d100f2004c30a86170a7a01b40728087017e026c2b58f910e520e2c38b838d0a8221dc43c887d01763efc0028fad0c4222ec37e80b104e23e7485986dd029a302c1948c41099e221a00cc7170085004e03c8012801f0344010800f003e49fa00bc74301a600ba007c00f0042002c063827101a249fc03182e90d4a0392007c06b00170084057800f0b6219a400b80d10066005403c801900560204038823904aa006c0ed822905a602a4005802300cd006605780d10042003c334801500f200cc25e80170b5200d479980190bd6076c038801b004a00b435e8023055100b612a91730085009617a8056803308e40e686bd22e6007200bc021001e19a400684b9015e131c0eb8090801f034425e80af098e02446a680250042003401a8663097248c498d80911a9a055400c8017001e029c0f681cd0a7a17ea00cc0911a9a05542cb918101e214f47be85fb0e220062012c0710102131c6a68021004a198c11c40258562131c010800d015e009433180f509720954162822b015200b40228091051e0b5c7c0402d8fd2251a012c4c70c3d00860168021007a008401a802502fa1ac4134402182fa00b40128021098e034411c803f034e095401c801703d900e611e85ab117d00b601080bd098e069a012c17d093e009405180c9009601ba012c49f02fa02bc047804b005a032401280c5013e00ec07f8038806b131c01b402d82fa127c01f80c9002e00b40f6807a804305f401a8021011e01bc24f8557008100ee12a849b048a097c71f84c701a200dc22982af0d6e01f2010c0af006a023c4708239121a155c2638020806b131c131402d815e03244798020802700dc06f80bf002644fa014c0350211009e1c580ba8047017c0f6401180c20554045400d801a00c40084019848e1504389820e8023005400680a100d2014c0088891006e1af400e4011806e0034050805b00d2009c02980110102008a008c053001a01a401b80af004e016c0508011003200a487b805480530c24169830e80331ac404a401180321af4571801106562d9c592821515cd008e35e80198d4e00445d0855f15e900460b29218801b02b4029800d00220134184401181064e440e6400d805a01d4029800d005200ec2f4843d0172004437886e300320ecc8a28023137500ee0068053005a0bec1d583b100ea02bc0488f811a9900a603a800d005a014c24b8493053e02bc35e803701e6023411d83ab07660ec47e18d4c8033033404686f106c500360068011003202b403a80530052030400f81b0805301d401b8053047e16ac2d9843d09360a7c0fb80aa801b02b403a803700a600a4006804d008e07dc01d823f244e16cc11c86bd00a2005201dc081009100a60298083011202b4016807500a6020435e80a5047e16ac05b886f011a00dc0148f1104750086010800f002e00ec04840ad801e020c00b8075006e014c056849b053e02bc0e681f70d7a029c00a81ed0cfa01e407d8bc2807700ec6a640ad802e10f42d48f6f010601d401b8053012a0204055c6bd002a07b4028c1ff003900b602880af010602540cb807100361af400a8079005a0aa2052c43d01960c240408514812b014c044c29f01ed020e2f280e280eb3e6c02984c70982039c03a808301ee1974356843d001a003c02680470612022414782d301e1020e03a80e70982131c35e8081010a0034007804d008e03c4141407581ce1304263805301061ad435e801500f202140268309015a01d2042d103015501d60e4801b0b220034007804700a20aa42f480b909a215ec099801b011a02a403a90430e960b8a041c09501ce1304263859100a603dc32e869d087a02e4006800f009a011c02884d10af603c417c83090d62489c187808320860eb4042938101190216042809b014a03bc3b98cd481ef08e40e1804d21f9025604080e70982131c00d8053084e005403c87ad016a037c2ba8095109a214442a8849210a40ec22b804f01aa14ac4bf809c812b11e442d8095091501d65f3833317a1015602a84e080a71ffc1c683f300a6417c2bd807481e70e34048405381a217b402983d9016d010e0218c168003000419f40ef80020dca075c0010ce903a600088c281bf00044f540bf800227ba05dc00113c102d600089e8816300044f6409d8002262204dc00113e5021e00088ec80cb0004474405780022752027c001136900ce2f081f6805b05c493f40238756081a000c057098e0004011845904a2006c02b80010af614b4011808d07a6013c2ce40018046023400083d300fd0006027802d00ae1304011808d0002019406f803314f2039c09380b5035607045088b4f16ae03c44bf40658046015c06f80be809f008c02b85990f261e9408f402d805a00ce02b80e70046015c06f80ea805b015c073802d00660d44844897e8067015c018802d0a6e02c4011808d024e015c00082592412037c0de842914e900b6027802380ae039c1c68022805716a42d680e8804701c400d80ef002a00cc378802b0e360204038801b0136005402b87ad06b2008c01683cd045202ca019c001010e015c3d68065006601e435682a880cb020404d80570f5a14d4392809d105a041c018402b80ae130401584c70002265453a8a7901760192077c57100ad03ae000808681333e7c0594087836a265202bc08725a6) (ReplayFast.packedGroup 4 0xe01b80db000a021c03280b5006e130406f8793015e026c00580d501de037406b80d90102013c4bf809d001a14ac0618003003615d400480b10852255416680cf09ba048c08e867100b900360188036801700dc0188005006e130406f80b508f21e4c81d800b220602c2005c855085214942ee807e8013001401b87930de24e0460a8139010900060028193016a11e405f85690b1200dc05d809b00021bf4003801b0e523f9c0a288cd119e13dc27c885910da06547d7400580e202bc005801501a201e42638037003a0014012849f0036002400c8c1c801302bc0058021018e007400a8005097a131c068801b002600dc0128059093a00346a6806325ae004401486a5001e005c1388009263600ac2b181370072015c82881eb19c500a601b802501da00ec0074013802a184c009401d898e002c0108071006a09ec02c8015093a031c00680af003a03440f6806302ae017c25e86bd01021aec014803b001e353201dc02b026e01b401c401d8016008401a827b00b202bc0688081002a01e435e86bb15ea2bdc00e853d1ee100e602b80ef01c202c406f921701350036010800c802f0e4400b4033930a02ca017c39101d100b68a380b280570e4405440238a8602ca00fca5b0165003e8f280b2800b01c405780210016003c2638091006e)) (q (ReplayFast.packedGroup 3 0x13e43da8faf02f20354039400d800a002404d80b5000602bc00380df001602ec2768057000200cc027400b800a02d400380df0012026c00180af0016015c077920310b22334006800f005e0262007c0050012026c00380df016a000c05780970679003604d80570cee013c0758502801704ac2058fb317d60e2c1f94007898202bc0488093098202fc057800d0366013c00380050006024c05a84c1017e47bc43b8fad0012002c04d400d800a000c04980b5098202fc8f788771f5a002404d8d4d005a002e7ce8026800f001400184c1017e02d48f788771f5a015c004809b000e006c0f380990175002603680db07e5) (q (ReplayFast.packedGroup 2 0x37c00580bb09da015c0078023013a01dc00f80d509520032007c005000200c400380df016a002404d800b0176000c7ce88cd10b240ec05780fb01fe0bb4006c8650161000600280b50012026c00180af000e037c00580bb0dfa11e42c680bf000215a40278097001a3e741f688c9119a06ec874885909ee) (ReplayFast.packedGroup 1 0x28003015e002405a809b000e037c00580bb0002025c018800d009e48f47d2400d800a000401880af016a002404d8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29294 : (runProg 6 (evenMask 217) (s29294,get4 s29294 0) p29294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h72 h78 h84 h92 h96 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z986 u84 84),(R Z5173 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1610,Z6806,Z1610,Z1610⟩,⟨(R u113 Z2603 113),Z7536,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z165,Z3765,Z165,Z165⟩,⟨Z1136,(R (R Z5588 u32 32) u96 96),Z1136,Z1136⟩,⟨Z1939,Z6960,Z1939,Z1939⟩,⟨(R u120 Z2815 120),Z7685,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z359,(R (R Z4430 u32 32) u96 96),Z359,Z359⟩,⟨(R (R Z1226 u32 32) u56 56),Z6056,(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R u43 Z2222 43),Z7141,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u109 Z657 109),(R Z4892 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1395 92),Z6582,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2360 109),Z7409,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3569,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,(R (R Z5272 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6831,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2654 u56 56) u60 60),Z7576,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z225 65),Z3821,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1153,(R (R Z5670 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1988,Z6984,Z1988,Z1988⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7728,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z472,(R (R Z4733 u72 72) u78 78),Z472,Z472⟩,⟨Z1305,Z6296,Z1305,Z1305⟩,⟨(R u107 Z2241 107),Z7202,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z5014 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1495,Z6686,Z1495,Z1495⟩,⟨(R u49 Z2491 49),Z7432,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R (R Z5373 u32 32) u84 84) u96 96),Z1095,Z1095⟩,⟨Z1782,Z6879,Z1782,Z1782⟩,⟨Z2742,Z7617,Z2742,Z2742⟩⟩,⟨⟨Z272,Z3878,Z272,Z272⟩,⟨Z1175,(R (R Z5761 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u120 (R u104 Z2083 104) 120),Z7021,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,⟨Z2893,Z7791,Z2893,Z2893⟩⟩,⟨⟨Z509,(R (R Z4767 u72 72) u78 78),Z509,Z509⟩,⟨(R u92 Z1334 92),Z6356,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u45 Z2300 45),Z7234,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3153⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5080 u78 78) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1519,Z6739,Z1519,Z1519⟩,⟨(R u113 Z2519 113),Z7467,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,(R (R Z5466 u32 32) u96 96),Z1111,Z1111⟩,⟨(R u104 Z1870 104),Z6934,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u120 Z2775 120),Z7656,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z320,(R (R (R Z4012 u32 32) u72 72) u96 96),Z320,Z320⟩,⟨Z1193,Z5970,Z1193,Z1193⟩,⟨Z2178,Z7081,Z2178,Z2178⟩,(R u124 Z2973 124)⟩,⟨⟨(R u107 Z557 107),(R Z4824 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1353,Z6458,Z1353,Z1353⟩,⟨(R u109 Z2326 109),Z7276,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3203⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5128 u32 32) u78 78) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6784,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u113 Z2552 113),Z7499,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z993,(R Z5196 u84 84),Z993,Z993⟩,⟨Z1614,Z6815,Z1614,Z1614⟩,⟨(R u113 Z2613 113),Z7551,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z182,Z3793,Z182,Z182⟩,⟨Z1141,(R (R Z5610 u32 32) u96 96),Z1141,Z1141⟩,⟨Z1962,Z6967,Z1962,Z1962⟩,⟨(R u120 Z2819 120),Z7700,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4514 u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1255,Z6100,Z1255,Z1255⟩,⟨(R u107 Z2228 107),Z7157,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z6594,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7416,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R Z5328 u84 84),Z1070,Z1070⟩,⟨Z1742,Z6848,Z1742,Z1742⟩,⟨(R u49 Z2682 49),Z7584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1157,(R (R Z5710 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2018 u40 40),Z7001,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u120 (R u104 Z2876 104) 120),Z7771,(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩⟩,⟨⟨Z480,(R Z4749 u72 72),Z480,Z480⟩,⟨Z1313,Z6306,Z1313,Z1313⟩,⟨(R u43 Z2247 43),Z7212,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 Z778 16),(R (R Z5020 u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1499,Z6713,Z1499,Z1499⟩,⟨(R u113 Z2506 113),Z7439,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1099,(R (R (R Z5377 u32 32) u84 84) u96 96),Z1099,Z1099⟩,⟨(R u107 Z1819 107),Z6889,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2757 u56 56),Z7626,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3882,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1179,(R (R Z5767 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u120 (R u104 Z2092 104) 120),Z7031,(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,⟨(R u113 Z2924 113),Z7796,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4774 u32 32) u72 72) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1338,Z6384,Z1338,Z1338⟩,⟨(R u45 Z2312 45),Z7240,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3171⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5087 u78 78) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1527,Z6751,Z1527,Z1527⟩,⟨(R u49 Z2524 49),Z7480,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1115,(R (R Z5472 u32 32) u96 96),Z1115,Z1115⟩,⟨Z1878,Z6942,Z1878,Z1878⟩,⟨Z2779,Z7663,Z2779,Z2779⟩⟩,⟨⟨Z344,(R (R (R Z4149 u32 32) u78 78) u96 96),Z344,Z344⟩,⟨Z1197,Z5984,Z1197,Z1197⟩,⟨Z2200,Z7095,Z2200,Z2200⟩,(R u124 Z2984 124)⟩,⟨⟨(R u16 Z576 16),(R Z4848 u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1374,Z6476,Z1374,Z1374⟩,⟨(R u45 Z2331 45),Z7287,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3208⟩,⟨⟨Z936,(R (R (R Z5149 u32 32) u78 78) u96 96),Z936,Z936⟩,⟨Z1583,Z6790,Z1583,Z1583⟩,⟨(R u113 Z2556 113),Z7507,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R (R Z5225 u32 32) u96 96),Z1001,Z1001⟩,⟨Z1618,Z6821,Z1618,Z1618⟩,⟨Z2626,Z7563,Z2626,Z2626⟩⟩,⟨⟨(R Z191 u84 84),Z3800,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1145,(R (R Z5616 u32 32) u96 96),Z1145,Z1145⟩,⟨(R Z1969 u40 40),Z6973,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u120 Z2823 120),Z7704,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4568 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1280,Z6160,Z1280,Z1280⟩,⟨(R u107 Z2233 107),Z7191,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨Z696,(R Z4951 u84 84),Z696,Z696⟩,⟨Z1466,Z6599,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7422,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R Z5339 u84 84),Z1077,Z1077⟩,⟨Z1756,Z6853,Z1756,Z1756⟩,⟨(R u113 Z2712 113),Z7601,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1161,(R (R Z5716 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u104 Z2029 104),Z7006,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R u120 (R u104 Z2880 104) 120),Z7777,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z489,(R (R Z4753 u72 72) u78 78),Z489,Z489⟩,⟨Z1317,Z6330,Z1317,Z1317⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7220,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u16 Z784 16),(R (R Z5057 u78 78) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1509,Z6722,Z1509,Z1509⟩,⟨(R u113 Z2510 113),Z7453,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5385 u84 84),Z1103,Z1103⟩,⟨Z1837,Z6903,Z1837,Z1837⟩,⟨(R u120 Z2762 120),Z7636,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1185,(R (R Z5773 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7039,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,Z7846,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4794 u72 72) u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1344 92),Z6414,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2316 109),Z7257,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3180⟩,⟨⟨Z906,(R Z5096 u78 78),Z906,Z906⟩,⟨Z1537,Z6760,Z1537,Z1537⟩,⟨(R u49 Z2528 49),Z7484,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3378⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨Z1127,(R (R Z5532 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u104 Z1882 104),Z6947,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2801,Z7671,Z2801,Z2801⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4214 u32 32) u96 96),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1202,Z6010,Z1202,Z1202⟩,⟨Z2204,Z7110,Z2204,Z2204⟩,(R u124 Z2988 124)⟩,⟨⟨(R u92 Z605 92),(R (R (R Z4861 u32 32) u72 72) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1383 u28 28),Z6498,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2335 45),Z7292,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3216⟩,⟨⟨Z959,(R (R (R Z5155 u32 32) u78 78) u96 96),Z959,Z959⟩,⟨Z1587,Z6794,Z1587,Z1587⟩,⟨Z2575,Z7514,Z2575,Z2575⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1010 u28 28),(R (R Z5268 u32 32) u96 96),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z1622 u96 96),Z6826,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7569,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1149,(R (R Z5663 u32 32) u96 96),Z1149,Z1149⟩,⟨(R u104 Z1981 104),Z6978,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u120 Z2867 120),Z7711,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z455,(R (R Z4572 u32 32) u96 96),Z455,Z455⟩,⟨Z1293,Z6190,Z1293,Z1293⟩,⟨(R u107 Z2237 107),Z7197,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3092 124)⟩,⟨⟨Z750,(R (R Z4992 u32 32) u96 96),Z750,Z750⟩,⟨Z1477,Z6626,Z1477,Z1477⟩,⟨Z2435,Z7427,Z2435,Z2435⟩,(R (R (R Z3290 u32 32) u56 56) u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1090,(R (R (R Z5353 u32 32) u84 84) u96 96),Z1090,Z1090⟩,⟨Z1778,Z6860,Z1778,Z1778⟩,⟨(R u113 Z2725 113),Z7607,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1166,(R (R Z5755 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2048,Z7015,Z2048,Z2048⟩,⟨(R u120 Z2884 120),Z7787,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z505,(R (R Z4760 u72 72) u78 78),Z505,Z505⟩,⟨Z1327,Z6338,Z1327,Z1327⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7226,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z792 16),(R (R Z5074 u78 78) u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1515,Z6727,Z1515,Z1515⟩,⟨(R u113 Z2515 113),Z7458,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,(R (R Z5444 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z1862 u40 40),Z6913,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u120 Z2771 120),Z7642,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z307,(R (R Z3979 u72 72) u78 78),Z307,Z307⟩,⟨Z1189,(R (R Z5781 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2155,Z7069,Z2155,Z2155⟩,⟨Z2963,Z7851,Z2963,Z2963⟩⟩,⟨⟨(R u107 Z548 107),(R Z4814 u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1348 92),Z6434,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2322 109),Z7263,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3184⟩,⟨⟨Z927,(R Z5108 u78 78),Z927,Z927⟩,⟨Z1552,Z6779,Z1552,Z1552⟩,⟨(R u49 Z2532 49),Z7489,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3388⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,⟨Z1132,(R (R Z5545 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u45 Z1892 45),Z6954,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2809 u56 56),Z7680,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z354,(R (R (R Z4276 u32 32) u84 84) u96 96),Z354,Z354⟩,⟨(R Z1222 u32 32),Z6042,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u43 Z2212 43),Z7119,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2992⟩,⟨⟨Z618,(R (R (R Z4867 u32 32) u72 72) u96 96),Z618,Z618⟩,⟨(R u92 Z1389 92),Z6532,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2339 45),Z7402,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3235⟩,⟨⟨Z982,(R Z5166 u78 78),Z982,Z982⟩,⟨Z1591,Z6801,Z1591,Z1591⟩,⟨(R u49 Z2588 49),Z7531,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,(R Z5181 u78 78),Z988,Z988⟩,⟨Z1611,Z6809,Z1611,Z1611⟩,⟨(R u113 Z2604 113),Z7537,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z166,Z3769,Z166,Z166⟩,⟨Z1138,(R (R Z5598 u32 32) u96 96),Z1138,Z1138⟩,⟨Z1943,Z6962,Z1943,Z1943⟩,⟨(R u120 Z2816 120),Z7686,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4432 u32 32) u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R Z1227 u32 32) u56 56),Z6066,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u43 Z2224 43),Z7142,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u109 Z659 109),(R Z4896 u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1397,Z6584,Z1397,Z1397⟩,⟨(R u109 Z2361 109),Z7410,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1065,(R (R Z5275 u32 32) u96 96),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6834,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7577,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,(R (R Z5671 u32 32) u96 96),Z1154,Z1154⟩,⟨Z1994,Z6987,Z1994,Z1994⟩,⟨(R u120 Z2873 120),Z7729,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z474,(R (R Z4735 u72 72) u84 84),Z474,Z474⟩,⟨Z1306,Z6298,Z1306,Z1306⟩,⟨(R u43 Z2243 43),Z7203,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R Z774 u80 80),(R (R Z5015 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1496,Z6688,Z1496,Z1496⟩,⟨(R u49 Z2495 49),Z7433,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1096,Z1096⟩,⟨(R u43 Z1789 43),Z6880,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2754,Z7623,Z2754,Z2754⟩⟩,⟨⟨Z273,Z3879,Z273,Z273⟩,⟨Z1176,(R (R Z5762 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u104 Z2086 104),Z7027,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u49 Z2902 49),Z7792,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4768 u72 72) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1335 92),Z6366,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2309 45),Z7236,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3158⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5081 u78 78) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1524,Z6747,Z1524,Z1524⟩,⟨(R u113 Z2521 113),Z7470,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1112,(R (R Z5467 u32 32) u96 96),Z1112,Z1112⟩,⟨(R u104 Z1874 104),Z6937,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u120 Z2776 120),Z7657,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z321,(R (R Z4082 u32 32) u96 96),Z321,Z321⟩,⟨Z1194,Z5972,Z1194,Z1194⟩,⟨Z2180,Z7083,Z2180,Z2180⟩,(R u124 Z2975 124)⟩,⟨⟨(R u107 Z558 107),(R Z4825 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1358,Z6460,Z1358,Z1358⟩,⟨(R u109 Z2327 109),Z7277,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3205⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5138 u32 32) u78 78) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6786,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2553 113),Z7500,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R (R (R Z5198 u32 32) u84 84) u96 96),Z995,Z995⟩,⟨Z1615,Z6816,Z1615,Z1615⟩,⟨(R u113 Z2614 113),Z7558,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3794,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1142,(R (R Z5611 u32 32) u96 96),Z1142,Z1142⟩,⟨(R Z1964 u40 40),Z6969,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u120 Z2820 120),Z7701,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4516 u32 32) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1275,Z6118,Z1275,Z1275⟩,⟨(R u107 Z2229 107),Z7169,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u16 Z682 16),(R (R Z4927 u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6596,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7418,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3260⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z1071,(R (R (R Z5330 u32 32) u84 84) u96 96),Z1071,Z1071⟩,⟨Z1748,Z6849,Z1748,Z1748⟩,⟨(R u49 Z2688 49),Z7597,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3840,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1158,(R (R Z5711 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2020 u40 40),Z7002,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u120 Z2877 120),Z7772,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z483,(R Z4750 u72 72),Z483,Z483⟩,⟨Z1314,Z6314,Z1314,Z1314⟩,⟨(R u43 Z2251 43),Z7213,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u16 Z779 16),Z5023,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1503,Z6716,Z1503,Z1503⟩,⟨(R u113 Z2507 113),Z7440,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1100,(R (R (R Z5380 u32 32) u84 84) u96 96),Z1100,Z1100⟩,⟨(R u107 Z1827 107),Z6890,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2758 u56 56),Z7627,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3883,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1180,(R (R Z5768 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u104 (R Z2097 u72 72) 104),Z7032,(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨(R u113 Z2928 113),Z7811,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4783 u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1340,Z6400,Z1340,Z1340⟩,⟨(R u109 Z2313 109),Z7244,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3173⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5089 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1528,Z6752,Z1528,Z1528⟩,⟨(R u49 Z2525 49),Z7481,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,Z5473,Z1122,Z1122⟩,⟨Z1879,Z6943,Z1879,Z1879⟩,⟨Z2780,Z7664,Z2780,Z2780⟩⟩,⟨⟨Z346,(R (R (R Z4150 u32 32) u78 78) u96 96),Z346,Z346⟩,⟨Z1198,Z5993,Z1198,Z1198⟩,⟨Z2201,Z7098,Z2201,Z2201⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4849 u32 32) u72 72) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1377,Z6478,Z1377,Z1377⟩,⟨(R u45 Z2332 45),Z7288,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3209⟩,⟨⟨Z941,(R (R (R Z5150 u32 32) u78 78) u96 96),Z941,Z941⟩,⟨Z1584,Z6791,Z1584,Z1584⟩,⟨(R u113 Z2557 113),Z7509,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,(R (R Z5237 u32 32) u96 96),Z1002,Z1002⟩,⟨(R Z1619 u96 96),Z6822,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2628,Z7564,Z2628,Z2628⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3810,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1146,Z5626,Z1146,Z1146⟩,⟨(R u104 Z1970 104),Z6974,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2828,Z7705,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4569 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1281,Z6168,Z1281,Z1281⟩,⟨(R u107 Z2234 107),Z7193,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z724,(R (R Z4956 u32 32) u96 96),Z724,Z724⟩,⟨Z1467,Z6600,Z1467,Z1467⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7423,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3604,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R (R Z5342 u32 32) u84 84) u96 96),Z1082,Z1082⟩,⟨Z1768,Z6854,Z1768,Z1768⟩,⟨(R u113 Z2713 113),Z7602,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z261,Z3861,Z261,Z261⟩,⟨Z1162,Z5741,Z1162,Z1162⟩,⟨(R u104 Z2032 104),Z7007,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u120 Z2881 120),Z7778,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z495,(R (R Z4754 u72 72) u78 78),Z495,Z495⟩,⟨Z1324,Z6332,Z1324,Z1324⟩,⟨(R u107 Z2272 107),Z7222,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u16 Z786 16),(R Z5059 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1510,Z6723,Z1510,Z1510⟩,⟨(R u113 Z2511 113),Z7454,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,(R Z5389 u84 84),Z1104,Z1104⟩,⟨Z1853,Z6905,Z1853,Z1853⟩,⟨(R u120 Z2763 120),Z7638,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3887,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1186,(R (R Z5774 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7044,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,Z7847,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4797 u72 72) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1345 92),Z6418,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2317 109),Z7258,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3181⟩,⟨⟨Z907,(R Z5104 u78 78),Z907,Z907⟩,⟨Z1538,Z6761,Z1538,Z1538⟩,⟨(R u49 Z2529 49),Z7485,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3380⟩⟩,⟨⟨⟨Z147,Z3741,Z147,Z147⟩,⟨Z1128,(R (R Z5542 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1883,Z6948,Z1883,Z1883⟩,⟨Z2804,Z7672,Z2804,Z2804⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4216 u32 32) u96 96),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1204,Z6012,Z1204,Z1204⟩,⟨Z2205,Z7111,Z2205,Z2205⟩,Z2989⟩,⟨⟨(R u92 Z607 92),(R (R (R Z4862 u32 32) u72 72) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1385 u28 28),Z6514,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2336 45),Z7398,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3220⟩,⟨⟨Z960,(R (R (R Z5156 u32 32) u78 78) u96 96),Z960,Z960⟩,⟨Z1588,Z6795,Z1588,Z1588⟩,⟨(R u49 Z2576 49),Z7517,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1011 u28 28),(R (R Z5269 u32 32) u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R Z1623 u96 96),Z6827,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7570,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1150,(R (R Z5664 u32 32) u96 96),Z1150,Z1150⟩,⟨(R u104 Z1982 104),Z6980,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u120 Z2868 120),Z7724,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z459,(R (R Z4582 u32 32) u96 96),Z459,Z459⟩,⟨Z1301,Z6198,Z1301,Z1301⟩,⟨(R u107 Z2238 107),Z7198,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨Z764,(R (R Z5002 u32 32) u96 96),Z764,Z764⟩,⟨Z1489,Z6628,Z1489,Z1489⟩,⟨(R Z2456 u40 40),Z7429,(R Z2456 u40 40),(R Z2456 u40 40)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1091,(R Z5362 u84 84),Z1091,Z1091⟩,⟨Z1779,Z6874,Z1779,Z1779⟩,⟨(R u113 Z2726 113),Z7608,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z268,Z3874,Z268,Z268⟩,⟨Z1167,(R (R Z5756 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u104 Z2076 104),Z7018,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u120 (R u104 Z2885 104) 120),Z7788,(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4761 u72 72) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1329 u28 28),Z6346,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u107 Z2277 107),Z7227,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u16 Z795 16),(R (R Z5075 u78 78) u84 84),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1516,Z6728,Z1516,Z1516⟩,⟨(R u113 Z2516 113),Z7459,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R (R Z5454 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u104 Z1864 104),Z6916,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u120 Z2772 120),Z7652,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z308,(R (R (R Z4009 u32 32) u72 72) u96 96),Z308,Z308⟩,⟨Z1190,(R (R Z5782 u32 32) u96 96),Z1190,Z1190⟩,⟨Z2175,Z7071,Z2175,Z2175⟩,Z2964⟩,⟨⟨(R u107 Z551 107),(R Z4815 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1349 92),Z6438,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2323 109),Z7264,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3191⟩,⟨⟨Z928,(R Z5110 u78 78),Z928,Z928⟩,⟨Z1554,Z6780,Z1554,Z1554⟩,⟨(R u113 Z2549 113),Z7490,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3392⟩⟩,⟨⟨⟨Z161,Z3761,Z161,Z161⟩,⟨Z1133,(R (R Z5546 u32 32) u96 96),Z1133,Z1133⟩,⟨(R u109 Z1918 109),Z6957,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2810 u56 56),Z7681,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 Z355 16),Z4379,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R Z1223 u32 32) u56 56),Z6044,(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨(R u43 Z2213 43),Z7137,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2997⟩,⟨⟨(R u45 Z622 45),(R Z4871 u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1390 92),Z6572,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2356 109),Z7403,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3236⟩,⟨⟨(R Z983 u84 84),(R Z5167 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1592,Z6802,Z1592,Z1592⟩,⟨(R u49 Z2590 49),Z7532,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,(R Z5185 u78 78),Z990,Z990⟩,⟨Z1612,Z6810,Z1612,Z1612⟩,⟨(R u113 Z2605 113),Z7538,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z167,Z3773,Z167,Z167⟩,⟨Z1139,(R (R Z5608 u32 32) u96 96),Z1139,Z1139⟩,⟨Z1949,Z6963,Z1949,Z1949⟩,⟨(R u120 Z2817 120),Z7687,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4474 u32 32) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u120 Z1231 120),Z6068,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u43 Z2225 43),Z7144,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u109 Z660 109),(R Z4903 u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1412,Z6586,Z1412,Z1412⟩,⟨(R u109 Z2363 109),Z7411,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,(R (R Z5276 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6837,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7579,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3824,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,(R (R Z5708 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1996,Z6989,Z1996,Z1996⟩,⟨(R u120 (R u104 Z2874 104) 120),Z7732,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z475,(R (R (R Z4741 u32 32) u72 72) u96 96),Z475,Z475⟩,⟨Z1307,Z6302,Z1307,Z1307⟩,⟨(R u43 Z2244 43),Z7206,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3099 124)⟩,⟨⟨(R Z775 u80 80),(R (R Z5016 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1497,Z6708,Z1497,Z1497⟩,⟨(R u49 Z2499 49),Z7435,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1097,(R (R (R Z5375 u32 32) u84 84) u96 96),Z1097,Z1097⟩,⟨(R u107 Z1815 107),Z6882,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2755 u56 56),Z7624,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨Z1177,(R (R Z5763 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u120 (R u104 Z2087 104) 120),Z7029,(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,⟨Z2916,Z7793,Z2916,Z2916⟩⟩,⟨⟨(R Z511 u78 78),(R Z4770 u72 72),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1336 92),Z6368,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2310 45),Z7237,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3160⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5083 u78 78) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1525,Z6749,Z1525,Z1525⟩,⟨Z2522,Z7471,Z2522,Z2522⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,(R (R Z5468 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u104 Z1875 104),Z6938,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2777,Z7658,Z2777,Z2777⟩⟩,⟨⟨Z340,(R (R Z4084 u32 32) u96 96),Z340,Z340⟩,⟨Z1195,Z5978,Z1195,Z1195⟩,⟨Z2196,Z7086,Z2196,Z2196⟩,(R u124 Z2976 124)⟩,⟨⟨Z559,(R (R (R Z4828 u32 32) u72 72) u96 96),Z559,Z559⟩,⟨Z1360,Z6464,Z1360,Z1360⟩,⟨(R u109 Z2328 109),Z7284,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3206⟩,⟨⟨(R Z933 u84 84),(R Z5142 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6788,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2554 113),Z7501,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,(R Z5207 u84 84),Z996,Z996⟩,⟨Z1616,Z6818,Z1616,Z1616⟩,⟨(R u113 Z2616 113),Z7559,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3795,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1143,(R (R Z5612 u32 32) u96 96),Z1143,Z1143⟩,⟨(R Z1965 u40 40),Z6970,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u120 Z2821 120),Z7702,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4560 u32 32) u96 96),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1278,Z6124,Z1278,Z1278⟩,⟨(R u107 Z2230 107),Z7188,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u16 Z683 16),(R (R (R Z4942 u32 32) u84 84) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z6597,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7419,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z5335 u84 84),Z1072,Z1072⟩,⟨Z1754,Z6851,Z1754,Z1754⟩,⟨(R u49 Z2694 49),Z7598,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1159,(R (R Z5712 u32 32) u96 96),Z1159,Z1159⟩,⟨(R Z2021 u40 40),Z7004,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7773,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z484,(R (R Z4751 u72 72) u78 78),Z484,Z484⟩,⟨Z1315,Z6316,Z1315,Z1315⟩,⟨(R u107 Z2269 107),Z7214,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z781 16),Z5024,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1506,Z6717,Z1506,Z1506⟩,⟨(R u113 Z2508 113),Z7442,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,(R (R (R Z5381 u32 32) u84 84) u96 96),Z1101,Z1101⟩,⟨(R u107 Z1830 107),Z6892,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2759,Z7629,Z2759,Z2759⟩⟩,⟨⟨(R Z296 u72 72),Z3884,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1181,(R (R Z5769 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7033,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),Z7831,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4785 u72 72) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1342,Z6402,Z1342,Z1342⟩,⟨(R u109 Z2314 109),Z7246,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3176⟩,⟨⟨Z883,(R (R (R Z5092 u32 32) u78 78) u96 96),Z883,Z883⟩,⟨Z1529,Z6753,Z1529,Z1529⟩,⟨(R u49 Z2526 49),Z7482,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1124,(R (R Z5511 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u104 Z1880 104),Z6944,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2785,Z7666,Z2785,Z2785⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4151 u32 32) u78 78) u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1200,Z5994,Z1200,Z1200⟩,⟨Z2202,Z7102,Z2202,Z2202⟩,(R u124 Z2986 124)⟩,⟨⟨(R u92 Z594 92),(R (R (R Z4859 u32 32) u72 72) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1381 u28 28),Z6480,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2333 45),Z7289,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3210⟩,⟨⟨Z957,(R (R (R Z5151 u32 32) u78 78) u96 96),Z957,Z957⟩,⟨Z1585,Z6792,Z1585,Z1585⟩,⟨(R u113 Z2558 113),Z7510,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R (R Z5248 u32 32) u96 96),Z1005,Z1005⟩,⟨(R Z1620 u96 96),Z6824,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨Z2638,Z7566,Z2638,Z2638⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3811,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1147,Z5641,Z1147,Z1147⟩,⟨(R u104 Z1973 104),Z6975,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2831,Z7707,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4570 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,Z6174,Z1287,Z1287⟩,⟨(R u107 Z2235 107),Z7194,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u16 Z726 16),(R (R Z4969 u32 32) u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1468,Z6612,Z1468,Z1468⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7425,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3606,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1083,(R Z5343 u84 84),Z1083,Z1083⟩,⟨Z1774,Z6855,Z1774,Z1774⟩,⟨(R u113 Z2714 113),Z7603,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z262,Z3866,Z262,Z262⟩,⟨Z1163,(R (R Z5753 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2035,Z7008,Z2035,Z2035⟩,⟨(R u120 (R u104 Z2882 104) 120),Z7779,(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩⟩,⟨⟨Z500,(R (R (R (R Z4758 u32 32) u72 72) u78 78) u96 96),Z500,Z500⟩,⟨Z1325,Z6334,Z1325,Z1325⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7223,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u16 Z788 16),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1513,Z6724,Z1513,Z1513⟩,⟨(R u113 Z2512 113),Z7456,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3321⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z1105,(R Z5391 u84 84),Z1105,Z1105⟩,⟨(R Z1858 u40 40),Z6908,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u120 Z2764 120),Z7640,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z300,Z3888,Z300,Z300⟩,⟨Z1187,(R (R Z5777 u32 32) u96 96),Z1187,Z1187⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7050,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2952,Z7848,Z2952,Z2952⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4798 u72 72) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1346 92),Z6422,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 Z2320 109),Z7260,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3182⟩,⟨⟨Z908,(R (R (R Z5105 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨Z1539,Z6762,Z1539,Z1539⟩,⟨(R u49 Z2530 49),Z7487,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3382⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨Z1130,(R (R Z5543 u32 32) u96 96),Z1130,Z1130⟩,⟨Z1887,Z6950,Z1887,Z1887⟩,⟨Z2805,Z7678,Z2805,Z2805⟩⟩,⟨⟨(R Z351 u72 72),(R Z4262 u84 84),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1207,Z6026,Z1207,Z1207⟩,⟨Z2206,Z7114,Z2206,Z2206⟩,Z2990⟩,⟨⟨(R u92 Z611 92),(R (R (R Z4863 u32 32) u72 72) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1387 92),Z6516,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2337 45),Z7399,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3232⟩,⟨⟨Z962,(R Z5157 u78 78),Z962,Z962⟩,⟨Z1589,Z6797,Z1589,Z1589⟩,⟨(R u49 Z2579 49),Z7519,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3557,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z5270 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1624,Z6828,Z1624,Z1624⟩,⟨(R Z2651 u56 56),Z7573,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z3818,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1151,(R (R Z5666 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u104 Z1984 104),Z6981,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z7725,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z463,(R (R Z4584 u32 32) u96 96),Z463,Z463⟩,⟨Z1302,Z6200,Z1302,Z1302⟩,⟨(R u107 Z2239 107),Z7200,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨Z767,(R (R Z5012 u32 32) u96 96),Z767,Z767⟩,⟨Z1493,Z6682,Z1493,Z1493⟩,⟨(R Z2484 u80 80),Z7430,(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1093,(R (R (R Z5363 u32 32) u84 84) u96 96),Z1093,Z1093⟩,⟨Z1780,Z6876,Z1780,Z1780⟩,⟨Z2731,Z7611,Z2731,Z2731⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z1168,(R (R Z5759 u32 32) u96 96),Z1168,Z1168⟩,⟨(R u120 (R u104 Z2078 104) 120),Z7019,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,⟨(R u120 (R u104 Z2886 104) 120),Z7789,(R u120 (R u104 Z2886 104) 120),(R u120 (R u104 Z2886 104) 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4763 u72 72) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1330 u28 28),Z6348,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7229,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1517,Z6730,Z1517,Z1517⟩,⟨(R u113 Z2517 113),Z7460,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1109,(R (R Z5464 u32 32) u96 96),Z1109,Z1109⟩,⟨Z1867,Z6932,Z1867,Z1867⟩,⟨(R u120 Z2773 120),Z7653,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z309,(R (R (R Z4010 u32 32) u72 72) u96 96),Z309,Z309⟩,⟨Z1191,(R (R Z5788 u32 32) u96 96),Z1191,Z1191⟩,⟨Z2176,Z7073,Z2176,Z2176⟩,Z2965⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4816 u32 32) u72 72) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1350,Z6442,Z1350,Z1350⟩,⟨(R u109 Z2324 109),Z7271,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3197⟩,⟨⟨Z929,(R Z5116 u78 78),Z929,Z929⟩,⟨Z1563,Z6781,Z1563,Z1563⟩,⟨(R u113 Z2550 113),Z7492,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3415⟩⟩,⟨⟨⟨Z162,Z3762,Z162,Z162⟩,⟨Z1134,(R (R Z5549 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u109 Z1924 109),Z6958,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2811 u56 56),Z7683,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z356,(R (R Z4382 u32 32) u96 96),Z356,Z356⟩,⟨(R Z1224 u56 56),Z6050,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2214 43),Z7138,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u45 Z628 45),(R Z4874 u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1391 92),Z6574,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2357 109),Z7406,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3237⟩,⟨⟨(R Z984 u84 84),(R Z5170 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1597 u32 32),Z6804,(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u49 Z2591 49),Z7534,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z992,(R Z5194 u84 84),Z992,Z992⟩,⟨Z1613,Z6814,Z1613,Z1613⟩,⟨(R u113 Z2612 113),Z7545,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z176,Z3774,Z176,Z176⟩,⟨Z1140,(R (R Z5609 u32 32) u96 96),Z1140,Z1140⟩,⟨Z1950,Z6964,Z1950,Z1950⟩,⟨(R u120 Z2818 120),Z7697,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z365,(R (R Z4476 u32 32) u96 96),Z365,Z365⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z6086,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u107 Z2226 107),Z7147,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 Z663 109),(R (R Z4905 u78 78) u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1442 92),Z6588,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R Z2381 u78 78),Z7414,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1068,(R (R (R Z5317 u32 32) u84 84) u96 96),Z1068,Z1068⟩,⟨Z1731,Z6838,Z1731,Z1731⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7583,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1156,(R (R Z5709 u32 32) u96 96),Z1156,Z1156⟩,⟨(R Z2017 u40 40),Z6991,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u120 Z2875 120),Z7769,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z478,(R Z4746 u72 72),Z478,Z478⟩,⟨Z1312,Z6304,Z1312,Z1312⟩,⟨(R u43 Z2246 43),Z7210,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3105⟩,⟨⟨Z776,(R (R Z5019 u32 32) u96 96),Z776,Z776⟩,⟨Z1498,Z6710,Z1498,Z1498⟩,⟨(R u49 Z2505 49),Z7436,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,(R (R (R Z5376 u32 32) u84 84) u96 96),Z1098,Z1098⟩,⟨(R u107 Z1818 107),Z6883,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2756 u56 56),Z7625,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1178,(R (R Z5766 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u120 (R u104 Z2089 104) 120),Z7030,(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,⟨(R u113 Z2921 113),Z7795,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,(R Z4772 u72 72),Z512,Z512⟩,⟨(R u92 Z1337 92),Z6372,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2311 45),Z7239,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3169⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5086 u78 78) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1526,Z6750,Z1526,Z1526⟩,⟨(R u49 Z2523 49),Z7479,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R (R Z5471 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u104 Z1876 104),Z6941,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2778,Z7659,Z2778,Z2778⟩⟩,⟨⟨Z343,(R Z4122 u78 78),Z343,Z343⟩,⟨Z1196,Z5982,Z1196,Z1196⟩,⟨Z2197,Z7091,Z2197,Z2197⟩,(R u124 Z2983 124)⟩,⟨⟨Z565,(R (R (R Z4839 u32 32) u72 72) u96 96),Z565,Z565⟩,⟨Z1371,Z6474,Z1371,Z1371⟩,⟨(R u45 Z2330 45),Z7286,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3207⟩,⟨⟨Z934,(R (R (R Z5148 u32 32) u78 78) u96 96),Z934,Z934⟩,⟨Z1572,Z6789,Z1572,Z1572⟩,⟨(R u113 Z2555 113),Z7503,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R (R Z5212 u32 32) u96 96),Z999,Z999⟩,⟨Z1617,Z6820,Z1617,Z1617⟩,⟨(R u113 Z2617 113),Z7560,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3799,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1144,(R (R Z5615 u32 32) u96 96),Z1144,Z1144⟩,⟨(R Z1966 u40 40),Z6971,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u120 Z2822 120),Z7703,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4564 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,Z6140,Z1279,Z1279⟩,⟨(R u107 Z2232 107),Z7190,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z688,(R Z4947 u84 84),Z688,Z688⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6598,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7420,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5338 u84 84),Z1076,Z1076⟩,⟨Z1755,Z6852,Z1755,Z1755⟩,⟨(R u113 Z2708 113),Z7600,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z3848,Z244,Z244⟩,⟨Z1160,(R (R Z5715 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u104 Z2026 104),Z7005,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R u120 Z2879 120),Z7775,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z485,(R (R (R Z4752 u72 72) u78 78) u84 84),Z485,Z485⟩,⟨Z1316,Z6320,Z1316,Z1316⟩,⟨(R u107 Z2270 107),Z7218,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u16 Z782 16),Z5030,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1507,Z6719,Z1507,Z1507⟩,⟨(R u113 Z2509 113),Z7443,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,(R Z5384 u84 84),Z1102,Z1102⟩,⟨Z1833,Z6900,Z1833,Z1833⟩,⟨(R Z2760 u56 56),Z7634,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3885,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1182,(R (R Z5772 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7036,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2937 113),Z7845,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z528 43),(R (R (R (R Z4789 u32 32) u72 72) u84 84) u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1343,Z6406,Z1343,Z1343⟩,⟨(R u109 Z2315 109),Z7247,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3179⟩,⟨⟨Z894,(R Z5094 u78 78),Z894,Z894⟩,⟨Z1536,Z6755,Z1536,Z1536⟩,⟨(R u49 Z2527 49),Z7483,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1126,(R (R Z5522 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u104 Z1881 104),Z6945,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2787,Z7669,Z2787,Z2787⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z4152 u32 32) u78 78) u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1201,Z5996,Z1201,Z1201⟩,⟨Z2203,Z7109,Z2203,Z2203⟩,(R u124 Z2987 124)⟩,⟨⟨(R u92 Z599 92),(R (R (R Z4860 u32 32) u72 72) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1382 u28 28),Z6484,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2334 45),Z7291,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3211⟩,⟨⟨Z958,(R (R (R Z5152 u32 32) u78 78) u96 96),Z958,Z958⟩,⟨Z1586,Z6793,Z1586,Z1586⟩,⟨Z2574,Z7513,Z2574,Z2574⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1008,(R (R Z5258 u32 32) u96 96),Z1008,Z1008⟩,⟨(R Z1621 u96 96),Z6825,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨Z2644,Z7567,Z2644,Z2644⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨Z1148,(R (R Z5653 u32 32) u96 96),Z1148,Z1148⟩,⟨(R u104 Z1980 104),Z6977,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2839,Z7708,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4571 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1292,Z6182,Z1292,Z1292⟩,⟨(R u107 Z2236 107),Z7195,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u16 Z732 16),(R (R Z4981 u32 32) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1471,Z6620,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7426,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R (R Z3289 u32 32) u56 56) u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1089,(R Z5346 u84 84),Z1089,Z1089⟩,⟨Z1775,Z6856,Z1775,Z1775⟩,⟨(R u113 Z2720 113),Z7604,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z263,Z3868,Z263,Z263⟩,⟨Z1164,(R (R Z5754 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2041,Z7012,Z2041,Z2041⟩,⟨(R u120 (R u104 Z2883 104) 120),Z7781,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z501,(R (R Z4759 u72 72) u78 78),Z501,Z501⟩,⟨Z1326,Z6336,Z1326,Z1326⟩,⟨(R u107 Z2275 107),Z7224,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z790 16),(R Z5066 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1514,Z6726,Z1514,Z1514⟩,⟨(R u113 Z2513 113),Z7457,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1106,(R (R Z5433 u32 32) u96 96),Z1106,Z1106⟩,⟨(R Z1859 u40 40),Z6912,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2769,Z7641,Z2769,Z2769⟩⟩,⟨⟨Z304,Z3889,Z304,Z304⟩,⟨Z1188,(R (R Z5778 u32 32) u96 96),Z1188,Z1188⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7068,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2953,Z7850,Z2953,Z2953⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4803 u32 32) u72 72) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1347 92),Z6430,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2321 109),Z7261,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3183⟩,⟨⟨Z926,(R Z5107 u78 78),Z926,Z926⟩,⟨(R Z1545 u32 32),Z6763,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u49 Z2531 49),Z7488,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3384⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,⟨Z1131,(R (R Z5544 u32 32) u96 96),Z1131,Z1131⟩,⟨Z1890,Z6952,Z1890,Z1890⟩,⟨Z2807,Z7679,Z2807,Z2807⟩⟩,⟨⟨Z352,(R (R (R Z4274 u32 32) u84 84) u96 96),Z352,Z352⟩,⟨Z1213,Z6028,Z1213,Z1213⟩,⟨(R u43 Z2210 43),Z7117,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2991⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4866 u32 32) u72 72) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1388 92),Z6530,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2338 45),Z7400,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3234⟩,⟨⟨Z980,(R Z5165 u78 78),Z980,Z980⟩,⟨Z1590,Z6799,Z1590,Z1590⟩,⟨(R u49 Z2586 49),Z7521,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,(R (R Z5271 u32 32) u96 96),Z1063,Z1063⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6830,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2653 u56 56) u60 60),Z7574,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3820,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1152,(R (R Z5667 u32 32) u96 96),Z1152,Z1152⟩,⟨(R u104 Z1985 104),Z6983,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u120 Z2870 120),Z7726,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z471,(R (R Z4588 u32 32) u96 96),Z471,Z471⟩,⟨Z1304,Z6232,Z1304,Z1304⟩,⟨(R u107 Z2240 107),Z7201,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R Z772 u80 80),(R (R Z5013 u32 32) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1494,Z6684,Z1494,Z1494⟩,⟨(R u49 Z2490 49),Z7431,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1094,(R Z5364 u84 84),Z1094,Z1094⟩,⟨Z1781,Z6877,Z1781,Z1781⟩,⟨Z2734,Z7614,Z2734,Z2734⟩⟩,⟨⟨Z271,Z3876,Z271,Z271⟩,⟨Z1173,(R (R Z5760 u32 32) u96 96),Z1173,Z1173⟩,⟨(R u120 (R u104 Z2081 104) 120),Z7020,(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,⟨(R u120 Z2888 120),Z7790,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4766 u72 72) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1333 u28 28),Z6350,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2299 45),Z7233,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5079 u78 78) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1518,Z6736,Z1518,Z1518⟩,⟨(R u113 Z2518 113),Z7464,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1110,(R (R Z5465 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u104 Z1869 104),Z6933,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u120 Z2774 120),Z7655,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z310,(R (R (R Z4011 u32 32) u72 72) u96 96),Z310,Z310⟩,⟨Z1192,Z5956,Z1192,Z1192⟩,⟨Z2177,Z7079,Z2177,Z2177⟩,Z2971⟩,⟨⟨(R u107 Z556 107),(R Z4821 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1351,Z6446,Z1351,Z1351⟩,⟨(R u109 Z2325 109),Z7275,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3202⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5117 u32 32) u78 78) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6782,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2551 113),Z7496,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3417⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,⟨Z1135,(R (R Z5550 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u109 Z1930 109),Z6959,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2812 u56 56),Z7684,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4384 u32 32) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1225 u32 32) u56 56),Z6054,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R u43 Z2216 43),Z7140,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u45 Z634 45),(R Z4881 u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1394 92),Z6576,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2358 109),Z7408,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3239⟩,⟨⟨(R Z985 u84 84),(R Z5171 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1609,Z6805,Z1609,Z1609⟩,⟨(R u113 Z2602 113),Z7535,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29294 ok29294)
