import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s32665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926620958785) (lf 1062953972912341028) (lf 57349)) (node (lf 1044936280432255112) (lf 1135017070347386952) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 9371806279240076607646) (lf 9298086847040151207976) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1925349) (lf 936823494652559368) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3350935) (lf 8560118009296671146032) (lf 11476787339)) (node (lf 34637770743823) (lf 837765192095219736) (lf 34637770743823) (lf 34637770743823)) (node (lf 119311039013061) (lf 7084369475098456277038) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150634525732254580904) (lf 8560117987306438590472) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2080579607) (lf 3408249) (lf 1098986069808808004) (lf 2080579607)) (node (lf 12416606357) (lf 6420223629252828135454) (lf 12416606357) (lf 12416606357)) (node (lf 53331750395977) (lf 9372062984415078187066) (lf 53331750395977) (lf 53331750395977)) (node (lf 130857723298000) (lf 855777391849848844) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 88255274378863047984037892) (lf 1144021518340046878) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138001528610987) (lf 8265069173412979130398) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885013) (lf 74775381303304) (lf 16711885013) (lf 16711885013)) (node (lf 1121531563521933528) (lf 882783596854083598) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1335431) (lf 3424537) (lf 6789194543922755797030) (lf 1335431)) (node (lf 6862972516324592599178) (lf 1117015865977405536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8657575985) (lf 9371729710346070769708) (lf 8657575985) (lf 8657575985)) (node (lf 7852597349) (lf 8707529810309797806088) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911367) (lf 3391821) (lf 9002947953457562779696) (lf 96217938911367)) (node (lf 105015240155279) (lf 1135007169977434136) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 8265069182209072152622) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 8707718961494147710984) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 7527046288075924013086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 1062950674377408524) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 127004935774343) (lf 900814494413422636) (lf 127004935774343) (lf 127004935774343)) (node (lf 1423205656265465900) (lf 7084324435803647606824) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2056415) (lf 78073916186638) (lf 2056415) (lf 2056415)) (node (lf 17114816699) (lf 1062927585975828494) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 1098969576328626214) (lf 2617319431)) (node (lf 33538393350181) (lf 927828389891653656) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115943859833552900) (lf 7379562415175108132908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 7010510420318724866056) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435940873) (lf 3473751) (lf 1044936277210497080) (lf 5435940873)) (node (lf 8781505959783715618958) (lf 1116998268757737496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 9298023804341949300790) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 9003074032256896827400) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14765211796) (lf 107214866432024) (lf 14765211796) (lf 14765211796)) (node (lf 1515577) (lf 7084369466302363254814) (lf 1515577) (lf 1515577)) (node (lf 729159) (lf 9298167929425630068808) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 1098986069003108364) (lf 16443547861) (lf 16443547861))) (node (node (lf 26940786663433) (lf 1008913531129298998) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705583) (lf 8264961092519480180776) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 1062965521945559082) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792886373586534460) (lf 855777391849848868) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 40134926082057) (lf 3162419) (lf 828755793951522858) (lf 40134926082057)) (node (lf 15839109290) (lf 1116985074618007576) (lf 15839109290) (lf 15839109290)) (node (lf 40136939708425) (lf 9150503889449974857772) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 6567833598545164107784) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422724115) (lf 3228009) (lf 1071971067906097212) (lf 3422724115)) (node (lf 106114751766697) (lf 954876376337989656) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929465358) (lf 9372062982216054931510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718383) (lf 4026826764) (lf 17114718383) (lf 17114718383))) (node (node (lf 794655) (lf 774708756708950046) (lf 794655) (lf 794655)) (node (lf 16711622839) (lf 7600923336363444011038) (lf 16711622839) (lf 16711622839)) (node (lf 1630359) (lf 9298167936022699835476) (lf 1630359) (lf 1630359)) (node (lf 70926621139049) (lf 6494001589552452780046) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 89464347826477860678582280) (lf 927848738507571264) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200686117023) (lf 9150449844055423057960) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 8590712892) (lf 1843297) (lf 1843297)) (node (lf 140204578824383) (lf 101159096746020) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 155655) (lf 3260675) (lf 1062977062656868388) (lf 155655)) (node (lf 90068884532267570048622626) (lf 1117004870861127756) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 4362592317) (lf 9371954888128416448552) (lf 4362592317) (lf 4362592317)) (node (lf 1925351) (lf 6124958618387998687240) (lf 1925351) (lf 1925351))) (node (node (lf 909820593553129611) (lf 3522881) (lf 936845484885508144) (lf 909820593553129611)) (node (lf 61027123585063) (lf 927837185984806936) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595131529) (lf 7084387489496965791790) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 828737106817253384) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691241495) (lf 3506553) (lf 1062977063999078504) (lf 3691241495)) (node (lf 12349489300) (lf 7527028273677414498334) (lf 12349489300) (lf 12349489300)) (node (lf 114912858317001) (lf 8265042170506912530496) (lf 114912858317001) (lf 114912858317001)) (node (lf 129757943038128) (lf 1071950177184858124) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 30239724216359) (lf 864783498371137576) (lf 30239724216359) (lf 30239724216359)) (node (lf 1126004372998078634) (lf 8265096195010743402526) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117015867454554312) (lf 14965571596) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1121531562716496056) (lf 1071934784022216718) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1597579) (lf 3359007) (lf 9002803832771928522790) (lf 1597579)) (node (lf 8633913991695749628042) (lf 1144037463741677664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115624272048) (lf 7600878308063751618604) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693605) (lf 828737101985251336) (lf 7315693605) (lf 7315693605))) (node (node (lf 783713206178758790) (lf 3408207) (lf 97865125298226) (lf 783713206178758790)) (node (lf 96218744414351) (lf 918836583665713176) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 8265096203806836424750) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 9002893888271801679880) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1269907) (lf 3539327) (lf 1269907) (lf 1269907)) (node (lf 105015777091751) (lf 9150359766565317345310) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 9150593972437638709312) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 107756703416332) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 127005875298439) (lf 1116987276527599660) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356244511) (lf 7084333443002902364200) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 122607358050340) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 792724797103849508) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3457321) (lf 8707718977986822127654) (lf 11208302727)) (node (lf 59927477755949) (lf 1134993975837704216) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412634141899923931268) (lf 8265006130714777223212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 8781397851398063046664) (lf 15638257831) (lf 15638257831))) (node (node (lf 106505) (lf 3490139) (lf 936853181466918972) (lf 106505)) (node (lf 35737416622121) (lf 927851479636181016) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306960662733) (lf 7600977392753112088630) (lf 130306960662733) (lf 130306960662733)) (node (lf 13503584176538450182222) (lf 78067741605900) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 4228112399) (lf 107215269134360) (lf 4228112399) (lf 4228112399)) (node (lf 31339772715033) (lf 9371765731446508404766) (lf 31339772715033) (lf 31339772715033)) (node (lf 974871) (lf 8265069198701746569292) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 1098992666072973324) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727112241161) (lf 900822190994817082) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672799) (lf 7084387486198430908456) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810645) (lf 1071979318672736304) (lf 1810645) (lf 1810645)) (node (lf 139105000128732) (lf 1062942977795899428) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 109960357789828) (lf 3359031) (lf 855777391849996330) (lf 109960357789828)) (node (lf 34637904994347) (lf 819749693805658136) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535120437257) (lf 9150512896649229615148) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 7231916385199915925512) (lf 15638257865) (lf 15638257865))) (node (node (lf 7748434236364146507923) (lf 3309933) (lf 1099005860212703292) (lf 7748434236364146507923)) (node (lf 864788446912544936) (lf 1144027563506122776) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8781650092566125297862) (lf 9371810782835944980538) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 129749620129804) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6510092313) (lf 878301993499017246) (lf 6510092313) (lf 6510092313)) (node (lf 12953526441) (lf 9298023791147809767454) (lf 12953526441) (lf 12953526441)) (node (lf 6510288981) (lf 9298276029010826690656) (lf 6510288981) (lf 6510288981)) (node (lf 70926621024313) (lf 765690006005432334) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 101716168335497) (lf 1008911880586788928) (lf 101716168335497) (lf 101716168335497)) (node (lf 105015911243935) (lf 7822320299542938452008) (lf 105015911243935) (lf 105015911243935)) (node (lf 1013431976714764496) (lf 122608298229822) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555359906676926) (lf 1098979471933243428) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 1099008059235991588) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 1008919579315667022) (lf 102816082665643) (lf 102816082665643)) (node (lf 70922862583865) (lf 7084333445201925619756) (lf 70922862583865) (lf 70922862583865)) (node (lf 1925315) (lf 639585917903945736) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121270128132100) (lf 3293509) (lf 1098975073886765104) (lf 9887797121270128132100)) (node (lf 91277957943850287122137102) (lf 1135002771930857496) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560226109437932765320) (lf 7600923345159537033262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1044909887320457224) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282224791) (lf 3375485) (lf 12282224791) (lf 12282224791)) (node (lf 16376070292) (lf 9150341752166807830558) (lf 16376070292) (lf 16376070292)) (node (lf 14027448521) (lf 7600977398250670227520) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 855780690384781324) (lf 16577896691) (lf 16577896691))) (node (node (lf 88859811084653856798556166) (lf 1116985077504344104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9224227823600260169882) (lf 9150593953745941037086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 14160461836) (lf 680011) (lf 680011)) (node (lf 8389615675) (lf 8781505941087655018510) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 8707691956389057855526) (lf 2483134469)) (node (lf 26941055131661) (lf 756691601501437976) (lf 26941055131661) (lf 26941055131661)) (node (lf 565315) (lf 9297978762848117375020) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1044909887320260616) (lf 16443580645) (lf 16443580645))) (node (node (lf 927837191354310790) (lf 3375445) (lf 1062950674377441336) (lf 927837191354310790)) (node (lf 131403384971407) (lf 1116994970222805016) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 9298276001523035996206) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 8781587002582412951560) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671579275) (lf 107212987154456) (lf 10671579275) (lf 10671579275)) (node (lf 105015642841239) (lf 6862972508620426952734) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974708232082422267924) (lf 9372062987713613070400) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104933028069) (lf 130849266171916) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8486322021408760414342) (lf 1144021519279570988) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956087) (lf 7822203205952626606120) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956932425629850) (lf 14965768228) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889492541) (lf 936839987327189028) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355835527) (lf 3260715) (lf 8781695105466144456742) (lf 13355835527)) (node (lf 59926403915789) (lf 819747494782369816) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302198343) (lf 7527172396562072010796) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 6789167505832317108232) (lf 16577781927) (lf 16577781927))) (node (node (lf 663565) (lf 3440993) (lf 104462195081276) (lf 663565)) (node (lf 4362477613) (lf 1135017065582231576) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472298815690) (lf 9298086854736732602422) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13503584176538181550126) (lf 78069352218636) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 999903581552459926) (lf 116561319460888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 66524816023593) (lf 7600896314765679738910) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777863) (lf 9298167931624653324364) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 127551939608588) (lf 16712130791) (lf 16712130791))) (node (node (lf 31338833158153) (lf 1008913531397734458) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691405487) (lf 9150422822457658785832) (lf 106115691405487) (lf 106115691405487)) (node (lf 794719) (lf 116010825809976) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 855780690384781348) (lf 2089087) (lf 2089087)))) (node (node (node (lf 109962438189188) (lf 3506487) (lf 1071950177185005610) (lf 109962438189188)) (node (lf 26941189316623) (lf 918828887084204056) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877828) (lf 9371900847131911159852) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016101) (lf 9002803816279254106120) (lf 16712016101) (lf 16712016101))) (node (node (lf 1243039678052057092) (lf 3260783) (lf 129750962896956) (lf 1243039678052057092)) (node (lf 11289920813158002606098) (lf 1144030862041055256) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092016033906830) (lf 9298077849736501100602) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960177) (lf 765703198936973324) (lf 16040960177) (lf 16040960177))) (node (node (lf 352291) (lf 900827138461597726) (lf 352291) (lf 352291)) (node (lf 1116998273120780456) (lf 9150485867354883948574) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510288969) (lf 828737103797354504) (lf 6510288969) (lf 6510288969)) (node (lf 113643491687329514818043960) (lf 9002803819577788989454) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 128105521225897) (lf 1135012670153392192) (lf 128105521225897) (lf 128105521225897)) (node (lf 140200551833775) (lf 9371846801737359360040) (lf 140200551833775) (lf 140200551833775)) (node (lf 843877) (lf 127558315147368) (lf 843877) (lf 843877)) (node (lf 70927023841377) (lf 114354578489380) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 765703200144965670) (lf 1335429)) (node (lf 129205167038635) (lf 1008922877850550356) (lf 129205167038635) (lf 129205167038635)) (node (lf 70922862567473) (lf 7822203208151649861676) (lf 70922862567473) (lf 70922862567473)) (node (lf 1597603) (lf 8559928836122088685576) (lf 1597603) (lf 1597603))) (node (node (lf 5301985295) (lf 3424585) (lf 7674728336952530599984) (lf 5301985295)) (node (lf 131403519221931) (lf 918834384642424856) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663051) (lf 9371810776238875213870) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 74775381114888) (lf 16846250155) (lf 16846250155))) (node (node (lf 3825410069) (lf 3473789) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 6715389548831227346974) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101206729) (lf 9371864829330008408128) (lf 15101206729) (lf 15101206729)) (node (lf 16846315699) (lf 1098975073886666764) (lf 16846315699) (lf 16846315699))) (node (node (lf 96218610196615) (lf 1144006675268616232) (lf 96218610196615) (lf 96218610196615)) (node (lf 68723839311917) (lf 9372062969021915398174) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810643) (lf 14161018892) (lf 1810643) (lf 1810643)) (node (lf 16980599019) (lf 882783600880680974) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 936839987327369254) (lf 10000343173)) (node (lf 59926403964965) (lf 837756396002066456) (lf 59926403964965) (lf 59926403964965)) (node (lf 1613893) (lf 7527109346167288709164) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 6272640657369000624136) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288457229) (lf 3490133) (lf 8707718987882426777656) (lf 3288457229)) (node (lf 131404458745999) (lf 918839882200645656) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 8264979114614571089974) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484301) (lf 8781695088973470040072) (lf 16980484301) (lf 16980484301))) (node (node (lf 1261716) (lf 95668450738200) (lf 1261716) (lf 1261716)) (node (lf 9076653869361651925142) (lf 9150368773764572102686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 9298077857433082495048) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114389) (lf 104462195081228) (lf 16712114389) (lf 16712114389))) (node (node (lf 31338833174565) (lf 1008913530592428078) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638576148527) (lf 9371729708147047514152) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241820749) (lf 14966325284) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419804) (lf 91268055351332) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1122313) (lf 3457327) (lf 7674638261661448142890) (lf 1122313)) (node (lf 11812577450) (lf 918826688060915736) (lf 11812577450) (lf 11812577450)) (node (lf 15503843527) (lf 9150485875051465343020) (lf 15503843527) (lf 15503843527)) (node (lf 66527500738601) (lf 8560054936911655288840) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219401) (lf 3195235) (lf 1071964470836232252) (lf 5436219401)) (node (lf 11879702701) (lf 1008918473160097816) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806735) (lf 9150593966940080570422) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718439) (lf 91262015537164) (lf 17114718439) (lf 17114718439))) (node (node (lf 253977) (lf 138551552344088) (lf 253977) (lf 253977)) (node (lf 11511308769138242404392) (lf 9297996769550045495326) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2023635) (lf 9298167932724164952142) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 747675606019506190) (lf 17114783975) (lf 17114783975))) (node (node (lf 57728186064937) (lf 900827140743299136) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691372703) (lf 7527136365566029725736) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843423) (lf 129756532932668) (lf 1843423) (lf 1843423)) (node (lf 115457138711704186097745982) (lf 1062946276330831908) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2885787659) (lf 3244349) (lf 855777396279197738) (lf 2885787659)) (node (lf 61026184060943) (lf 1116987273641295896) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614661) (lf 9298276000423524368428) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016073) (lf 828737102253850632) (lf 16712016073) (lf 16712016073))) (node (node (lf 14295408773) (lf 3195253) (lf 8560226103384309628990) (lf 14295408773)) (node (lf 16308953267) (lf 1135043453861691416) (lf 16308953267) (lf 16308953267)) (node (lf 5436465229) (lf 9150593969139103825978) (lf 5436465229) (lf 5436465229)) (node (lf 15906709713) (lf 1062940778772611084) (lf 15906709713) (lf 15906709713))) (node (node (lf 1466531) (lf 1008895937332641822) (lf 1466531) (lf 1466531)) (node (lf 33539064487979) (lf 8265060166213724373022) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 116007604027400) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456441) (lf 7674674275065304383502) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1044936280432255142) (lf 927851487487967304) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 9371810785588751548590) (lf 9371864816135868874792) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 942183) (lf 792708304429219848) (lf 942183) (lf 942183)) (node (lf 70927023611969) (lf 134148203708452) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 90117) (lf 14167680482238421270592) (lf 1044949469739221028) (lf 90117)) (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 1581121) (lf 8265096200508301541416) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1062924286097981448) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3375425) (lf 8781478938181588418608) (lf 13624270987)) (node (lf 61027123585067) (lf 864786790262095896) (lf 61027123585067) (lf 61027123585067)) (node (lf 128107132035269) (lf 8264961095818015064110) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 8707691939896383438856) (lf 1925227) (lf 1925227))) (node (node (lf 3691192343) (lf 3424633) (lf 1044949471350030416) (lf 3691192343)) (node (lf 16443187379) (lf 6862945487022662680606) (lf 16443187379) (lf 16443187379)) (node (lf 5436448841) (lf 9372080998813587701818) (lf 5436448841) (lf 5436448841)) (node (lf 130857723297968) (lf 936842186350477324) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10773348921001831055364) (lf 783718705078321192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102816351084699) (lf 9150512888952648220702) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 116007604584456) (lf 15101272265) (lf 15101272265)) (node (lf 1121531563521933496) (lf 936826793187835918) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597575) (lf 3490073) (lf 792724797909237798) (lf 1597575)) (node (lf 8633913991695816810658) (lf 1135030262339436640) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 96718788228421268288241712) (lf 7084369473998944649260) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258181) (lf 747672307484622856) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124955783) (lf 3457357) (lf 1071953476928258096) (lf 113810124955783)) (node (lf 131404458762415) (lf 1144014369366392856) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772278987) (lf 9150512897748741242926) (lf 15772278987) (lf 15772278987)) (node (lf 68726792429645) (lf 855758704581525512) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3959676955) (lf 3441023) (lf 3959676955) (lf 3959676955)) (node (lf 93696104703966975552176150) (lf 7600833264370896437278) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990867) (lf 9150539929242110165056) (lf 1990867) (lf 1990867)) (node (lf 13724936103172250681444) (lf 1098979471933243404) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 100617059360903) (lf 927836092177694764) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564735) (lf 8264916056523206393896) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 116008409890836) (lf 1826971) (lf 1826971)) (node (lf 16846315707) (lf 1098956382994857998) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 91268055531558) (lf 2617368583)) (node (lf 26941055082509) (lf 954849988058529816) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840344261) (lf 7527136367765052981292) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 7674593206973476683784) (lf 7449927751) (lf 7449927751))) (node (node (lf 401423) (lf 3359067) (lf 9003074058645175894072) (lf 401423)) (node (lf 1450033) (lf 1135012667535654936) (lf 1450033) (lf 1450033)) (node (lf 130306155323595) (lf 9371810780636921724982) (lf 130306155323595) (lf 130306155323595)) (node (lf 1957999) (lf 1062924287440945160) (lf 1957999) (lf 1957999))) (node (node (lf 1802388) (lf 105557411520536) (lf 1802388) (lf 1802388)) (node (lf 35737953558569) (lf 8264961087021922041886) (lf 35737953558569) (lf 35737953558569)) (node (lf 974937) (lf 9371954905720602493000) (lf 974937) (lf 974937)) (node (lf 9298276040563618513108) (lf 107760730013708) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 57727649128487) (lf 1135014320695902262) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705567) (lf 9150404808059149271080) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980386013) (lf 116010288382000) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245805) (lf 882798990016725028) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 110512261111943) (lf 3195187) (lf 8707691958588081111082) (lf 110512261111943)) (node (lf 15839133869) (lf 1134999473395925016) (lf 15839133869) (lf 15839133869)) (node (lf 57729796874311) (lf 9298077842039919706156) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757367775272) (lf 6789194527430081380360) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1812127763) (lf 3342697) (lf 114357799878716) (lf 1812127763)) (node (lf 11879686313) (lf 1008919572671741976) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929432590) (lf 9372080996614564446262) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 104457765683212) (lf 16040714415) (lf 16040714415))) (node (node (lf 6510092319) (lf 878296495940796446) (lf 6510092319) (lf 6510092319)) (node (lf 106115288719529) (lf 7822284265248361283614) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023575) (lf 9371954912317672259668) (lf 2023575) (lf 2023575)) (node (lf 70926621122665) (lf 747675607495917582) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101716705222823) (lf 954868685058244672) (lf 101716705222823) (lf 101716705222823)) (node (lf 105015911309487) (lf 9298023796645367906344) (lf 105015911309487) (lf 105015911309487)) (node (lf 8657838161) (lf 14966325308) (lf 8657838161) (lf 8657838161)) (node (lf 140204310388927) (lf 855785088431357988) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 1071984262045827108) (lf 155659)) (node (lf 90068884478223274941366282) (lf 1135019269370642508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 70922862583869) (lf 9298275998224501112872) (lf 70922862583869) (lf 70922862583869)) (node (lf 1990887) (lf 6272532570977943535624) (lf 1990887) (lf 1990887))) (node (node (lf 5167489035) (lf 3547567) (lf 1044931877553012784) (lf 5167489035)) (node (lf 61026049777679) (lf 954858784151683096) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 8264979110216524578862) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 855758700152324104) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671546515) (lf 3539321) (lf 1099008060041363564) (lf 10671546515)) (node (lf 16376070322) (lf 7600815249972386922526) (lf 16376070322) (lf 16376070322)) (node (lf 123709085573325) (lf 9150485886046581620800) (lf 123709085573325) (lf 123709085573325)) (node (lf 1990771) (lf 93467078639628) (lf 1990771) (lf 1990771))) (node (node (lf 56628540203047) (lf 927848736896958504) (lf 56628540203047) (lf 56628540203047)) (node (lf 1126004372998078618) (lf 9150539910550412492830) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778333) (lf 116010288283660) (lf 778333) (lf 778333)) (node (lf 1121530463204868280) (lf 1098956382189092878) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1597587) (lf 3408159) (lf 792724802472640550) (lf 1597587)) (node (lf 1417261) (lf 1135043458626453624) (lf 1417261) (lf 1417261)) (node (lf 12953567416) (lf 7822239236948668891180) (lf 12953567416) (lf 12953567416)) (node (lf 7852564517) (lf 74770817515528) (lf 7852564517) (lf 7852564517))) (node (node (lf 927828394254614662) (lf 3440975) (lf 855781794325708850) (lf 927828394254614662)) (node (lf 131403384971431) (lf 927843783054671896) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 9150593962542034059310) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 882780302345797640) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1269899) (lf 3211649) (lf 1269899) (lf 1269899)) (node (lf 101717107859607) (lf 9297933719155262193694) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 9298167925027583557696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114419) (lf 114354578489356) (lf 16712114419) (lf 16712114419))) (node (node (lf 6715398561535624495238) (lf 1116999921515298860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956091) (lf 7379481348182792060968) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 116010825220132) (lf 2056395) (lf 2056395)) (node (lf 70926889607229) (lf 828753594659684388) (lf 70926889607229) (lf 70926889607229)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 855775197255942182) (lf 13355786375)) (node (lf 59926672416781) (lf 1144001175226662936) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 9150449846254446313516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 9002758780282980319240) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288440841) (lf 3318163) (lf 1044939574134423612) (lf 3288440841)) (node (lf 3288719401) (lf 954873077803057176) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 8265060179407863906358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538450182190) (lf 765690004797243404) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 86441664369572064459407374) (lf 109964249595928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 66524279136297) (lf 7084387480700872769566) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038938879508502) (lf 8265096220299510841420) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 114357799878668) (lf 8523800631) (lf 8523800631))) (node (node (lf 31339370061861) (lf 918836589504331834) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216607263) (lf 7379535391378320605224) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353229) (lf 122607358705712) (lf 16980353229) (lf 16980353229)) (node (lf 139105000063196) (lf 1071950177184858148) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 900812293645844612) (lf 3408183) (lf 936842186350624810) (lf 900812293645844612)) (node (lf 26941189349391) (lf 837764092583575576) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259970569) (lf 9371873825534146887724) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257833) (lf 7674638242969750470664) (lf 15638257833) (lf 15638257833))) (node (node (lf 1220629) (lf 3162479) (lf 127551939608636) (lf 1220629)) (node (lf 1466419) (lf 1008922871206674456) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 8265042167208377647162) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372022478413690945710) (lf 130849265975308) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 794689) (lf 878304192522305566) (lf 794689) (lf 794689)) (node (lf 16711688377) (lf 9371810767442782191646) (lf 16711688377) (lf 16711688377)) (node (lf 5973385289) (lf 9372063005305799114848) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943320) (lf 9002776797980024717326) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 128105521160359) (lf 1008911876090257472) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551866543) (lf 8265042157312772997160) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709958095064) (lf 116011631116356) (lf 123709958095064) (lf 123709958095064)) (node (lf 1148553160883421374) (lf 101163660148772) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 129750962896932) (lf 1106053)) (node (lf 96218878664843) (lf 1117005970372755534) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362575929) (lf 7379481350381815316524) (lf 4362575929) (lf 4362575929)) (node (lf 1925283) (lf 7010402333927667777544) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3342661) (lf 96765613670448) (lf 1171471)) (node (lf 97318524510375) (lf 1144009971319816216) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262138234951729288) (lf 8265006131814288850990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 1062924286098374664) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282159239) (lf 3391869) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 9297915704756752678942) (lf 1499191) (lf 1499191)) (node (lf 15101206735) (lf 8265060184905422045248) (lf 15101206735) (lf 15101206735)) (node (lf 16846332147) (lf 936845484885409804) (lf 16846332147) (lf 16846332147))) (node (node (lf 88859811120682653817520134) (lf 1116999921246863400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738222026797) (lf 9298167906335885885470) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007691) (lf 14965768204) (lf 1007691) (lf 1007691)) (node (lf 8523833403) (lf 855762003116408846) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 9002839861568947552294) (lf 4630618117)) (node (lf 59926672416811) (lf 774706000279355416) (lf 59926672416811) (lf 59926672416811)) (node (lf 1614019) (lf 9371765739143089799212) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1062924286098178056) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600842271574514024582) (lf 3391829) (lf 1071957873766400056) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 1135009369000722456) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 9372062977818008420398) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484325) (lf 9002947931467330224136) (lf 16980484325) (lf 16980484325))) (node (node (lf 12550660251) (lf 107213658325016) (lf 12550660251) (lf 12550660251)) (node (lf 100617327796375) (lf 7084333437505344225310) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771141) (lf 9372081002112122585152) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028053) (lf 134148203708428) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8486322024707295297670) (lf 864786796906020910) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356146207) (lf 8264925063722461151272) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321749) (lf 129756532932644) (lf 6510321749) (lf 6510321749)) (node (lf 70926889361469) (lf 1044926379994693668) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 1044926381605847078) (lf 11208417415)) (node (lf 59927477723149) (lf 837761893560287256) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893181639) (lf 7600959372857044434988) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 765686707470549000) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436219405) (lf 3490145) (lf 936856480001851452) (lf 5436219405)) (node (lf 4362477609) (lf 1144024264971190296) (lf 4362477609) (lf 4362477609)) (node (lf 1062970472097464516) (lf 8265096208204882935862) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718443) (lf 936826793187459084) (lf 17114718443) (lf 17114718443))) (node (node (lf 999903581552459918) (lf 123156241842200) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 66524816023577) (lf 7822257243650597011486) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023641) (lf 9371954907919625748556) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 1099008059235991564) (lf 16712130743) (lf 16712130743))) (node (node (lf 57728185999397) (lf 1116994973108994106) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691405471) (lf 9297996775047603634216) (lf 106115691405471) (lf 106115691405471)) (node (lf 778319) (lf 122607895576632) (lf 778319) (lf 778319)) (node (lf 70927023726655) (lf 882802288551657508) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1138699) (lf 3211577) (lf 93467078787114) (lf 1138699)) (node (lf 61026184060967) (lf 927836086473162776) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135164195684672269221896) (lf 9150593961442522431532) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 792708309798223880) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220755) (lf 3285391) (lf 130850474541116) (lf 1220755)) (node (lf 11289920815357025861650) (lf 1117015860944044056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1712209) (lf 8265069188806141919290) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 792724797103849484) (lf 16040927441) (lf 16040927441))) (node (node (lf 417827) (lf 918841536971112478) (lf 417827) (lf 417827)) (node (lf 1531963) (lf 9298059819944828796958) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 950360685572194312) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445145505848) (lf 792711608333107214) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 128104984289417) (lf 1135014321366990912) (lf 128104984289417) (lf 128104984289417)) (node (lf 140200551833759) (lf 8265060171711282511912) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 639585914816921608) (lf 876645) (lf 876645)) (node (lf 70927023841345) (lf 127550328635428) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 8560054953404329705510) (lf 1597573)) (node (lf 129204227498123) (lf 1117009268907638868) (lf 129204227498123) (lf 129204227498123)) (node (lf 8657575997) (lf 8264925065921484406828) (lf 8657575997) (lf 8657575997)) (node (lf 8929278100447367282850) (lf 8781289765007005958152) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43433863667727) (lf 3457353) (lf 8560172052492199690288) (lf 43433863667727)) (node (lf 105015240155303) (lf 954863182198259736) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302231115) (lf 7600977388355065577518) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 7231979435594699227144) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759285257) (lf 3506557) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307680295) (lf 6862963501421172195358) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322191048) (lf 8265069192104676802624) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9224480056519836713138) (lf 96765613572108) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005338443943) (lf 819749701120606252) (lf 127005338443943) (lf 127005338443943)) (node (lf 1423172670715281452) (lf 9372080983420424912926) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810635) (lf 1004399483456716814) (lf 1810635) (lf 1810635)) (node (lf 16980598971) (lf 8560226076996030562318) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 1044926379994873894) (lf 13221568645)) (node (lf 33538124898317) (lf 864777994168942616) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734412161093) (lf 8264979109117012951084) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008067021611204) (lf 6494001586253917896712) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 5435940877) (lf 3539285) (lf 855785092860592184) (lf 5435940877)) (node (lf 7010555477762724118670) (lf 927847081589604376) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 9371783759039157452854) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 9003056017858387312648) (lf 16980484269) (lf 16980484269))) (node (node (lf 14765211796) (lf 107214061027352) (lf 14765211796) (lf 14765211796)) (node (lf 9076626847213796245654) (lf 9297942726354516951070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 8265069196502723313736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 936856480001851404) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 22542605918217) (lf 1144009973803499566) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148511) (lf 6863008542915004121128) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 1004399485067329574) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419772) (lf 792726996127137828) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2751668233) (lf 3506479) (lf 8707655929791062081578) (lf 2751668233)) (node (lf 129754184655018) (lf 927833887449874456) (lf 129754184655018) (lf 129754184655018)) (node (lf 13893165191) (lf 9298059827641410191404) (lf 13893165191) (lf 13893165191)) (node (lf 66527500509225) (lf 8707628889501600137224) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 663601) (lf 3228003) (lf 107760730013756) (lf 663601)) (node (lf 106114751783081) (lf 1117004865827602456) (lf 106114751783081) (lf 106114751783081)) (node (lf 61028197556239) (lf 9298167919530025418806) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040911055) (lf 93461307228172) (lf 16040911055) (lf 16040911055))) (node (node (lf 4362330137) (lf 139648916504600) (lf 4362330137) (lf 4362330137)) (node (lf 11511308769138242289688) (lf 9371783745845017919518) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1728663) (lf 9371954909019137376334) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 78069352398862) (lf 17114783927) (lf 17114783927))) (node (node (lf 57727649128457) (lf 918839888039215168) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200686117047) (lf 7600923341861002149928) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827023) (lf 129757338239036) (lf 1827023) (lf 1827023)) (node (lf 115457138711701987074490430) (lf 1098975073886666788) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 5033271307) (lf 3277117) (lf 8707908131370195288106) (lf 5033271307)) (node (lf 34637770743847) (lf 1135001672419213336) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595147973) (lf 9372062976718496792620) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016041) (lf 7010591485112017682440) (lf 16712016041) (lf 16712016041))) (node (node (lf 1745045) (lf 3277173) (lf 936856483223175236) (lf 1745045)) (node (lf 12550824083) (lf 1144050653250650136) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412361) (lf 9298167921729048674362) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906709681) (lf 792726996127137804) (lf 15906709681) (lf 15906709681))) (node (node (lf 55528088969221) (lf 1008913529518686238) (lf 55528088969221) (lf 55528088969221)) (node (lf 34638576115755) (lf 9150503881753393463326) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 122604673794056) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238745) (lf 8707691943194918322190) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1044931881915957384) (lf 954873085252239432) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9371810785588751548574) (lf 7822347321140702724136) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 942187) (lf 828737101985054728) (lf 942187) (lf 942187)) (node (lf 70926889590881) (lf 8590426148) (lf 70926889590881) (lf 70926889590881)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 1062963868517138468) (lf 155653)) (node (lf 32438747504683) (lf 954875284275494988) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356260921) (lf 9150593959243499175976) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876163) (lf 74775380721672) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3408193) (lf 828759097049808944) (lf 11476885643)) (node (lf 61026049810447) (lf 900815587817930776) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 9297978763947629002798) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 8781478916191355863048) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563219) (lf 3449251) (lf 1062963869859545168) (lf 2080563219)) (node (lf 16443138197) (lf 7084306415907579953182) (lf 16443138197) (lf 16443138197)) (node (lf 6510223437) (lf 7527172407557188288576) (lf 6510223437) (lf 6510223437)) (node (lf 130857723101360) (lf 1044928579017981964) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10773348923200854310916) (lf 819747502097350696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 138001260109995) (lf 9298086841542593069086) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711950553) (lf 122604674351112) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521802424) (lf 1044913185855340558) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1204363) (lf 3522841) (lf 7010555472807673069606) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1135030264486920288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115691389105) (lf 7379517379178834346028) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258149) (lf 765686706262540296) (lf 7047258149) (lf 7047258149))) (node (node (lf 113811198697607) (lf 3490125) (lf 1098975074692530224) (lf 113811198697607)) (node (lf 131403519221903) (lf 864793387331960856) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893197963) (lf 9298086850338686091310) (lf 13893197963) (lf 13893197963)) (node (lf 68726792233005) (lf 7674728314962298044424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10404224882845061103626) (lf 3473791) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93696104730989123407757334) (lf 7822194193255813709854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 9298113881832055013440) (lf 1728659) (lf 1728659)) (node (lf 13724936101522781798484) (lf 101163660148748) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 127005875364007) (lf 1008900885470511148) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244535) (lf 6715398561528040243240) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 116009885581348) (lf 1728715) (lf 1728715)) (node (lf 16846250171) (lf 7010555462912068419604) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 7674701309857208188966) (lf 9597689991)) (node (lf 59926672416805) (lf 1008893184392282136) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172896167502018) (lf 7600923344060025405484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719))) (node (node (lf 663567) (lf 3391835) (lf 1062950675720011832) (lf 663567)) (node (lf 35737416622125) (lf 1144019866924613656) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301381) (lf 7822320307239519846454) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438291503) (lf 1071931486695702536) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302559) (lf 105564055535640) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 9150404802561591132190) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 9298276015816687157320) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 1044949469739221004) (lf 2023543) (lf 2023543))) (node (node (lf 31338833174537) (lf 1144021519950659638) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638307647519) (lf 9297978760649094119464) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843421) (lf 122607358148656) (lf 1843421) (lf 1843421)) (node (lf 1139548161054703836) (lf 936842186350477348) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 110512261111941) (lf 3227955) (lf 9002839863767970807850) (lf 110512261111941)) (node (lf 1433647) (lf 1144006672784883736) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 9371864818334892130348) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757233557544) (lf 792708305234821128) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10134659219) (lf 3178861) (lf 1062977062656868412) (lf 10134659219)) (node (lf 12953460909) (lf 1117005965339246616) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644899552838074382) (lf 8265006138411358617658) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485231) (lf 114354578292748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 532505) (lf 878297595452440606) (lf 532505) (lf 532505)) (node (lf 136902151184567) (lf 8265006123018195828766) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002143725928598) (lf 9372062998708729348180) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926621122617) (lf 7010510423617259749390) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 97318121824393) (lf 954870336271843392) (lf 97318121824393) (lf 97318121824393)) (node (lf 105015911309471) (lf 9371810772940340330536) (lf 105015911309471) (lf 105015911309471)) (node (lf 106390194929471084095537232) (lf 1071979319612260414) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1148555360443678942) (lf 1044936275599491108) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 1099005860212703268) (lf 548875)) (node (lf 90068884532266470469812234) (lf 1144026468625399884) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738356228145) (lf 9372062974519473537064) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892547) (lf 6493893499862860808200) (lf 1892547) (lf 1892547))) (node (node (lf 5167489029) (lf 3195205) (lf 1062946276330930224) (lf 5167489029)) (node (lf 61027123585039) (lf 1008901980485435416) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443769540) (lf 9297996778346138517550) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 882780298319200264) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282159251) (lf 3187075) (lf 12282159251) (lf 12282159251)) (node (lf 134152768077972) (lf 7822176178857304195102) (lf 134152768077972) (lf 134152768077972)) (node (lf 14027448525) (lf 9298059838636526469184) (lf 14027448525) (lf 14027448525)) (node (lf 7852679219) (lf 828759092217905164) (lf 7852679219) (lf 7852679219))) (node (node (lf 88858040197222780681601030) (lf 1008898686447255592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1126004372998013082) (lf 9298113863140357341214) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761931) (lf 122607358050316) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 78073915998222) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 828753594928267302) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1144050657881211000) (lf 26941055131685) (lf 26941055131685)) (node (lf 12953567408) (lf 8264961094718503436332) (lf 12953567408) (lf 12953567408)) (node (lf 6778560549) (lf 855758700152127496) (lf 6778560549) (lf 6778560549))) (node (node (lf 927837190347636870) (lf 3457359) (lf 855785088431390776) (lf 927837190347636870)) (node (lf 105015105904783) (lf 954865381221548056) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551710733) (lf 9298167915131978907694) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484331) (lf 8560226073697495678984) (lf 16980484331) (lf 16980484331))) (node (node (lf 1532059) (lf 3342721) (lf 1532059) (lf 1532059)) (node (lf 135802102669479) (lf 9371720695450234617886) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 9371954901322555981888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 127550328635404) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8486322024707362447522) (lf 1135014320024813612) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 35738356211759) (lf 7527055300772736909352) (lf 35738356211759) (lf 35738356211759)) (node (lf 1663131) (lf 122607894986788) (lf 1663131) (lf 1663131)) (node (lf 70926889558125) (lf 91263491948580) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134610055) (lf 3195179) (lf 8560226090190170095654) (lf 10134610055)) (node (lf 33538124849165) (lf 774711497837576216) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172895966150788) (lf 9298023798844391161900) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 747672313524437000) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435924489) (lf 3375457) (lf 1062953972912341052) (lf 5435924489)) (node (lf 4362477615) (lf 1008916274136809496) (lf 4362477615) (lf 4362477615)) (node (lf 990906280989769924) (lf 9298077847537477845046) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503516619794991923246) (lf 792711602964119564) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 105014032031887) (lf 112163272884248) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524279136281) (lf 7379535385880762466334) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777875) (lf 9150539935839179931724) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 1062977062656868364) (lf 16712130803) (lf 16712130803))) (node (node (lf 26940786647049) (lf 927848738104918074) (lf 26940786647049) (lf 26940786647049)) (node (lf 96111964126363120197550110) (lf 7822257249148155150376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810637) (lf 122607895019576) (lf 1810637) (lf 1810637)) (node (lf 1139548161054703836) (lf 93467078639652) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 900812293645844612) (lf 3424567) (lf 1044928579018129450) (lf 900812293645844612)) (node (lf 61026184060971) (lf 864785690750451736) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874249) (lf 8265096202707324796972) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 8560081958509419560968) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46730922074117) (lf 3211631) (lf 1071986461069115452) (lf 46730922074117)) (node (lf 11289668611578869858322) (lf 1117009263874179096) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092566125297806) (lf 9298059835337991585850) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960233) (lf 134148203511820) (lf 16040960233) (lf 16040960233))) (node (node (lf 303139) (lf 864780749256523806) (lf 303139) (lf 303139)) (node (lf 16711622825) (lf 7822320294045380313118) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 9372081019704308629600) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943288) (lf 792711603769704462) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 128104447402121) (lf 1008913531800387648) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551866527) (lf 9150485872852442087464) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709958095056) (lf 122609506189392) (lf 123709958095056) (lf 123709958095056)) (node (lf 9408965512754617893054) (lf 104457765879844) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 134149009473572) (lf 1138821)) (node (lf 129204361732267) (lf 1135020368882270286) (lf 129204361732267) (lf 129204361732267)) (node (lf 70922862567481) (lf 7527055302971760164908) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990851) (lf 7231763262812585050120) (lf 1990851) (lf 1990851))) (node (node (lf 3154370575) (lf 3375433) (lf 7231979457584931782704) (lf 3154370575)) (node (lf 105015240155307) (lf 837769590141796376) (lf 105015240155307) (lf 105015240155307)) (node (lf 8560262142083443769480) (lf 9150449847353957941294) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 1071931485487333384) (lf 16040943819) (lf 16040943819))) (node (node (lf 819742003734659206) (lf 3416479) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638441930803) (lf 9371702681051725103134) (lf 34638441930803) (lf 34638441930803)) (node (lf 14027432137) (lf 9150503900445091135552) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 1044931877552914444) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120685952352403462) (lf 1134999476013858856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 68723839311931) (lf 9371954882630858309662) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608356753915930) (lf 129756532932620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114833147) (lf 7674728318260832927758) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 855775192826740774) (lf 2483200005)) (node (lf 33538124898341) (lf 783713199668314136) (lf 33538124898341) (lf 33538124898341)) (node (lf 1630403) (lf 7084387488397454164012) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1071931485487136776) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739465) (lf 3424597) (lf 1098979471933276216) (lf 1006739465)) (node (lf 131404458746023) (lf 1144016568389681176) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 9372080992216517935150) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 936823497874341896) (lf 15906676941) (lf 15906676941))) (node (node (lf 12550627475) (lf 94568939094040) (lf 12550627475) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 7379481342685233922078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 8265060189303468556360) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980582645) (lf 8590426124) (lf 16980582645) (lf 16980582645))) (node (node (lf 1384489) (lf 927848737299611694) (lf 1384489) (lf 1384489)) (node (lf 69823350956079) (lf 9150368779262130241576) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321741) (lf 129757338239012) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366077) (lf 1062940778772611108) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 1062940780115361830) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 864783491727163416) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503794375) (lf 7822320301741961707564) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 7010528434717234380808) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 401417) (lf 3514795) (lf 1044942872669356092) (lf 401417)) (node (lf 11215908654132681343016) (lf 927853678659469336) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1062970472298815684) (lf 9298113876334496874550) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040943823) (lf 1062927584632881164) (lf 16040943823) (lf 16040943823))) (node (node (lf 999903581552427150) (lf 123158389325848) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 66524279021593) (lf 8264979101420431556638) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777815) (lf 9372081008709192351820) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 129750962896908) (lf 17114783987) (lf 17114783987))) (node (node (lf 57727112224777) (lf 1116999922454822970) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200686117051) (lf 9371783751342576058408) (lf 140200686117051) (lf 140200686117051)) (node (lf 1040479) (lf 122608297689148) (lf 1040479) (lf 1040479)) (node (lf 115457138711704186634747998) (lf 936845484885409828) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1006739467) (lf 3178813) (lf 8560145027595900534826) (lf 1006739467)) (node (lf 34637904994319) (lf 954857684640038936) (lf 34637904994319) (lf 34637904994319)) (node (lf 99135754527527676485877768) (lf 9298167914032467279916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241449) (lf 6789203534629336137736) (lf 15638241449) (lf 15638241449))) (node (node (lf 14295408787) (lf 3342703) (lf 134149009473596) (lf 14295408787)) (node (lf 12550856883) (lf 1135030259721961496) (lf 12550856883) (lf 12550856883)) (node (lf 44535523156041) (lf 8265096210403906191418) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040927409) (lf 828753594659684364) (lf 16040927409) (lf 16040927409))) (node (node (lf 1368227) (lf 927848736225869854) (lf 1368227) (lf 1368227)) (node (lf 34638710399027) (lf 9371846796239801221150) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 828737104602660872) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955257345633878072) (lf 8781451897892126474254) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 128105521160329) (lf 1144021520621748288) (lf 128105521160329) (lf 128105521160329)) (node (lf 140200551768223) (lf 9150503887250951602216) (lf 140200551768223) (lf 140200551768223)) (node (lf 942181) (lf 74769206706184) (lf 942181) (lf 942181)) (node (lf 70927023808609) (lf 129749620326436) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 8707628905994274553894) (lf 1138823)) (node (lf 129205167055019) (lf 1135023667417153620) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362543153) (lf 9150368781461153497132) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 639585922467348488) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 3490121) (lf 8781532981377116962864) (lf 96217938911371)) (node (lf 97318524477583) (lf 1008906378532012056) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893214411) (lf 8265060175009817395246) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 7674701293364533772296) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3825410057) (lf 3359103) (lf 3825410057) (lf 3825410057)) (node (lf 93694038668630720082395158) (lf 7084324430306089467934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 696403) (lf 9150512907644345892928) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 101159096745996) (lf 2007157) (lf 2007157))) (node (node (lf 100616656707719) (lf 878301994438541356) (lf 100616656707719) (lf 100616656707719)) (node (lf 11658900736126696767532) (lf 6420241649148895789096) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056413) (lf 1004407180038225934) (lf 2056413) (lf 2056413)) (node (lf 17114816755) (lf 8781695092272004923406) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 1062940778772791334) (lf 13221666949)) (node (lf 59927477723179) (lf 900806791724777496) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681079912863791333380) (lf 9150422824656682041388) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 6789149491433807593480) (lf 1892455) (lf 1892455))) (node (node (lf 122889) (lf 3359063) (lf 882806690624864312) (lf 122889)) (node (lf 8781505959783715651750) (lf 954868679756480536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 8265006136212335362102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 1044909888931430408) (lf 15906480301) (lf 15906480301))) (node (node (lf 14765211796) (lf 107214597963800) (lf 14765211796) (lf 14765211796)) (node (lf 9076653869361651826838) (lf 9371729702649489375262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 9371873840927309676616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549861) (lf 1044942872669356044) (lf 16980549861) (lf 16980549861))) (node (node (lf 57727112241189) (lf 918841538581725238) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216705591) (lf 7084369471799921393704) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 122606687060006) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 828755793682972708) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4899151881) (lf 3211569) (lf 792727001495896106) (lf 4899151881)) (node (lf 129754184655018) (lf 954855485616750616) (lf 129754184655018) (lf 129754184655018)) (node (lf 1646665) (lf 9371846803936382615596) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004648) (lf 8781415865796572561416) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10035389090457404407816) (lf 3178857) (lf 1044949469739221052) (lf 10035389090457404407816)) (node (lf 11879702697) (lf 1135019264605519896) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644900102929465414) (lf 9371954895824997842998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 96760244764684) (lf 16040911023) (lf 16040911023))) (node (node (lf 6509813785) (lf 139651063988248) (lf 6509813785) (lf 6509813785)) (node (lf 12953526455) (lf 7379562407478526738462) (lf 12953526455) (lf 12953526455)) (node (lf 2023647) (lf 9298276019115222040654) (lf 2023647) (lf 2023647)) (node (lf 16577781943) (lf 936826793187639310) (lf 16577781943) (lf 16577781943))) (node (node (lf 57728185999369) (lf 918841539252813888) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115691307167) (lf 7822284270745919422504) (lf 106115691307167) (lf 106115691307167)) (node (lf 2089183) (lf 8590614588) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 96765613572132) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2885804043) (lf 3326269) (lf 1044928580629102634) (lf 2885804043)) (node (lf 25841409253391) (lf 1144008871808172056) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 9372080991117006307372) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638012073) (lf 7231952413996934955016) (lf 15638012073) (lf 15638012073))) (node (node (lf 14295408773) (lf 3252619) (lf 1044942874280263748) (lf 14295408773)) (node (lf 16308986035) (lf 1144052852273938456) (lf 16308986035) (lf 16308986035)) (node (lf 5436465225) (lf 9371954898024021098554) (lf 5436465225) (lf 5436465225)) (node (lf 15906513073) (lf 828755793682972684) (lf 15906513073) (lf 15906513073))) (node (node (lf 10773096719422698307588) (lf 1116999920575774750) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 105015911276715) (lf 9298077834343338311710) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 950373879711924232) (lf 15101272277) (lf 15101272277)) (node (lf 136905641238713) (lf 8781478919489890746382) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1044936279962468488) (lf 1008916280780783688) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9371810785588751483038) (lf 8265069178910537269288) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 106994141370981130044981282) (lf 74770817318920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889590849) (lf 882809985133166628) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 114357799878692) (lf 90119)) (node (lf 90067113590792198824411146) (lf 1008918479804039244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738356260913) (lf 9298167911833444024360) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876131) (lf 639585916293333000) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3440961) (lf 882802288551755824) (lf 13624500363)) (node (lf 34637770711055) (lf 918829986595848216) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906181) (lf 9371765740242601426990) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 9002839845076273135624) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080563207) (lf 3473785) (lf 1098992666878574672) (lf 2080563207)) (node (lf 16443187349) (lf 7379454321087469649950) (lf 16443187349) (lf 16443187349)) (node (lf 6510223433) (lf 7600959383852160712768) (lf 6510223433) (lf 6510223433)) (node (lf 130857454665904) (lf 1062942977795899404) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1368103) (lf 878301994170105896) (lf 1368103) (lf 1368103)) (node (lf 855786745484361882) (lf 9371873817837565493278) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885001) (lf 14160265228) (lf 16711885001) (lf 16711885001)) (node (lf 9187586568371679461560) (lf 1062927584633257998) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1335435) (lf 3293467) (lf 8560081975002093977638) (lf 1335435)) (node (lf 8633913990596238000266) (lf 1144037461594194016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 106115624272048) (lf 7527091331768779194412) (lf 106115624272048) (lf 106115624272048)) (node (lf 7315693637) (lf 792708304429416456) (lf 7315693637) (lf 7315693637))) (node (node (lf 113811198828687) (lf 3359055) (lf 1062947375842558002) (lf 113811198828687)) (node (lf 105015105904807) (lf 900822184887795736) (lf 105015105904807) (lf 105015105904807)) (node (lf 8634004080183119200394) (lf 9371873826633658515502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788191944845590572) (lf 8707745983091911983112) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1302683) (lf 3506559) (lf 1302683) (lf 1302683)) (node (lf 101717107957927) (lf 8264916051025648255006) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 9371900858127027437632) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 104457765879820) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 127005338427527) (lf 1008913530458210348) (lf 127005338427527) (lf 127005338427527)) (node (lf 35738356244527) (lf 6862972514117985091624) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056403) (lf 116010288283684) (lf 2056403) (lf 2056403)) (node (lf 9372081034555501134010) (lf 765703198936973348) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 8560145025396877279270) (lf 10134560903)) (node (lf 33538393350157) (lf 1116979577059786776) (lf 33538393350157) (lf 33538393350157)) (node (lf 7822338331541218279556) (lf 7822284272944942678060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 8707610875103090622472) (lf 16040927463) (lf 16040927463))) (node (node (lf 5436219407) (lf 3440987) (lf 882809985133166652) (lf 5436219407)) (node (lf 3288719405) (lf 918844280247222296) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323589) (lf 9298059833138968330294) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438094895) (lf 1098953084459974664) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2080563215) (lf 105557613084696) (lf 2080563215) (lf 2080563215)) (node (lf 66524816023607) (lf 9297978755151535980574) (lf 66524816023607) (lf 66524816023607)) (node (lf 581655) (lf 9372081006510169096264) (lf 581655) (lf 581655)) (node (lf 8523817079) (lf 1062963868517138444) (lf 8523817079) (lf 8523817079))) (node (node (lf 57728185999399) (lf 864793393975787578) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823216672815) (lf 9371765736944066543656) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353237) (lf 1004407182319927344) (lf 16980353237) (lf 16980353237)) (node (lf 139105000128748) (lf 1044928579017981988) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 92368171745412) (lf 3277107) (lf 828755798514925610) (lf 92368171745412)) (node (lf 26941189349415) (lf 783720896249823256) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874309) (lf 8265069181109560524844) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 7010555456314998652936) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013707411) (lf 3244397) (lf 1071984262045827132) (lf 12013707411)) (node (lf 12953460905) (lf 1135020364117164056) (lf 12953460905) (lf 12953460905)) (node (lf 131405666967695) (lf 9150449853951027707962) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452463) (lf 127550328438796) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 794649) (lf 819744752982736926) (lf 794649) (lf 794649)) (node (lf 136901614297257) (lf 9150449838557864919070) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 9372081013107238862932) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 8781397854696597929998) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 128104984289447) (lf 1008911876090232867) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551866551) (lf 7527172394363048755240) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976714764496) (lf 104462195253310) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443547838) (lf 1062950674377408548) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 127551939608612) (lf 548883)) (node (lf 90068884532267569981440010) (lf 954876383787122766) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 4362592313) (lf 9372080988917983051816) (lf 4362592313) (lf 4362592313)) (node (lf 1990891) (lf 6789041405042750504968) (lf 1990891) (lf 1990891))) (node (node (lf 5167751181) (lf 3227973) (lf 1071953475719888944) (lf 5167751181)) (node (lf 91276186993368266130636814) (lf 1116988373152940056) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7969930299079227113608) (lf 9371783754641110941742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 936823494652952584) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546503) (lf 3219847) (lf 10671546503) (lf 10671546503)) (node (lf 16376021140) (lf 8264898036627138740254) (lf 16376021140) (lf 16376021140)) (node (lf 123709085573321) (lf 9371846814931498893376) (lf 123709085573321) (lf 123709085573321)) (node (lf 8255332403) (lf 96761050169356) (lf 8255332403) (lf 8255332403))) (node (node (lf 88859811120685952419553314) (lf 1008913530189774888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1126002723126591642) (lf 9371900839435329765406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007709) (lf 116010825220108) (lf 1007709) (lf 1007709)) (node (lf 8523849851) (lf 8560145012202737745934) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 8560118003799113007142) (lf 2483101701)) (node (lf 33538393350187) (lf 1144052856904466556) (lf 33538393350187) (lf 33538393350187)) (node (lf 12953518256) (lf 9150404810258172526636) (lf 12953518256) (lf 12953518256)) (node (lf 15906709733) (lf 936823494652755976) (lf 15906709733) (lf 15906709733))) (node (node (lf 927837191354310794) (lf 3490127) (lf 1044936275599523896) (lf 927837191354310794)) (node (lf 131404458746027) (lf 1008908577555300376) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928820162629) (lf 9371954891426951331886) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 8707800026287440527368) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671579283) (lf 89620801110040) (lf 10671579283) (lf 10671579283)) (node (lf 105015642841255) (lf 6715398556030482104350) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 9298276011418640646208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549875) (lf 129749620326412) (lf 16980549875) (lf 16980549875))) (node (node (lf 8486285992611741450374) (lf 1144008874291871788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356211743) (lf 7600842277067709333544) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 14160461860) (lf 2056347) (lf 2056347)) (node (lf 70926889558077) (lf 855775192826560548) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 8707908129171172032550) (lf 11208351879)) (node (lf 59927477723173) (lf 783718697226534936) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 9371810775139363586092) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 6494019600652427411464) (lf 16040911015) (lf 16040911015))) (node (node (lf 401421) (lf 3408225) (lf 1071961172301299772) (lf 401421)) (node (lf 3288703017) (lf 1117002666804314136) (lf 3288703017) (lf 3288703017)) (node (lf 1062963875027697860) (lf 8265069186607118663734) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503584176538449985582) (lf 828740400519954444) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 999886538786652302) (lf 113262784528408) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35737953443865) (lf 7527109338470707314718) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827033) (lf 9150593979034708475980) (lf 1827033) (lf 1827033)) (node (lf 17114800375) (lf 1099005860212703244) (lf 17114800375) (lf 17114800375))) (node (node (lf 57727649128485) (lf 1008908582051905594) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691405495) (lf 8264979106917989695528) (lf 106115691405495) (lf 106115691405495)) (node (lf 2072797) (lf 1004407182856798264) (lf 2072797) (lf 2072797)) (node (lf 139104597410012) (lf 96761050169380) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 109962438189190) (lf 3473719) (lf 1062942977796046890) (lf 109962438189190)) (node (lf 34637904994343) (lf 900814488306286616) (lf 34637904994343) (lf 34637904994343)) (node (lf 57730333745161) (lf 9150539918246993887276) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915945) (lf 8707655911099364409352) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1243006692703223812) (lf 3244399) (lf 1099008059235991612) (lf 1243006692703223812)) (node (lf 11289920815357227327522) (lf 1135023662652096536) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092566125265038) (lf 8265060181606887161914) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960209) (lf 8590229516) (lf 16040960209) (lf 16040960209))) (node (node (lf 319523) (lf 878307491057238046) (lf 319523) (lf 319523)) (node (lf 136902151184553) (lf 8265042151815214858270) (lf 136902151184553) (lf 136902151184553)) (node (lf 5973385241) (lf 9372081032898448162936) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 7010555459613533536270) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101716705222793) (lf 1116999922857476160) (lf 101716705222793) (lf 101716705222793)) (node (lf 105015642808479) (lf 9298059825442386935848) (lf 105015642808479) (lf 105015642808479)) (node (lf 123709958062288) (lf 127557509841000) (lf 123709958062288) (lf 123709958062288)) (node (lf 70927023841401) (lf 107756703416356) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 6789167522324991524902) (lf 1204357)) (node (lf 102815948431499) (lf 1144027568137027662) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362575921) (lf 7600842279266732589100) (lf 4362575921) (lf 4362575921)) (node (lf 1990819) (lf 7674485120582419595272) (lf 1990819) (lf 1990819))) (node (node (lf 5301854223) (lf 3408201) (lf 8560145030894435418160) (lf 5301854223)) (node (lf 97318524510351) (lf 864791188308672536) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443753096) (lf 9298023799943902789678) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 1098953083654209544) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677910037) (lf 3441021) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796967) (lf 6420241643651337650206) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206733) (lf 9298077853035035983936) (lf 15101206733) (lf 15101206733)) (node (lf 16577880243) (lf 1062946276330831884) (lf 16577880243) (lf 16577880243))) (node (node (lf 100617059377319) (lf 1135014319756378152) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723570860077) (lf 9298275992726942973982) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827037) (lf 129757338238988) (lf 1827037) (lf 1827037)) (node (lf 16980599027) (lf 8781532962685419290638) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 882796790993616934) (lf 4630814725)) (node (lf 24741897609229) (lf 819741997224149016) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 7379535393577343860780) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 74775380918280) (lf 15906676933) (lf 15906676933))) (node (node (lf 122893) (lf 3473749) (lf 101163660181560) (lf 122893)) (node (lf 131403384938639) (lf 900825483422728216) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 7084387493895012302902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 8707908112678497615880) (lf 15906676909) (lf 15906676909))) (node (node (lf 12550627467) (lf 107213926793240) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 8264925058224903012382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 9150503904843137646664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114405) (lf 1062953972912341004) (lf 16712114405) (lf 16712114405))) (node (node (lf 26940786663461) (lf 1008901984982138926) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956063) (lf 9297942731852075089960) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 14161018916) (lf 8389402717) (lf 8389402717)) (node (lf 68726792364093) (lf 1071947978161569828) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 792726996932493354) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 900812289282998296) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490512007) (lf 8265042159511796252716) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 7674611221371986198536) (lf 1908841) (lf 1908841))) (node (node (lf 663561) (lf 3162467) (lf 1062957271447273532) (lf 663561)) (node (lf 97318524526761) (lf 954875276826345496) (lf 97318524526761) (lf 97318524526761)) (node (lf 1695823) (lf 9371900852629469298742) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 78073915621388) (lf 16040943791) (lf 16040943791))) (node (node (lf 8191210140077751713934) (lf 136352529055768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11511056563710617518104) (lf 9150422816960100646942) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728711) (lf 9150593980134220103758) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 134149009473548) (lf 16577880247) (lf 16577880247))) (node (node (lf 31339370061833) (lf 1135009371618508858) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691372719) (lf 7379562412976084877352) (lf 106115691372719) (lf 106115691372719)) (node (lf 778271) (lf 127557509644348) (lf 778271) (lf 778271)) (node (lf 115457138711704186634616894) (lf 1044931877552914468) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1812045835) (lf 3195197) (lf 8707718980185845383210) (lf 1812045835)) (node (lf 61027123601455) (lf 1008900880973791256) (lf 61027123601455) (lf 61027123601455)) (node (lf 99135754527527676485861384) (lf 9371954890327439704108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 7674647250169005228040) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220741) (lf 3482023) (lf 882809989159747646) (lf 1220741)) (node (lf 12282388627) (lf 1144037459110920216) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 9298113878533520130106) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040730801) (lf 91263491948556) (lf 16040730801) (lf 16040730801))) (node (node (lf 1400995) (lf 954870333990141982) (lf 1400995) (lf 1400995)) (node (lf 34638710399019) (lf 7822338308443889827870) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 1004403881100640264) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 828740400788733966) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 828759099802173576) (lf 918844288233209928) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7084410014100092207262) (lf 9298077839840896450600) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 876647) (lf 765686706262343688) (lf 876647) (lf 876647)) (node (lf 70927023808577) (lf 130849266171940) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 765703204708368422) (lf 1204359)) (node (lf 129205167022219) (lf 1144030866671910996) (lf 129205167022219) (lf 129205167022219)) (node (lf 8657575993) (lf 9297942734051098345516) (lf 8657575993) (lf 8657575993)) (node (lf 7315726437) (lf 7674512142180183867400) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124955787) (lf 3375437) (lf 882802292578353200) (lf 113810124955787)) (node (lf 131403519221927) (lf 1116992771199516696) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 9371864819434403758126) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 8560145008904202862600) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104730989123407855654) (lf 7379472335485979164702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1745107) (lf 9371873836529263165504) (lf 1745107) (lf 1745107)) (node (lf 66528306159701) (lf 1044936275599491084) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 127005875314855) (lf 878307491996762156) (lf 127005875314855) (lf 127005875314855)) (node (lf 1423205656064114732) (lf 6862963506918730334248) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1810587) (lf 1071979316391034894) (lf 1810587) (lf 1810587)) (node (lf 17114816747) (lf 9003074035555431710734) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1105927) (lf 3162407) (lf 1071947978161750054) (lf 1105927)) (node (lf 59926403964941) (lf 918821190502694936) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681115941660810297348) (lf 9371783753541599313964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 747672308961034248) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288457225) (lf 3424599) (lf 936849886153408568) (lf 3288457225)) (node (lf 8781505959783715651726) (lf 1008911876090232856) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 9150449851752004452406) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 8781713103371979554824) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1802394) (lf 102265520603160) (lf 1802394) (lf 1802394)) (node (lf 9076653868811560468630) (lf 6863008537417445982238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778329) (lf 9150593976835685220424) (lf 778329) (lf 778329)) (node (lf 16980549845) (lf 1062957271447273484) (lf 16980549845) (lf 16980549845))) (node (node (lf 31339370061863) (lf 927848737836482614) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576082975) (lf 7822239234749645635624) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305045) (lf 1004407181648838694) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672121417788) (lf 93462515236900) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4899282953) (lf 3244337) (lf 801734200750653482) (lf 4899282953)) (node (lf 129754184655018) (lf 1008898681950502936) (lf 129754184655018) (lf 129754184655018)) (node (lf 57729259987013) (lf 8265060173910305767468) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 765686712033951752) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1204243) (lf 3211625) (lf 1062963868517138492) (lf 1204243)) (node (lf 12953460911) (lf 1144026463994478616) (lf 12953460911) (lf 12953460911)) (node (lf 100948774286038799349235726) (lf 9298276005921082507318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718415) (lf 101158828146700) (lf 17114718415) (lf 17114718415))) (node (node (lf 532511) (lf 878294296917508126) (lf 532511) (lf 532511)) (node (lf 12416639145) (lf 7527136360068471586846) (lf 12416639145) (lf 12416639145)) (node (lf 2023623) (lf 9150593983432754987092) (lf 2023623) (lf 2023623)) (node (lf 2039929) (lf 1062927584633061390) (lf 2039929) (lf 2039929))) (node (node (lf 89462576903014139050622984) (lf 927847087293972544) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200686117039) (lf 8265006128515753967656) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826975) (lf 14161018940) (lf 1826975) (lf 1826975)) (node (lf 140204578889919) (lf 97860561813540) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 10403045515) (lf 3162431) (lf 1062942979138617386) (lf 10403045515)) (node (lf 61026049810471) (lf 819750793317302296) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147913) (lf 6863008546213539004462) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 7674674271766769500168) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1237015) (lf 3375481) (lf 1062957272789778500) (lf 1237015)) (node (lf 8929061901273685835922) (lf 6346436652957855711262) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223439) (lf 9298276008120105762874) (lf 6510223439) (lf 6510223439)) (node (lf 15638077617) (lf 93462515236876) (lf 15638077617) (lf 15638077617))) (node (node (lf 10773348923201055662114) (lf 1135014319085289502) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 105015911211163) (lf 9371864810638310735902) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 1004417075240370184) (lf 14564368585) (lf 14564368585)) (node (lf 136904835801273) (lf 828740405352136718) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8560118009301034123400) (lf 1117002671837872200) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9371810785588483047582) (lf 9150512894450206359592) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 855758700151930888) (lf 1892581) (lf 1892581)) (node (lf 70926889394241) (lf 1044939574134423588) (lf 70926889394241) (lf 70926889394241)))))))
set_option maxRecDepth 524288 in
private def p32665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18948f68e5706fa3a3c74e824104ee47ca8f6ce2f02da08b413691dd8d1246368c68208a3530dcc717804f1c2e3a3c8f68833106e243447e884b10f246a472b826b00fa473a8d4ce2f048247728c6c84f11fa20dc0bf485d84de0c9c73581791c5e05b48e691f1235247dc8ec91ff0e2a3acc315817f1d1e20d4487885d231947fe8f88179064e47dc1148e5723b2473417f801f1d1e06ac0d991ed06d218f432788331d62243434488eb23e61b2c74e91fd8fa20fe28fbc1790c12183c0d9801f05fd46a6735826f064e47348ff91fd009e385c74791ed1066243442591a923ee395a8ffce6b04de47c419391cd02f238bc0b686090c92476475691f70c4a395c0bf8e8f23e620cc74e890d0566212c70b91a980fa46a28fece6b04de0c9c8e691f71cae47ee7478e2f045a0c9c0bc91ed1066243442591a900fa385c88c82b323f33ac474e910f8d12443a8fbce6b04de0c9c8e691f59c5e0a9c74e8e8f048247ce8f68407233b20d48ce82d4a3e30c9c8e68179003a009403982ff0c163a3c0d991ed1066243442591a923df395c1548828a35338bc120816d0416473c344837723523ac28e6c17904ca47348f2c01d004a06cc30582fea39b09940bc91e50366007c02782ff1c2e183c13591cca3cb0994304864f04523ac41368e5684df39ac0bc8e4323ca0994138914b04e609bc70b8eb11d3a020434b837d045147b6717824123ce0c0c75951eb9c5e47a60188e00a3cf05b4315817ea3cb39ac717816d0602387c7478035048205f441a890f10ba38bc120918ca37746ec7578eb10d0a1a9a8f1ce2f23c3090c70051df909620fc10482070bee001c0c851dd86e60df474e84070735476e1b98e2f02da464472b837d1d3a3a3c20387b507394766717822b045a089c72b51d7906e475647e88790735473e0b6822d040d47361148e56900f01e4717803102da20cc403820b0be60612403c8331c5e00c474e816d109e201c43291cd1c8606140be85f50c5606e47598e7f1d1e0ddc1818e7706360bba8e6c8331c5e00c474e91cd1d5a473c73b91d38c9205d4717816d030a1874314862b0c5a3abc7598ea50e2a10cc8e8c6b10c35473e8e68ead0c9205d44198e2f006205b41bd818502fa17d4314862b0c5a06d417782f31d5e3acc752831301c206c470f80130d7a44da8e6c8331c5e472e01891c982da18940c248e180aa06c23c5c03d226d1e0e3c185530f1504de47e88e0826b04dc09a802ca38f05c441f884b03224716003820aa38705641ab51c19d5e1ed435551bf9d620ae470b51bd8d123ac28ddc7b51d5d46e6154804f044a18240d951b786e60e6c74751af84ca46b40218e9d235e06428dac8fd10f146ce2e787cca36305bc132818f03220c6c0218e9d055a385a8d7c645055e3ac28d6c26502de0c640c7818d0c8a010c75882b11c2d46ae4868860904b0ddc1cd480d901a20928d3c4a9234d46a615a8e9c8f8f1f1c2ce87cea34f149c29491a5889a3a928d1c4330899468647988faa33f013c0d7519d921e21728cdceb11c2e020488f5199835606b400e86090451465e3248eaca2cf459c1055195921a20fa8c9c1910086385a8c6d18d05a9210e4038842a3231a1c104468d8d1a1a3c2d8518f9cae39ac8a58269065e3a728c6c4191d69462e1bc8e8ea313004c00a81af0c1208928c3c2930445461637d8eaca2cb09ec72b826505120a1c8b25183a2e208328c0d11101dd201641f880511ba19728bfc90d109545f63b28eb4a2f71ebc75a5179908245de487886289ab007411244cf89aa166c2675175a26a0502409c8cb102515fe2bf91738b9214ea8b3d1671095223e40888fd111d459e4029166a2e301e4700516f91ce45b647e8836a2d718a401a8184a2d31a6c0438226a2cf203c04851659c2e3ac40408697044920a670080b91c2d17a62df857d0bd102c648f8828815f02bc00e80b094a30d441a3835314a1458e1a58355152d45867478eb5082a39fa8afc0410c820642727d15f1c72393c1378e54a2bf457c72082691c75457e13d82671ccd457607b8310a2b7021c2d851598e2a18c43a15157a2ae3a243b18e86a2af1da43b38ec6a2ab0da421751538db6186a8a8c54f0a9a01fc04185b0a29f02043488228910f240c4828886a29b241c44dc8f71135452e7218e6b04ce395a8a4c023002618e42255147838606dc71851458bb2450e2c285eaa283049c0a744878bb6449a23dc48708f6159289fc37d05fe183c114513d8d32089289dc7a50f46186a88dd11b02ae44e6098802c892f19040c94491892e15442485137886614d431c844c8d2b099404a91368d271a5434985b0a26f28d404c8a40a26b04a4095802ca267233c332c9151165198e33285f10cc544c60988088a25f126c25c4d99894a13c26c7c17503f922be6c78d91082a36623efc5dd0aca1f7c2d8480b901622ba896c5db08a6127428484eaa2571e6c894c2110719449e22984eea24b1e843f45123893a132a890ce3b1cc6071c736511f8d2e08a21c4c221044a04b434c869b0b610e1e1c485af070d447634386a6a237042c0978156a2330adc0d9511782660542889c57b069a1dba2c5c58b16ce34a40ae8ac08b17444c5c8815b15e514fe28e853f0b1614ba88ac12702a1444e0b48163148d444670f81191cfd443e0b8828306ee0822886c16d0301) (ReplayFast.packedGroup 6 0x1ebc41c91a10e450d6673f841f1c5e06e41718a5486af003473f835906ae1d948888d7d860a3aca47dc16d0c4a1da40bf8359106a243c43946ab80fa09f4105444d84fe1132299c0df01ce0cc2226c645238d0cc67178e1f006a460210dc17905360cbc0d640f18456003473f8e2f02da06140be862503723ab48e98e42802f08ac0068e7f02f238bc0b682571d1e3abc70086290062061441988371072243447e88f3107e239c40d91fb24021aac70f833104360bfc01280170056037c11480f10c021a0c29386a9095212d48d243319c5e05b43148031030a20e447988fb106e23f440881790c06183c30a870b0e2a08a4759801500e61ed439291a70121086e1898e011c5e05b411582571d5e18a4018800d1cfe061441b88fd102220cc486883f02f235f46bf9193002a00a4039821b01220c4425484b51d4a18e422684490c3614cc31e875d08aa12542b286490c8e0cc47218eb124063a728c9ce011d1e003473f8e2f02da08ac12b8eaf0c5200c40c28833121a20fc900817904521a0c8c987b11d69464e717816d0c5200c40c2917d906e23f447386a68d57003473f8e2f02da08ac12b8eaf0c5238040188e8f030a20cc486883f240247ec41c88f311f620dc47e88e702f2039c1828eb30f6a47fc9028e9d240e390c0dc917d06260be43558229223e1844758802d0c8a00fc0c946ab801a39fc71781b902da08ac12b8eaf0c5238040188185106e23f44738833121a20fc0bc80290436464c31e85f70c82186c3558ead096a18cc752517d81ce003473f817905fe1c2c8be8722a40f05e419782ff227e182c00e81b2a40b1ed4717816d0c5200c40068e7f030a20dc47e8879080a0e82901c16d03720a240c752019c5e0a4c14a8e431d3a06e48d651ff9c5e18a400a803d1d4a12d435586830d0a08a414c8eb0a3f738bc0b686290062003473f8185106e23f443c837306fa3a74202839a90bb020442e51f58b9e1f22137c83f109609ba887ce2f046a05b488782071d6201f41528e16888317dc0ca421d886212d4220400d9c5e0874757800d23b7093c747400d9d1e38bc7008031043a3abc1818eb30c5600341b9816d0f6a476a8f8d17f106522464658890a3b338bc1268e8e90bb0a5c112421d801a0dcc10e91d904ae395c70080791c5e00c4115885ca3b3003410e81791c5e35fc8ec837d0d223a3c74e91f1044a02047008e17049a1bc475a8eb1224a0a343e98c20a3e30034747837d043a0a4c14c91f11c8547ce8ca8832a3e33ac474e8e2f1afe1bec16f82dd1d5a3ad489281bd08161f4c5f251ed82da06128ecce571c0200341b991d90439476e0c2883711fa21e41cf51d980f238bc0188e8f046a21760b686f11d624764344885d041947667178625230947060de8e42a3771f4c69948d78fa61b2a330c6611c5d00367178e8f001a19861268e0088f7010c0ca426f84f60ddc10482070bee001c0ca400d88f638bc0b683031d6618ac1808e1f006a061441b88fd11ce20cc486884b1d1e0874700800d11ae390c33081bd04dd235e10e8179064e0bfc00f81ab053e0a6c1498eb11d3a443c72b46619c0200341808e1f1d1e11ec717816d06063acc3158035030a20dc47e88e71066243441f821d0cc2235c8c9864104df09bc756519382f238bc0b691930452009404082ff1c2e0c4c0218192a32738bc0b68265052e464a46bce01109638bc0b68e5700f2235c8d4c20b22f71a1c3448eaf0de23ac246bce5704ca09fc13d8eb11d3a109417486f104c11986700800d0602387c747847b1c5e05b41818eb30c5600d40c2883911e6206c41b88fd1022239c419890d109620fc10e86830cc212a446b917b1cae082c132827f04f63ac474e868b084a0984174517b8d0638bc31586911d5e1ed435348d78c221804717803502f205b4003800b00f203c472b85270a521a5c7528eb1089a191400b819306260bfa330c6831c5e18ac04880791cae1a448e0400d8602387c23d8e2f02da0c0c759862b006a061441c88f3103620dc47e8811106a243c46f8833121a235c10e8179036a07c40f1835f1d5a390c17f8641002e00ac06f80f10a4e14a4752917b0c021a0c226844b095211740488661001a1c7c2fe517b8a523a9429386411c5e05b43158035030a20dc47e8811106a243c46f8833121a20fc8bd80910952111c22e865ea2f738bc0b68073000e01e40c88e5704ca08a223dc21d0602387c74783031d6611ec717816d0c5600d40c2883711fa239c1378ead0ec63ad238bc457005911ee3858e2f02da18ac01a8185107223cc47d917b0e4510fe03c809084df38bc31586f50df646ea10ec1791c5e05b46be8d7f1cd609bc0da81b7039e390c75683270c9206c400e801f00aa014c10e82ff06020c0c301860f0e2e387c75991d90aca00d431581850efe20ec34088cb08ba11ec4488ea5086214a421f421d9cd638bc13781b71c8606d41938179039e3ab432481b1009e385c01181ad04ca05b41b982fd06020c0c70f8e8f1d6600d431591a90482395c0c2821d106620dc30d890d11fa18bc425887923b63aba8d4c16d045a01f4103885d909e23f441b818484df39ac137885d06e647c413291f31cae46a48fd8e2f0c9e19247588ead0c4a47b28f9ce6b04de21748f8826523e947c61b9832702f238bc8d481ab036607ac3278ead1d62)) (q (ReplayFast.packedGroup 6 0xd5c419890d001a39fc71780171cd6072c22686ab237d09be0fb82650662390c206835710662434425883f001a39fc71780171cd6072c0b68319235a063c0c68e570bee47120fbc00d1cfe38bc00b8e6b03960cc40fb840d04de452c12c8b9c84df201c70b83311c8609bc206835710662434475883f001a39fc71780171cd6072c0bc816d1742020474e8229223e1a0c75882730c8a30440c786cb08060c4c8fe433184de10341ab8835121e237c419890d1096005c735800d02f238bc0b6835b1d3a0cbc8e68c3523ee23ec61182291c2e395c03e80f104160cc47584c3586b63a742068357106624344258e2f02da0a9c15a82b30a66395a611c04f0cc208040d5440d802e478c735435b86b6103472b82a91c2e201e7008017017239aa206c35b04ca005c7358e2f045a0d5c419890d1096103415b8828881b39ac717822d02da3ac4344880686b7005c7358ba11cae09a40068e7f081a38bc11681cb06b52e860068e7f002e39ac2068ba110523046137800d1cfe38bc00b8e6b039605e4040822104560d6a5d0c26f002e39ac0bc827704ea466a137c00d1cfe38bc00b8e6b06e609bc74e840d1d1e09048eb83568cc319248b8435ba33a0d5e0068e7f1c5e005c73581cb06b109be1b9800d1cfe38bc00b8e6b039605b41be8e57045a0d64419890d109609bc758826d0d120822137c00d1cfe38bc00b8e6b0396395c1168359106624340b6826f04ca0ad48ef8e4284df003473f8e2f002e39ac72b822d03960d6441a890f11be20cc486884b04de0cc62f985f70d0e3abc0068e7f1c5e005c73581cb0dda3ad475687690cb909be00b8e6b1c5e395c116817902da0834104807d2296463c8d240179c5e3804018826f002e05b4198837306fa476472b817d00f220cc486884b22f60832198c26f001a3a3c3308359106a243c4398eb522c20cc41898356866309bc0bc8e8f0cc20d6475a883911e6206c0068e7f06b61d947598715060a0bfc06f833086b73a3c330826f06b220d44878eb510e600348c0835a933f02142d8441f852a1a44111435b9cfe444420f835a85030a8c8de828091f705e48f242819c5e05b413282a1041601f470b426f802e003473f8e2f0372074c72188251d59005e8e38016840f0994149910f1cad005e13782f5002e100c1378373040e06d414044d5a36a20da103c017080609bc1b9820705033a3c8eb8358840f0dcc0068e7f02f238bc0dc81d31c863ab432481ad0526395c103884b121a21d420191b6802f3a7400b800d1cfe0a0426a8e8f080a308c5d0834914d9081e0068e7f02f238bc0b681b903a6390c7568649232606b470b826500fa081a26ac2f504dd0a0613783731d3a005c0bc8e2f02da06d426a8e570502390c8b291a923bd0a060da84d51cae09bc1b98e2f02da079c75686250502099414f91dd1d610a067178ead0c4a135472b826f002e0bd41b98e9d02f238bc0b682810366193c758868905064632140ce9d001a39fc0278e17050230442028e8e89ab09bc74e8017001a39fc0bc8d7f070a3a3c202835910660bd44868c23107e0c649008e4318220f1c62783331d621fb41468651232d0cce327869709aa06ca137ce9d002e003473f81791afe23ec0da826f03fa3a3c202866106b220cc486883f05ce30d44cf83771cae48048c38221182247dc00e801501020efc199911b1639474e11b8e00973f1a448c3426f836a079c7218e8f02f2005c8b2800d1cfe0c64717816d0cc20d64419890d107e09bc0c78e570c8a46b47588697044523ee74e8b9f001a39fc71781d31d5a23ec37d8eaea34f17342664b9f9d3a005c8d38e571d1e19841bb8b9ea34f3a748d391c78cc23a3a8d3c017001a39fc0bc91a7240220fc8d4c90d10660d628d3cb9d0442088c8b2801d0c1206bc72151a58c9e465e70b9171809e06ca47dce2f0c52005c0068e7f02f205b40da81b91c8619248c98e1711f645c472b868700fa0a04105884f11fa20dc8c1d1e9030945c61498221003a06ba47dd1db1c5d20960bc832f0c92079c14d81ac889b1a242264807a2e2082a299ceb11c2e03c6344828500fa082a00bc17901e2390c403804f053a23ec00b8e570456003473f8e8f06b220dc47e88790a6606cc1978e9d080a2092299c04f232e23ec0068359107223cc40d8833121a212c305819f0c9e3ac4344853302f238bc0b682ff06e6460a8cbc8fb06b220cc486884b02f206bc0d5864f065e47e28c9c29d0c92079c8cf48fb801a39fc0bc8e2f036a074c8cb81ae900f03c472180171cae385c4038281050a3a74758864f05c6086a403c0171cae01f41158e2f02da201c1ac8833121a212c8d443599c5e05b41ac4807801a39fc7178e8f01e2390c00b8e57045605b40da81d31d5a192410d8e9d06ee081c425890d100e3802355c04304fa05b447d81910be217dc0bf91f10d5523ee0b6883f108224344878833109a05fc2f986aa86b347ac0be40f1801a39fc71781b906b2005c72b80f11d623ad4115800d1cfe38bc8b088fb1afb1bd475640f1801a39fc71781b9045605b4344827f0c8a11340c7890d108220cc487884d0416000c078439d809a15921acceb505ca0c4c0068e7f1c5e06e4115841f06b20d34888918106e63a3c6be91e70f5e20e41ce887b91e621ea8c0c0e702f238bc17f870b0e2a3acc747862b23ce) (ReplayFast.packedGroup 6 0x177c1f69116986b049c41f4c238a4616c2608d135027d2e860b38a4c9213199c48487970f912e762a28474921319c430d87c58d5a1e643e248fd8bbe23f22aec55d0ac623f61e9911691e316bc3e4486d920a21b2410c905104123b63a8874d0c3523862e7879b0f91125e2ec849691b71b7c27448d78bba0f843f385af02a1234e2ee83e1222922d63cf879d0c3522ce291879d0e35225e142908e90ff17743d083ed0fd921ce28f853a8a6f147c29b486791aa234a038c5dd07ea1b843f5406f80de004c03848658b861f2218ac67106291b9e37286e70c35218e39587370c35218617a838690a31e441ca87bc909f0dac215484d8b9e1f2a425c2f50715211636986d90c3520fe2ef83d90222054241bc7450f1120c6093813e9053171409e48238b0e19e43c4435b86b622ca40fc6910449201e4668731923e2472393c2f506711aae3cd86838b961ae43e546478ea604442fcc2f506c20ce22f9c5d50e960ec43eb45f18baa1d2c1e487d68bd317642e29142866317641984533922a244a24bc5c50bd511ee23b844d9166110648a8896881b241445a440787ca044488b426f8baa1e3c3f9826f0fae0f36489835b922a24821acc8b3122a207a1abc7a10e9e17741ea87e68663161415243198c8e1f9218ac74f0bba199c30d879f0da61f92177c7270e62186a176c8d510610a962e185ea8503234c46a890884df1fcc107c78f0f7908262ec85e8840f1d3c0fbc739030b16043c24181806e06020bdc6530ca21592070c7a100fb1d6c3f340178c421d8c32e400f82ea194c47040098c26182402481ae800b38bc0078e6b23c201f40078e6b04ca003473b8e2f02da002472180051d5a073c1ac8833121a212c430801705e6002c8e791ee802f003c7358e2f000a3ab40e783591066243442580091c8601f4132816d0bf608248f7400583ee05ec73f807d01c2387c00b800d1cee38bc0b6820f05e600140c2862b040d083e0068e770e1a081e1838eb2802f003c73580171d3a3a3c203807d23aa2192070c1f700fa005c74e8265001a39dc717816d006a03848b581851d5e17c42f985f505e6219c47988f10dda3ad446b8eb083ef005c74e800f1cd63a3c203807d23ad05ee00b8e9d001e39ac747840700fa09940068e771c5e0c540e5817a831b2354411417b86b220cc41a890d121e21fc43991c3079900260078e6b1c5e06dc0068e77002e3a7418d807d04ca05b41ac8833121a20fc430818d00120bb203ec0171d3a003473b837b1cae01f4154800f105239aa03ec0171d3a003473b837b1cae003c73582651c5e05b4721831b036e01f470b82b11d6219140c7883f121a20cc7008e2f036e090c1ac407d801e39ac7178e43036e003473b80171d3a0c6c132816d0086063441f890d1066478c1ac400f802e3a740068e770662003473b81f71d661c34717862b04ca05b41378e5702f6390c14f829d040e3ac470b807d041e213c47e883710ca236c1798005001e06142fe82390c7e0a020bdc26f1cae003473b81f71d661c3471780171d3a09940b6831b05de219c479884510a20c6470b82a51d621a24322817a863301f40218441041d09be0068e7703ee3acc3868e2f002e3a74132816d052e0a4c14c8e171c863ac418d80430c8a0bbc8bc819483ef38bc13781f70c521894140d1851d5d09be2fb826f1d620a043788eae84df003473b80171d3a0cc41328e2f02da081c72185f7001a39dc00b8e9d06361a2472b82971c2e010c0ca8841121e218c2fd82ee840f0a4c14f91bd1cad07de00b8e9d04ca003473b8e2f02da081c137831b062a390c73f8293053e0a7472b8eb11c2e0dec31f807d1d5a083c42786fb11fa3abc41b823903ed09be1378eb1053e390c3208d7c84df17e400b8e9d04ca003473b8e2f02da19147218293053a395c70b837b00fa083c42788fd10ca0bba103c2071d5e0a041378eb08503005c74e8265001a39dc717816d05320a7c1528e571c86385c140831b0086213c421819484df081c75780171d3a09940068e771c5e09bc4878835109a218c1408e5706320cc61ba8e8e863338bc8ed800d1cee005c74e82931c860c6c717816d05da00140c2428182da0dec11c919084df005c74e826511da235c75a4207a3d61bec75682071d1d060e0b68182840f005c74e800d1cee38bc0b68207046a395c14b82931c2e390c021831b037a125c8f98182840f003473b8e2f002e3a741ba826502da0614419890d107e212c10482071cae390c14b831b08f6385a0bdc195000e083a00bce2f002e395c8e9817a802f005c7178295054e39ac0db8e4282f7005c717816d02f623f442782811cd606dc72182b5056614ca0fbce2f02da09ba0bdc17b106e07da137c30722d6387a0fbce2f02da460a0bdc865001a39dc717816d0bea05ec70f80e123160bca0bdce2f0c563acc3168ea5002e05ec2f9826502da00f489b84a91c0201e48b340179c5e05b400b8e4305360a9c15a82b31cd6395c7588e17045a03c442788fd106e0d6200bc1f7002e395c71783590d5620cc70b890d0572113475841f7802e395c8e98e2e802f003473b8e2f052a0abc7358eb10c8a46c441f890d106647841ac400d9c5e05b40068e7f002e39ac0e5840d06ae20cc486883f0662390c0fb826f1d3a0c6472b82ad235e385a18cc26f1d3a07dc1988e43081a))) (q (q (ReplayFast.packedGroup 6 0x1284266523d88a2137a2fec65d0bfa237a91dc03b088d48e621c852aa46f127c2d8490d8226243291ac78f0f7144ce899852aa46717348ba52319c3e1372917c43b0a5a48b625b922b914622da914c4e31c3e1f62913c52d0cca233c2f248c19182249a912c0fb0e85488e085802ca4431d1c90fc78f0fad48760a7813307f10bde17b80e8a43718e42245219893a13a290bc45109c548562c285eea42703ec8cc51b98936137a8d2c12d0279467e2d987fb0e421794899852ea333049c8c4c5c90275461e2268472801b003418551638eb61f9a8afc7fb22a71c8488951478f2a1f92396c72d0fc944fe24d84dca23300f42244b9f88a61232496c039007614e248fc04b0ac9245631a86370f02157c246490f8e3a1a7c3dc490d821a00b2482c4b709ba240e453889e91f31a2c8a9438982ee0e2247bc56b234923d63a5918691e705e489f48db8a22236a0c0c62d030123ae0ba8b9e91c705dc8cc48d982ee46e220fc177083d0876313821c866705dc199435186a2458a46ac1c1228d10f60e4915e85e705dc8c442f182ea44620b9c17305e1082e0b982f2832305bc0c8419582de06520c7c16f031d05c60b8820a841b05c41064431886210f2298c51d0a6105fe0b6817e89bf174c26f452f8a3a14ba295c51d0a5517962e885e48faf17543eb414b8bae052a3ecc5d50fb11f562ea87d48fbb17543ee44e58ba61392271c5d309c513762e984dc89c3174c270417d82da05f2460c8d51181206646a8818913b235444e45fd921e17f2465c90f11f12236487888c90ef243c43b4835921e20d2451c8f71145215647b8854909323dc4244809920a2022464c9051205209e48a88269143245445048bf923e22fa42bc91f10ad2206440892c918f220447a48c59102238a449c881112504964658124903723cc40d48c3921a23aa2fec8d90bf916564638594918323242ca48bf91861652413c8c50b29152e460854a901322fc2a54125904e0492008c8090021064e320816f03251f6e2ea87daa2271d2488943198bba0c62893c511224d46063ca9180854b1774152466182ea1982078c17101e121760bb885ca29f05d48cf51418bbe450289ec177229d44960bb913ca23f17748924d998bb6366238dc177223d11162198444889710cc22545258a461c6a074c52501d106c60ba81b0836705d40d9422182ee08822f6c5d90bd9179e2ec85e6835f05d40d741ad82ea06b20d5c175035514f628f853c8a73147c29c44a7886e129a223c433088d1126219844889d7176c27545ef8bb217ba114c1770451088e0bb8222844f05dc113422582ee0892276c5db09d913a62ed84e889df176c27744f18bb613c23f6c5dd0fd91f962ee87e48fd317743f44e77801a39da17fc17905fd05562ef8154829f177c0a741518bbe05423f3c5dd0fcd1fae2ee87eaa2c30f948b052118f2a45ca907c3db228522ce3aa88b2a32705d48c9516982ee45a28d2c503234948362e2888aa41700ec03352098f3e1e7436c831510c61e0a903c11107de055e2ef81569213173c39a89090f0548161d191158bbe445229dc5810b92147c07d853aa407167409e520188aa15928ffc43b08e514ee39c853aa3fb467423951fb824e04ea8fcc6790f01054e2ef8152a3e3173c39a91790f921f3c8e351ef9d661dba8f5c5dd02220fcc88a473b82060c9218cc75906311cb639d872d108947a63e791df0f9547960888564a3c71cbc42251e18b9204fa203c5c90a3e03ec20351df8d5a3ac23e7c6b30e7a1f3a8eec1c91f5911fe23f8564a3b7246c452c8d51149476645c891a888311448978473088222828ebc189208547562b08494a3a70d2c3a4876ea39f0cdc3de51cd89f6465a443c8870845471e3cc87970c3522664828898a3871acc8e151c58b86222a8e1c6ad0c35449e3719126a37f13d462f51bd8f2a46de1fa91808ee71dcc47f891d923e175448e87d6a36b176415251b18f2617541de874b0fad46be1a591ad8e921dca8d4c69f0f95469632d805f087611da03ec5df07e601f28cec8a71129449e2ef80a7224d14b628e852c8bd717642f5519b80be39ca8cbc45108e946463a78784a31f18bc30d40e18bba0382724c1dd1c6d236e22988da9173235445c4e359d7238d40de8e48914f247c453518d8f36212a8c5c05b00be29ba40fc177103d461e1e3916aa30b1e044598314a30317748c051838cb615dc02f845109fa11d28c0c6e10fd145ee2aa85630f0945e63a886670f0145ce2ee874f0fcd445e2ef9116a2e340f42598ef6a243409c0ee9120a2d7062419244878a22121a489c92510b323dc42c4337866e244a8b3cba10edd459607980f7005945862ef81110266055a8a5c2df08510cde48a8900866b0cd42b18336973b2e743b551438eb635fe2ee8d7ea26f16742cf838a8e7f1474390852e880f1cfc29d43e78bbe101a070c3e701c12e86332890095ff1d1c137457f8a3e15fa526cba115fe0564526511b8a3a10ec2954ba38b8a04fa2f8c78f0be121a648f886897432e845d146e58dca3ac272bc12d1cad44462e78830a21f03cc0164eb38e6223fa45ec91f117a152a758c7550eb2186a5d1cba31d5f17144184e9d85d60c82735c51f22e5222e2ec85190b06179a444c88b1111395e2e7813c9c3f2494456c8f7115935fe3ca87e69afb1cfc2e387c8989f) (ReplayFast.packedGroup 6 0x17aa230c7d1261e1182925c13307160e1c92581528e5b1cb43e5538b9e661d8c79653898fd21fac3ac88b4a70f16d42f253858146027c016531f8a2a1ae4384482fa63e233a2c8c82f115a20b42eb809708a220242c884dea70704b409f5125a24a0e2a9c0c59d0b3e0e329bfc19b0ca94df63f7878f26f71dbc75987d4a6f31b843f587e90aa61d642ce853910e618e445a5377894a00b29bac3e10859050e1e3923081f3172407c8142a4631b1c228849b24621f72396c79523be1cb22a5c4df115a152a9b9d13523c144e6097815502a6043c89c53719d621faa09cc1390b3e050a9b7c7910f791b963f386e50fd14db628886df0e0d4a263dc808f25114dae0c193698cbe4d9e462883ca6cb0f4c21653638f2624729b0c13302a54d7e2e78142a6bb058451c53178e8e4c5a097c12f021605429adc7f115f54d6643882ed02954d5e1e98152a6ab1dbc19b87c0a6a7173c8fd455d8f4215743f344e1893613829a8c2c71e1d4d3e173842ca69b1aec3e5534b84220e1a9a4c5ab0fd1488e0879222a68f15b42bb8acaa68b4d042f588d78aa6155446b534384c644f412c53418b3e16741f0926f267f0f843f3533d8dc21c0a97dc5c125f5493e2e98451249d4cee44d854aa4b7496c0a5522b8b7210ec915533982ce292299bc74925fd4cd68b68810a6671a943df53318e921d1c6714d03a662340c3fa8cfaa6631fbc3fd8cfca65b1aec1314fbb9f764cc49969057049a3bea998c22d0486090477f532d846a08dc7874fbba65a3f3c76e823b1f754cb69968edb048e3efa997c23504724232996c231045e3b8208ac0e502294cae1e283b9078e2d6a992caf702b22e52485c15d16ad20762b9932488bf147422f88b11176199445e880d1202047c23287708a7f00f48d145318a221c1a230c74b153d117e28e853f0a62118408f881d101a22f4485845e88c3118423588bd265323fc3b84807900e1792993c1090206291a992c56d0af62baa991c5b90a5d4c862d9852e8aeb2bb42ba8d5ea63f228425e52db8c624b6a98bc7f5262d135626a83a0a58b4b1408f491d923a179298eca9d02b22d0a98dcb5502b22aba98cc5df0bba100298bc5b318914c5685280c31f454c4e2dc8c48a62310ec29651d9a3b2083a6a6c5bb0b7a35328f7c78f23de1f5a66bc7470e92335a140c76f05021792987c7470e922a8a986c7470e923372985d30b148e0584579530b82ce4c260ac8b90a60f05645c9529788764a5a982c5130bd94c0e2e6813ea603086430d52ff8ada4bf639085bb18914bee28b85eca40716bc90152f9a2264bde75991b0a5eb114c2888494a5e704b495452f18cf20dac41187830abe1cdc24a92cb091942ee1aa83c121754bbe39e87c6a5db1b843f552eb8d72448a47cc7c90f8e16ac3cb88f8a5d30d943a98822923b247446652e78cce1e0a972c5cb0d72132a47cc8f909d14b8e1a68b18a5c31c843b752098e9e1f9c90487eaa5bf0054034522f8ad648ba96ec0810059236604088d8a5b718bc3e352d9814e13c2892c0812249496e92d84e2a5af166c2f352d58f260f043eb52d3a59a1f1a968c6e3259f143427652cd8df61e0a965c03b23454b2695685cf0f2a1f2c31a85dd025a0f5488f838d1afe1a2c0bb85591d624b1e21b85b0a58b016424852c38fe231ea960c36305ce10a295fc6e1223d117e22f8770a57b0b7c1e88428a5771b7c27452b98e8e1daa33bc6770f054ade2b18156a56b22d43f247278aaa154c1e78726a31b04cc8c652b3879e4aba958c19703f14abe096918ca55b1e548fa52ab8c6a1a2c30d5233802a48ca954c7a107154a9e33f8788a54b17342d852a387b622d43f352a1a54229d42ba8c6ca54315bc2b48a76a53f19ec3c1529d8c6e112294dc131013e053a94cc097247948ae295922b097d4a5e2dc912f245614aa5d0cba10ed54a5645f889ea5271e4445f5291816e137a090c12102794a3e31c8444a51b1e843f6528b88a613a2944c5930979477e35991dea50f1d3429252858f2a1a0a941c5ad09a144fe228913ea44f16cc2b485010876489a940c44b0c6e134293fc15701430274050802c85e3013c17851af8cb646ba3e6c79b0f99448e2869122973b017c32d8b9ca4fb1d3c3c4527b8f2a49e63a787e4a4ef17348fd521f8e96487a93ac6770c35456618491590621313602481f89883157c2784b1d87e60542203c57d080d04ee0348039027511ee21d85b908f614b2536cc4114da05648888b1c9893459c2974c478b9e04fa620ca6d02ce31242e28c41188713cc2f64c4194da059c62485c51886159c2bc85e70a323102621ca6d02b22c74093816718921714626920d1882310c6238c4b81f604ea621ca6d00ba059c6249145189616ec3908c430bd949ce07d8538a4e314ac924d1d90f71311692489249887145c2898c43188a10ec22891870a5549be2b18150a4db04448a0526b808a4502934c3070279499e2d584d2a4cb00ec03452638eb60fcc3f65261808a01a292fc3ed24bb1e843f3525b915a20ba92cc78f0fa9495e24992558abe1e22929c03b099d49463ab82f90a49493e2a5889b08e9493625186d509d1492e3d2885ca49322b427052478f1e1d1c3ea52458266055a921c03900d111de3058742889b11dc17bc44d0a55043608682f6a35b0d348d65179a2f249068e387c8a47f)) (q (ReplayFast.packedGroup 6 0x47c0b78841108e232c46287250cbe519e2dc931081cb043c072802c96930e941d58b48a8cb057c0b58a44a7a709449e9537d8e8e4df298bc573262d11ee2b5847a922b18bc48a545b8af6516a0ffc36f03fd508e1b49422834f05d40d34dbb876236ea9d5c625275515761f6855ca65f08b49974575903a15d28d6c57b235950763fb9464a78f16cca0e47c18c721f022f9c78f0be504560238114a7771a5c9dd5347894a4f1a8c6c57b268d1c9e1ae8726963b044458e48db87ca46320c0c5dd11b505b60b6818091d7095c475441f84ae107a10ec03304390cce1558332a8cb1e4c1d59460a8c70bf445954618e8e1f5a9bbc4ef09da116c9bb545f8eb21d5445a88450fd1459e39091670a55241624d8904a8bb0c4418487150e85516e3a4834d0ee1516621992738b9249caa2bd4570ffe1fec4f7545793e6200451554558e6a1f1aa29c5cf270551468058962a89f04b41ea92a88b7f248429987b88a6f15f42df8536a89b10cc7dbc57d0b7e49ca79fc43b0d4a3cfa71ad3ad2725389e7138e35039207547db544b8f4e16c2a24c7212491511e219843709a54ec63a39362a6bf23540ac8932a0a305840ac8954a017173c0b0942726be173c3e587c9060e511c21786fd0bd93f5e35d8eb89f6749a43e34eb9a84e1f2a713ceb920a206ec80548d59c4e3f5c46a8fb3039a3912781d3b11e0507fe173867b03fd511e4aa85cf1062507aa22d393049e4eb2a21c37f0b615106281922aa87f4efc12d543d85ce10baa1dc2e5085d50e62e784370a4250de096879b0b614b96219843725c950d63ca85dd086e14842e781270b6150cea1988010ff228b2a19c9ef0fea27d2a18c433086e172c35c84d29e833d043b18f3ca85f10dc21a92baa04f1aec3e34fd79c4e39b47eb81bb204d50b639a942b8b9e50a63e494278b5e04fa29cc5c90a715096088833ca8470b84100542187a210b2a0fc15912f5280e5068a030876287aa0ec5690bc949262dd92490a5d49d62888b9e8f8314d422545f38fe617ca3ddc66f24e9163e3dd858f0f81506e04b8095182d467e2b9919ea79b020434b93cca833056453b52f78af64bdc8d654179a2650562818d088daf1b7436b861a9b6b324c64c87f51929365e04b8ca09b2702645c24d899b6a364c6c4824f1b2d367e6cf8c0e887b05e40bb838e82df05bc21e541387322fba6f4c04900cd376e30482249b9b168c2d085dd0bbe0e2c1c783291b9937569b3865c9ba705dc1138611005937160ad8b2682c7056c0b18a769b630ca41ff4da98c9206b26c6cda91b1a364c1208d889b5337146d482471b613716121824d1b89373e63a87f918f9373615383fe9b6b36d4128824d1bb510462088dd51bd210546e744119ba6102c2088dcc9ba7378c2028dd29b6b36c41298db4834f18340d3802ca8232d8c21d8b5c9b37366c5b545f5878632da0b9c5f502e5503e3438170a81b18a48f6540b8c9e06b2a04c04f0355501e1e58ce89923025c64846a98d0a1aa2a02c7ff0fe632baa01c7ef1955500664987f1193136f66d88dc5036e36f28f9c049035d379602481aa9b9319240d745978b42165c9a64d9f9b3e1fc46e3c7ef1809367e60587f5180d367604c809516150c7e60287f1181909de8f993ec84eb09d46ce8277063d36766ce8dc684eb367c6f282751b914ffe1db83b107562cfa0d4c1a906754ff61e18be49b7f0eac58a4dbb87920ef45a54d9b877633a218fc265051a0a246cd831f1b753676132827904e6367418f8dbea7f7193c0d753f990021ff46b64d3b8a0a13e42818d3aa7ef18fc32f53ed80860a2c9f653f58d0a1ec435353f386d207e29f8c369084d4fbe1db8bd4a7db19140c852b186be4ac29f5c0810e354fa63c487850cce218a9f3cbdf17b613dc5ec53e58322197c4628846a7c7011405553e1a7be2c3c0b38a30a7bf05840ac8a5ea7bb193c8a745498b46165c09f431f8bb6177c040804f01650c7618f854906394f6e04082a904494f66017910ca7af015402784eaa7ab1a4412b885ca7a718a49e7916f0d514f4631f862526d24f3e018910ca79b0ac411247d98d8e1f629e5c5810b8e1ccc29b53c98db6116427453c7813e44c2910c7ef24414f1624486330076112a915c56b24554f0e31786350f0115062b885b70bc913764928927115a219c26e85410bc94f067878fcf04a242329dfc26304454ef601d8633091211229bdc74726f54eee14c82249c634eec7f28fb3038a38c29ddd3bb0372074472253bb9d0206ec8174fa98c6e18e43e34e279c4e073c0e181db1c45389e71381d5037a38ea713cfa91c4d4ee67ee824d1e354ede7ed824d1e313c5678a8ff31e5a090c8454f15a76e3c541208ee6a76f09341238fd6a76b1b7c28d8708a76700e403653b1a7623fc411b8f2aa76308ec11a8ee49e0741ac781824d1f894ebe18880e705fd4e4e9d793931dfe08e47705393847e4e4a9d7cf2f1fea08dc83753ada75a08ec1268fc8a75b3c1c11a8ee8a75706f40bf53a9837a070c7e753a78f2a21329d1c795274621329d2c18914994e8e3ca87e90de210b29d0c02100463ac29cfd069046e3c9a9cec1bd03863f429cdcf1d0ed23cd29cccf35046e41ca98dd31b272f059c9ae53959fe23cac1219088a72709447df539185324e3e34b82229f5307247d442f18c9e0bc29c6c5bf0afa) (q (ReplayFast.packedGroup 6 0x40484288f90d4a29341a58a68a10b2bc4532908515a504061a68355177e04045e34fa1828a02bc8628f7f1f331a94a0d4e35828a02bc254878b044638d4a0d8fa11dae12d47cc4e358d4a38d2389c7130f4d452e022806691f31e3c47c50bb95e210ec569502787b6458a710c6010c1e1d0a6f3c119023a388212ac20504a925a63ad87ea91f316fc910454f8a9e16c2392c397155d02c62de85d701621c845788ae1159617c43c7849b00be24846c08826816304243a4918d0b7a1dbc47f8901016219940a580970e4921e68c68a5d28de295a43ac5d725251c96570911b15911c7e09c80eb07361c7c2da85730e4a059c52485cf10ea04b4470879b0e3a1f2c34f86bb0a0a28cc2f2808f119e228433284bd2646126424d8a431482147c2ed85b090eb29242e785730b6a28e428285e5119a229c39891e914961d1c3c992d5123a28d41d194a28edb1b1c04c84e08e5b1a44111472582ce03ac282919f01f6290a38fca450eda21d45c985cf270603ac2bd8749069a21d45c9872d172a173c0818b55077a46c4490892301f61994464882110da2e2499191ad023e0c9438f872503920994587836922951cb64bd8979255a1cb438e9313171121d61a6874901d64bfc07d8b888edb29145a1876d1726173c9c1920f172a1d1c2e7857b01d62d543c980fb06ba2e2485d85b907460f5ca30892112461994464852f22961c741aa9027161e0b9ca53476d968625ec4bc8a4501d61db41e780e1172a1d1c3c780fb01e603dc1ae82f517120e1c19a896925fe1a941aa8b27161e085ca63476d8b7a2d0c522857b01d62d543c880fb01ee0d745c4873f0e4225a445886650d4a1cc44808b2705ca52d45ca874725fe4b543b58355166e195c58794a928450e6e0b0839a8d4713dc9c3439b873604e4351815915ea173c3b6812d11c21e6c3e586ad0d7629dc0478307060a4af41c78a8d044a02540408ed68edb04242eb80eb155e0eec091887515ee1e4c8d88921124e03ec33282ed103a2bac0a585b90eda025c04a931109322b8ca688a8c90eb173c4a989550e5a4ab49d1949f07be2074575871d15c62a34991809b116202c40a546a381d616f40ac86a329a62bdc2f889210cca03ec40e873f15d51a8e3a480eb155e1e4407d8aeb12d24bfc3528341287629da1cdc1610735190e1658f72881b10342ca4547842e0e321cdc5d70272056454e839b15ee03841ed875b241e2abc97687eb0fce2bd40918a8d0d861b7c3c685bd077e2b8c6f3849b0136209c41588a90296151c272439b81d60e6c557812d079e03ec17a92b3103a2bac1c5838715ea16e439f878d116225a439886a5244229dc1e5821115190e6e4a989550bae03ac09183c30f265184490866501f6207457585b909561db4991931115ea126c38e8acd0b9e1f3c571851108a623e2080c78f0e8e16f4080857b0bae1474390873f25fe25a44588665081a0d5435186a50d421cc445e8901122e48843ea86430ed6083c1e5839b10f221d409b88c30cbe11443664fd78b9e3f5aa6bd4d707860f2c64554d799fa0efc65751e3a3c61f922bfc57f16dd534e1ea94d32985535631a8742a9a71b8436f8a8d015e0f1434a8f92a9a351d4566472d8b9e1cb495654cf8f2a1f2aa53cb37294e2c9a8a5cb3716aa1dbc38e90270f8a2c9c111820520cd42ee8a592c1166e42ec58754cd8b9216c2a65c3db08595326390922aa98f067401654c581020b02962c5c90a7947a64978931258a47a2a61c3d5223d4b1636186e10dbe28d4520869509c114a621c85292589530655694ab14e952fe2cd85ad027931366268200a97b065c15e54bb840a41caa5cc4550ca91cb63ca872ca96f0e8c91054b587b610a2a59c3c1123952ae3c894aaa847508c626cc4d00d14ed69da8702821b04a408654b187aa10aaa57c119249152b60b38a42a9570e5c99954a98cfa4ac2a53c08f058e3c6aa52c721251148d639086a52469528e16f842ca9430f5492e549f8dbe47a63ca91e90fc95276352808f097951d62889474a9371e4c282891ca9331e3c48e54978aa6497229fc6370a7d5256024806a895714cc33285bd0ada1c8429584ab0ed944ce280843b226617922c7c6a50b1d12ae25587b8a51314cc45085bd0d4a4a22a49c3df274552460758138a91f51fc8ba4543866e150a9ffd47f088d32ee1d783a919752d269ff8b4916b5523638e872110e62a6aa45c71d061d52261f89142a90f0cdc3dc54858cd619d445a532f956e05645ae505b9fb24cbc82d548187d61e84a40548396d205645615481825a44a2a3fc0f7027151f6095813ea8f705645b05479886a14842b250fd8c02182434050858876196c87e441d82f205d419d4417882e104c20e9092882f421420b90b696930ea45a454778c66468a3bac7950dc21f923b6c51d0b72209a238c5770b7a10ec39082f785ee11c22a1c76d0a861dd2a3ac6e3251551ce3ed94499c3e1382949c123252525a62b694488e2b0c44184871505fd259e4b38969005951c61d5839528e11a3e1f49116894f16c4253868f0f95312e2e4812d1895051e2eb849b08a211c444a88a7117a051c26f54718e8e16e4390826ea8df16f421d9166a55f0f8c957546d8e3a21ce2e28872a8d7057c52448738afa03ec439546982220fbc88a48cb82be28ca392c7250392047a392c6210c82) (ReplayFast.packedGroup 6 0x44ec61152bb8eb60f6c3f5504d893a143495d50038a1a48626bec0fb1afa16bc8c44ead9d5a400c0dd904c97432e8429748b391662112a71c7930ee5517ea2f87e6a9c318dc8d154df825a10f2a6ec0ef010a089263fc34706a62a723e0c03d0f810ebe1d78c7e918f231c42353ef87524fba0a3c43b028d1dce3a38772a98305e40ba833e99770edc65d4ac780222b1a6bfc2f529810a9615285531afd536e0bc8177070d536622884f508e545ae08483c522d5534e3f387e50dc20fdaa68c21104b532661df8c9886b748841ad871ea8df16b409f439d80a20e72970d2832605474e2b692e0a35f15dca374cf78aee46ba678c56d0e42474a676cced19ee33c2940d2810999329604b8ca490a31c844284c7f876631faa64c217071d531e2e291a4a9830f8c9a554bd81d64bfaa5ac04f01514a6621d9299227d52ae98286df2953144c2cd859d09d2157c3f254a7955613d4553513f89ea44faa4bc0eb0e3f16ec38f548d8b762142a1dc12d26054d5635e84d0a66716dc140c57305014c4e10893808beb0f242fa5299a6264a62988c43b253315b42dc852a928f1b7c3708ca092870b4463b472f9e3639cc05a8f72895718dc2224107831232b2082c74926a902c62de83992665004605880112875022e04a808a811b1cf4397861a8023057c008408b812e2a22008c159095600445628795128a25243e7401182b2251c4a184ab0e8e523455d9299157a00448e28ab6802316e42b6851d09f2126c2eb8451087620ac45488ab1142199440484b926220414083808d01160042a46c159095612a48e28513156e08242818abd08764a4c87d5299880e12aa6d0c5c526092e7637184ec8fab13e489744ab82be12aa2a5d0d3096a3caa255d20d02b22b0c2558aa50b7a2adc2bb85030a964afc56287470f1e368410882d925322af421d87210a5622c445b86650e62226c48092210be21f545ce83a3152e1b0ca5e8a54a533056456184ab10522a926d0c159156e140c536808f0d4a20a4a648abc9057140c24d9298905304b4414454b82b22adc281857709562a942e285d7028a2a0c04a882b158a4c140708abb015e2a5c24d84511b421d24084854a9057056455b85030aee16f43a3878f079648c43eb8abb1242144c332820910562af2255d20d02b2171455b8503260a2aec24d809708a2137c45484ab28bb4e3455e52bf87d64afa38bc4350e2d163e1cc858e905303ec41452b18c6e18bc2464cf7887633da1f8c75b07e24bb28adc2d7256120ae390911a904f1d6c3f2481b904e20aa077d15b07110046008881b01dd1dbe3a483470edd512e3ca87cea87705640588abf028a5192a13c5bd29551f3e2e787cb23be1f3a3a0c0fb0e81508e188863528b9507e39087bca3c71d643f647cf8f2a173c3e791e323e91d063a08e6aa75f1e549a653238e36227409585b0a62722b445b51e9a3d233941db8cfca3d30ea41e18d2c82c7058c53645a58b4a13c28aac1b308b2193c27850bb8c2a184421b944aa10b017c281865b08f531262b68c488957175c09187910955230602280a887370f7c97640b181620404460839a9593017c52e48f78d2208a2460c8c102b223dc25491b50b064a4c2e285ed0ace4c1417386fd0dfe1f1c3e5871d0f1a16bc3ca879b027a42140758747060e10ac1d1915528c22484491866511924c8c3b5865b159523de2e2920d05ce17b45688a6300de1bfc32d805f1d7923062e2815911ee46d4217842d0aa6159c2c1834106d2514c1d184a9252617b498292d500de175c8aa90bb23d22a9c56588c1159147a632d805f23d23aac21d8aaca17742ec569805f1d5545562eb8a5d14a6296c53288c18a3a16e446048f78b8a2bbc90693050bda2b4457384f30936025c22884df1156226447b915514c54b563ca87cb25671bbc3f248c182461e4c24d88c128c116564048594a5273ea4222439b828a0e6a8f4c7470f260f0c3b9518d8256311a8b1c30702714426156913c9f434ebc1854c4d989a018c1004f99a83e255271ac1ab035a014c0bd4cd782b2298a570c12b044d24b6242892d0891227604382288b1b1a4411344bf82ee096225dc4bb0b1a12fa43cc87907860eec66e487999fa0f2465c473f87aa525c2f542db85b6109a38fc56d0e7d190e2e29382816302c409c410181f604e2058c0fb1c6a0da41a08101028a1c7c2e2920d260a21e4172842d113a1c841ae80b107be02bc0ac8ae114ba2a2c04b864281631c841d185c50bda13cc66b80b107a205645788ae115962a2c3c7923081631c840378159291a2ab40588a5c913b0da40378ec701aa429243cc1450e3e17142f58553241a03ec71a8369260a16f443c94a11f321c840ac94c115c22b2c52e891b113a460a7ccc1450e3e483471a836900de04047cc4879828a1c7c2e2920d01f638d41b4806f260a0d040808f9906ba4e0c3908cd700de0564578948d10f22ab41e480b1824602c27cccec701923d5a71ad43b0202051438f85c5260a17b421782df0dfa1bfc7d08e350ece43ac3da91089c6b0514057910b1f323e8a080c1450e3e0c1c08088f98b8a17ac2a985ed085e1bdca1387e48e4f15542a9833b083a531a080c75f0f5203ec1838e2109521e2c38e8403028a1c7c2e280eb0b7a483498285ed0bd610bc21582df05ca0b9c37e86ff074638d41b987271f42))))) (q (q (q (ReplayFast.packedGroup 6 0x223c0485025817a02dc6fc4ecda73a40924b6c12712de25b489a4c81837a09da1d7c3a9075d306e70680c91d99304e6448b330776320245dc8bb1835191e1f2864691774bec45d85e9183922ee6098a66901b0384a8f938f0fc90b86170958119050b868328cab05c243a409c8a8d0206419465582e10e3a03ac39c8ca90b7615bc29788bb101a0b9c5d995618692016c08f50f5a16e3fec0dc9042a1d31cd465650c58dea557a832ca8d20ca32bc1f09578a0cb2a34ac183a305860b9460d8159166e0f4c6459111195a0e5c3f79560904b08ec11a8ee685c34194412958518360b845d98a8d0692320c1ec9578904b419421288250f0632ac820d0410ed21d948745041a1ea1d9c8754825a0ca1094185882520823fec82181b9176607cc74c811d151941061738425061620948328bb3218a06e4820876519561bec969957b2079431621290651ff21d9465586fb25a655ec7fa50c383a207147d65065a0ca109416183a32ac2430c85a90c50df642ba861d57d21694196832842506160b9460d90c30f5e561a862c6570ec61e0c65550c39fd608d412790672b124312832c42506163fa41728c1b046a093c83290c32b130df43965585ab0a561ea158cacab0b0e5c64583d32afd560eac08c83069a2a32ac0c3d92aff2cdc0ac8a8caafb1f1c858957b8f5a32b2abcc159166d55de9ea87c68a8f00b409a8546aaeb140c226c43b08994bbe35992eeaae71b54945525b88a213f404b925a8de71bccaaf5571807207bc8a541518c5209449e740e58266054478b80f701ca04fc0409380909f0f3c427556f87a610aaab6c6a51e5d55ae2a985eaaad30f74a515341a68220c2ab3c5cd106155961ee8426aac7477c3789146aac342dc849842521a11376363849b09ba1f62895c133225548de91b861aa2570fa489545f98ea617e202ac055035d557e18a879d24f14ade08891149d73173c75c47eda56e1fb2aaec6b50c35556e39b862f0f05538e088815090bf0f04a7142d585aa217c42193ecaab308941e8822697d31d3c3f54acb855219248a74ac99592016c5f44ac995922b2aaabc63308954fd631493f4841b1a1c1065555801e06c40298564a7eb093c9fa916f23d9515ea2b955393da28943fe8a20992b554c64a8cab0ffa324a64ac7ff0ff63252aa9ccb1195a200464b427784ee060a90ed21d07fd554668484fd1a35553e00e801500d555365c88b930fde2e52aa5caf715ea55263f78af2aa8f1fec3fa8afca75b007400a8066a7274e4c9d68253047a3b6a429c6250305211e4238853000f06440038170aa8b044470f95438b5e055aaa0c7f30f7d54fe36f8eb1256954f62c185e6aa772984a9d8c0502b23abc588553b82ce2982a9cc3e1274554de0b288caaa6b06ec0e6902aa8cb519451d8161157d54ce74c846b21b554c625184f0aa5f12d49e9481b82461e440a5849b103554b65cc87f1172d54ae0408228aa5308040fc80490365549e1f6813324ba447c2b193cd02ad412e0c4904aa98b0204110414b824604241dd814aa6ab173424e850d26a9110e2e684429dbb011403480150159092676e82489acf088ca628226962f306c6b38b16aa4b1a6411355238e6a4b4aa90c5df024e4b1aa8dc35d08550a460c48290a78313a4276845b01513f660e793ce9e2f049c0a94edd9dba3c5c12082431e5d3c5e76e8f17049a4f0276ec24f04a2091478742499fb2092476e825327810926124951a9fb33f6477482471fe921963ca8864aa3f1a64111551d8b9e543e3cd87caa523480c3e54b9f8a122e7a8c3c74b0ff224728b5c749069645aa70fc75b0fd930663a79145242a167437b87e48fb703843ad82290d321f92272c7db1c3e139260bc7a10fc930561b7943c982715ec60a85c5230e46d48e2857d18264c1460c85030876017460b85b908825364228849b112a229c9485187a30e4e3460c546782ca29b28c3cc1f0af61c8490693050bda304c60b84f308764c4402e8451230d3ace34d82249acf05745334d259d6617ca687cd0f0ff21ffc6b34d0f9a4a1fc46934d0d9a1a1fc43ff8d0ea51b00741144cbbaa1e1ffc9464b4999762d2248ac58712294c862b49320a3ef15aca33489d8d36227247dc32f054e0df447d91f70451117e2bc845ea5e3161c978459189fa1642918c4f52461050e3a58142a6e703e49b9444d8ad61132951c75b2545110627a8440a4ab1d3c1cd4c4198821faa5e5c05b1795351e2a892549947025c04a8ca29a1b34343fc8d46a51b34bc3fc8d6e87d70fac946551b84963b825f4c05d17d1546633687888f7f1e3c3df55178cf60802a8ac05d17d9544e39a88e0aa231fc4561550f9a621fc4697550d869223d2a85c365257954260118029086a02a4275550786d610a2a82c0f7028153fe85e846b21813a8e33994fe996f02d475143bf877e32daa81c7210f7154061e59220a9ff19a430d52c78a424b1aa7ec23b20b953ee27f8d06a9f302d479654f78b6e083aa7ac6570d3e0b7438154f382f20c22a78c49d09d9347e27f8d1ea9df127428684d0a9db0b441698a4ca9d719f424652cf893a4b3aa3ac49d28e94b4624e92d0a9d3066c0fc488d8cbe10c444688dea9cf243419e410d81e6043235fc6bf04c548e63909238a9cb1274284928a8887143424e93c90bb6114c9268c230d6a110c8914c238c36) (ReplayFast.packedGroup 6 0x35c3e58f651c8216bcab8813c8f8b4b6c3e387c90f8a1ae43c685ab0f2e471c62f8ea32792315c9188c66a1f331f42e7942918fa051c4ce85cf054a409c60f928b085a0c1c72b813d26a616bc58b87cb26561bf437d85e321f14a2e18391e39cae4d4c200499d98fa0a948f1899d1336512a8f1cc1f028e31f4a9c8b17029a29341a09451289625844d289a90ae61d248b592ad10d21c749944c7d983e051c152814d149a4b0c63e94210312478c63a934125162caaa10d341162d478e0a382a518fa4b0c60f814d149a508463988bb26822c9c1e2916b10e20bb404a814b18761e84a6183d523c61b7c0578f64a8431fec0a392c3273b4d0459481472517057484a524f835a502c3ac9146983f0b7c21683dd028e493ca498c55183e0564318524f828e4b0c1ef94a2935b269c4d687fb135548460d69409035618340099138935f26bc4d4518b85be50828a1c5112515431e1d183c7085a0b7c45d509594ee29ec3fd8a78a04f56bc6164f6f94d204245194c55ab6e29da0a3c2a5029a17142f684f3092e159c445938d25f64c144188147163205645344147949a3dbc6378c55164a1d240a34f6f949a14747b78749204e29bc0a38a32a04f1d24526810300b605647d941478cb6051a7d9cb1f1646196c9274f6f94f205644188b28828f051c76ec15914e9051e28e815914e2051c5394e4f89e6524423d4c7d985e30b43fd8c3090cb16e4aba42a586ba0a92318cb2d0fea2c9a152cc7d14da1fdc40082a5029a393c5368a4d238a01bcad894890f2a450c43282e9065218c446a4e4fa37e56d263eca7906ba519a152c2a506ba29b21acc359023d30862ce90268f9f0564594440782ce29e2152c2a518a23082152c7cf054a0fcca9b42a5829a29343e783f10bc222ec164840312d21b7c1528407076602bc174941b1edd0a963ad87e70b3a222c2d789690dbe29341f885e111762034201811102ae0ba476e93dd2316393a0a6c14d054a0d8c1b38a6d18fa3ecc95b84069f67450c7d987f7256e2cb27d9d2b716511f3e3e787f30fee31e263ec14d054a0d8c1b38c7d14da56cc3fe815b14f531f65368c7d2286056c53e4e9b82b629b263eca6d0fee56b23e7cc7b0ffa31f2203cb290ffa2caa152c2a50bd21f3a152c2a5080e0da453687fd02ca29ea203ca7906d2519a152c36914da0a9420387f72b61101e3e7836914da0a9463d8c2f14f20ec420385c31b9f1f2c2d78fb2880f1f3c8e28c59080e31bc1b48a6d029a1ae42558c610876431c02e84191d3607bc84a42a58f9e053415247cfa73a56fc3ca8dcf134e26943e74dcfab7e05349ce92112b76373c53655bfab7629b41b695b4ab7705349a755b794f21fd453e55af985e1fd4619539d86da56bc6398c750ffa4e72ad7c36d2b5e30849ce55af8ffe4e761b48a6c829b0da40a652c3a5864e7463b87ef18e94e763fd87f518f94b0e63992c318f126be4d287f5135d307eadb8c72829b0db40a695bb06be29b4adf87fd04ca4e741fb83ff2b5e307c53d55af8b8a56bc432539d892e049c2aa814f04ca17143fb87fd260a4e740b2893714f6512c53e55bfab6629b2adec5c50bd956ee1b695b994da314461095b51b9e46fe4d389a52895373eada8c511842371640089a91356512a628c7ff0ffa31ca610cc75100231e260ecdcf0ffe1fcc63b44fb983a13ec8df4c1d98ae13dc628414d86da05323bac16914f905360a68775117630742f088010fea29b46109539162d1dd63ba8dc4ab6f05745944dc586d229b4ada83f50b1620046e28a76ab6b56d463d880118ed56d63fb87f918e51dd60a6836914da1dd4ad9c16514f11dd653687f70eea56c60b28a7cab5f0c1c8d247758b8655ac3ba55ad82b629e20a6c14d2b5e0dbc53695b114f656b463e87f90bd231d2ad6d5ad14d956c63ff87f30bd231dc53b83f51b8956bead7836914da1fcc3fe8a7918f60fd40ad8b28ab5f29ec63c836914da1fdc63e95ad87ea307e0ad8b2a829b307c45d87ff0ff629b41b78c1c80ff053403f95aba78202baad4cbb717521ffc5d955a7853e4feaad2c04700cd4f960de864100864f92ad1c6411009568601d929cab3f183c360559d88ba01a2acdc6bb2a1d56660b28adeab2f0a74a5a450f8b06143c96b928aa4af161c92b53498b0e1d4c1b392a6a4c74d248fb4b1d963a16bc9315595a4461592318c63106330c6434044bb811e1a9425d559387be10a2ac8c45109fa138a914c6c72451527624d949ca75f173c9d751858e9e4612272c6c708a2126c27251ef8e421d1c8f753499162229c89f4c41a6923102ac7c67f2b09563636387dca52f15dc3909296ab1710eca6c509988764262ac4c735255913762da84f709b9561e1e086c70f261f72ac2c5870929560e2e6946f09a54a462e792909f634e049c1433582f205d419a4f9d85121f4c5dc4f9b82661e841f6838c800f1914344827f000d3e5e7cb8fb103923ab27cbc1d51d59201640281909c3713f470d86f71f2b3e547cd4e1b9f3a3e5c2358e1a9f2b385c2358f94a3c706b4a0591e2ab0343cc839827f20852bfe2dd872115fd0a461658290aafb45a4348899f044d55ee39a957986da4a7a9cec021004e02b2874c17902ee0e42832c749297931262dc8c48967f01249d94b2f8c1e0bfa1d7c3af20ca2cfc1d38b2ea0cb0e941d68b30911f)) (q (ReplayFast.packedGroup 6 0x135c0a185d30bb2170463287dd26fa1e346319151094d206e0b1938d164a10ec97d8b2089c711440a185d302c617840a384e3165a1fdc536842f25f60b7c59088bb0d8e44fa271c1630b8a17ac2aa91410126137c271849b0b83050c2e981630bc2051c97d8c650fee1b1c53689af1175145e0b18a710b82145c6e24143983a29e40b28c1d02c6483462c81630bc2051c40d8a6d135e22ec60e92fb18c2174c63d85031346155447e8c3d0f26171461a9305185e050c6344c218e960f1c918481b983a058c594881b271a31ba40dc1630b8a125c53c920d260a17b42b392fb18b231a42798c6100ba1144415843b23f9174e2e98a6d02ca174c5368c5f183a29e43fe8a7a8ba7309440d8163268a17846108c270aee174c37088bb015e30ac6148c210ba61b840b19345103648346138c250aee178445d80af1856506c361814709fa3de40ac85170dde4e3453a8f611ef530ae3618163028e2c8c519845109fa026402e84e31ef222ac28b86ef11322c847bd8ecf096a53622e9cc21184e30940b1934518be4aec6158b2b16462c6451985d308a21d24081857702c64e3497d8b251642147439088bd11624c42615d2bb298630946108c270aee058c9a28c29012e05645348a6b1ede1d242c8c591029530a60ac8a72984f058c9a2920d163e05645374c25983a058c9a28b2902b229e2610c6df2129268e24b81629037268c62f816305ce29349c6920d25f6206c3b487650696308495d9045186230ac6128c27204e30a2610c9a305ce293440d834b02c64d1460e86f70bda3084863481b82c64bec90685e105be22ec1738a4d268a30745948c5918c2017c04a850310361bdc36f80af00de385a40dcc1d02c64e34637851d268a2ca42eb8c5f18f24bec6a68c6129864aec8228c3d185e206c63450c79eca29a284ac163208b52a498250278b7a0bda7b2c15918cd3d8662f8c1d14f629e45378a7114e61eb494c4dc58bda058a633cb2925c628ca62fc1630b86125c2a992d50bd9315e8e28b1e98ab05d40fc4c1d8bd2058a17bc56b087613d422882f6935b0a5ca6245cb8b964baa4d2c5bb13591dd63a886670f111d363a8874d0e124aac383416382c61dd44d2816718393146081950c983b29f43f88a7a934b29dc7ac877502c629dc9618c1d149a269429d92a0983b058c60e8a6d182a4b0a4d2c163183a269453649af85be55924d2cc35185a0d24081816318ee55a445d950d121321c402d88d7831a524408f47758eea235c5368163134e2694ada814712111dd646b8a6d02c61fe43ba48d791ae0c4c0b18147085e10ac4d78c7714ee040c17382df2a46293445d8c7300b60d24a86857b10e2063408f80eb23c526be0a3842f02c6548c0b38c5491af235c4d789b182ce29a246bc9af11ae266c0a383d9085526be46b8c2d186a2c9a46bc161283113ee1e7842a82c7235c0b18a6d2a7213ec4d4c1611337059c51948d789f6058c6e2958902c7058c27d89af133629b2379c16714f513ee0b191bf18e906161f0842a82c71ea40b19095030a314453682c982b24d0459341858f52058c0b3909482c7058c3ff81850592059c536874f028e28cc46b8937126a4312164c16102c506160b187ff1351058e0a389b10f0619ec5268147136246442c387830e9e061453b81631176269c4d2955f0dbe19c437986f50cce1bb463384fb059229b49518c2d28160d240c490310f5a40ca27dca7718ae29340308c6d1ec24f142678c5f09f642627b0ce710f5a39ba46bc8d70f113d660ac8b26936326c463ec6d918a749e461bc5af183f167409f4b179d0a39441428e0e9363269c4d28737116a49e43698862935b15ac29749aba18638fa4d4ca6d1347051c2174163828e058c3ff89a282c726a40b18b2693531b841fa807113561fa20b1c14702c631444d1ca6d05be564a0b1d25502c52686a9b8a6c829b408c7b6827d20ad051e0a385e9029a051c1b58a6d134229ec3ff8a769343051c1b59466888310ec220499d8bba502c71a85a724f1266e0b48a7a92c3073c7d747c5856a502a0a6c1472b120532399c32928150a9601e8446829b05342f48146829b0a94536814d0e661fe453e473394ee0536152814d14da30740a38a4d0e6626944d387350a7647c463685870f8e315c35c806118be4a4c21d806f29da140c73486fd1d491cce152816914d9171e9e587330b8e3ea48bc42ed860655da152c36b028f051c15282ed0c63506459342ed933a4d040a38630854b0bb40b082a516510bb617682a5828e0a94318d11125850bb6152814702c218c2152c99d028e0a944d6953928a10a964b0899d136254e4152814729262c5c96487c513520534526865b133630944d08c3722d621c4176814b0136173ca4f8c52933725844ce89b127461094a9c82a5028e524c58b814d249e1f1432b8a4d26da512c01080271336268c059818901363d840e78f5892c326744d8953912c2512a4d8c9a90ff626744d7c16126822caa4d5c5af24dd26a64ce939d1352512a4cec1472b711f160a395b9028e26743e289a713621fd44d547c598fa051c4ce85cf135e0a948138c1f029a293487c8c771176431c0c487c51eca4a2c4708f8f906210027b2d0471bca502474f80bd1f1d1f163e286f90dfe1f1c945842c8f8b36a445d8c73261a31dc2e787c5251610b482286fb018a) (q (ReplayFast.packedGroup 6 0x25ba25bc5bd0a3a10ec2b58875113e22c425b87ad0a5514b60af852c8ba31e4c3c88a2e8a6f05ac0b285e912a914b60b289308a5302b48a0445f91365362198c05b1d3105a63a7807080db309c03685e9142501b61988a17184e05a44a7806d13c210cc1a9852d12ea14a44e69435142a47ac4df87491f6e117a294c331142e309c3d084638bb2171409692c68663253c03689e108c614a450a8331184d14b64a7806d02b62782294cc2702d2253c03689e10a6e283c2e88911122e1cc446485f30a5226fc50987530b0a14b22e8c06d13c2309c2e883950c8627322e8c537141e16ec0b4820f0e4230a4509453788663edc613452d983a118a294c3530e8e474a0b4c94f00da27842948169142114a603689e10b8a14a450b87f7228a284a294c94f00da27842f48a130ffa2854a1a846382b625d222fca0f23a61c844808533291905762ef8133258d01b60ae8a150b9e01b40ae8a150f36548461241638bb250e20aecc291426058c50887fb00da117c1a0815d141e1c8409c80eb262e4bfc50b8745294105760b18a1100da51644a7855502ba23f44ba445f80da312ca488c291426283c390816314224c844588731233e1ea430a86050e8601b43fd86110052008ca588a1706b6491c1d1842705be0b944da80ad044a03141418f6a82c71ea40368c29142610cc30a86050b8a1cfc8d28a1701d648943a387ef0a6e283c97f835b06820e8c215406d88c628546148a1302c626fc3a4894f069a117c03689752426283ca5e813880db253c036815d1421117e2318a151852284c3fd87ef1422285c036934512e901b62318a151852284c2198fb7141e1c8430a86050e8617140b189bf0212175c3a4802b05fe006c3068023129e222c1a689f908be03ac184836913161a04036865b00c23aea231c4631422170c4188c2488c730a45098163137e1d244e685d10ae6402c4ba9539142e1e4c1de87f50fae248449189270cca232441088671856283c28e85b3278e13cc9a980eb0a5e14b44a7834d020646b4404865708c614a44fc4c2ba016484c4ba4163929e058c5088c3502ba25d20b1c35d0866253c7db8a0f185628542158c29142615ec1d183db142e1fbc0b1835a985730d46124c298bd2309e5088167129d30968058974983b177c08894788b43169c2d08564965715c48e646a78d0a18a4353916f27b12c8e34893da8da3025c65346cf995e0e9c67e45f78d9e17dc3684b21964232ec6b54b21a7f234cc3fd8d2c963f3de47ae81d11c2d2a2679187691e9d2a1635b91d094f70a748a74a4f8b86179a4d7c56b06b247da4d1c25b0dda23524d0ce651273030c70848ab9d5e118244ac4510876126ca6c919d09bd206e28e876188a24ceca6c46f38de6293c02e8baa8de7016c02f8a8488c30f4c1ee846119160f741e9889488c31d841ec83dd07c20e8c88886f30ba6059c5498a91127624e454784610f2616dc2b9891d09fe141c2828a89150a2a1c8969277013e028c8b246f387b20f741f083a3190632bc6558a8d0de632b23b0c76110360f74a16889982ce2a4240dc3d307ba206c44ac1671501206e40d87f1182a0f641ee83a3112a487c0b38921149e14cc44c94f70e3a30541b587831b5243d244cc39714ce0b94272489582ce29fa40dc3dd07c2059c54945c78b8e10cc9e5476187ba0b8427246f38af60d343f791ef242632a22e3c5810b8d174e2e987f50ff632d22e9ccb30fe232c22e0c7ef23dd164684981c3208513961b5842e871b024c8a042ed82661e6c1e9815308560e2c1c682ed26c9138e49288ad227d04862538331024111ce1a2834714f10cc62e188308243129c090953714da125c2b385c30bda0cc40a384e314f228cc5348f6f0e9211cc285945314e629ac04b859089c717b427984970ace4e340a3845d028601740ac8c6716522c9458c87490a3a040c98292fb1f664ffc5908a4d08760da485e4121894e0484271879500fa483c4d044e3ab6229b461a8a7d02b22cb2090c4a70242138a23dc0a725a1048609085c10242056c53683d72a3504862ea85c328d2051c1988a330af22ca48da857d164a14749578b1b0f264c1497d85ed16462c8402e84f3093616e421d94d908f622540758121117d11ee2dc849b210a498c526847b245e1b0ca7a44e3894e138c272833114f113962728a6d186a28cc2e0d2fb08e513962f088bb076a1d1c2e18143238a29bc98292fb14e629c404c84e489c7059425384e314da0d74217920d028e0cc43e7805d05ce050c526806f06aa3a2228bc7530cf60d9c3c444e3986a519a253ca7b094e056459544a78de63abc63a44758b0239aa082c56d0e4204120a3d20d028d11ce2f0814314e217a40088a78828f051c5374163823247ba0a3c5c502b220c458f414382c6051c0a185c3241a29bc418815918ad050e0a385d302c6050c9068c5c8287050c0a381630fde483462d4147828e058c2e285ed08e64c144188159164511ce0b1851314e5051e0a185d302c617840a385c508ea11cc28b8a7d0fde1fdc3a38a7b14da3714217842b05be1bf41d188bb0f961e34918447582c61714621447382b2017422881430aee138c45588ad113224948c1847508e629343b487630ec2206c0b1938d028615dc2e98147094e10ec63887f7287a29b2253c16325f617142f58555222a0e8c8a081270a9a) (ReplayFast.packedGroup 6 0xf2429b91a4879316dc3fd85730bca233439882f501c244dca5b898085b716dc3fd857309fe179446888c90866457c88989770e3a27320b1c97b02c613cc27b92e512e5058e4df897b0ae61fd4a1c951d0d56378c2cb8ded0d3e1bf44b989631b96126c2da86a3048e20ba059c15712d602cc0b1897e8167513404d80b312de055c4b5806d12ee1c842dd856d0ffa006c01580290046118c3c687a113021d1c16d91d326f647bc48086c7076214cc4b289670f7a0e646bf896285b70d4c49840b38bb2055c4b5809b289a1714a1c8977234a1cfc4bf856d01d626041ad87470fde0e8c97e83410855026e16d85e9129a257c16d815713a2026c514897b06ae057c4f6409b92da257c4ba89ed02ae27443e8894d12f60b6c03686110052183401183c907a20f3c4dc80b30dd627040d9809b1ece062460a898e87930b6c4af897513da25b40ab89d10fa225344bd806d0c2200a430680230156025c1e489b90dd60f2c7c843c98036008c95e950b06de27044aa8067131e0f2402d8e1292db257c4ba89ed02ae27444a682db00da00a401186c30d8e26e41e8896d05be02ac160497592be25d44a6c95f138625540b2894c938717a416d494d85b617a44af89ed12be055c4a689d0937f26042ee9438937b1d3c60b498b8d4a023c7aa494b929628124bec587092525c602e958a9297252c4a6c029004625324b6c60d00464af4a85836f0361257e4a58029004605840b3816b126225244a6c3d326c255a4056494b82ae059c4a04927924e1fe43ff8a2e924f27cc3f889f4923b1d3c92f48678f42177421b8521025a4a9216dc15713aa0b6c49383d1123a04b44ab80290046219c05591150aaa125a493c2db02ae275409689570052008c0568867a6ae25f216dc95702ca27ba0abc2db02ae219c48eca2102ce255a433c2db02ae255c16d81571d5e25f22e8c72114310e363a3838c88c30ef448e438d8ae61e4c3fa94b285b70e340ab837308c2174430282db0c1a008c493842f06d21a041ae81b110cd249e2e285ed0c2200a417286fd044e24440ac893690cf006c011806926bd1746828846089bb1c84500446188c20e340ab837300da1844014802309ba02ac2e8897f250a524c9d78973045225944b1808f0132081476545d19262059c4bd92fb12e61ea4498843300361854302802305b651344b8806912ee1d0c21d805d0e423aa229bc0eb01f6467c4bb44dd88c20e3426e8537126217440b3897a8ba3173c49882db289a4bec21785ed12e225dc4b9836900ba257c32d8e4e8a6f11844c0893102ae006c30a8605004625fc3f7816712f60b6ca26897100d225dc3a18a1089bb2604498838d06e601b400d86110052183401182e505ce0b7c033822712c6257c4b286eb00b608143638e5c88c30e340ab837300da148401480230bbe049c61a8eaf2222118416f80ad22823c5c2aa88ab07c2516485d85cd09b911869ba8c35024e177c1b98521217617242e684dd08c210b226ec5d11296137451487fb0a6d13763a387ef2b0e0f0449189271192219c4a689c109ba26f24a6c81d129a1a8c4aa9153143125364a689e12225252e2e889c3144a282c51783bd0fea137229bc9c5145225745068a1f0e920d3427b8721266514b6835905904823f121c6c38d0a6e281416d898a8a5314a442842db8866006c21a80230b060b6c4b64529866e474a1c6c537137e252c1c685290a59284602e8a0f8e423b1a294c0290046125c2a9855500e214a226fc15f12610e3697d815700da059422885e1129a255c4ae84fd09361fdca0e8011124a24c4456849709be15541c6497d82b225f21e6c3cd2a81252e29b8165129528160b58536937f14dc0b589be93f341cc849823321e1278638e843314121c8450289cd81f64b124dfc537131705944aa497582be25ea4b6c51900ce123a4a7c3f32a8924ce0b389ec8a6f006c01185370b8a24cc4b6813e926705644a44537937e27b216dc433086a160c28c94ea83ff0fcc03e81112a85055e29b8157137e01b40ab84ff129e0dcc219801b0c2200a43068023131601a44e6894b03fe24cc02f9255045202b40d7893b01320b2c70b8e0b1c12383413f86ff1c3507fe00d8023131601a44a7860d05b625d40d981fe85b70dbc4a783df05b527360b3815692eb0f6c96045a18b0e27320abc94f0e9e17a429b843513da3e6499f81570b0e25d42d049cd86de4a9a4bac5870866006c21a88230cf20dbcad2849282af17a44a7874f0a6e27b40368f9907c22fa499f85af02ae27044aa801b0052008c03489fd00ba495405689b901320ee470941578052008c1b28111067a055c15b80ac929f25d44a7942d12b1253e0b3894e92eb253c4ba89cd02ce25324e6c5e9129e414430a83730c221ea43d385cd2a42059c4984975929e14dc4ba89bf82ce25224bac36b095201b44a784ff0bd225d400d8023285a26fc94f878300ce19e428d816712b224cc4a587f100be3ad24dfc94f285a17a44ba871d0e72262c0b385b512b225444a587f1136b15a4899498b86d610cc00d84350046161c33c8493287a019a4a7c5e90c2a0dcc29b89ed06d625d4015898b186a0bfc4e0842b00da1844014860d004622ac1ee80990d8e1bac05681b3129d262e2f48f9892eb25740b38a28929f3dd47be83171ecd2446a22939290eb05844f647d782c2)))) (q (q (ReplayFast.packedGroup 6 0x9447964ef39e9a402412690e49db706f471e4ecfa3ba38aa75dc1bd205933a674c8ffb03aa43aa673d53b19ce33a2759cac52a222afa754cd0f1a4132ce5f287f117bd32ae65588010ff232ca655ccaf0fee32aa727c9990ff22632674cbe117be1fd45f24ce790021fdc60449cb99d233943fa8ce6871f167c1c7452d8a5a272c12082431e65272e9db90908a5b3fe47ed82471dd908b629689cb046a08b24e5ce4f1fe120163108763100927264e789c90a02272a735c5510aa6195272ed07104f23da2118c79b071d02262cd859f011108be1179073048e3c2a117c231045e3cd2727c52d045e3f52116d06b045a4222722c435086e13a403642f795d62b6457182f71599386ea9287ca90f321e45a18b55077a2e5270bc4e91c274f3437189bf09d5382e335861a9c133c9c78882411dc52e862dc8ba09bdb37b49dc8241048e3bba6f6cf351ff6090c84946d78dc601b436b4da59b4a535c59b83c11729375e39a92e69b9707147794dc58b564f248e34dc184e240626d2d4d716a908fe0509138846708cc11f4d9984425314042814e9aff14145fc44778bfe11da0abc1572369353602e8b06977701149d680ac813f027c6cc4ba597762e945d383bd17712eee5dd83c107722f1a5ddcbbb078e2f5269ec36900dd14962d587e109e10bf617e852498b302649144c2f8f42517a2aec8230cf215724eac3b1230d0f162dd878f0fe60d4c3a38721239e474a1dfd465077e059c0ac8b64877f0594a3243af875e27541df83b9078a2d2a1dfc3bf168129465de8a511a7911ce62c8473185d34f61a78343153d34ce2c3874f23f134962e787cc99770234654d1c723e91d3694f82e70e9a1e224fdc3ed13f5139e158804509ce329a313c627006610c2653c08101592ef65de8a5514a229825decca7177a0d345f04ca7868a29445e14ca59a7a025c5ba4c7b8c4a07548864c7986da1e2240ec5810ac915d62ba881d0ad215bc57946e78f3a1e7c373937098eb50247c64c719d2e3a643d68e9286f743441bd90a898df05d40bb82bc98d31e743cf884526e10dee1bd907298cf0964631cfbb02852016021864104e22012630c2f1208509f613e8285207d317e15694c4831f09cc0c74c5d890a48ea62cc35308e629a20dfc273037d14860bb85230a42316262dcdaf039e375a62cc691231d315e31591ec989b0ca41599408856b193c15a81b2837f06fc18b818f8c8a063a621c03b29c130c631281bd0c82197a615c45d00dd2c861948de4942f2c8450b8cbb1a5130a637f87888b3316a42cc813e984f309c6d9823d1b49309e12782351b81153e2a6854e8497173426842458c8a4fb446386cc847f416c11f8efb047a3c3a11fc253047e415a119c2330486092c1188fc8846708cc774822d1e0d08ce11982451db53096acc8d18983b147ca664b218ebe2c82609c023005202a2590cb21142e1fd43f78d2a974315ac88d4a1f9a8a1ffc69f47e38abe1f8c2744a15942a3d0c87d84b321fd285e59087f90fee1fcc6b44a15942a44142588f54942b12bc25a8f4a942735443fe8d1294230fdc41383fc941b0e04a21495f83ca257a502cf311fee094487649fb82664aa24fac0951949201e2db8573100e270a49dc9b912752786390931093733684036493b9372059c49d44d589aa47b24eac3af182525b63f7896c92cf16ec4b3482f8b7a20ba17bc5b905ed20363ad880c939b090c7ec49b58b6a26d2013c029004d1cce15a8732938b128cab949c38fde491a2fac4370be926fe0438eb2930350bc036497f859a0b1c53649778552453c30493da92eb1a5c99149738ada2e824b6c5bd246925ae0098c4c92cf15b48b349658a4242ea013c027246517d6a84806c867b170c9a641a5876e17d20bec1a5067900d6312803526d205f24b1c5cd0b92468a4afc0492b4d25361fc88ab08010ade15b93dc92972394473917f22da503c00191ec92633fac7f287631fd107667f281c91f55075e498894b224207640eb8e44929724c471e902103b640ba498c931129607040e18e80929724c473181c9210124c60df81c7038a39b245ec177002a00a4040913882635314110813102a521fe28285031599219e31493d8905f13e4a4e479585624faa374cb8917261c845c8460d96d22d8c3908b668ba30b5ca68459787ea1ba40538c408b1f1e543f4455d8abe561229ec53d0ff61fd4517453d944a1fbc514409b8ba22892036c06d0136414226ec011140d026e321809a82bb1aeca8e41578aa6451a04dc06d02ae05644a0406d80da055c26e809b1d5e274204dc4dd00da177c04d859712aa50e4512815d186a23f44e085550e920d34a2c8a19027203ac97f87ef0aba28a20aec59709ba01b42ef9439144a026c4aa857b0ebe27b4aa983530c1a27043a48103105e057450c872123a623fc48088690e6214cc2f98a2907da4bcc43382eb140e0c842c783ad134e52044dc415d8bbe50e451284330b9214f40ae871d0f421dbc6928a28905f25544e0874913da0d4c3af9553144a03ac97f80fb14311ef602d86a3859639ca306c3e700d9165e0368133174514de37e85ee89bb252c03644638e92040c45e43cba922467a1e4c4dd13f5058e0b1887e85b7497c0b1c563189d02ce2a4943880db026c059815712d601b4015801b004600a44bd893102c625fc16d896709fe) (ReplayFast.packedGroup 6 0x29121b1c33106c6171490693050b22478c16f9093085e0da403780d51d31164690684970afa4ffc86d85670b8a17b49829027254242043c9859105be424c217842d06820da41d1806f0ee63a64a9981db160d164686d9277015e3e34061909305ce047437f806f21a243aca9983c116690d8e198836305be0e6e84980cf1e690d8e9408da521a210045c88b3721a20e6c587836328790e6e1659093084a42dc1aa8a4486630e6c2f4839b0b220cc24bcc05d17d5164692a874f182a4c6c9ef8d3d263a0eec86886e5104619e42c3842521d626742c846e5a7be01bc74c81590b43017c5664331873625e45228b790e9e4954198867b06de1684173927d276a2dbc2c084ab22a62e22198cb0f255a0cc21cdc6e51e6652ac24b85530736478e0578f8d02b21a549524f33a95617149068497271a4ffc2a985ed21b60e6c93b80af1f1a030c84986f70fd60476173842500de42dc08e8e988dcb4a043724d3da5760fc436f80af23c63e32372ca45172225e45a186e5069a2dbc85b8369161e018469e8e9892f34aec1f886df166e2e0405792aa8dcb2d0c1a690b706d22c3c4bc897b00b63a6495682df07be424c37282cf0ce62c9c35b8f32a55b2c3c5a18b371bca475a0a4c14921a2030c04a82e121254aae04c8f8ca5530564953502796f6409c5c55081a1022d4a953cab900222b02952ca8700222a3a951c2371e694a865bf8b8f08762dd294cc36508553186133826b04da318294bc691113a267c114528ba8fa08a2940d28100224c2a940c15915b149de51f8a43087628f2937cb7308762e322a1c7210a85498e0ac8ab8a49f16f43df5247a8222d7a91ecf1d1fc208dc830523b9e3a48de7f08251216107060e08fb88ebb180cacf417d8eba05f291ac3c7243d48ce7fb8f31046e41c2917c6a524551b4604a86d0a423017402d8bd6a41f248c43688f4a3fb0f041e38cb889c70f0427151f98d8e13e404c9472a3ef026489051ef85c607ea630d0f318c23e328f1c095012e251a463c191118e1b2a7bec205197206245e744a1802a1282705c3b507562cc2443c7490a511dbe1a388870edd12862509280985f1e8492f81630eae03841f68133185e3e6c3aa86d305e23df42738e0aa3bb017402f8a64a3b3017402f8a52929708e44a545298b7614a28e8c0b32895473e72293768d53187c3544a5188062942403c7fb100d21462dd88508b8315b42e050e9886a43a21c8c7a1072131ee0178c7a8c4f12d431342fd8f460bf24e6c6251399009e00e8026938b14444e250bb8db21b4c36f806d0c350396a6d80e48a531ff429441058b76041216ac27105a9118e2bd84628d9f42ec36748518ffa21428e6c175242146fe31293e480ff16b403f4f9780b23e5a8dcc4f5252d46b61a38353146d091626c828b0489387605c8e1ca33b1d54a69519187ea1b9207ac3f50dc24de407a8fc4a31f328c59c809917053dd63638f74a30f1fe468044a38daa086425151218936461a874c6050c2a4482422c75b02220fcca608844a167558c37e89809c1743a40fd86751c15097675892b281fb1adc12e40f581fa03d405046e7886a10dc6b246e58dce1b927bbd0b320c20a147bb518789ea48f27d4c7f90ffe2e6a5e0cbc11f51358e43195789a1f358c68787f31ac1460e15586eaa2f301bc74c4fb78d8e3eda8b7c6f721c544ee36f92788fb344ec91b44e38d8e138c3ec47878ea60d843c34d639a1e358a8b3c91102854596275806c97830d141a78bc0a2bf33f4657820518ed07de3a9836103ed22562b584f51129454e21d90da8353086410b861b005a1d740d451518fe62e4a899c8ed27d11e163a985850f0944b61da83b1190544a61d883ab1971448636b843725b201b288dc5031aa1441616982cd17653c8e1718f22a1ff33746048189195d43e686e8ff1037a40e287ac5550ac61e02863c6790b0e49d285ec367253d42ee1da83ab1915425684a87f30ff2336a84acce30ffe3372848cafd0ffe2bda840cb4d08762d3a0bdc2d704b101562b2817b00a9416e09983e9225104d6089890d026a532282cd1d90a5d415e0cf81f8a0a3114427a88a72371411636f8486a05f2e443ff8b96a04f10ec5b8500b8bfe19d4a944fe999b20e9467c4f7d85c63df27f2c045194d3f6e3ad83f328493f661fa8597025e01b411f4fc9845e424a44bcf6d112e415a7e2c7eb0fd2158caa1439187da04cc1c84fb781320a427d9c63d02ff37540bf4fa99f522a726c7d4a715510066010801900d2363a7d4c34314bd3e6645a92789f2316ac93c4f7d8d6e19d438449c38d8e13e4a2489c29ef71674ab54f799abe1fdc6b14f75813256423abc3ed26c10c960c583248d3b06dc7f844a389461a7219cc75706713c8e33d9528857f140c00242bb8422177c92282bf057615542b186dd1e4655527b5c5ab0b5a0e2a7b3c59b0b561f227b0c67d05ce4c7a6a5c50d0b963ea46e24c6998d2517a691d51f24f101f61f98c6900f92dde6a58b770fea348a422c675290a211470f4f5d8d5e5572326c6970c9a1baa6b2c4f100d9352e3fc8b769a4f549c7cd4b779a4e20046b24ad796ee352c0b38ad69e670b7c99e4b779e663abc5bb4f3382b22b5a3a6c67b0e993c8e54285d09e0f0e8c95b4efb905e476c058455d8a2a1572779c2b3229d3b9e7798efb1fe6094c7734efb849e)) (q (ReplayFast.packedGroup 6 0x1bfc37b90f301c6135c28d40e38d0a43ac31f861f1d3200bc6ee8de11ff633a4128886727a61a9c9e88833107620f42da84ad0a8215c423288c3118a233446886c90d9a197439887470f1e0e34a808809117e038c03b8124831701e403a83f520e5057625984b121e2568486d4113896612d4871848521b503d63bc9554805f03d4321802e80af18cc88c8140807f0c4c0da803f0226067422d904300ae07cc8758ffb0326210441a93aa82932b1c51e4041997a324c0c48bde805f052407a83e7029203d46ef802f2ad2057402082bc82bb55a41f4815d0316198489390d1257e377ca89804122a60ec46658c2d199e336c3c78efa80830b64020418b8b220dc465e8abf17be0d2485b417f88ba146a0aec2dd2ad2377c0ae8d13008209c20aed09307d2434495f8ddf0082250c1d882d1185901061f494db21d204b482d934b26261e8c17d950501420aea017c14901ea00bc1e9956f26ca0b94134924a805f052407a8041197a324c01792a517be3e340c480990cc2410c68d940b090d00be6498d13005e24746968d13197a2afc0818271197a0f1c868874b0cf643ac3af81b513ce27ac0ae82e31a56424c2de921f18c2248449190730a6621b41be820f249e42a438e86210d421c343c185fd06820c92017cc931a5232f44f689e9157e0d3485b802f212625fc617817f1a5900be0da81f103c607bc87590431d323fec312818b005e01749b5417f997a0f1c868815d05c634ac84985bd2442170463089211a4241cc29980fb06fa522c1074041829203d4020891d02fe441484982e902ba44146ef8de30cc22f042c38e35208643fc896842311061cc48408847031217cc603417f923a0db485b929f0e3a544c2078847068a2bdc56c8af50e9616f4137416f8c4a05fa020c0f50b2201043df90b680830ad4020909305a20b3445d4041868206d46ee8de1058607bc0f881e31d323fec8759043008200bc312864110a620cc41e9195118a064c0b7865d0cbe0eb4237846b08da1194211876f1106221438e84631142238456c8af5097629da15ac2e30569211e0b28a9c8293052407a47bf98fe2bcc1a28cd88dcb26f436c86d310c6518c542826287eb4f547c64149873605241d2c2df077d0cc63328ba082930efc173957f066205241e7929925010526abf833102923e340ac91d686630cc41e7951a86632c3c5a192ad03123a6482180bd18e90ae66898d2108763422134c301027104761fa86e11f8903d608e812717460474134946904d2099407a811d0662424c3df83a521a2211c05382b9055a0acc87990730dca410a423cf8d0662030c84947bf8662424cab481271a5a344c6728cbd077a46c406190d1124224947c68533115a029c15c8c471a36036c06a8d2b2242438c74c85bd0f7e342434f848b0e051b96344864505a60b4406d80d5108e438c74c88c50a361174242848b21b643ac31193f686630b7c16c8331054243441d282bc86630b6416e82df04ca3e3415e83a50b22434414d904306621986955806f1d32149602d89788663117433c90eb237e3fea15ecd1304e329b40478f3484d30e6c08e80f5057a09a4367827102ca2b645578af70f26149419892ab05c626b4959452581263ccc2928ae284d309c41348c351a5a344c67283c10f262afc33083311a121b9428182e321c629b44d686fd122119860498d1b1e6614968fc854524510cc628892ae857b047407a926d04d109c61348c35210109a66d28269212610b44558c6120e609c489e87950e0643cc33092a884e33e34138914084d3369417282e724aa5314a0490732086457c1348f7d274a30b2134cc8b05c2320c1de90d081eb047407a8c3507e20fcc0ff8b1d21a21b7c3ca907304d20af487186f70dde424c4fc82cd04b622ea15ec2bd074e33bc27c8cf2857b327427c894684d3324c6898d1b04d213e48b7909281eb0474198807102d21b841fa91b70b2e154c2b1855f21a23f1403688d3013a03d42c88fe905ba31fc63790b72322521438187070d6e18dc28d9525092607a415e40f5a37a46dc3708169157e27a465e8d291a560d3485b837101ea0b74a428d210e061a7c0824331823a4d041988525056b424c166908084e3043c13c827121e60ad48214525a6820cc4292908102ca2abc8eb82e3298a4acea5d8a76a3af2a74a0491d714bd4abe79990e2a55701bc52f85a11d3114969a08f8d22823c5c84085610ac64aac36f85250fc94aae0b2809915c50cc664983312126318406a80c320e63a647c6952b0f2a011430490f303664aa613990428663339492a92a505c6531419852a5997a324ca0491d717bd49567c69247816e3cd28fec10d0059478e34c952aa253084c04443a5a25233f41d28cdca2a7059457b4da587f243443678da523fa324a840cc9302ca2a32799c0d11e69369667e8cdd077232ba1b1c1bb2085047608e8362958f2b1c5674d4d956e017c52a4b6f96de28f402f8a309a7b28fc2818a3c992302543794b6f80b6353259acb35012a324259acb6101322cca372c06f24223a622c8ca5106e242da198c33120e50d8e1df85c5241a4e348a293ff21b60d8c954924686c74e349ff90db02be059493b433199260814536411d86620d8c2c8811d0bd23694868840125d23054372411d823a164616f84e4823b17a46d290d108020d94974842f023a) (q (ReplayFast.packedGroup 6 0x19ec33a867d0cd6285c9c488b50fca1f8c4638847a1be11267f882511e55015e17180571e5e1bfc06890de80af05dc37f8e4511d224e4423892700260114028844900ae19cc3349389116a01fc3f2813f0aa6258c247405782ee1bfc722892700261124aaf808100ae231c0ce93c0908f391412284652abe174c64a854b0312251c27f8507108e19cc3348487116a209c66449479426353a2a5cef701763d8a122c54b09664ef47988ee11bfa3b4477b8685048924e637f88e902ee3fc481c8f2b127222fc49380451287032474749399c8a3254ad4955f0376119474793bd0a95249e0bb8e45194e020405480570cf219cc33489c52a7e285a02bc12702ee391402b955f02c643f4a954057942e1194338854b00ae172422248e99b523724009801d0fb6112650b84650ce219e4224854b8a9612cc2578f28848b06ec12248dd994e02a4274856111f909f613e903f20320a147b1427d91ba09f413f8f8891bb41c41458f6891a7326c27f8c9c918f34ec42388c38a0e13f46a448bfa1c20a2c7c148939a1a3502447c09516dd22160608f6c9107357468e87ff1aad219e7878853816e3db2423cd351a6e1fec69c4815842e488a0e7c1cf036e070c7f941cf9f5a073c81d4811995636d2407cc1d08951efe2ce947c8f4703843ca477f8456088a3bcd4ed12fe0b3c5d4476f941a25d2386c4ad08763aa2384cf2901723e02366c75306c2208a364c5df2b291aa691191408d43249c5148a250fe61a82353d361077d1a8649389ec86672034199426b815e497c3ca426784d63da41338f6284d709ac6e040d981b2032c795418b83163a3c0638e108cc307e432795288c5b3eb47ad8ff3100a3fe2310c3850e320bfa237c6970c9e460a19dc90d0675119623784648bfb017452c45d387ea2f7c1fa8be30ff62f822d3d433145227b43fb8a208b23191446345658b9a1f1c94887cb0f82499a2a0c5590b4e1f920cfc7a10f3e22d49b8819f03360fda18cc319142d14963fa8b9a84e73cc41398ef689cf15442a984d78caa4ad20c8c081032112ee04b8894895b3434684446f88de354c3f98d5088df1ffc3fc8d5488cb345c68c87f11a25118e6fe8e93096a3a321a2c34515f1116e906806e887f174c6579403195910c62a88780881f1d543f243f5857a30143ff8c0a875b0e6c292805d0fe22fc21cdca5f0fe229921a2d35b15e5068e0d191fc865b500464b432581aa24e207ac6490efe03d215ec7fd1002301a136ce5d04da09ac7c4417182e200ba15dc2a70859076e15d8e2b03b63fca15dc1cf039a3a4215ac1e9085d09c62e68388841f10d46b2419388ba11220c8c2a92969062e06c80bf1f0505c61248263028505760b690d680f308dc0ae402f873600bc79a86f7057900be03c839b1ff600bc9238f8d27aa4e62078c81f007f0214981402f9ff600bc254820f21d618941389073007e410c0de8f3502ba4cd49e7403f80f2064474c90f30d12064c1cd802f0952079452681d3216e3cd40c5815d101e45fc07881711f1a0994141803f2811064601784a918f6064441d42719ff6083c8758625032601e4879839b27aa3e341389043037a4fb44208835279e3cd2138cffb21d60e6c01784a90526207c79a807300620244408916d239106464098190841f01e437d839a832701e435e802e80f301e48788ffb02a3094479a4079a1e201e4875815121e5064679a815d806210fa0a8c02f09521aa4473916d1ff6472c79a4079a1e243cc1cd802f09523fec79a803102a241cc03c8091101e45fc078940f1f1a464cac04151805e0e6c1078e991e6a07cc0a88f8d0176438c245806e82a307cc0228297194e539403586ff24a504960f98649052647ca071c1ed1595000631286411862237446f9195106a0644000910c807f0ca48684033865a1592017c03321b604949de90eb007e054462185c9007618dc219845d1e6a377c6f18ffb005e08ac6f682370de241cc879869127aa1b047c680e320860a2c8df40e382ee012414988eb226a1e6c077402f8066436c09293bd21d63cd401f848521c6054462185c9007610cc01780e30c4a3cd4018818b02ba20448b6910d037a410c0ba8049182105762828090824b3cd474c8151056a3cd40928e9882a300cc86d803f08ba0574242803b277a43ac87890e31e6a3fec08990430e1202ec7c681e52295044e0de8c3126ce0542019c15d1e6a00fc22e8ffb0c5a044c87880332126034c871848b21d627340e7883d118a09c2019cf35007e057408990f11ff600cc11b907327aa3e3405d819280673cd401f815d022643c40c58ffb0c5a117401984b1032500ce019888f0861044e7fd803308ba044c31382511122224c4748815012201e403a90731f1a0aec15ec0d121c50aee24584e721d61aa487942b58196424a138d3f70dde43ca107c0c91e6905760ae8f3483271bf4871415d81923a6201fcf35007e033c84940e381a6424a01fc0e3007e568486d80e31e6a00fc37e90e302ba1bec875818b0066119c31180bb08623e3444993d5102a41cc7fd8237012100fe0718f35005e178487880d121c61bdc28d90f30d0a3fec128819321b600ec90d806f24c2499417182e703de00fc53690b7253e11ca0cec59b28dd064e79a952f036a01ba071cf351d32038c87881258dfa033487140e39d3200bc2f080cd21c6) (ReplayFast.packedGroup 6 0x1bac3258acb904601a2259c02f02e2014c75c86f50dee12cc2e989470dbe1d3c3af8171005e19d414c82e904d608ac56590dd1fe240e44f58f2a95971d7c0628aca896707f433a82991d721bd437b90f9178212cc23286df0e9e1194135854a89672f848b88641037a12cc7fa4be1a1ca12cc7964bc18dee1bd487c86750532285c36f8fe50a97152c32080bb17733e140de8f5a8c833b840de8f2c83fb19d414c8eb90dea0a2432082e303fa050c9c893cd1dce249c350861f008628a41b689cd942e1b7c6938099012a2cd44e688828c831bd4144867505323ae42e989470e9e1b7c13586f70ebe1bd414c864112ff08ac174464185122b2c4bf90dd1fe2190481c4acb9da23d8c7c289eb1eb525fe1448acb12fe02ec770497f8c8202ec77b464193d619044bf8dfc959702ec7964a29992a1d7cad1461f8c3e18947fa49f9959643924ddc5e32101251e4a38cb30ffe1fcc60449b38c4a1d7c7d9886292f338ac74982391ca51f8e3f188d891bb23747f98e2b03ba3f8246ec8dd03a2074c748497797522ee43fc8bb2927326ec4db87f91365237685781d51cf12076873906d050a3e12029ceb900a51f8e0e381bd1fc11efe05b80c91c211b365fc8bf70fde2fd228fc8dd1ded118e7988ef704fe3bfa1d6cd0f1d51065686f80cd1e5d044e3f48085183d015e5da8bb30ff62eda029c171005e015c3808675032a044c11582e505c61d6450b87bf0fc6014c6f286cd00dd014e017832d08ca285c029894708c61d7c40e89390ebe18949e7883d118a1974331863f08ba0eb474a405380a6118e74894f91f09014e3af881d104e24e40ea81d31af635e42318e79065206ac0d6800f1c6a004c02987510a3e161c22349399eb6231e05a8e2a904f209c0ea8e951c220a3474548279fee3d6c1468fec903b3cc477089391bf91f8e2328a17009e453c65385ff0a761444037844508c625e41d689468f7f285c3af832d08ca1efc3f1903b207a3bdc81f8fad096a18fc4bf90371c7e121403747e3903a1f8a3dfc139048a0a24463475985c60b943ac89770fb61efc413497791c606ac0d68219182e17fc9d047598eb2314c4bb49398c7e25fa3f1c8dd12721f8c4f5c6410c4a19749b393ce92ef174c64a881d1ec602dc77b481d927206f43f1d0e705163e123acc1250ba604e41228289903a3bdc0648e3e848b00e48a54125937a478c93c411380ae065433a8701028626fc502811305ce049412289770b161a84144843f051a258c1e78223016e02f40048dfc85130d949748d4709e2146a122c143140a3b9c33a89bf124e0a2435081b3087e09144b1842511560b846a384f10a36284c22e89f914510a260a189270cea26b404087e30512258c21283d30eb11f8e33a8081124e3b9c1228963084a22ac3acc8c113d64f82122cf9d0fa606f465a8caf13f23fd2092c11300ae19d40ca880d29860c6c34c86cb044610943aa8601027248947d041138286281433a8057032a26fc3808113142e0cb43ac824503c6079494f81250d420a344b188fb1a8e1f8c3c583088d433e1c76882511eb504964d68125032109163ac8057032a044c19686a1028619d40bb89270366020409c8245007201148874245848a285a4b1cfed219a21761288f268eb3015c0ca82e88b1706ac0d6801d1bb506ce46e893904a22172089c1431b12015c7738675032a26fc3808541101a0c6c64a82e90d96154c2af87590b1613c4089851b124e07940d984930026007411283890c02258a2c5c6750d3226fc62f80810b16058c460411391ba13c428d845d1272044c42ed0ed05163e1a365c7e5182e547a34cd11f2a3e1fa22c5c1431b123b9c33a885d135a1a640968163183a38842c5938b0ec6032474b431b937a348a0cac67504ca0a5c14a829305b20b7416f81431dce249c3208bc1037a3fd47fb8f5b1dc23fb434280430fa61b2c4778843032a0c4c18d8fdf17c2023c2324be188921fa401286209783174c5f48465128e2c3e047956c924f249c81e4acb9fe608e48364a29a1ca3fd48df903c903b20740de81c91c55284e4fa8b3a93f31a943f88c9e87370e6c53149eb91b220740e381c91cf11dd63ba81b29127343444987f31a85279e8aa81b30b5619443f249cd90022e024bfc62503aa375463d497980be016c68685a092eb1d4c1948788928f301c60787f917c50cb61969405195a1fe465a48c7928e25d44634947928e297a4bac7ff12d3059c52a481d9fe63a440dd903a8a3f147c40e494782ca059c5ef48c7980e05ac5f1427b928e231c81f827b20e1251e83490cf04fe40d2474c5410bba25a43f585531c69236681d8fad03a640b2463c289050640623f1c4f112fa146a386c70d0876343a339c4590a35112695f95250fd109161b681fc824b191c46c40578dfe19d40bb8057052e0a5414982d905be050c4698e4508920914232955f18824e2433988c680af19d437f805705ca1f8c09288d39f0e437c05d8f2e824b0b944df86ff0fc613b40a182e70892234c6d492bb11d20492469c449048a234c49388dd04a224e67fb828b1eb5249e77b82511f5923a66d48dc9003a213c1104125887e23a476888dd01823bdc0928dfc91d3094405d8f5a91bb3cc41458ed08fc726fc4d6808111ba013402884e911fa02ba33ac26122cd015e37f8e4502ee015c0a189bf05d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33484480d91d1d033606680d31cc9198e06785408b8f171c21645f79e1e03646fe45c78d22556404082868b2319ec33c806a8acb3ac461b87e489b303546fe405780ae319a26bcd0909ea346a231ceb109ad10c6758856487eb0db40fc42bd8862195213ec0c504f9015e02b82e30286009c37e8f03057a009c02b82e705ba0b8c0a186fd13763c0a02bc05718cd0a2e8ef9146846f3fcc796823720d909ee9cf8fec80af09ec02b80270dfa0b7c17281431e060af41458bb2857b0344231428b8a0a141c27f8bad175653945d7427d81a23b4213dcc67004e1bec37e828b21f1073e0e7827b1311073e6738eb1098104de844869d207104a60e790232752422a02bc05704b2318c02bc02704fa015c0948137128e314c1fa4137826e49ec859827b931a20044c8413792ee09eca298c47024e0ff2094c0270df604dc0944057804e1bf437d827d057a015c87c8ba8857b09f401382e90d7a0af418ccbdf0a0a2f6215ec0270df60a2e068831885130bbc920427d82520a8401386fb0dfa0b640a1827d143e1ae48c08ce705123c0c35c828b131a2fcc2e3850309f22fac5fe84532b0a161c621927485171fe46bf428997be2f645f2850521921f4c870427d804e1bec09bc2890fc655c409c412984fa04dc013812912ee56a44c190b28253009c37e86fb051643e409484d917723d8a094c0270df61bf487c81290bc626dc65090b309da3e4464a41298df61bf487c828912720cb42e78139027e178c01c8129239e328209bc2d9028604dc7b48f5b046e3b4209bc0270dfa1bec13e86990dd604dc81f90e71fee43840218625237e568c2838503057a1ae45f9413784fa04dc81c8ff120d6437402186890c4a568c3fb8590826f136409b8bfd25a2121c5f9850317d504de26c87f91002141c2fb88ef026e210c33193ed20751bae13e8bdf0dd640e47f8906b21ba010c31295a30fea438434485908dd7141427f8bd9259e2f6a34cc0270dfa1bec2a5c54b21f10a2e81f90e7037a3fda136c26d112d076e0ed8fcf1cca0754845418b83160a2c7324675878234b2325c7a305e1030606086ea8c8307d4217461faab210b22b2d4850fc90a1e14389a08a8311fc7324325942e1b8464a428b910a4222143c325017a3db2133c28b2b45030614380cd01823b42023c047123d0536133814c89a719e4037447f81923c3a18fcd9f063e1fec23f44c18ba6451c673447f8fde3022237c7770ef611fc03743db8f7e3b4405e8dfc8633190477b428d81ae37f2138c59f250508e668c8d130fea34520fec2e9052a287a0b8c3db0eb605c20f1c29f05362fa20d9c7890b0e01ba0b8cc370fcd050683090b104723f8202bd03920d609fc870405380a626ac816405380a606ec8618fe080a738ac0dc8e78804f015c02985cd29de00bc0b886750526050417382e51062162c0a189bf101a362426884d3004e1bfc28a87c1167e15940d983650f0506ce33a846f140a127c350843f051a36744b1832911b9050602b8171005e19d414980530b9a0c640d986f70a2a15940fe82e303c6050c4df8d8909a6009c3e08783142e1504365869904e2154c2b1855f010a1f7a013c5cd0282009c2d4838883fb014c2e694ef00ae00bc33a817105260c640d9849f0a2a159437b82e90eb2251c1969583098207f401d949483fb23740fe832911f636c447181ab035a37340938381002617fc407449f809e329a0d9c29329de134438089bf113a193c23782e301c206b202bc0530b9a53bc01781710cea127c17382df05ca20c40a189bf015e249c26886a10dee1bfc28a804303663b9c2b2861f117e10fc02b94c30c96088245fc75f1452568a24fc0530b9a127c28a92e0893f05c401780530cea236418c85cd0aca103c37b849f05c6050c49381b30c670cb418d8c94836706cc9c189ac893f00bc17487591452251a207c5cd25c10c660bb85cd288e1bfc37a84d1099e16ac2d6849f137e1f2c0a082e3063219e4751840f142d0c6601e8633117e0c6246cc02f0cea014c0b882dd05320a5446c87010a2a159450f8a2980de0a2250fc94717d2174a46cc5cd0dfe4b82449cd472b1d220e449850709fa220c6ac87fd1a35224e50f8d0709fe3422256c89309591f8e46c87e3215e06e47f94a1f943e20043fe8d40939b3f641df48bf8a76555a2fec5fd17cd209e86c903705163e02375ce8f1bfa02ec70846cd917e40e20fec82721ce3e1414690ca835f06bc0fe42879e5602d47c141fda1aa11b474641af88ce11a47484053805e05c402981af05ce0b9416f86750d2e089400e93fb1d720b940a18675279a1a8434b82df044a4e4437a82e7124e192c0fe835707aa015c143896283fb0b940a18675279a1a8402186f51dce187c9c882e70dee07f43af95a3050e258c21283d31a8e384c6ce41fd8d9a07f40478f2a8c974eb414444b38a0614145f541fd8d9a14146038dc7181106be017817100a63ae433a82990d2e07f432784b30c960ccc171940b035e0384946464b8c9e1a5c14c86f50dee285c4a386eb05c6078c6a38e128967193c4af869705321bd437b81b511ba502c0d78733064e007438d80e11ed64f5c37541fd80a600bc0b886750d2e0a6475c86f50dee07f425981b505c607bc0a19391279a089477389270d42007400a861f008628a44e68d471c26192c3a78aca8c97) (ReplayFast.packedGroup 6 0x31e0008043031605d4013828703d21ae435d838b0286147c21480f1011e10a40638f151c123c3c377939b05a21484798438b8dc21b9c14540438002010c143822d809206620cdd55b11da208a0ccc06701a700e409c4043804e00040ba818b050e034c37381e90336139415a87832ab606646338691054e186c47680430e52208c25683ad04e64994116843b08ca1af4353858c83cf1c34256418b8002009c324862f03ce1bec1c581e70cf201bc01386fb03150e2e245868083cf000401381e703da062e37c818a864f23ac2c5881f0f360ca419380850715135e26b8d128a83182436042bb8576319a27bcff71eb60a147df44d789ae140427b8d068a431f4c698451f854e319a272d55b1f3104a631a8fa081a70aac633404385de1e0a000c04300021b7c37080270de204a46338fe501a5136637780c6898713e42828d1a8917031c2458286851b1cd47b34289851203441464431957e0d3465e4421a9e6218a1fac5dd0fc21dba160c1772272487440a83f88513250c7954267a1ba3a3c23590d2847301bc8a5814d8b0e00ee01d848c819b3b840b68f288087034c01380010dde010c0a686f1019a011412c82b10f2a020413340d3804e000437786f1018f031c069823884cf4d94054414d8086053400080270de2050c7dd812900861a2c9d6861e829b009c00086f10dda4fca094c001004e1bc437780cc8087009c00081290085015e04793508087009c0008043279a015a094c6bb142e1bb4378812907ea251a021c02700021bb4378804303f205341b68a16845b1c24843420f886a10dc8b2414d804e000437880430dde55ec09bc6bb0d7203c40a1808f018f031c76840578de2319a021c001004e1bb43788129128e1aec02181370dc601b402b4137828604a44a389bf0e5a36342fb864080af009c4a386b30d1605dc67386dd0eb1010e01380010dda1bc409489470d76050c35c86b319ce1bbc345822d029a25dc37186dd00da4f9c2e78e4f0511000602b80270d22000409b80432986099c10786b70582049416a913d1c8a0f7c37c8129269e263c4cb87fb13250b0601380570d22000409b80432986099c35b81770dce1592133cd6707be088a021c00100ae009c021808106361adc160404384ce04dc013805702ee1a4400086e7084207ec38380430d6e1af475887e50ce622d2021c1770d221b9c21081b5041e050c16080851e2a10c431a80430ec614b2218d3030d811086317843084cf009c13386b70002015c18d86e702ee1a442b2431b841e0b54a2b8125824a0ab45f442d58d2205dc7589389182e4422133c02700ae0004160808104cd0b0640f92bf0b19099e0a1802700ae00041078137058226f413342c18dce050c01380570002083c09b869102ee089c133875f2abe04a438380430d821454aa7828684cf174c09482cf0dd61be411ccf6d01764222107c17705161aec2c78029086e083c156881e826f000401380570d22095c09b94c305be088a0fed3d50dce1a440bb8eb12712305c20f4137826e015c01393d50dce095c000869102ee1bf485982dd137e18cc18d86cb09da1b342a9855f1d624ac44414137804e015c12b800102ee42cc29081fc80873c5430e86350a5a1ddc09b9023211e3db40218266826f090c31640c79e1e031c79540f1847230943fb87f91a9d03662a0866309b1000606c802700ae1a4400086b50d7a1ae40a180f10e0e145428684c3099236342fb813703f60b04139861e858301b43488177142e23b4139881f0b1a283416093e30266308c34785610ca909ce00e92de826f03c401380010d7a0364383851502521ae402b894700de171a078c02700ae000435e813705ba03c209bc057004e000435e8699026e0b7c9d6881e826f009c00086b90d3900062a5822b0a3e036427281f90e0e04dc3d1836f0ebe0004067812920463f3c4f5908a80033c3c1398001065a11741df84210a36029c16a47a38a9608ac28f80d909ca07ec09b8a1700ae009c21687a30f7e0204156913d07a623023dfc0cf10a51e8e50b840305aa3c3c13982ad087d152e01380570d2204dc36086350a3e1394abc854a8eef3c3c77b88051da1152e06c81f906d2285a272c13701b2147c094831f09ca251a000c1291e1e3bdc7708f2d04e6000228fc137004e015c34886fd04ae4f5436086370a960b9c16e8465065a147c3d186cc8a97009c02b8691026e095c36093d50dfa03642a589150eed1e8e25888268eef01bc34c469d8a42251a34cc057004e4f54060c6fd0181152e2a5831e8ce7195423e86728c83173ca1b4137804e04dc02b452180ae009c9ea8698826f1aec34e40d98a42036401386fb0c8204da069c0d301723e0a09bc0d9004e1ddc35d86f90df6134c09b42d59e1e3cc477b86eb05aa3b4209bc31f0dd6034409b4777804e1bec29080d90c821dda3bdc3cf07ae088a3bbc0270eee1bec29080d900ae17344188691275a01bcaac881f29ca4f8c1604777804e18bc02b86910d3a1b023acc2ef19511a763488689988e514c57045218a42036433c867b00dd148601380570df61a743358521142e009c35d81431b1a1a2234ec0270df61a72375cf0f1dee06dc770469d99ce36f40138a170d76050c02b85f70d13173ca1594530f8655f22fbcdaf1b86090c6c840d981b2009c37c80cc81b31bec01340cd8bee)) (q (ReplayFast.packedGroup 6 0x7ac07a44f58d321a0a220c5590d010d3e4968c5c869b13d42204265869a0992192c34f0649065e3f781968dd708ac3bc44a38f4a128a366c62912951ace30c90e88d4f29341738a6c835305dc0d4469d86da3c8a34cd4311a951a3e1b7874c8d03153463c467f878e3eda33bc09913850286053806d014119ce7dd858d0491198ea0481ab021e4912329c67f1125194639892348c9f0f1c54a459589fe344215dc3ab0575136e1de83c114fd052e084851d024615ac22888090b2a20b426d814a8c97059c0b58ac28c930db439b8676872305e40bb8391138d190658e82b703fd18ce0c48205203d18b639c85810f01187e39592508c3b42ec90192788b8f0d2c67b865b00be241c42481e08b1f059457a456d8a0e141468245658a52152e8f08aea8a8705945574541a71e36642b186ca80fb0fcca60807c8a431a947a944e189f2138228fc7fd002113ee82a81bb1d8513de21f801089db059451e4441887616e422044e580be2252271d051113d1386417890309c113668ed84bc836715ac0d942d385a6466a260ce1d1c0912de7558e05096a3b0a0f3c56f00ba079a24fc1bd1c99122e0af8a3e88831144482443f893613d425b442993c246e445888a7016e4482211c08f245d0f360af8a3c87871ff4524438b87162bec3fe8afc87171fdc3f98af8866f1c842dd91d3066e4dba0d2cb49034906be2dd81ae864f0c9c57c4365876e382a1a8c2d30686108a199c3cd0be50cae525801115bd0c9e524801115b90c961a88349197d0c6e55291b1152d04962a1812485e71e4c27142efa4464452174c2e9204a306a174c0d50186033c6f942bb87860f0459942b580c226ba13ec27d019e03546ff4289960a4ff45e4427d9e220324733426d84da033c06a8dfa84f3498c5af41a5834a366c6614267819e37ea0d2c1a504cd09d60ac8af884db398c0648f0c847f04bc11f42679b762d02132c7490e750976a368a4283db059451c41e78366076e05b8894839f509c8ed882e836716e422041af8b7a2b5a0cfc1651481065e2b687210b7641620c5c15916cd05b61a88bbc829b4a9c51d413782ca292a094c16528d504962dd941e81b32d9c0ac8ac0818f05940af8a468107020c27740c19a16140c68a408389da154496b404380b6017c567402faa2a2982013d1dd17e100260178001804e0004004804f0086464c14e80c103ca257c8f98de50ca6036417486fd0d76031c0418b1d142d0366000804301820794004829d23e6194c6f2802712be1bf40418bbb279216b441f4083853a02bcacb808309d10306013804300d31bf41444043800200240278069056e03040218dc90e0e319c24f851100dd0306000800900d20adc02780c10086453c6e4865101b2076c2608947024a319a06cc001001204a401340c180020024034842f189a10b2034c0010012009c03480d903d210bc6338b230d761adc50b864b063501a60138001001203340f4929f009e010c03481290b02161c2a9867b085e06d40ba8c670d222c8c89e822b0d7a310c93081910036497c06090d513663fba094c6bb1646319a066c36d2a2d03060f3846480d3145c3ba4057835e099a021c00900020aa463340098002009c02180c10092015c06681e512be47cc0048de51b921b9c2ff865300d20ba437e8257018e073c64a8a1709ee207447481d306523dda063c06f029a019a034c0c10002010c06681e5004e012437e82e500d2031a066c0570182010c00080cd23e637943278129026e325450b826d275a1f6a09bc1290002030402180cd23e61944329864f009237246f2805700de4eb42c38c670fb625d43c48947065a09d40cb8032825300040608043019a47cc3278de500ae4aec094843f063e0b2c4334129a3e619440248dc91bca0d940d940cd80ae03040218001004e07b409b86e70e0e09940c58c95142e09b4066880d129e04a2066c02703da1c1c0f481b5009254a44f3863d0ca21b2c11586bd0a3611742428867033e1c24311865f11be20d4066816d04b9099663380270002010c0608057026e1b9c132804903d207b4aad81750d22066c476926504e61e24114881f0b02305c35e83ad065a12b4232843b1f02436413c908684cb07a42148c67009207a40ba869111f6066c9218308826f1364013405780020304021802700ae07946f286bb0dfa0ba406388eb064e13ea063c14304fa3c0a02bc0c10086009c02b80c680d30bcc033405780d2010c0008175004e1ae435d8143026e1b9c145818b01e2015c4084137804e1ab435d80c1000207a40f68069008619843778265026e0ccc633426588521dec63340698182010c0138069018f4eb463386bb103d01a600080c1008605d401381e900d21b9c35d86ad033609cc0634069809207b40f4878302ea1a2c327866105de4d2400d80688183009c0608286845b17fc2a040c7903e319a021c0430002031c0f2822c818f010c0608026808700040ba804304ca031c1438049056a515c50b83f1036217fc28f8c68856b009c00081750086099406386b90d760e2c0a18ce701e20b3c0478f0e84cb0aec0004033865600ca12ec0b91eb5067e79680b91f09065e62d8dc282531adc358819e818f00040218197018e062c1328325142e4afc14381e928ae05d40138c670d220a9c9b886030251067e0ba819f04b9062e00082b5050d) (ReplayFast.packedGroup 6 0x9d608482e50be20d041b4827527c217842e29305241a4bec9c6842d07460a1c5888b150b822c3213ac36905ca17c413a85e10b8a4c1490692fb08b64e3421693ff07be02bc1438b0b160e2dbc5848b0d1602026421d8e14850f0a1c195815914c10cae0ac8a5914b6295c27b8a5c850f0564529427586d24f8208bc6790a6104261b58109022e09d45cb4117850e04240da832b173617543a3843f0a4a2e4c2e29305241a4bec2f5938d170a2dcc5b78a4916fa159c5c6908524de147408b8760887f17c45ac8a49087e0d745a3443fa5ee059c32d8b93241a2dca195c28702120cac0ac83452a961714982920d25f64e345738ad115ba2bbc04b84e48743059c57e4287887e0b9421683df0fa204240da822b0806171c1438a49074221f40b384708b8f10fc172842d07be1f4408481b50456100c1438161100624ac43b83a088e32204401443f85ca10b41ef94cb021217c419581b51676210c5a3432b85ca04240ac816111fa0c9a084c8e905ca0d041ae88fd06560424238843f168a291c2928b9916f62e44993805b0baa1d2c2e29305241a17ac9c68b8316e2159c5c59027103510fe47482e511fa0cac1a0835d021211c42bf88df0b8a4c14906938d0b8e05645728acf087e2bb22e3c15915b515fe0b3834488e31fec3f7857f16fe2e542e29305241a17b49c68b8716ea13cc2388b8e8aff1fbc3fd8159112e2b7c2e29305241a4e345748ad3087e2bc2084c42d036a0f7c084857f148e2ce402d816705962e442e2930508b602bc8c78e0c8aff06d498585c5260a483422d80af1946010c70681591205042621683df074606d43fd81090afe2d0c5228b370206016c2bd818904ca235c43841098ff610b41ef83a3036a048c0ac81090aff1714982845b08c302bc174414b8296496a084ca9d151a04248b5809526b10cae17288fd06ba23a40da85c7065611845a28a4717322dec993805b0baa1d2c0b38b910b8a4c1490685eb08b64e345c18b710ace3604813876088c306d40b0930b0b8a4c14906845b271a010c7398159019e2b6c5638aed03662b92195c35d0f2206d41a0832b08c215fc2e2920d0bd6116c9c68b6f085a159c9ff83a31d564a842e087730cb62db22bfc81d16862e5497c92f70e3a1ba432d80fb0afd11863c885b702ce15cc5258a3f146e4c3c282846086570d040b0801125024e342168ad7074617040ac832a8b8f0b9447e835d036a17c421683df0b8e24145a28843167124160b08159036a2bcc547920d08b60b2c0218e7292070b2c54745c7885a0f7c0da85c71206016c0b389050b8a4c1422d80af098239ca482c1b51686210c59b4903836a28d451b88438312210a2e3c42d07be05840089281241a056454c8a87158e062416585c691fb1af4131428780021714982845b015e0a1a474c5f11206241447e88e911fa241c5aa805b241a4bec9c68b4d169e2d4c32d872110c9241e0ac88fd95622abc2e29305241a4bec9c68aab154e363c47e49058ff6242c9ae49038be24e5c481931b0b8a4c1490692fb271a17b427988e902b22d3c5a88b4d16a611c6228865b08e1240e5588a39155e004497d8aa891fb2aa4228865b08e22ab21b7c5e906de4f82478c167156523be0b38bce91d717045ea480f901e059c983480f901e2bd2474c15916ad237e9848af291b3058499c48bf800243aa3efccf919fa2abc65c87df1915227e855837920f1193e55a889f0c9e2a0244fcab50b822ac244ed0290f5e408a44bd54915ed224e3d88ec090cf340c67c4843859640ac471940b2812417485182851ee517c6a2985f08383219c4219535038122160088a8691071d1c3f792fe86570cac57d45f18c8617c2433c8431c6e06dc72648539cca1ebc73848439ce654d47ee483594c229942e08a62904f131c13146639d6249722f8c82707a617c41088fb08be30dac4138c3507a60da433188fd0be2484c072947f0c0a18544c789c112aa288449d809b0e860624ad2805b1c9520b62b7852e904f0dac40a83d507464e0c2e485f10682209c0ac8804904f2e445ca8b930b822e22402caf315ea2014575481d95e629140088ad8902b4e0c1349136900b170457b45f18be20f441089381070e0c048d245f18be220140b3895901c920160b385f1100a0dac61a83412426039449d895d12a224f41e385c112ad03961e980e5027117c61ae81670be2203e0b08a488be30dac0b38369068204e49c180eb0b9209a4a279137068a0e8c2f88a9f15460d6c54d45f1901e4cdc5308a47151e17c457d480f94862bc452e85f1151520360b08a4a900b09a4a2747e3878e412a3f0c7470f1e1fbc390948723a517c6084920f0be11f7e62883c710da248c91045478052007400a80250a8d1f6e66e87ef19b5151ea6d854684b70c44487825a8f7f00e41884525aa5a1fec29247a587460d6a3d1c67f12261d323bcc50729f51dde0bc830a8eeb17846818cff0fe234023acc7590ff61d643f88ce0847f0f7411f476f8ea248023accce30fea337a1a2c5e12a8e0d123a6c74b078e563203ec11101c21d6c341807c8e771fc4661472986da0c42386cac10fea2b1234cc3e50d311c262cf88f08d3304cc430916105ea449219cc2f906711a0e30086b7287d1a0679287671ead150682090b6889b549c2a044318b7211321facc7f086107ae15783f481eb))) (q (q (ReplayFast.packedGroup 6 0x48607281670242051c093883f080603942b485b3028629a428385e5119a1cc48d88a6b26ca462c1e98c150d4e299c8e687e2828f26a4072412582c228ca090c40701cb050c0728121029629b40a382c90cb21c842dd813901d604943a3835b110625cc1d183410cb61a9c213412581ca0b2432c8121027203ac38f88b7113607ac0a381250b8a4bec9828a7d18ca25c463542c981ca17a453c80e50bd20b243e741eb81ca051c2f485770af229e20a5c15f01ca052c2e2883103d50b2675780e4825f04bc0508f1683d717148a28b28829704940a5835303d60b2461f815b025a039432c81250b8a04840a18b2d07ce04f48328c32859307ac0a580e50cb204942e2812102b62144596891b024e22e4a4b813c83d7052c1a980e5024219641e284090b81052e0a5864301c9052e09280e5024229f453583ab072a19fa092c0e50b8a20c40f5814b14da0394090814305920c84594865906a6049458c8749266e14a407594c71635049609086590286038458d83950f22049485b835f149a196c0a343218bd20392164c1eb02963a6a0f5c14b14da039446585c50242349c8f58a6b14d24e348a2864f14f211cc443414b81ca04841648791271a193c2dd95bd028e4d142f4814302e207ac5198f6f14f229a42eb801102460eec3a48a710a16052c53941eb81ca05c49a285e91eca03949a285e90f9e03940b8934503d6056458c41eb81ca04849c6864f0e420b2424b85530a9a17140a181030e92444c99b833711fe03ac434813d0b5a16bc3f287e703d60e8c1ef8265064222ec0c48379149a0da483342c981ca171439f93450bd2050c61e8b1b00224bec61c40e581ca519c53b40e594ee03941648c7681cb0cac639872f185a1ba42538a7701ca30ec0a181590dce2c9c909864e86571cbc6168a7701ca30ec0a1863118ee46c449188210a7604e432780eb0ade0cac60a8a4c8c634d04318472f94ee30d47ac40e581ca29da374d1110c611b9e39092f881cb3d64a3389a701c90c36075830c8d471ae4a2a45b78b6e526233fc12115fe1966080864f8c9e31b476e8eaf1649193e0b38a748be305dc98045ed9d7a06ec82945c7a09e06ec75b45319b7237c40ea8d8489ef3e5c75691c11c5d135e3bc84d689cb139476482531ebd1396127824d1da90e0e4df83830a9d136e14c82970dcd135680a910b04a23d5a260d12928f911c63008228887f32445b743c1816e380204ac0951b2d0e868ab8e80866b0cbc18541a3866a068ca73436f878e47e2195c1032ac10b960da834900c206240378e7b1c7a238c3e29409162d0a0639784c1017e032c76b40ed85ca03b421742758622039c185423f8b0e1dba0f0c7510b0e54620efd00f2182074475e418d8b6a0a0208fc5b50b662b5a076c0ed0b9e1aec6e740ed86d20dac076410982ce2a82076c2e502124dd4ab38c350be251fc13a80ed132e2f4c4ca8c0f178a2fdc531823f0f262edc0b38c070b8a4c149068c0118422fba076c275021230d42f882e52ace51fc9099375045610fc34191a3065603b457c8cdf1ade32c40b38c511ad221c42e29305241a202c6ae8f751a8903b661a921326ea4cc40768ce3154233546668c850f2615ec2dc83c1023e336c2e29305241a33449188cc6823f1d64a4d40eda6ea30d4909834107420dbc238879309b6016c07685c50bd6116c2168555115645040c482cb09ed03b602d857b02060d042018cad1ac20624165884318a20004438886f031a212408f81e103be03b432c84d489b72a444028add0b8a4c149068ae718422b42238ceaf1ad90e861d087f510862262195cab3191a23c402d82cb19f6483422d8ced1cd109d60848c350be20b94ab3947f24264dd41a08275065611c44c2898717862f1c5df823f174a1702238c791186a1394ab4847109b630345da8bf502ce30142e29305241a2ffc6108bec89b7136c2988eaf181114c62e08c0315ae2ec42e293050cee2fea272cba5077a1acc4cc823e89b7059c238c83514b90cae2f882e5021230d4a3f827524264dd40938341087e136c19584e508e214c42f685c719b117b63ed85c78b8a116c02d82cb0bd914c661a853119b2116c3de4531986a15ec2e3805b0a61171e1e0885f0b82196c669920d198914c666e8c8708b61a8a272c5f105ca04249ba956728fe09d421f84db06561e44909812706820dbc272842d115606242e3805b0596193c6b58d4f1abe00043a58c510f5e21ac437886d0cca212442c89231742078433f87dd1a7e195c6ab86c30a61193e2e2845b0bdb49a442945c782120b942f8947f04ea10fc9ba84db065610b4455818906de040c1a0857b1212099227bd4091c75139661a884308e322ac216436f874610b2195cc3524260d042388c352426049c1a0832b06de20142e285eb085a49a42aa88ab2282062416594091139136e61a921302ce0d041a2836f08e32a8c54f8a9b09b617021b7c32b06de210c547443f85ca1acc1ee823f1e2e05d40bb8c6f2296268a1b7c34110862a4c2e08a8a86570ee41de895b1526257411f4275986a484c9ba8127068209d419585c50bd6116c09e92692ad210b42aa80eb129a0e8c8a0940906de2f445ea835b17990dbe0e0805b0596214a195c27511de059c4e889cf047e1f7a13acaad127e250411f864e821304241b7836904ea0424143ccd71625) (ReplayFast.packedGroup 6 0x62407680e5072e081421782c3182a042c6cc9141012650241478fa70c66405c42d824d03a2178c40c80dc821715542ad8563021e042c71a88230f121c549d98ad10dfe017c2838e42856b23c467d422381da03943d485e900120e5c05ec223085e559c05e4223885e0cac2008c1926350616170832b084a0e8c07680e505ce002411181850cf2161c93e8400830b0b9c170832b084a0e8c05e80ed01ca0614111c22304731c9457a41858cf215744118d470ac6145411c9140817b0f7445585e9065610941d180ed01ca20c42e480bd028e0c3400082e70dfa3c0c2f192f1030a088e1d3839719722f3c1728cea830b21fc56c40bd9062172409c80eb07ba22ac21281850bd20cac1d180ed01ca1cb462f82212722088c6cc82c9003a00542aa80ff0ac2158c8bd95310f121c7432b82b50bc60b9c37f859102ce0e6c58f80bd07810ad607680e50592000407680e505ce208c17b83a7072e32e46778bcf19d633d41a482b4874f336c60382e51a810c36076830d01c90cae19583cf07b210943a98379242a1614614437981da0394000836fa6360e5c40743539f960934784432b879e03b407282c9083e0c361868321864208d495143219ff608ec77742c982a23fec777825320250546164815121e10b2612782c8861b03b407282ed9e163f341269072859309347aa42c5a00a09347a3425f8d760392117d3af01c908963ad817502f20fcc088833e841f1e84a6f40b38dfa051a054c177097e3eec072409b8f36537a036c74b06dd00ae00d817725b900a63cd951e804709347e3401b820201b46d080b3015201b421b801b28ae00a4011802b13e627bc4f289dd0e4226d44ec818122861b0c04d41eb876a488204dc023005202a4059801b28ae1854302874300da10cc880809b220e201c2888a02813710cc05480b30036515c30a86050e8644042588f56805705ac014c01b005217340548a210166026c4f6806d08664d54186912301ca24ec162802a805302a4059801b28ae2864510809b13da185430287430656281c359893b059a00ac014806d08664404257843b220e14444fe402b815202cc00d94570c2a18143a182c9214900a605480b30036515c30a86050e86442a00dc023003602cc01480a91442026c07680e50c2a18143a18611140e1b040478f528053289407680e50d4a008c503401b8056006c07680e50c2a02a430280b30e8601b430881eb0a22008c360802914122b5c39084d483d7008c0f580ed01ca02cc30886050d82083c054843314360894504420f8a0e083c1e58ad6841f03b430280b30c221b044c580e483d703b407286150152181405987430c2227fc1e480230d8227dc04785208057006c0598a1d01da039403684330c22181401186c11416023c0148511140210ec7a1402988662852011c06d086610dc28691a6803703b4072861501521814059874300da10cc00d84370c2200ac30c8029004607ac1178a2b143a14f43fa8321030242ec3608a0b1402530c047843b1ba63d041078232845f03b407280b3015201b421984370c2210d430287fb0fe2286c5168181209a27fc50486c1044b023c79f41eb816602a40368437086a288450c8a25013614f40c0904d130227f450384f3084502ce4dc80b32222097c059887522220bb2059d11103d6008c01580b30052006c0768dd301da039411282df045e3f22195c0a9144213744bd41eb80da173c982832b06a650d419582ed03d50d4e05485a6865702cc2e7801b005600a401180ed1ba620c411282df18cd08960368437086a0892190c06d086610d42e5904d145d02a6195832101522524757816b12a90cae19080a909be2522190c5e90152059449942258bea304c11284f085931bf43788e44844b1bbc37b8232841f1bfc4c040a9815250b40768433086e184430282250d82173437e84cc815303b43088029015208ccaac9506815350b4076806d0bb6184421a80290c0a008c36085cd209a0c3410780a9024e4d944b2422f845e53f478d425f859225ba112c0e50c2200a40a3824909b60892119c23304be0392186c06d0a1a1b8c72242ed82be0b260b5897a84c3106c000420f80da143410741eb8fae27b20a3c26112220392092c1251662323c1db8c88824b04941d99406824b2d6c1da8b4a82430ea41d38b3c81cb03940b38125028e04849a08a7c8243048432c414b8ae64ec20a1caff08261702090c121024b29b40b580e4824304840b080e48243048461a8124824303940b08121024b266c072412183d6048417684a6824304844668731024a050c91a814b2ad2299a090c0e502ce050c07293c703d6048409680e50a0a13fc49b893514de29c42218a7283d703940f5816714d507ae092874b01ca15a42d98143077a4d8c27f80e502ce29cc07285b30ad21d2c0a183bd26c614140b3812114e229bc4e280e50b6615a43a58143077a4d8c062816702c213cc8d8892510b2248433287d10b9a1274a7294750d8628cc53381eb024e0a442c3854f149a29e47b08369094e1c4c3d3835b0e320c320f5d4e50d8651d407285690b66299c49b8935052229347b0867d0d1e129c5cf923914f104964d880e4824303940b38121024a0392090c121080603942b485b30286049c41f814b14d2141c2f288cd11a21cc446491b119ee29ac52686a707a64fc20a5c16701c9)) (q (ReplayFast.packedGroup 6 0x28c469e8a3d16de0f8c1698eb50dfa1bdc289951d1d8a290451c86c707260b6451a41498b8a451475780c70fe61ea475792fb0bc20524008810115ae0c9c0cb8346829307b43f987a90b8a222c75787d125f617840b28149071628fc0f586771242067c332851313c2082452141ed9d5e031c0af87471d5e4bec1db81ed02ca28e451f83ab28e216f412e41ed9d5e0e540f643b79d5e171444587f3080a08440b283b71052290a202c39905a2424c16e83e396de45e2124c24904c50ede1f191ad086a28da137ceaf018d097612e826e871f137416c826286b716741c74347876e056c57f839515510c9e1db832702b617041a38a98832f0edc2f082f5032e0c9e0ad8326832f065c2e080eb06820c22192c08f2881065e1ad8197080a220a0b6c16d14a20c945de4861837a3902192c32515811a5650989f51b25022e34a808b1469133e35e84ce90bf1c44912485ba42235320a0c14110b63ef4127906290b708d411e8fe687c70f8c430485998e221644498ec690b31ebc3da8ec290a7093c776484390863c6406d8f489087034406790a0907f0114015464387960bf22a8c19d0a26154441f86430f2920fe41f84e88aa3210c2a885130bdd210e289884309d50e2e51a8a8f0716221221ac3b10b810afe02f82be8107144c3718435010500b607b80f30059214671882e510a207440e481dd1f5521460e88e311c52071c711484997ae140c5ec4435814a171421a484581e603dc015443582ee51fc4228434908f412480081bb1d412116079802a9087166c982483f8aa217ba41acb771a410d9e1b39056894b230405784a5228609ca0e1c1c312c1209e1e48c169043033ca2041fb83f623544a3473b99821cec65e481f96ca1fc45b5481d8216049240dce251f9a3f1c7e1846b09592066282941487d70f241f5480b852e0a5478b4807956e05ac56648058ffa3362198d13f069a22a43d6833081d303a4016480389aa053a3f3c65507751f8e0008dde8c47188c233863f11191f7e4308217086508ae1f7812e808708ac02142238456088a014c22b00511d761158d26898308ac3ae40e589820392339c22b0ce50e0e11583828037006c07247dba69603923ecd34301c91f5e41380e484b7096c07245478a8e0392076c0ed01c91a661158698845b08ac11646838d06039203ec07d01c91136115844c8d9708ac365477b84561dea224c22b0891162e115858a85830b04072468984561a222fac5f501c9128e25180e48f9f47bc07247c5ab36039207ec0fd01c916462c880e48d3b1a7407241a9835203920bdc17b01c904d609a80e48f7b416c07247bb8456207a3d3c22b1c2d1dd611594dc8ee708ac6cc4131845604c23b7c22b2af91636115858c89bb13740724761a25603923acc22b2a3d1cfe9aa80e48e5f08aca62472d845626fa35fc6bf01c91c9e98980e48ba31744072433d867a0392392d15b01c903be11580ee8e333f5c072471584561cb2374c22b27211b9e115938e8dcb08ac9e646c9a65a0392360c22b22d1095e12b80e4842b0854072421984320392109c21301c9088611582208d631ac407242e385c6039216cc2d901c91af635e80e48d7708ac36042278456089a35bc6b701c9096612c80e4871308ac1c442d785ae0392108c21101c9085e10b80e4897b12642d591a90979098e13180e48d67000485b46a983aa41d2353c00120e51a3eaad8735080247d22a2c4f923f2151462c467f810a04fa331cf531e9a1d8c7aa465985ea0c2a327ca5300be2a9a021c58d1c3500be021802e8c6742c43b390e48be300048784345868a552a00dc01b0be1068e00d81a28c63006c9c2461b8036198a03ec01b00f90b5600d82d488c7006c231419b8036066a210c01b08410a2e00d828a8583006c16044e78036139a19dc01b0675186600d86c88c2b006c354461180363e62302c01b226517d600d86e48baf006c6b145cb80361f622d9c01b2321169e00d88448b23006c61741a9803606a209ac01b026915de00d88b28ab7006c6e2453d80363d72290c01b1975145600d88ec8a17006c93f44df803631a226ec01b1509136e00d91c2811b006c04644d58036488a25fc01b230912c600d90c4895f006caaf44a780363a8a239c01b2895110e00d8726886f006ca4244358036523a219c01b1219108e00d87ba883f006c9b9440780364822200c01b238d0f6600d91f08797006c431431580360c521e4c01b1d610f1600d88b48783006c8ba43bd803644d21ddc01b0c3500b600d802c85db0c8417643b589362e8421d86a524590ece1aa87e0838b094c7f38fb5038a38ca0e8c24f03a23a0c0dc8e4683a307440dd903087530ea41278e0303a23c821d4cdf51db2071476f43a79c5239e41cdc24d1bf50cae1959009046a41ea195c24f047a3f1a17bc1c71db10bbe0e981bd1de90b9617281d31d750b967d681c71fc10b1642382c5049e094c77241df83be0b940e981d51d110b967248fea856b1dd4433422384460392147c24f04a63b7a111c147277609220c2ca170591042e15d8c9916d5042600d82ee817b10bca9180bd085e042407685e901ca00240c2839711b104262f4810904460ad2084c0ed01ca10bc2f4832b001206141cb810901da039421785e900120e5c0c28c150216059c531410b885e17a40c2800911560cac98c83a302ce) (q (ReplayFast.packedGroup 6 0x50414a91810c42202ca298b488c4342b485c824f1fc50a2e2f782d905161ae411b428b8bde0a2c75791bd05b20b7c16e84d70df61bf43568681275a18841138295052e4d82340c64f0c420a5414b81550aaa4752327c00510b620640788e8889af08dc16c43fb89ae0012145c5ef07f61b8414593a687f70b7c16e9453034a0fec32791c5077d193e037885b1cf518863408245000117de3e18621061517be16f82dd2a4605b211ec2dd05be08f22c8c25d000b01bc42d80048adb15b4a0b43dfa01e3ee40e48e3684bb1de4aa8423d92d22f7a0eec8d505b21bc414c832b03ba07540de86f283bb0f7c0ee81c90c4638aa0eecfa7047a16420e3c1c703ba388a089c6e1028e0a54089825c8b233b3c0ea81bd1c7d0f7e7da9009039238ca147c591051e0922017d20d005d0a3e2c888f9084a0a3c0a383df0aa61bdc2f74591a5f601fa1efd4a101da1ba43f583df0d95138e271864e8a5b39bc73287b11ce50a0e14185f7048e09346d343ab87561a5c345823289c747645e5442d80de02bc59a885b1c21109e134842a87bb47ac1df43b58d2e1c0a190cc3506dd0a165bb8f791069046e6d18dd10236360a122c59104761a5206bc7691f8209343b3407f81ae01fc34880ed05be0a14190868909821aec31a82448643035c16f842b050b01fc076871501ae109440a40d780fe1a44076868901ad0a0e27185f681af035c03f869101da130435d8635084e09161a386a681af01fc34880ed0d1210b4076807f01ae163409583dd17460de46f640d781da01fc34886bb0c6a14b4096881507ba2e8c6f680010f5e203a062c08f15b901fe169807f01da04e417386fd1e06031406b80d1048a37da062c0c51e0501fe076832105060b7c37882e70dfa0d4cade8f030012178c11a823b05c209fc1428ed9076a29ec03f8c4704590a0e076876905be0a0a3b4c27b04761d9a141cfb101da0c8437886fd06a656f478182830012178c1bb8c8a8ecf09ec78082351dc51d966d68dab0b61138e6c582411b0d0c962718325049a24c43b290150ed240323b2c7670eca403a3ccd089049a3f52353c30b06fa3e821eec0ed07a60f7438a4205840a3c021a9d23306a608ec3cc4541864215047e6824d0d4d1e6611a8eea820f041c66d4797980e0e5c5e7477b82ce2032346c6bb0b921a32392c02311ba1c940e982350d291c96392823b0b2207746fa47258d2a077471241318eba04c204ac095166e02645c040c5818a03441da45918b223c72384d0011e6e0934866446d88da11a479e46f39c8e38fc11e8e3885ef171417b8ba28da3445c45e84d48d43173498182f7a70604ac11042ef838e3ed2172c2e505de093411d8695038e3e9a177c59105de0bda311ce25047a38ca01bc03703a6188a147c7eb1ef61fa211bc28f2475008e11b882500451a567de868f9dfa093483046818642419a337cee903723be2321d0111ea6093487745b79bb236541268db288c302145d1443f8da22e1c04c8b3c876b3b2c76482351da10da63968a0d09b50cae19589f8835f06bc21780ed2b7a1bfc37e8286864b0c947a78f1f0eca3d42192c6810ec62a22143c6430b6d06be8b1938d06d2483497d8eaf1b421714ade845b087e06bc16f86ff0dfa1c2405787c7050e1a5402f865b1c3106be07681af064a0b3c02f865b1cca39b437c8e6f04a637e2192c36928520a1a0d7c4f306d203b40d7832510b2017c02e8ac90bfa296c39083b4864b0da4076869f0df2118402f8ac90bfa1c84192446181da10b41d1836906821bcc1cb846123160f7c33782cf0cb639b2337c8eb0cdd10fe9c6836908b656f42e28da11d5e458c1a0920d01da1a3c384843f10b21be4379839727061a82379ce911d321d8c74b443f885a0e8c0768b6f15921c842e0843f07be0564569443f815e1bcc21f82c71ee11c2616f86fd015e2164379888f15921c847c58f9f0f623e8a350cb4d02b22a9a347ceaf241a1a3c568815916e51a3e8b18709174519be52e8159161902ce05982d28a9f170c2a78a4e8c870b247738769051f0a3c790824d1fcd16de1648ee727361da491b45919dfa08d476f454186423c2a271c541208242bc3b190b489b71cb43ac899f044112ae348868880a70714029402380463c12251d5ab0a2602ba1d4c4e50d4107161d481d1038900a62e780290f95117e37f86f90491067e304819e88931b5c381443583aa36da20ac0810f75065e3e481970f8d10162c392f4833f183c0cf4403882a00021f1c6170c850af63a882bc82971fd40a543b38b760eca1c2c7f10b6d0e0e1c28382876f0b8c80543aba77e08ca1b3c66f06cd0e2e2dd87e0868f1dec07643278d62128a179c09b23a10b4e7dd825885831cd43e38dd70eee1a3a137c0ed058109ae171859084bb1b8422440cb856209aa05fc4ab049102e627c843b0172032c05f84e3225d07b606a80b883d722dc22f81b3916e228c45888a7087616e43ea80b52241065e3cb84da829305243fb85e904dd05262e2888b1d5e057c276938d02be4bec75785c51116059469e892f147e05240cb87d108064a4c93b90db21f6144c52081b30f361e6451c83ab07260bcc87b8a3507f64bbc290866b0e4906ce19e87cb05a21bf484f419f89b610043e5414982923abc09440b9912a02e40d9419782be05942e2888b00de052475792fb1492) (ReplayFast.packedGroup 6 0x216c37e83a902b6023c053814083a30ea437e8ed2823b003c06080830b8a4bec16f82dd111604720adcd11012e2d7a08ec4f300de212408e82bf09fa344208ecd0509f2341a060c00f0b8a3abc97d82d905be0b740a386fb0dfa485444580231e06047442480c10cb64cba08ec2d905ba0b7c00781470dfa485408e83f10b8a222c7818eaf25f60524acc850315a6056c5ba411d86e21042007c00f0749029e701824f1be9003e093811d052e051c16c8127023a0a8414b85410002035c053829d03a20b7c37d86f10dfa008c1a98f0306320b943e9800f07e21a22007c2df05ba003c0b4837083a30b640e883a5024e047608e9207001d074614b8541000206f415080d6837b102c00041419e6a3b847938ef71e563cc437e86ff0fa63b9c0de8be48227401c1268f4a81eb1bf408982d8801f003c75780f480771b8c05384ee801f003c0a080f4801f074400786070c0217fc16f85550ac600ec0f18a170ce20f2c3c041e385920b6201dc5630ac2155401d81d1001e0b6416f82dd0df61bf431b86b525624f0c0378a1706e205b40ef8e890c9e53fca09403b80020b64164800105b21bec37890eb007643ca0a0d1150542450207ac3a52b7a0b7c16e814106e21bfc37e80f5001e0b6416f81e30a324bec31d85c5271a0a942f791a50349078e00786070c0217fc1e541418a321bfc37e800f0c0e18042ff82d905be0b740f1814105260f2c143953b00de21420f1c6fd05b20b7c16e84a102da08da0a0c6070c0217fc0a083cb02d903d614a81e301ea051a0d3c3cb0f0503d60e8800f05b20b7c37e955b034e56f450b80f50d65078e16f82dd06e20e942c28537052a051a0e8d2ef001d072627c85050986355c3fb8d5a832f141428188191a7e1fdc6a1415187260e644eb403b9e6a15047fd8297052600c43128f8d1902410a007c2dd05be003c0b68371051600ea07ad067046a3faa01dc4d70dfa1bc416c82df048a0a5c0fe86910d764bec50b90bf1e4a02ec7bf400f85b20b742a78549032e17a40a8823d03a2072411d800f0df619e403780f4801f0b641278235001e1bc414f832b037a4072007c2d9049a08d416f82dd051a0a74007803b057a1bf427795850b2100ee16c82dd00de078c02485870dfa00ec033428d804606f4778423b85b20b7c16e817705320a5c149823b0df61bf434885150536001412e94f1173a0a3435d429b8b0e0fea11dc293052a0a6416c824d049e0b7c16e945506c62fa433c877d10b601bc75f88591d8646ec42341d185b20b7435982350d1e0a64149823b05361c0426981d0853705dc37d869108064b3211ec1510bd208f20a8c5e905ba05440b581dd82ca297a0a8c19705b2077437e944503ba1bf42f481970a92153c16c8295047607240a8840b0bdd08ee37e84d683bb17a40cb85490a9e0b6411d824f0546077414d870101ea0a541498847081613ea07ac24f046a05046138e5b01ea06ec80e429b85b208d437d83d90812102c236829b0d523952236c46d203606ec72c446d83aa06f471c4409a0fa075472f43d9852a0a4c20483d9208e06ec74f43d983aa2182151c2d9049e08d416e806f0b0e19e415186f107b205dc14986910a2a0fee3c094b907950f6612682350a82008c20581bd1e020a6c77842a38e020a64151907f081641da1b1cee7037a3be215ec24f057a0a4c2e381d5037a391a15ec24f046a0cac0ea8e5a847717a40cb85490a9e072435941e3852651120e4c00105b20b743f181c900de19e445f81bd0a820a4c82141c999d23a6407a8362832f17a40cb8621047a0b6416e8393073207240b58c0683931cd4470816b179d065e16c82df05ba188409c80f70b621bec37e8197004205d4309806709ee0f7c34a81c90d760efc130847b0b210726a8986a313920e4c40c89da832f16c437e86f10df604e407980f70a9e188429d854905b20b7c16e81c90d021a5422583d903c609142a083070476544c2e786a3032e1f242ad83fb057a0e4c205829b09c638b20f1c1e309cd0f6629d80f70d2a112c1ec868b0e9e08ee40d823b1e0615046fa846d09591a2e34587888d2b161cac2855f0d16351a340d3ad00de019c2c38717091a14fc35785990d01072637e86f10df60b7c16e82970d2207f48e78515039201bc2c3819b0d170c1c3c041c98526072427b83df1c4e102c3e986899a3e34b20eec29f0dea07720e4c295052607247ff46818a2a011a316c297028d07267d781c91c5918860008ffa86330b7c16e8bdf09fe141c18c8bdb28ea2f5a2a7c3410a9d17de33c92568a9f069c2a745ef8e1217bc129824f1dc517be42e8fec8a9f0b7c16e816d0bd2153a2d8c2df0a9f051c40583be89431bfc3c141a785be0b740d3817705261a440b686f10df64b34aad84039a8e145432a83ca834f1bf437886fb05160b6416f854f0b62556c6a39215034e08b435d8611249a100c78141a78dfa16c437d8d472ab64b342a786f10d5e17340cd85150c5a0f2c09c84a10caa03cc07b81a68807150420184c308c916c616f82dd02d9153e37d828b05b20b7c16e86070c261aec97d817500461504172840313110a2e16c82df05ba0a2c0bb9523082305b4122428baa46514c310828b0bde1bf416c85cf048a0a5436080430822009404285f70a9e16c43b286b3049a22ba122c245247918862f7828b05b2))))) (q (q (q (ReplayFast.packedGroup 6 0x62c0a6402b9d5e17a4147802b01b20a3ca558eaf0b8a222c0158007274e520c97d82790f5a031c51d8abb156e20ac454866517425172063c28f29563abc01580c728f5034600282e30859031e0038eaf274e52ac14785c5111600aca4192fb04f21eb427c815916ba0174063857b051e0f641f886571682465c8a6945a818f0a3c5ae8279166a225405ad38d16c501ae139806f05c60e240a3402ba74e3abc2f480c70ffa04a200bc5c3299d001e00b800721da1bdc86f80d11e5d005e84680cf1e5d001e7fa80b5000e005c0158e93008a092406f8146805707540e681bb00d5005e12480b501ce051c0158241002d00ae322863f0055005e00380170dfe439200bc0e31d263fd463d883d118a189405a81470102039c00385f10a264bec28c865f21e202b423580170026435c90d90ee81cf18b405a40e3828e02d4022800701bf0a5c65385130be1001e05a86c3032a3a4c003824903de051c0228297194e17c4287806e800f02d47fa90b1000e072c0e981b900d74234015d0e5232640f2003c139216202d40ca8e93008a3fd401c827721ca001c419802b0466088c0f9806b03a212240ae402b832a3a4c01c80b5008a038c015903d01be039c8538317037e42340c78841030645dc0b941bf808a00e40f98066800f09dc87281951d2602d48ca800701c640f401c90b1016a09d418290a7037e452c0f9908c800f45fc8ca80b520de08cc111919303e640f40e8800684eb011413a829284ef437c7fa86570c4a18fc0c1883d118a197432f863304ee43ba0c1cff5030600c479742938056051a13bc45d08ce1f0486b422385ce09da05acf870492234c37f8ff521ca02d40da81d51d2617c428c806e816b3cbc05a82490446079413bc45b0be1088e7fa90e50c4a3cbc0188222816b02d4749424788ba1f02120c2f70be1088e13b903c843f0fac113421b8de21f9208ed395023a09041238ee483e312ac16941bd8ab20a7a0c2c1bd1039029e25980a70a0e2fca09dcd2902ce2b02098c131004a103c12481d1000a051c2e2813b08be07c42f38383061504ee0a38249000a0094757818507520b2410d8ee70276190c3b1837e830b1cb404086e5094504ee10d840f004a1f1c10f85ef030a17144458eaf028e09240028d8908061cb404982bb052609cc09d83250446012c278918e830b0b243d882530816061469742bb804a3abc1248005028e086c15d818506ff15448c742bb84a2231a10fc131004a051c1bf8ba2830b3b9c164938b0ec6214c3314131804a09240028147081e1b9c3ac81311d5e2842098c249000a051c3bf8601004a1cbc1d48177081e17bc26f8eaf024a0aec2a8843e804b051c1248005081e086c01285ef02621b9c110872f0eb2021410f91b30309087e3f681c8826300941248005081e086c6928185028e04c41df4025828e0924002840f04360094110837d1a4a0fda012c40f049200140a3821b004a087c3ac91b307ba061210fc025028e0214207821b01c2311c0c24025804a09240028147084e087c3bf8d25049200140a3877f081e086c1fbc18513f60efa10fc14704920014207821f07f20fdc0a38249000a1132213c37d165e1dfa208d11b1a81103e1248005028e103c11080851746051c1248005081e1cbc3bf860f05921f1c000836f186a3c5c2128fa0849f16dc12782531b0d103e0a38249000a3624201813f081e44dc212830a881f0df4213402f84660b9c01744098c96163c69544038b3e16a409684da8437092410d800d801a1e0a10dc36b06da0742006c6790cce19ec201845f001a1e141248005058a4b4c16480010bc6051c124830b0cb2086c11087972a9e014a006c45f0806102433c867b001a1c14002814704ea553c479830a88131bd4124400d8cf2199c33d8705000a06b490a840f00a600342fe84b30589100e2158402801b1f1c006885917ee140c5f744038cf6074412441d981321b1c27041c7838e07621fdc2e304010f66002933c83b338c40ec8edb1c5107660ea81d887a73a0c73e84b51bf50bc63ab82f102c50ed675990910fe61fe457a43af8a4a55321d2c6970c350e1e36b851526fe0eea1b1d0950e750be61b083cb05f20c2a06bc71501ad06be11387130d82267a041c3b5046500be07681af005e116c04142fd85fa0eea1a9c22d0d760f1436987e4836f06dc7ff432b9f5245445ca4319986e45ca16fc6b509bd0b764e3839713e10b661e98386857f0afca568b88857f05840ac8aea857b016c2d042a3a60601fa0dbd047036e425a150c16702d6295214fc5570a461f9a14ec4c31a25071e71881d3038d0a663678c930cea3392149c1ef03a10a366df8b0285171ae403f42878e1a2afa13dc12d0b9a172a12cd02f10021ff45c9423da2b2080211dc4d50a1507f6002844883c710cc19f41d1800a25fa0e4c3a31c3e0eba0adc259252e092206bc0d704f505060bb8232823b1e6478940f590b60524013c02723ba016c56940c1839203c2053cbeb0a0a2f9a041c9790c46093c11a8e5a801f148435d4005801e17140608295000a4bb42a980f50bcd001600780c101060a5c14a85c51d5e4bec16c82dd000a0524acc808f014e13e45c3815915d1029e0e8888b194a01bc8ee8dfd1bfe102c7024005801e03040418293052e0a5414c85c51d5e4bec16c82df05ba0474445800500de) (ReplayFast.packedGroup 6 0xa16004828483f700240fd416d801205b21abc00929050d36004881e821700240854125801204921a3c00907210d16004864a834b00240d240e78012039a18dc00906350ce60048946865b00241fa40f1801203c2192c0090dd50c8600485d2863f0024196430d80122042020c00900810ae600482b885f7002430642f78012119217ac00913950bbe00483ac85cf00241da42e580122842170c009142d0b7e0048c9485bb00248f442d98012277a168c00917bd0b160048988858300244f441d18012074215fc00912890af60048b5e8577002468942b58012276a152c00915750a8e0048b60853f002468d429d80122af214ac0091a410a4e00489e285230024695428f801234ba146c00915710a2e0048ac085130024561427780122afa13ac009152d09c60048ac4849f002452a424d80122a92122c00919c9090600489c6847700241fe42398012324a11bc0091505088e0048b66843f00245b2421380122d8a0f9c0091695074e0048b68839b002451d41cb80120dc20e2c00907fd06fe0048d288377002469641b9801232f20d7c7470e4216ec3c785bf24b106162e681850b5a4c0a0c2c0d70d7a134206bd3030b3e16a42d185af010a035c169812d0edd035e1248085810a001498185a304e213cc2018194810b0014042930325f61abc00485a30b5216bc2cf877505da049c096818507fa035a042c08502ee4a1498192fb05da00040968150810b021498185af035e18dc35783c9043506be0428005260616bc2d185a90b3e09c437b87e906d2051a042c24901524c0c31b86af05a616bc2d185a90b3e1dd404286e1043d0546004815105b906a6004866b086e100450b419b8012102207ac00901e906560598f02831f124405e418b8b5612f43e5808f04bd01ae1b6806a830704cc1f2884a82fb0eac376866082e70b8c26e823282e30fcc08882e306be080419c85a6826b0fcc1b08406817b002405e8eaf026a201a0aec399161d02f609a83cd017905360a48260826b059405e40ed822210740764115822a0bd41b083810c3e04d40d441158fbe17e2076c3ef02fa0ce41c740bd801203b405e8167156d03b60048eaf265d03a633d836d07f5014e1f494db07d204b43de87db0e4e16ac17d950500a608ea05ec0091a12059456640b5801207a41b8409d86da49f204ac4c10c6a1a34a6a408384260b4a03fc3bd01d1014e04e82132261010e0048ba7176e0e545d4403f80120a742828594806f1ac4041402f9a661b6436983ca804f058c1f683a51f350096152863a804700241df400d86b220b2004c00d004600242e780ed004a1184021402380460094004c12d001203b415191630261008e006938d092e15342e285e9051e176407692fb00fe04fc098812d1c4206ba006c14700fe4beca1d8024801310ac0068023004a55bc013800901da00fc16483af02b20d12013c00d004654740124023801a014c24b8585005d003603f92fb004a514c012842b07a20f3c01f842f001201fc07682e70df6003418f86a100461c946f282e4801b009421583d100fe03b435082ec801310bc173842f016a01fc35786fd0df602f42ae80ed001a1ce40128115109e4af4aad86050de21cac1dd8e6b03564524a0485670012351c90c84a905161c741ab956f27c2077c215813901d6203c15f87b30a5e22c442b8027006e1dec992403781da0e9c40783a30fe24c7404a82e105222c7c7038e19006e3852013c2bd0fe2009a08ac0b500fe1abc37e86fb017a00940bc817502ee0b640e393e0817b351c037858703361234010920a816b0094ab7951d01da003495e82c9028e213c2c58001049e08dc2a48139101e4f843d881c50cde0454237824d05de3b9a035c7830f121d441e5405381da10ac217829505ed00fe14783d5004900363c186fb001900a61ad9382804b00a4169802500fe03b401f858c8053009403f85cd01da00a433f858c80530c34173802500fe04a401480530afe0094029836b08560004035807f0b9a00147c7406b804a01fc094832101d9014e012807f02524d041bc40298002009403f812901da1e5c0148397139e014c15a86af0df60dac0cd806f0e49014e4e78001004a01fc09480ed02e2057402982df00fd014e212823906920912014c02500fe04a4000802500fe03b4ab3930704710096014836b0a920092014c42f000a10ac0298eb9005203b409c806b0afe000448885e306de0b143b9845f0aaa158c345406b80a6000475c80ed07c20dba029c2c901d900a62a4805306d600960a380c701da00a405a802480a701ac076814d058202f421782e7000a238c11093ad0012014c3cb40bd8466001405e842a82bb336c1cb8cb8829b15240a380ed026210bc0028029016b1b0405a406baa3601ac1eb835d017901ae1eb854901da04c40a386c1005201ac1a341298d72051a073c28927de0a32071cbd717b22f741a68bda81bf1e748ce40d9808a329c0a340d182821c1438184a70a35031e0028248817330743a140b58efe01ae3ac82211c42021460e402b816a057c05a85c511163abc2768eaf0056171444580b52956177405c8ddf000a01ac0578e991f1a017404540b9a1260b4413140b58056171444593a71d5e52ac14792fb0bc2001ca4182790d4a16f40689093018e00445b08b5d017202d2063c28f1d5e17a497d85e10056)) (q (ReplayFast.packedGroup 6 0x34418f826100d60a7c04c80d880d70b84068831f0262071405f811700020b8c08c874b078e098414887ab00d6024c33d836d1a8e05ec17787af0f62400c17b808f288202f4288865281b301ac00080bf022e0b8c0988261052205ec17782e101a20b9c2b781030a3a0db43d581190e96175418f86c70e9a138449182f71012035c22885f70179024e1b686c30dee06943ee8653053e249405e825d013222b490b406b85c2045c00080bf05c604c413081c501a20c7c0f2812100d6069414f80d901321392035c117017e0794090805900020b8c098826105220b84abc872b0cf61924220836d1a8e05ec1778549072e09143d787ab0f62046416181c501a20c7c380806b09e6182413d82f701ba024c04c9531053d0376047922b01ba02f440b89c50e621d3414f412185c2045c33d8001017e0b8c098826105220db46a38119038a034418f86f10dfa01ac357924d05ee076414f406b8cf601ac73585d6823306ec1cc8d6c822f0ce409880d1063e0b84000817b05de0b9c2b781590242045c0ce8c5110d6106c0cd86652ace04643d9852b0872431c15c41178262045a08cc13101a20c7c0008291053e1eac3d140bf862604c4068831f05c21d7c000817b05de02fc20c82c705960a440dd83390f5e0f1c33d836d0d3a182431e81e112d6033433080bd04920b4c921805924ca09cc38386bd04520c2427982f705720df4218816f1ff902fe09880bf022f09840dd40bf833a034418f817b05de0c4c09882e10002106c14887b30f56045c19c867b06da198405f829f0d8e1d3484189210cca0b9c08c882c822f06d401440bf85c20ce433d8707000204c414887b102f60bbc068831f0ebe045c28680bd057202fc17b909b213a5104362808f02de3f4a0d2c6d50db6175a0cec131033a00020bdc53b05c1055609880d1063e0a440dd829f0d8e0cc2090c32b02410346068813182ce0b9a068c1a501a20b8400281c502f6055438186b7026200a20aac1d702f6034410a81c5034a0b8400282ab05620abc36e81a70bae0f2c1b0833921ea055443c81b703863b320bdc00501a205ec01441d781a2001410882d2838b288c16087f3144d0696170867b03470014014419d8f5e0496130829081a30b840c88177018e1a440ce862f0df2049435d80d1044d0676002819d0322031c348817705c2175c014419d8322031c2a480050dba08b438384c9050630dc9c1876e83230014169415b85220e5c122413186da55e46a3872b070e1a440fe41258c5e199c08a410984920b4c34880a90cf60422090c34d03a5042608485d6822b0f2c28a82fc82170db4184410986da53a2071c1ad06520cd2068c5cd01ae48fa045c08b02160492045c36502420492034c97d0179015e01683c080570674266400781a200ac034800700ae117c77382c90002146405e846b1e5209447f7405780d2038c068802b00ae0b24045800081a3034407186fb01c6034401586fd00ad03460688006805701a4003802b01a337f41288e2a805701a40a3810901c601a408a80850056368404580d10b06146424a864d0e0103460688015007a531c1104115852e0f6a084c00100d20b2207ac03d027101a603480e281cf124c05e40e381c639946fe82431c55038e06a847e81a34a7490d8130816f538400a87ba81171bec01586ff04124bec00280b705c619f409880bd251e01746d08eaf011602bc7c184691f0102de90680f4814302848c38cf881431fdc4008cfc80733dcc05b8f1a805300a405080e7027200e407982d3107e02a400e8615004502860cc802880a31adc068402980a2056c1748c370256039c054813901e603dc180830701420924169913d082a1b440c189fb0052072c94380e303f6199c26e40e383820772040c24922120b4a028c26d01ce008c0408139068203dc07982e90152028419280510491020609c834101ee03cc08482e901ce0454071804f0052211404080510465038e07380e303ba03246e540e382b6039c09c80f301ee04540848c3701c6399471d82d306fa060c2098e6100820c5c0b3827482b7039c011411585d202a40508022805304e402781ab108a0cbc01440e385d21f64040c72f05a5014609c80f70b3203cc07d810905d204ac07380a905a6020442282ad009e0144026913d06fa50ec185863501c6217c19d816d04d9038e16982e9055a44f41be830b0c6a1a4434f8549015204542fa83cb0a2a0714333823f0caa18c40fd81d70d86105c071410985a604e407b82e901ce02a40408109004504ae623836b0d91039e22d8ba3025602a409c802d174616a41b5812d0b8a17642d7815b05a6092475782e903221e54156827d0346180c31a862f11aa039c2f48e1f03963e820d1c0a917460dac00982d30b5204b42e285d90b5e056c17482ad04fa1e547578191049204ac09c85eb05aa154c0d281a30602078a1b5c12d054304ac33941dd8542077416840578922015c05e436988d602f2031c0630179068ea3f81a28303060405e436388a602f214dd53d017908ae0939505045500be33c8d330e9e161c4ce802f0e6e0a6c3048610827707d40e54009801204ea071c00901c50d76004856c84f3002413c40df8012037a1adc00906c50a66004829885430024150428780120a1a0e4c00903910d6600489cc8183002406041978012065a12ec00904b9) (q (ReplayFast.packedGroup 6 0x79c1514057ab7a014400b8eaf25f6015a00bc0170dde055a02bc27902925662028c101241a02f42f48eaf1b424bec028805d00ae29245208a470852290a02bc05d017a057c14e82a500ae12ea02ec48b04f1015e05e828d06ae0a74152828b03662782028d20d25f602f42f48eaf1b4201740ac816504460af40e982a30426076c8dc40438392022a017caf5072a2aba013c29d02ce0a5200cc7350f8e097c00c957b03a100663e3825f001b37b4000c001285a0032007c1d10051000600680010d561e6c00c80f10b9e238404d951d025a1f1438e86350d3e1ab42a48c4b001e0a140479441017a11543348e570f1607c418280050dfa08c4246854d01dd006600682f300030034000802700324a14017839308e605dc15a82c10a0a0652017c00d003211cc4e782411002274a00cc02f0032010c00680270b9e4bbc160819f00a2089c00689110d7203040ca4051a31a0032021c00d0b9e51f40068027005e0bd42e78d7d050a147400c81bb0baa1e4c97782c1033e148436d845909ea03c42dc8043043e048c02882dd011e089ca3f8057014a0c3411d820480a3003424384f1032e126494a818a808744440064019803200be013800107260282013c7190019009624d86c72b0e0264622401982ce0a1a006c00d004e1ffc01280190011009e012801904c20a3a012c00d0ff60d12006c2610002009c00f800d005e01ac16080250dc201c48db85970b661d543cf86bf00a10096035802f0002009c00f800d00860b040938061004a50240d58013003a200a012c019037e01ac0178001004e007c006804303720184190834b00820b7c01282cb204101860138001003e0064006868300d600bc02182c1024e00942ee817d00c207e433581a90fca1d541e48fa102e61a6c05c40618002009c00f801905220914035802f001a010c0dc82df07721a0c0df87490f5e049c0128187065a01842bd826510d223fc3b886572a52182c7d091e10e85010e1f8807c803f024c0ad400d805e009403582e3001a19047ed400d84c200641718321000a0004013802f024e009403581bf052206e402087b10f661ebc1a58043003e03ac07d829500c215d4081805b0019007e8c4801e80870014305879d0eaa06b410d9030803f0c2417f801f035640cca6a9030805f0984017815900c1009e00c806f004e096410f4027824a01ac3ae87a1026610f41f684df0d6e038417880810032009c190802500021ec402190492062102c1a581be81030064013832100d64afc16f80e10312010c083402784c201bc03580e1257e0094160802f0eba0edc0134043900a06e2012c06f04c2010c035802506e600bc1a3875d04d501be0a2802280870064035802501c2072a012c261004a0d1414840258046009400c806b0002010c1608245072e01bc0e582e304921adc26f808105d1010e00c804280df0fc43ad8b1d00fa07fc36f86f10196051a017c01903a600bc111406180320a2413b87fb0515009600c806b004a1b8403081ef0de2072c9d680e10e36051a030c02500020924377819b0f5e04e41838842804b01ac00c802500de02d40fa81ef0e0602a416980a704e601ac00c8025016a07bc0fa870300de018404340b5803201ac0e58b1d0045021e05480b50d6e137c05f86b10792021c3f2879d094d02fe0f48b20816b1c54169406f803201ac00283f1257e02a409d81cb07b21c1c037806506b101be139851b0ce61af2012c6df00de02d409d81cb03de02a49b6870305a609cc34880a7257e165c33980df0d6e00941c740a78d2208a43dd86b7104d01be36f83f106be2c7403784a52089021e383847d08c5018616d802280871fec004402f8ff6087a012c45908c5006600c836d005201ac62980050dea1bdc378806b063200641b687330db21b7c36980250a760d84000814702ee08a43ca8087005e0f2c00a954f049602f4223863b0aee0bac0308043014e3e5473b809900ba296a030c0bd00be13dc42c8060804b14ec1b68361257e26f4107812d005e1b4c36c802902724c0c08a83cb09621bc4012401984c20062030c0bd0a0e104200cc06b017e1d3c41180bd040e0004068802102ea05443bb94f305820afc149871d01d64c8445b889b00c2006416293b3038d018632b867b058a018459582d90e7e0ad4280843081a301ac05f80d1095e12c437686e1075503460358c7d0f061cdc0d386d30c2102fe10789bd0db21d3c36983e3062a069a049c393073233ea035c26100d60d6c09881c501a20c7c170800105221ebc06e80bf0cae19e433d8667017a0ce4165805f03ee0bbc43282f701260744738852d0e5614f2049c2e1017e19e405e867b0672017c000813105221ebc32b806b06b6024c0fb82ef10ca1cfc17b40bf81ba024c000813105221ec4170806b06b61d4c068831f05ce101405e80bf00ba1e0c3c4858101e60d7415c928f1d4e3a9437e8e690596036419c40f385c202fc6a3809302620714286849d249a4f240d340dd80d60d6c170836105c201ac1ad8753104601bc170806b06b61d4c41182730a2e42f409c80f701e60c1422140d985c201ac1ad85170b020bbc04980bd000204c414887af0f62034418f82c70e7e208417b40bf85c201ac1b0835a812701ac1ad82e106c2024cab3802281270b84035835b0ea6208c05e82f702aa07dc177406b8262) (ReplayFast.packedGroup 6 0xa72043cc37010d01ae09680011b4201ac0af812d80023abc6d082a3029a2e1c08c85e9170a1ff45c14049840207e4024959c809f05d402781b1056e3bcc1e28e1e8023087c005800100220aea083c0a102a1004600881be81af0a9c0c840a79856019c05380f28017002c083402b82b2087a005c00b01ae00aa087c12700e204f2083c00b030a133a026c04d0269007e1b9801e80a3014409a40f986e623da017c373005d03d62fa813481e3060c09a405380a604d2077c3730531039e16d813481c70c9c09a40e18a8e04d206ec699026903663ae8134819f0dcc18d40cb923a04d2061cf9b026902ee323813481731f3409a40b5989604d2057d381026902b607081348157395c09a409991b604d2048c7a1026901366278757009a02b201cc039019e030c76b400b8122002c35e95828123024437e92fb00020b22048c5cd26064e0c150402b8b9a00aa045c217026901ee023959c801700cc005808a80f3058c09a403380ee00cc0cd81dc80ef131c0738138806701dc0da80010016037406580d9016a068c0da803280ef002c06e80d90002026203aca4502be09da019c1df0a6200cc6f784351b0500ce0198e3480e7044c01ec6b70491002e01e800b0492010e31b8072807b002c37e8005008601d401e814680eb010c00286fd0016051c03985c900e9010e0058c4b01ea03f2005c043098a1f5c00286f705c61cfc000813f0b5e04b40938c2b001501d6300928a8087010c31b84c700e7064c07c81128087010c12381388087031c43981470b8a51f49c1947f04521804083403d81fa044c00a847080630fb409a401b93f604d2005c0af0085000e1d380f11c52006c72880031d061bec6fd80791d01000e00d8e5101e20e9c17180051cf2002c7438e290c561ed4343911d02de239447386cd000645fc8b6820d23ce0dcc1bb8e7b006238f40e3827f0dea3a12018c30b065e038c3058fa0803739e40058e871c5218ac1d380f104ae3a0c6fd87b5006205bc8f685fb0d0a20e474291a10dea0e84391400b9cf2043c741800b04a637ea005c13902f220ec40988332356054c7288e291bf600c40bb80bb1aee35cc03b8639007a14d4123878b060a12a473a809100e6002c03a8e0f00f60dcc10c820b0e161d0c00d80a10a2a029405c8195073a186407780aa80f7054c7288dfb1c5200c40bc883b102601dc3c584a9012201d4707810f1d06067c73c407781d605e441d8891102620e443d88332356054c7288e291bf600c40878e830e3a39e46b88d751cfa0f4c313821d0122002c03d807700ea383c1828e75033a0dcc0cfc7951d0a4fd4744419d84160e7c38787b7081a26920bcce291bf600c4087940d1d05054e0878203028d043e0788e791c52043c728839b04ad043e078810f0df63a02087ce291cf208d46fd8079806218948f68e291bf620ec409807901e23a2400085c50dfa05cc2818e7e8177045c0a38e291d0603c473c8dfb00623a2400085c30f96543c00291e31c1e02ec73f86f727ea3a12078c2671cc5039e07d853e80e3039c757800100e244540878179268e00b2038c12702a606740028eaf01ce559c88a810f0ac2155409380ad027e172405980150002067c03380f101fa051c37d8070833f0bb4171419d85a6039e88a810f108a3c5a038c07101cd04ce06080df026505e60bc817729b604d41bd819d06ee0dd482f419d82f205dca6d8135113e0dea038c00102fe01c428188c283370b8c124405785ae015c394872b0842108ca74419789b21ee2090c3e7026901f609081348087010c172807c832b029405e418b8a0e01c20bec5550ac203ca0bdc5030a0e0aea0b7c6290f6a45f462b414981d61c741884135826a05bc0a48eaf02b207ca0b9c08b053505be0b28148826b05240b3813482b716ec9384151818204ea0a4c24d02a209342f08eaf02924bec51c8ab5155217a408c8ab10a3e2aca0abc46b01cd055622791ff06c505460b58134828b524499b413b81be0d8c07941378cae219406041358a860912092c36705a60924348812509b904ce0508363017903c605e947701e104c61b184ea825315ac0f5402589f20092017c02f04ed049630b82f8803f008c00f409d8cf60272091c2250269048601187608233008c11741178046097a08ac45d0b11044e22e8444820f117422540fd88ba111a05ec495017903ce24680bc81e3123c05e40ef8a1202f206fc5110179037624180bc81b3121405e40d188fa02f2065c4790179032633e80bc818319e405e406580ca02f205fc669017902e633680bc816b120405e40a788ae02f2052c455017902862c380bc81370e64003407180e23ad204cc3df0bda075424f40978aae1692049c7ef035d022e28c80bc810f008c19e408589f21db203ecf39196e3e4a011c023002e0032011c023032a30dc03e40818226438a03ec4ab109901c6881846b21f5008e01184f30b9e1ae4042800509961cb40944023804602f42818507002e0d740af911116f101be1c98006804744448e2802280c33cec7008f4509220da202ece9d061d015e10a82d280a319ec0028c550422174407e86b129d2045200bceaf2b7a014400b8057029204dc0af805780ae014490691b50afa02f47578da100ba0184035c1590549018604b882b115222840ac829d087616e444a80c90fa9017605e81cd0426)))) (q (q (ReplayFast.packedGroup 6 0x45c01a80750002001403e803102820082013c5cf2a0900769098074801301d409391e1006a01d4000800d119a1cc400e85cf00620afc004823700fa008611580ce8013002c0178031051a1414009828b053a007403a81270b9e541400688cd114e047c004803500020e3404280b9054a1c7439e89b5234604ea00ec02f02d60034467866500260a2414e828b29221c7a006c00b002e004c2ba802f023e000404085e48013002c01780350026045c004810100021a7c08f80170aea13cc2f288cf0a6605ac144829d05161e3ca81400980121d142af8563022e00bc00680f30a0e49cc048400d801600bc004855f001a01d4093801c801b002c030804301790026a3f800b005e0024006806102025382006c00900ea177c00086fd00ee003409c8281073a2114059400d8aae360c6f581571bdd00260058009001a172407d8741069e14e2006d47f0016310c03a85df00121bbc01486fd002e02a400680370d6e008401340298016005cace817f00f6011404b402182760344010402780ce37a40de80468043005c00680a900ea00849bf838f0106148c30c402185a600047f280388013002ca3f8075024e002400ed1e11885002600e87070d8649cc08b869f002600d4017801702d60024013809305110076005810129c2029c03782e28027012c0148199005201d4009801d0042011430a40298066012c014405582d60a22019c00b009607440028017005e01d42ef805f006601e405080c1026602f42b0855f0aae015403f84f70a0a13fc56a407f82d6093a03cc00b005e14ec08f80010a0e15c408980fd0bca1cdc8ae88cd0e62001400b8019006a00041b08031051208dc91a827480bf14ec002804b005e000403f84f30dfa01e425b809b119a229c0b58035046e093c042805f01be0a9204dc02f002e00040b593c7004d01e60058079005d01fe005804b005e000403f80c10df6141c75a8a1500be296203fc02f00c300040c5818e8097002c00b8019005e19ec025809f01620b8c29d836d016e063c283807f00c2026c06240b7801602c4171853b000a000417680b7059102c6066809f809601d4037809f00af0b8c054867b06da015c0fc80d700e1027e025806f05c619ec04f80d306da012204fc075009601bc1718063016202a433d812705a609247f2809f02fa053a04fc00b013d02c600580a9020e092404fc41f188501be005802f00de0474040c50500f101be000800505da1cb4040800b005e141428384ff15aa0d8c3d3404b802e012c0068001013d012e03780d300ea049c05880df00de0b8c09f859b015256740258045034a13c2037c0e9001600bc05880df0ae213cc00b8019006a01d4000853b06da047c03f85e5013601bc4678aef15ba02ec450843b011e12e4550859313a902c600580b1002e05fc2b180a10cf631e2058c00b002e05fc05084f30cf6006429d836d106e024204fc6fd0591024603a9205006a00bc0188289053a15a41c2407f801600bc2b880010a0e047c2f288cf0cca0a3414e8ba10292489a01ac035006209c415f807f010f0284060805080ff002c000802f00620a342828271006a14ec14e93c7119a229c03a8169046e489c8fb80eb054a480c89d40518e9e1e04345872b0e6e187201ac075024e4784005802f00620a342da80010a0a0a2c2b985e511a22324467827102320a2414e919f294a03ac01a82750e9233c48e9824f06820b8ca118248806b00c413891eb00e900c60b5802f801601d400b800112a609dc56c803100322bd40438a9d006a2bdc0b480cb151a00bc166909300a2297c0c490431bca267474c805f01410146005874f002e0064171864906a6057201ac00b002e021c54e8ad90062006457a85bd04ee00042f9878f124214cc0588035000a01fc52f805106661a7c131407f801600d400080170062006457a878f04ee2b640438a9d0be6248429980b1125222241d8807506a200bc02940358016000400b803100322bd43c7827715b2021c54e85f3124214cc058892310da19941d885bd12a601d454682cd00da2b8c29d8aeb00fe297c33d836d0d3a0b8c0fc86610c7a11640d0809f005a1ca4085825b0e3a23ec5d08fd1212e00d47d2407f876206241a188f5063a03fc8a0929b28fe0bac051802d00fd021e03a812729c6002c00b803100322bd403a812315ee1e3c56c895300020e8c1f78a8d0a8a2b8c088810d228251fc31840318062005c579827700ea049c95b91eb07462bdc88891e115ea050c5754031802e00c457a85cf106201d2018c01715e60cb403a8127010e0e8c048803115ee17042a54091802e2bcc54e8749065a09dc03a81270ac9021e00b8af3153a1d24196827700ea01c4043852923322baa043c01715e62a743a4832d04ee01d400080910b922bac8e988ff01ce021a048c10f00e9021e39885f315ed014600b8019005e014203cc16b051901d600b807502d605840e6406b83da4262028c36d00a1013603c86df01b200c404880e10099000600085e900d6053404380011d5e04a45258a4702320f0a094c16500d7021c03580010b8a05cc75781cd0af24e342f4800b057a084c2dc843b025214ac38e942b05f5021e0ac815f000204b40438288825b00040af812d04e21fbc2f4828a825b002c03580010b8a05cc0af828d105622a433281190bd20a2414589e1271a) (ReplayFast.packedGroup 6 0x5c15d80050e3a00240008023011e0a442de86a5000e06fc008801f001e00fc14f92890936073c480819722261e3407881b8803f002c00e80170576008c14886a5011e001438e944102020a52007c00b003a005c00380110576008c14886a50b7a001438e800101be0d8c01d800f0f72509c3c781bb01861cb40c0400f8016005c00e8239058e001c00881bf0576008c14886a5011e001438e80090002245c48c88c910aa444c0dc80dd003e0952003c01d002e008c148853b052a003c3c780070375003e005801d002e0aec01182910d4a001438e808f288200242b785bd00021ee40ad891b08722294083882f053d001e005801d002e0aec01182910d4a001438e808f0a760a54a2080a10006016409b82c100a1000e005801d002e0aec002871d001200040018019052216f400786a5011e001c00f853b052a5104099803f053e126c0cb878f02b206ec065821e801f000c00287390016007400b829500060064148800f03761e3c16082bb000a1c7400480010e6e1cac07482d100b604dc01b803328fe468c755803108761b5c0998069005e19341d180ef015d00de004801d002e049c01540338016007400b82bb000a1c7414a8003001203a4168805b026e1cdc2a482c1000254148d18d831d5600c421d869300d202941e540318016007400b82bb000a1c74001800901d20b4402d81370e561cdc00781bb058200047558ec5087604cc034829f014a1b1c26e801b83fa08e2007c00b0006007400b82c10576001400480010a761cdc39580e9052a42ec18a82d124f2184402d859d0b5e54148d18eab08760294034400da3c20a52001c01d002e000c14a92130021000e005801d002e06fc15d80050e3a0024000800303761d1c006800f03720cb497c8c4901d602aa007c00b003a005c0088127037e002415d8001000606ec3a3800d004e149c002873d2346173c2bd82c10e3a026411580ef0f2651840178921124619944648ba10ed6037c32b818e801b002c00b801d037e002415d8001000606ec2938011024e177c0028291001e006c1a080210052046c00680950d4a379a014c0eb0f4a01c200dc01d002e004400181bb0522003c0df8f070b81003e0058017003a06fc00482bb00020044002871d03720cb497c85c107160f1c352800e8007002c293801d002e00440df82bb000a002408c8477052200a40dc832d00360b440e5805b0005006e002871d0002002488988ff10d21d244b38439120246bc08180c9031e13cca5282e30f9e08040c3830304ca0c8c00d8375066d00a600e8017002206fc08883f303fe02b401482d102e2007c00340298eb6001400481b500b60d540018303067e29ec8a7804f055218d41194005800a01148f5800b000a00a400e8017006e0b440198295057650ac1488009000206ec01c8c2b006206fc010872107661d1c4b384b51ead00e60048029003a005c01b82d100b600cc14a942b0522000401c8a0f037d00e6002803100720102022c0090052007400b802a8083002c00e8017005200cc14a82bb0876002401b82d100b650ac148800110b21adc0898eaa801f014c11c4005808a003c014801d002e00dc168800903720d2402d82c102b251fc10f81270086000c002814f0c2a1554072947d011209a425f826e800b0024014801d002e00dc168947f02b2087c02182c100020104002812f05660702020c01700520074004803705a2016c000804128123932022c029003a005c01b82d1001206e41a4805b0022072c00187bf008756949358066801f00dc00740398052007400b803705a20b3c0e8800900b600046158e72806f007400b8029001200ac00e8017005200cc14a942b052200240009579037e1c8401b823900720b8c02191eb009a06e419683b902061d24889933711fe03ac434805c8087002c00b801d005206fca3f8037047250ac1488033052a1c8415d80010376429498a867701b6035414f91071d8e028cace80de8073002c00e942b002e00a41488033052a1c84004856f05760004352803903761e3ca57838a8073002c00e942b002e00a414882bb0d4a00cc14a800123d603640dc832d003e041201bc00b003a50ac00b8029052200cc14a87210576002400094690372444c47f89010e6214cc01b896d284e039c0dd4037802e00a400e946903720b04000947f00a63f648d881ba806b007400b802b001100ce07d85c9003a005c014847523f60042018c0a101821e1a017c00b003a005c0008239057606ec2a2829e8053059c0044021803a002400b82d106aa06fa00ec1650011005604e80a106da19ec1718c5500920924169810901ea005407c40138cf60d841718c5502490036171835f04790026009802f001a002c00e85cf022e008c0048567002600d40178075024e005c000874700620a3415f85b50a0a4e1c46688a70e62009c0108237010a0e3415280b9016a0264071871d0e7a0454046818d2346037c05f86db1cd605b438381e5031d00760178055001600d400e87470012159c2aa802f00ea00c41468505240a0e1200ec013005e00360b5828a8013002c0098035005e01d400b8009003a047c2ba800d119e199409c80eb00e20e8c01481170b9e00c4146829d05161414297814b0e3a02e2014c00d11a2232400b80130aea195c01a802f000205ac144829d05161c8495c40218b9e)) (q (ReplayFast.packedGroup 4 0x7a009c01d002e00040088127004a004c00780df003a005c0008011037e0b04018801f037604340148631297e04c2009c00f06c6037c00e8017000200440938009037e15ec00180050e3a03dc0138065297e0a4401084e903021b0c9be81ba8003002c0078003000a14ec39b80012596041a000c00b006a007400b853b052a0064148800700060aec002871d000230ac5d0801300ae005445881b9047219440dd400f803a005c004802b0016008c34f801d002e0a7c15d800f052200cc0dd801b037e19dc06382388037002c00b801d006606ec01680230d3e0a7c16082bb000a000439b872b018200bc0dc806d003500be00e8017053e003c148803303761e3c003812106c21d4c07680ef005d00ce00e8017053e003c148802d0582021c018c01d002e040414a81bf23d6007e00e8017000206e41968144801f002c003801d002e0aec0008119003e06ec0298099001e08e2011c023005b04040058007000630ac171801702fe007414f803f05760a54039806a804b311c1484023803a005c0048101052a00d42b7800700060b04002871d000251fc021911102720b8c031829101d60b4c01692490f22022a00fc00b003a005c16082bb000a1c7400480010232173c00c81bb037e1d1c97c8025037208ac11c400f80da06e2003c00b003a) (q (ReplayFast.packedGroup 1 0x149c0048017003a00040df857b0022003c2ed80070006016415d80050e3a004c0bd8c2b1742045417188b7007a04ac44d874305220554291871123ca) (ReplayFast.packedGroup 0 0x12059c00e801700020044093800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32665 : (runProg 6 (evenMask 217) (s32665,get4 s32665 0) p32665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h76 h78 h82 h90 h94 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s32665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3283,(R Z7464 u82 82),(R u1 Z3 1)⟩,⟨(R Z1041 u82 82),Z4616,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1624,Z5401,Z1624,Z1624⟩,⟨(R u113 Z2507 113),(R Z6725 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,Z7647,(R u65 Z232 65)⟩,⟨Z1162,(R Z4968 u76 76),Z1162,Z1162⟩,⟨Z1874,Z5522,Z1874,Z1874⟩,⟨Z2678,Z6843,Z2678,Z2678⟩⟩,⟨⟨(R u43 Z519 43),Z3859,(R Z7832 u128 128),(R u43 Z519 43)⟩,⟨(R u90 Z1336 90),Z5194,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2060,Z5751,Z2060,Z2060⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6963 u70 70),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z906,Z4252,Z906,Z906⟩,⟨Z1507,Z5293,Z1507,Z1507⟩,⟨(R u107 Z2271 107),(R Z6025 u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3099 u128 128),(R Z7138 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3434,Z7502,(R u65 Z26 65)⟩,⟨Z1089,Z4700,Z1089,Z1089⟩,⟨(R u16 Z1645 16),Z5430,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2524 49),Z6760,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z343,Z3672,Z7676,Z343⟩,⟨Z1182,(R Z5000 u76 76),Z1182,Z1182⟩,⟨(R u109 Z1925 109),Z5567,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2742,Z6859,Z2742,Z2742⟩⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨Z1383,Z5214,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5774,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2958,(R Z6997 u70 70),Z2958,Z2958⟩⟩,⟨⟨Z972,Z4334,Z972,Z972⟩,⟨(R (R Z1545 u14 14) u26 26),Z5317,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2320 109),(R Z6165 u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3147 109),(R Z7169 u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R Z7537 u94 94),(R u1 Z91 1)⟩,⟨Z1106,(R Z4930 u76 76),Z1106,Z1106⟩,⟨Z1756,Z5464,Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6798,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3721,(R Z7762 u128 128),(R u8 Z360 8)⟩,⟨Z1199,(R Z5018 u76 76),Z1199,Z1199⟩,⟨Z1970,Z5670,Z1970,Z1970⟩,⟨Z2785,Z6879,Z2785,Z2785⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4080 u76 76),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1413,Z5248,Z1413,Z1413⟩,⟨(R u43 Z2212 43),Z5809,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2992 90),(R Z7020 u70 70),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z995,Z4496,Z995,Z995⟩,⟨Z1587,Z5358,Z1587,Z1587⟩,⟨(R u109 Z2357 109),Z6434,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3184,(R Z7415 u82 82),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z161,Z3553,(R Z7588 u94 94),Z161⟩,⟨(R (R (R Z1146 u70 70) u82 82) u94 94),(R Z4949 u76 76),(R (R (R Z1146 u70 70) u82 82) u94 94),(R (R (R Z1146 u70 70) u82 82) u94 94)⟩,⟨Z1841,Z5485,Z1841,Z1841⟩,⟨Z2652,Z6818,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z414 1),Z3795,(R Z7784 u94 94),(R u1 Z414 1)⟩,⟨Z1238,(R Z5036 u76 76),Z1238,Z1238⟩,⟨Z2020,Z5706,Z2020,Z2020⟩,⟨(R u120 Z2822 120),(R (R (R Z6937 u70 70) u82 82) u94 94),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4194,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u90 Z1443 90),Z5270,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2239 107),Z5855,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3057,Z7083,Z3057,Z3057⟩⟩,⟨⟨Z1014,Z4564,Z1014,Z1014⟩,⟨Z1608,Z5379,Z1608,Z1608⟩,⟨Z2435,(R (R Z6599 u94 94) u128 128),Z2435,Z2435⟩,⟨Z3252,(R (R Z7444 u82 82) u94 94),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R Z7479 u82 82),(R u1 Z9 1)⟩,⟨Z1064,Z4640,Z1064,Z1064⟩,⟨(R u16 Z1628 16),Z5411,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2511 113),Z6734,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3619,(R Z7654 u94 94),(R Z244 u70 70)⟩,⟨Z1166,(R Z4972 u76 76),Z1166,Z1166⟩,⟨Z1879,Z5532,Z1879,Z1879⟩,⟨(R u49 Z2694 49),(R Z6847 u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3863,(R Z7845 u128 128),(R u43 Z531 43)⟩,⟨(R (R u90 (R Z1354 u82 82) 90) u94 94),Z5200,(R (R u90 (R Z1354 u82 82) 90) u94 94),(R (R u90 (R Z1354 u82 82) 90) u94 94)⟩,⟨Z2076,Z5756,Z2076,Z2076⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z6968 u70 70),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z941,Z4274,Z941,Z941⟩,⟨(R Z1514 u94 94),Z5298,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2294 u76 76),(R (R Z6044 u70 70) u82 82),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3103 u128 128),(R Z7142 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7510,(R u65 Z30 65)⟩,⟨Z1094,Z4708,Z1094,Z1094⟩,⟨(R (R Z1673 u94 94) u128 128),Z5447,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2529 49),(R Z6783 u82 82),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3682,(R (R Z7704 u94 94) u128 128),(R Z347 u72 72)⟩,⟨Z1186,(R Z5004 u76 76),Z1186,Z1186⟩,⟨Z1943,Z5572,Z1943,Z1943⟩,⟨(R Z2757 u56 56),Z6867,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3886,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1391,Z5219,Z1391,Z1391⟩,⟨Z2175,Z5780,Z2175,Z2175⟩,⟨Z2975,(R (R Z7002 u70 70) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z982,Z4358,Z982,Z982⟩,⟨Z1575,Z5330,Z1575,Z1575⟩,⟨(R u109 Z2324 109),(R Z6304 u82 82),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R Z7399 u82 82),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,Z7542,(R u65 Z117 65)⟩,⟨Z1110,(R Z4935 u76 76),Z1110,Z1110⟩,⟨Z1780,Z5468,Z1780,Z1780⟩,⟨(R u113 Z2605 113),Z6803,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3739,(R Z7770 u94 94),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1206,(R Z5022 u76 76),Z1206,Z1206⟩,⟨Z1983,Z5680,Z1983,Z1983⟩,⟨(R Z2808 u56 56),(R (R Z6886 u70 70) u82 82),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4084 u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1421,Z5257,Z1421,Z1421⟩,⟨(R u43 Z2224 43),Z5818,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),(R Z7025 u70 70),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z999,Z4518,Z999,Z999⟩,⟨Z1591,Z5363,Z1591,Z1591⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6484,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7419 u82 82),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3572,(R Z7597 u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨Z1150,(R Z4954 u76 76),Z1150,Z1150⟩,⟨Z1850,Z5491,Z1850,Z1850⟩,⟨(R u120 Z2660 120),Z6822,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z455,Z3816,(R Z7789 u94 94),Z455⟩,⟨(R Z1248 u72 72),(R Z5041 u76 76),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2043,Z5716,Z2043,Z2043⟩,⟨Z2833,(R (R Z6942 u70 70) u82 82),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z796 16),Z4208,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u90 Z1450 90),Z5275,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2243 43),Z5866,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3070,(R Z7098 u94 94),Z3070,Z3070⟩⟩,⟨⟨Z1023,Z4570,Z1023,Z1023⟩,⟨Z1612,Z5384,Z1612,Z1612⟩,⟨(R Z2483 u80 80),(R Z6628 u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3261 u128 128),(R Z7451 u82 82),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R Z7484 u82 82),(R u1 Z18 1)⟩,⟨Z1070,Z4656,Z1070,Z1070⟩,⟨Z1632,Z5421,Z1632,Z1632⟩,⟨(R u113 Z2516 113),(R Z6739 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3639,(R Z7658 u94 94),(R Z272 u14 14)⟩,⟨Z1173,(R Z4977 u76 76),Z1173,Z1173⟩,⟨Z1886,Z5544,Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R Z6851 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3873,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u90 (R Z1359 u82 82) 90) u94 94),Z5205,(R (R u90 (R Z1359 u82 82) 90) u94 94),(R (R u90 (R Z1359 u82 82) 90) u94 94)⟩,⟨(R u120 Z2081 120),Z5761,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2921 113),(R Z6974 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z959,Z4302,Z959,Z959⟩,⟨Z1518,Z5304,Z1518,Z1518⟩,⟨(R u45 Z2306 45),(R (R Z6066 u70 70) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3115 45),Z7149,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z7527,(R u1 Z41 1)⟩,⟨Z1098,(R Z4921 u76 76),Z1098,Z1098⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5452,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6788 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3707,(R Z7737 u94 94),(R Z351 u72 72)⟩,⟨Z1190,(R Z5009 u76 76),Z1190,Z1190⟩,⟨Z1956,Z5584,Z1956,Z1956⟩,⟨(R u120 Z2764 120),Z6871,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4056 u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1398,Z5224,Z1398,Z1398⟩,⟨Z2179,Z5787,Z2179,Z2179⟩,⟨Z2983,(R (R Z7006 u70 70) u94 94),Z2983,Z2983⟩⟩,⟨⟨Z986,Z4368,Z986,Z986⟩,⟨Z1579,Z5334,Z1579,Z1579⟩,⟨(R u109 Z2328 109),(R (R Z6316 u82 82) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3173,(R Z7405 u82 82),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,Z7558,(R u65 Z127 65)⟩,⟨Z1114,(R Z4940 u76 76),Z1114,Z1114⟩,⟨(R u43 Z1789 43),Z5473,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z6808,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3760,(R (R Z7775 u94 94) u128 128),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u8 Z1215 8),(R Z5027 u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1993 u70 70),Z5691,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2812 u56 56),(R (R Z6892 u70 70) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4100 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1431,Z5261,Z1431,Z1431⟩,⟨(R u107 Z2228 107),Z5830,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),(R (R Z7030 u70 70) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1003,Z4536,Z1003,Z1003⟩,⟨Z1600,Z5370,Z1600,Z1600⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6566 u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3211,(R Z7426 u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3578,(R Z7602 u94 94),(R (R Z193 u72 72) u76 76)⟩,⟨Z1154,(R Z4958 u76 76),Z1154,Z1154⟩,⟨Z1858,Z5498,Z1858,Z1858⟩,⟨(R u120 Z2665 120),Z6827,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3822,(R (R Z7793 u94 94) u128 128),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1278 u26 26),(R Z5046 u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2048,Z5730,Z2048,Z2048⟩,⟨(R u120 Z2870 120),(R Z6946 u70 70),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4220,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1464 u76 76),Z5282,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u43 Z2247 43),Z5989,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3076,Z7116,Z3076,Z3076⟩⟩,⟨⟨Z1033,Z4582,Z1033,Z1033⟩,⟨Z1616,Z5389,Z1616,Z1616⟩,⟨(R u49 Z2490 49),(R Z6688 u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3267,(R (R Z7455 u82 82) u94 94),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R Z7492 u94 94),(R u65 Z22 65)⟩,⟨Z1077,Z4676,Z1077,Z1077⟩,⟨Z1640,Z5425,Z1640,Z1640⟩,⟨(R u113 Z2520 113),Z6743,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3654,Z7667,(R u8 Z310 8)⟩,⟨Z1178,(R Z4994 u76 76),Z1178,Z1178⟩,⟨Z1890,Z5550,Z1890,Z1890⟩,⟨(R u113 Z2725 113),(R (R Z6855 u94 94) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3877,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1365,Z5210,Z1365,Z1365⟩,⟨(R u120 Z2092 120),Z5767,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2937 113),(R Z6980 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z968,Z4310,Z968,Z968⟩,⟨Z1534,Z5311,Z1534,Z1534⟩,⟨(R u109 Z2314 109),(R (R Z6098 u70 70) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3139 109),(R Z7157 u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R Z7533 u94 94),(R u65 Z63 65)⟩,⟨Z1102,(R Z4926 u76 76),Z1102,Z1102⟩,⟨Z1731,Z5456,Z1731,Z1731⟩,⟨(R u113 Z2556 113),Z6793,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3713,Z7744,(R u8 Z356 8)⟩,⟨Z1194,(R Z5013 u76 76),Z1194,Z1194⟩,⟨Z1965,Z5658,Z1965,Z1965⟩,⟨(R u120 Z2774 120),Z6875,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R Z4066 u76 76),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1409,Z5232,Z1409,Z1409⟩,⟨Z2203,Z5794,Z2203,Z2203⟩,⟨(R u90 Z2988 90),(R (R Z7015 u70 70) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z991,Z4404,Z991,Z991⟩,⟨Z1583,Z5339,Z1583,Z1583⟩,⟨(R u45 Z2334 45),(R (R Z6348 u82 82) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3179,(R (R Z7410 u82 82) u128 128),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z141,Z3540,Z7572,Z141⟩,⟨(R (R (R Z1142 u70 70) u82 82) u94 94),(R Z4944 u76 76),(R (R (R Z1142 u70 70) u82 82) u94 94),(R (R (R Z1142 u70 70) u82 82) u94 94)⟩,⟨(R u107 Z1827 107),Z5478,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2643,Z6813,Z2643,Z2643⟩⟩,⟨⟨(R u8 Z372 8),Z3767,(R Z7779 u94 94),(R u8 Z372 8)⟩,⟨(R u120 Z1231 120),(R Z5031 u76 76),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2006,Z5699,Z2006,Z2006⟩,⟨(R u120 Z2818 120),(R (R Z6932 u70 70) u82 82),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4116 u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1435 u26 26),Z5266,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2233 107),Z5845,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),(R Z7068 u82 82),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1007,Z4556,Z1007,Z1007⟩,⟨Z1604,Z5374,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6586 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3235,(R Z7430 u82 82),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3601,(R Z7611 u128 128),(R u1 Z200 1)⟩,⟨Z1158,(R Z4963 u76 76),Z1158,Z1158⟩,⟨Z1864,Z5506,Z1864,Z1864⟩,⟨(R u120 Z2671 120),(R Z6839 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u78 Z503 78),Z3843,Z7803,(R u78 Z503 78)⟩,⟨(R u90 Z1284 90),(R Z5054 u76 76),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2053 8),Z5744,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2878 120),(R Z6955 u70 70),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4234,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1471,Z5287,Z1471,Z1471⟩,⟨(R u43 Z2251 43),(R Z5994 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3087,Z7131,Z3087,Z3087⟩⟩,⟨⟨(R Z1037 u82 82),Z4596,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1620,Z5396,Z1620,Z1620⟩,⟨(R u49 Z2496 49),(R Z6719 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3274,(R (R Z7459 u82 82) u94 94),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3288 u56 56),(R Z7474 u82 82),(R u1 Z4 1)⟩,⟨Z1042,Z4620,Z1042,Z1042⟩,⟨Z1625,Z5403,Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z6727 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z7649,(R u65 Z233 65)⟩,⟨Z1163,(R Z4969 u76 76),Z1163,Z1163⟩,⟨Z1875,Z5527,Z1875,Z1875⟩,⟨Z2681,Z6844,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z522 43),Z3860,(R Z7836 u128 128),(R u43 Z522 43)⟩,⟨(R u90 Z1337 90),Z5197,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2062 8),Z5752,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6965 u70 70),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z907 u26 26),Z4258,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1509,Z5295,Z1509,Z1509⟩,⟨(R u107 Z2273 107),(R Z6026 u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3100 u128 128),(R Z7139 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3437,(R Z7503 u94 94),(R u65 Z27 65)⟩,⟨Z1090,Z4702,Z1090,Z1090⟩,⟨Z1647,Z5444,Z1647,Z1647⟩,⟨(R u49 Z2525 49),(R Z6779 u82 82),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z344,Z3675,(R Z7686 u128 128),Z344⟩,⟨Z1183,(R Z5001 u76 76),Z1183,Z1183⟩,⟨(R u109 Z1930 109),Z5569,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2751,(R Z6862 u128 128),Z2751,Z2751⟩⟩,⟨⟨(R u45 Z634 45),Z3883,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1384,Z5215,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5776,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2968 u26 26),(R Z6999 u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z979,Z4342,Z979,Z979⟩,⟨Z1572,Z5322,Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R Z6230 u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3150 109),(R Z7172 u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R (R Z7538 u94 94) u128 128),(R u1 Z100 1)⟩,⟨Z1107,(R Z4931 u76 76),Z1107,Z1107⟩,⟨Z1769,Z5465,Z1769,Z1769⟩,⟨(R u49 Z2587 49),Z6800,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3733,Z7764,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1201,(R Z5019 u76 76),Z1201,Z1201⟩,⟨Z1972,Z5671,Z1972,Z1972⟩,⟨Z2787,(R Z6880 u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R Z4081 u76 76),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1418,Z5253,Z1418,Z1418⟩,⟨(R u43 Z2213 43),Z5810,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2993,(R (R Z7021 u70 70) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z996,Z4508,Z996,Z996⟩,⟨Z1588,Z5360,Z1588,Z1588⟩,⟨(R u109 Z2358 109),(R Z6458 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3189,(R Z7416 u82 82),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z177,Z3555,Z7593,Z177⟩,⟨(R (R (R Z1147 u70 70) u82 82) u94 94),(R Z4950 u76 76),(R (R (R Z1147 u70 70) u82 82) u94 94),(R (R (R Z1147 u70 70) u82 82) u94 94)⟩,⟨Z1843,Z5486,Z1843,Z1843⟩,⟨(R Z2653 u56 56),Z6819,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3800,(R (R Z7786 u94 94) u128 128),(R u1 Z417 1)⟩,⟨(R u120 Z1240 120),(R Z5037 u76 76),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2021,Z5707,Z2021,Z2021⟩,⟨(R u120 Z2823 120),(R (R Z6938 u70 70) u82 82),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u16 Z787 16),Z4196,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1444,Z5271,Z1444,Z1444⟩,⟨(R u107 Z2240 107),Z5856,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3063,(R Z7086 u94 94),Z3063,Z3063⟩⟩,⟨⟨Z1020,Z4566,Z1020,Z1020⟩,⟨Z1609,Z5380,Z1609,Z1609⟩,⟨(R u16 Z2455 16),(R (R Z6600 u94 94) u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3255,(R Z7445 u82 82),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R Z7480 u82 82),(R u1 Z12 1)⟩,⟨Z1065,Z4644,Z1065,Z1065⟩,⟨Z1629,Z5415,Z1629,Z1629⟩,⟨(R u113 Z2512 113),Z6735,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3620,(R Z7655 u94 94),(R u8 Z251 8)⟩,⟨Z1167,(R Z4973 u76 76),Z1167,Z1167⟩,⟨Z1882,Z5537,Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R Z6848 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3864,(R Z7851 u128 128),(R u107 Z551 107)⟩,⟨(R (R u90 (R Z1355 u82 82) 90) u94 94),Z5201,(R (R u90 (R Z1355 u82 82) 90) u94 94),(R (R u90 (R Z1355 u82 82) 90) u94 94)⟩,⟨Z2077,Z5758,Z2077,Z2077⟩,⟨Z2893,(R (R Z6970 u70 70) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z954,Z4288,Z954,Z954⟩,⟨(R Z1515 u94 94),Z5300,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2297 45),(R Z6054 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3104 u128 128),(R Z7143 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R Z7511 u128 128),(R u65 Z32 65)⟩,⟨Z1095,Z4724,Z1095,Z1095⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),Z5448,(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z6784 u82 82) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3683,(R Z7711 u128 128),(R Z348 u72 72)⟩,⟨Z1187,(R Z5005 u76 76),Z1187,Z1187⟩,⟨Z1949,Z5578,Z1949,Z1949⟩,⟨Z2759,(R Z6868 u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3888,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨Z2176,Z5781,Z2176,Z2176⟩,⟨(R u90 Z2976 90),(R (R Z7003 u70 70) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z983,Z4360,Z983,Z983⟩,⟨Z1576,Z5331,Z1576,Z1576⟩,⟨(R u109 Z2325 109),(R Z6310 u82 82),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3162,(R Z7401 u82 82),Z3162,Z3162⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,(R Z7545 u128 128),(R u65 Z118 65)⟩,⟨Z1111,(R Z4936 u76 76),Z1111,Z1111⟩,⟨Z1781,Z5470,Z1781,Z1781⟩,⟨(R u113 Z2612 113),Z6804,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3756,(R Z7771 u94 94),(R u8 Z365 8)⟩,⟨(R u8 Z1207 8),(R Z5023 u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1990,Z5682,Z1990,Z1990⟩,⟨(R Z2809 u56 56),(R Z6888 u70 70),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z750,(R Z4088 u76 76),Z750,Z750⟩,⟨Z1422,Z5258,Z1422,Z1422⟩,⟨(R u43 Z2225 43),Z5823,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),(R (R Z7026 u70 70) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1000,Z4522,Z1000,Z1000⟩,⟨Z1592,Z5364,Z1592,Z1592⟩,⟨(R u109 Z2363 109),(R Z6492 u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7420 u82 82),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3574,(R Z7599 u94 94),(R Z190 u72 72)⟩,⟨Z1151,(R Z4955 u76 76),Z1151,Z1151⟩,⟨Z1853,Z5493,Z1853,Z1853⟩,⟨(R u120 Z2661 120),Z6823,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z459,Z3818,(R (R Z7790 u94 94) u128 128),Z459⟩,⟨Z1254,(R Z5042 u76 76),Z1254,Z1254⟩,⟨Z2044,Z5720,Z2044,Z2044⟩,⟨Z2839,(R (R Z6943 u70 70) u82 82),Z2839,Z2839⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4212,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u90 Z1452 90),Z5276,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2244 43),Z5867,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3073,Z7105,Z3073,Z3073⟩⟩,⟨⟨Z1024,Z4571,Z1024,Z1024⟩,⟨Z1613,Z5385,Z1613,Z1613⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6650 u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨(R Z3262 u128 128),(R (R Z7452 u82 82) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R (R Z7485 u82 82) u128 128),(R u65 Z19 65)⟩,⟨Z1071,Z4664,Z1071,Z1071⟩,⟨(R u16 Z1637 16),Z5422,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2517 113),Z6740,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3641,(R (R Z7659 u94 94) u128 128),Z300⟩,⟨Z1175,(R Z4978 u76 76),Z1175,Z1175⟩,⟨Z1887,Z5546,Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z6852 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3874,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,Z5206,Z1360,Z1360⟩,⟨(R u120 Z2083 120),Z5763,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2924 113),(R Z6976 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z960,Z4304,Z960,Z960⟩,⟨Z1521,Z5305,Z1521,Z1521⟩,⟨(R u45 Z2309 45),(R (R Z6068 u70 70) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3121 45),(R Z7151 u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,Z7529,(R u1 Z42 1)⟩,⟨Z1099,(R Z4922 u76 76),Z1099,Z1099⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5453,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6789 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z352,Z3708,(R Z7738 u94 94),Z352⟩,⟨Z1191,(R Z5010 u76 76),Z1191,Z1191⟩,⟨Z1959,Z5585,Z1959,Z1959⟩,⟨(R u120 Z2771 120),Z6872,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4060 u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1400,Z5225,Z1400,Z1400⟩,⟨Z2195,Z5788,Z2195,Z2195⟩,⟨Z2984,(R (R Z7007 u70 70) u94 94),Z2984,Z2984⟩⟩,⟨⟨Z988,Z4382,Z988,Z988⟩,⟨Z1580,Z5335,Z1580,Z1580⟩,⟨(R u45 Z2330 45),(R Z6334 u82 82),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3174,(R Z7406 u82 82),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R Z7560 u128 128),(R u65 Z128 65)⟩,⟨Z1115,(R Z4941 u76 76),Z1115,Z1115⟩,⟨(R u107 Z1815 107),Z5474,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z6809 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3762,(R Z7776 u94 94),(R u8 Z369 8)⟩,⟨(R u8 Z1218 8),(R Z5028 u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z1994 u70 70),Z5693,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2815 120),(R Z6895 u70 70),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4102 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1432,Z5262,Z1432,Z1432⟩,⟨(R u107 Z2229 107),Z5831,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),(R Z7032 u70 70),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1004,Z4542,Z1004,Z1004⟩,⟨Z1601,Z5371,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6568 u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3220,(R Z7427 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z194,Z3582,(R (R Z7604 u94 94) u128 128),Z194⟩,⟨Z1155,(R Z4959 u76 76),Z1155,Z1155⟩,⟨Z1859,Z5500,Z1859,Z1859⟩,⟨(R u120 Z2666 120),(R Z6828 u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3823,(R (R Z7795 u94 94) u128 128),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1279 u26 26),(R Z5048 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2049,Z5733,Z2049,Z2049⟩,⟨(R u120 Z2872 120),(R Z6947 u70 70),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4224,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,Z5283,Z1466,Z1466⟩,⟨(R u43 Z2248 43),Z5990,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3077,(R Z7117 u128 128),Z3077,Z3077⟩⟩,⟨⟨Z1034,Z4584,Z1034,Z1034⟩,⟨Z1617,Z5392,Z1617,Z1617⟩,⟨(R u49 Z2491 49),(R Z6713 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3268,(R (R Z7456 u82 82) u94 94),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z7496,(R u65 Z23 65)⟩,⟨Z1078,Z4684,Z1078,Z1078⟩,⟨(R u16 Z1641 16),Z5426,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2521 113),Z6745,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z320,Z3656,Z7668,Z320⟩,⟨Z1179,(R Z4996 u76 76),Z1179,Z1179⟩,⟨(R u45 Z1892 45),Z5559,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),Z6856,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z579,Z3878,Z579,Z579⟩,⟨Z1371,Z5211,Z1371,Z1371⟩,⟨(R Z2097 u72 72),Z5769,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2942,(R (R Z6981 u70 70) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z969,Z4322,Z969,Z969⟩,⟨(R (R Z1540 u14 14) u26 26),Z5312,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2315 109),Z6124,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3141 109),Z7158,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R Z7534 u94 94),(R u65 Z65 65)⟩,⟨Z1103,(R Z4927 u76 76),Z1103,Z1103⟩,⟨Z1742,Z5459,Z1742,Z1742⟩,⟨(R Z2574 u82 82),Z6794,(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨(R u8 Z357 8),Z3715,(R Z7747 u128 128),(R u8 Z357 8)⟩,⟨Z1195,(R Z5014 u76 76),Z1195,Z1195⟩,⟨Z1966,Z5662,Z1966,Z1966⟩,⟨(R u120 Z2775 120),Z6876,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4068 u76 76),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1410,Z5233,Z1410,Z1410⟩,⟨Z2204,Z5797,Z2204,Z2204⟩,⟨Z2989,(R Z7016 u70 70),Z2989,Z2989⟩⟩,⟨⟨Z992,Z4418,Z992,Z992⟩,⟨Z1584,Z5352,Z1584,Z1584⟩,⟨(R u45 Z2335 45),Z6356,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3180,(R Z7411 u82 82),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3542,Z7574,(R u8 Z158 8)⟩,⟨(R (R Z1143 u82 82) u94 94),(R Z4945 u76 76),(R (R Z1143 u82 82) u94 94),(R (R Z1143 u82 82) u94 94)⟩,⟨(R u107 Z1828 107),Z5479,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2648,Z6814,Z2648,Z2648⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3769,(R (R Z7781 u94 94) u128 128),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1232,(R Z5033 u76 76),Z1232,Z1232⟩,⟨Z2012,Z5700,Z2012,Z2012⟩,⟨(R u120 Z2819 120),(R (R Z6933 u70 70) u82 82),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4118 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1439 u26 26),Z5267,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2234 107),Z5846,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),(R (R Z7073 u82 82) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1008,Z4558,Z1008,Z1008⟩,⟨Z1605,Z5375,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6588 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3236,(R Z7432 u82 82),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3602,Z7623,(R u1 Z201 1)⟩,⟨Z1159,(R Z4964 u76 76),Z1159,Z1159⟩,⟨Z1866,Z5507,Z1866,Z1866⟩,⟨(R u120 Z2672 120),Z6840,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3847,(R Z7822 u128 128),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1286 90),(R Z5055 u76 76),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2054,Z5745,Z2054,Z2054⟩,⟨(R u120 Z2879 120),(R Z6959 u70 70),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z899,Z4236,Z899,Z899⟩,⟨Z1477,Z5289,Z1477,Z1477⟩,⟨(R u43 Z2252 43),(R Z5996 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3092,Z7133,Z3092,Z3092⟩⟩,⟨⟨(R Z1038 u82 82),Z4600,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1621,Z5397,Z1621,Z1621⟩,⟨(R u49 Z2499 49),(R Z6721 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3276,(R (R (R Z7460 u82 82) u94 94) u128 128),Z3276,Z3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R Z7475 u82 82),(R u1 Z5 1)⟩,⟨Z1044,Z4628,Z1044,Z1044⟩,⟨Z1626,Z5409,Z1626,Z1626⟩,⟨(R u113 Z2509 113),(R (R Z6730 u70 70) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3615,(R Z7651 u128 128),(R u65 Z237 65)⟩,⟨Z1164,(R Z4970 u76 76),Z1164,Z1164⟩,⟨Z1876,Z5530,Z1876,Z1876⟩,⟨(R u49 Z2682 49),Z6845,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3861,(R Z7839 u128 128),(R u43 Z525 43)⟩,⟨(R u90 Z1343 90),Z5198,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2064 8),Z5753,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z6966 u70 70),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z908 u26 26),Z4266,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1510,Z5296,Z1510,Z1510⟩,⟨(R u107 Z2274 107),(R Z6028 u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3101 u128 128),(R Z7140 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3439,Z7504,(R u65 Z28 65)⟩,⟨Z1091,Z4704,Z1091,Z1091⟩,⟨Z1656,Z5445,Z1656,Z1656⟩,⟨(R u49 Z2526 49),(R Z6780 u82 82),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z345,Z3677,(R Z7687 u128 128),Z345⟩,⟨Z1184,(R Z5002 u76 76),Z1184,Z1184⟩,⟨(R u109 Z1931 109),Z5570,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2754,Z6863,Z2754,Z2754⟩⟩,⟨⟨(R Z639 u14 14),Z3884,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1385,Z5216,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5777,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2971 u26 26),(R (R Z7000 u70 70) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z980,Z4350,Z980,Z980⟩,⟨Z1573,Z5328,Z1573,Z1573⟩,⟨(R u109 Z2322 109),(R Z6298 u82 82),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3151 109),Z7230,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,Z7540,(R u65 Z115 65)⟩,⟨Z1108,(R Z4932 u76 76),Z1108,Z1108⟩,⟨Z1778,Z5466,Z1778,Z1778⟩,⟨(R u49 Z2588 49),Z6801,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3735,(R Z7765 u128 128),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1203,(R Z5020 u76 76),Z1203,Z1203⟩,⟨Z1980,Z5674,Z1980,Z1980⟩,⟨Z2805,(R Z6882 u128 128),Z2805,Z2805⟩⟩,⟨⟨Z724,(R Z4082 u76 76),Z724,Z724⟩,⟨Z1419,Z5255,Z1419,Z1419⟩,⟨(R u43 Z2222 43),Z5814,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,(R Z7022 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z997,Z4512,Z997,Z997⟩,⟨Z1589,Z5361,Z1589,Z1589⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6460 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3205 u128 128),(R Z7417 u82 82),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z183,Z3557,Z7595,Z183⟩,⟨Z1148,(R Z4951 u76 76),Z1148,Z1148⟩,⟨Z1847,Z5487,Z1847,Z1847⟩,⟨(R Z2654 u56 56),(R Z6820 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R Z7787 u94 94),(R u65 Z434 65)⟩,⟨(R u120 Z1242 120),(R Z5039 u76 76),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2022,Z5712,Z2022,Z2022⟩,⟨Z2828,(R (R Z6940 u70 70) u82 82),Z2828,Z2828⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4200,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1446,Z5272,Z1446,Z1446⟩,⟨(R u107 Z2241 107),Z5861,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3065,Z7087,Z3065,Z3065⟩⟩,⟨⟨Z1021,Z4568,Z1021,Z1021⟩,⟨Z1610,Z5381,Z1610,Z1610⟩,⟨Z2456,Z6620,Z2456,Z2456⟩,⟨(R Z3258 u128 128),(R Z7448 u82 82),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3339,(R Z7481 u82 82),(R u1 Z14 1)⟩,⟨Z1067,Z4648,Z1067,Z1067⟩,⟨Z1630,Z5416,Z1630,Z1630⟩,⟨(R u113 Z2513 113),Z6736,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3633,(R Z7656 u94 94),(R u8 Z260 8)⟩,⟨Z1168,(R Z4974 u76 76),Z1168,Z1168⟩,⟨Z1884,Z5540,Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z6849 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3866,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5202,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u120 Z2078 120),Z5759,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u49 Z2902 49),(R Z6972 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z957,Z4294,Z957,Z957⟩,⟨(R Z1516 u94 94),Z5301,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2299 45),(R Z6056 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,(R (R Z7144 u94 94) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R Z7522 u94 94),(R u65 Z34 65)⟩,⟨Z1096,Z4728,Z1096,Z1096⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z5449,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u49 Z2532 49),(R Z6785 u82 82),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3684,(R Z7733 u94 94),(R Z349 u72 72)⟩,⟨Z1188,(R Z5006 u76 76),Z1188,Z1188⟩,⟨Z1953,Z5579,Z1953,Z1953⟩,⟨(R u120 Z2762 120),Z6869,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3892,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1395,Z5221,Z1395,Z1395⟩,⟨Z2177,Z5782,Z2177,Z2177⟩,⟨Z2978,(R (R Z7004 u70 70) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z984,Z4364,Z984,Z984⟩,⟨Z1577,Z5332,Z1577,Z1577⟩,⟨(R u109 Z2326 109),(R Z6312 u82 82),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3169,(R (R Z7402 u82 82) u94 94),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,Z7552,(R u65 Z125 65)⟩,⟨Z1112,(R Z4937 u76 76),Z1112,Z1112⟩,⟨Z1782,Z5471,Z1782,Z1782⟩,⟨(R u113 Z2613 113),(R Z6805 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3758,(R Z7772 u94 94),(R u8 Z366 8)⟩,⟨(R u8 Z1209 8),(R Z5024 u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1991 u70 70),Z5685,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2810 u56 56),(R Z6889 u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z764,(R Z4092 u76 76),Z764,Z764⟩,⟨Z1423,Z5259,Z1423,Z1423⟩,⟨(R u107 Z2226 107),Z5825,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),(R Z7027 u70 70),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1001,Z4528,Z1001,Z1001⟩,⟨Z1593,Z5367,Z1593,Z1593⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6536 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3209 u94 94),(R (R Z7422 u82 82) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3575,(R Z7600 u94 94),(R Z191 u76 76)⟩,⟨Z1152,(R Z4956 u76 76),Z1152,Z1152⟩,⟨Z1856,Z5494,Z1856,Z1856⟩,⟨Z2662,Z6824,Z2662,Z2662⟩⟩,⟨⟨Z474,Z3820,(R Z7791 u94 94),Z474⟩,⟨(R Z1275 u26 26),(R Z5044 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2046,Z5723,Z2046,Z2046⟩,⟨(R u120 Z2867 120),(R (R Z6944 u70 70) u82 82),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4214,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 Z1454 90),Z5279,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2245 43),Z5868,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3074,(R Z7109 u94 94),Z3074,Z3074⟩⟩,⟨⟨Z1025,Z4572,Z1025,Z1025⟩,⟨Z1614,Z5387,Z1614,Z1614⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6672 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3263,(R (R Z7453 u82 82) u94 94),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R (R Z7488 u82 82) u128 128),(R u65 Z20 65)⟩,⟨Z1072,Z4668,Z1072,Z1072⟩,⟨Z1638,Z5423,Z1638,Z1638⟩,⟨(R u113 Z2518 113),Z6741,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3652,Z7660,(R u8 Z308 8)⟩,⟨Z1176,(R Z4991 u76 76),Z1176,Z1176⟩,⟨Z1888,Z5548,Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R Z6853 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3875,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1361,Z5207,Z1361,Z1361⟩,⟨(R u120 Z2087 120),Z5765,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u113 Z2928 113),(R Z6977 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z962,Z4306,Z962,Z962⟩,⟨Z1523,Z5306,Z1523,Z1523⟩,⟨(R u45 Z2312 45),(R Z6086 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3134 109),Z7152,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R Z7531 u94 94),(R u1 Z43 1)⟩,⟨Z1100,(R Z4923 u76 76),Z1100,Z1100⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5454,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6790 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3710,(R Z7739 u94 94),(R u8 Z354 8)⟩,⟨Z1192,(R Z5011 u76 76),Z1192,Z1192⟩,⟨Z1962,Z5586,Z1962,Z1962⟩,⟨(R u120 Z2772 120),(R Z6873 u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4062 u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1407,Z5226,Z1407,Z1407⟩,⟨Z2201,Z5791,Z2201,Z2201⟩,⟨(R u90 Z2985 90),(R (R (R Z7008 u70 70) u94 94) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z989,Z4396,Z989,Z989⟩,⟨Z1581,Z5337,Z1581,Z1581⟩,⟨(R u45 Z2331 45),(R Z6336 u82 82),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3176,(R Z7407 u82 82),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,(R Z7563 u128 128),(R u65 Z130 65)⟩,⟨Z1119,(R Z4942 u76 76),Z1119,Z1119⟩,⟨(R u107 Z1818 107),Z5475,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z6810,Z2626,Z2626⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3763,(R Z7777 u94 94),(R u16 (R u8 Z370 8) 16)⟩,⟨(R Z1223 u56 56),(R Z5029 u76 76),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1995 u70 70),Z5696,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2816 120),(R Z6897 u70 70),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4104 u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1433,Z5263,Z1433,Z1433⟩,⟨(R u107 Z2230 107),Z5837,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R (R Z7033 u70 70) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1005,Z4544,Z1005,Z1005⟩,⟨Z1602,Z5372,Z1602,Z1602⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6572 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3232,(R Z7428 u82 82),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3598,Z7607,(R u1 Z195 1)⟩,⟨Z1156,(R Z4960 u76 76),Z1156,Z1156⟩,⟨Z1862,Z5501,Z1862,Z1862⟩,⟨(R u120 Z2667 120),Z6829,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u90 Z495 90),Z3825,(R (R Z7796 u94 94) u128 128),(R u90 Z495 90)⟩,⟨(R u90 Z1281 90),(R Z5049 u76 76),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2050,Z5738,Z2050,Z2050⟩,⟨(R u120 Z2873 120),(R Z6949 u70 70),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4228,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1467,Z5284,Z1467,Z1467⟩,⟨(R u43 Z2249 43),Z5991,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3078,Z7125,Z3078,Z3078⟩⟩,⟨⟨Z1035,Z4588,Z1035,Z1035⟩,⟨Z1618,Z5394,Z1618,Z1618⟩,⟨(R u49 Z2492 49),(R (R Z6716 u70 70) u82 82),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3270,(R (R Z7457 u82 82) u94 94),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,Z7497,(R u65 Z24 65)⟩,⟨Z1083,Z4688,Z1083,Z1083⟩,⟨(R u16 Z1642 16),Z5428,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2522,(R Z6747 u128 128),Z2522,Z2522⟩⟩,⟨⟨Z340,Z3658,Z7670,Z340⟩,⟨Z1180,(R Z4997 u76 76),Z1180,Z1180⟩,⟨(R u109 Z1918 109),Z5561,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,Z6857,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z582 16),Z3880,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1381,Z5212,Z1381,Z1381⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5771,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,(R (R Z6992 u70 70) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z970,Z4324,Z970,Z970⟩,⟨(R Z1541 u26 26),Z5313,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2316 109),Z6140,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3143 109),Z7164,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R Z7535 u94 94),(R u65 Z70 65)⟩,⟨Z1104,(R Z4928 u76 76),Z1104,Z1104⟩,⟨Z1754,Z5461,Z1754,Z1754⟩,⟨Z2575,Z6796,Z2575,Z2575⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3716,(R Z7753 u128 128),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1196,(R Z5015 u76 76),Z1196,Z1196⟩,⟨Z1967,Z5667,Z1967,Z1967⟩,⟨(R u120 Z2776 120),(R Z6877 u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4076 u76 76),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1411,Z5234,Z1411,Z1411⟩,⟨Z2206,Z5801,Z2206,Z2206⟩,⟨(R u90 Z2990 90),(R Z7017 u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z993,Z4484,Z993,Z993⟩,⟨Z1585,Z5353,Z1585,Z1585⟩,⟨(R u45 Z2337 45),(R Z6368 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3181,(R Z7413 u82 82),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3546,(R Z7577 u128 128),(R u8 Z159 8)⟩,⟨(R (R Z1144 u70 70) u82 82),(R Z4946 u76 76),(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1837,Z5480,Z1837,Z1837⟩,⟨(R Z2650 u56 56),Z6815,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u8 Z376 8),Z3793,(R Z7782 u94 94),(R u8 Z376 8)⟩,⟨(R u120 Z1234 120),(R Z5034 u76 76),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2017,Z5701,Z2017,Z2017⟩,⟨(R u120 Z2820 120),(R (R Z6934 u70 70) u82 82),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4120 u76 76),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u90 Z1440 90),Z5268,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2236 107),Z5850,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3045 107),(R Z7076 u82 82),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1009,Z4560,Z1009,Z1009⟩,⟨Z1606,Z5376,Z1606,Z1606⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6597 u94 94) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3237,(R (R Z7433 u82 82) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3604,(R Z7626 u128 128),(R u1 Z206 1)⟩,⟨Z1160,(R Z4965 u76 76),Z1160,Z1160⟩,⟨Z1870,Z5508,Z1870,Z1870⟩,⟨(R u120 Z2673 120),Z6841,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u90 Z505 90),Z3854,(R Z7826 u128 128),(R u90 Z505 90)⟩,⟨(R u90 Z1287 90),(R Z5056 u76 76),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2056 8),Z5746,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u120 Z2882 120),(R Z6961 u70 70),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z904 u26 26),Z4244,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1503,Z5290,Z1503,Z1503⟩,⟨(R u107 Z2269 107),Z6006,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3093,Z7134,Z3093,Z3093⟩⟩,⟨⟨(R Z1039 u82 82),Z4604,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1622,Z5398,Z1622,Z1622⟩,⟨(R u49 Z2505 49),(R (R Z6722 u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3277,(R Z7461 u82 82),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3322,(R (R Z7478 u82 82) u128 128),(R u1 Z8 1)⟩,⟨Z1063,Z4632,Z1063,Z1063⟩,⟨Z1627,Z5410,Z1627,Z1627⟩,⟨(R u113 Z2510 113),(R Z6733 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R Z7653 u94 94),(R u65 Z239 65)⟩,⟨Z1165,(R Z4971 u76 76),Z1165,Z1165⟩,⟨Z1877,Z5531,Z1877,Z1877⟩,⟨(R u49 Z2688 49),Z6846,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3862,(R Z7842 u128 128),(R u43 Z530 43)⟩,⟨(R u90 Z1349 90),Z5199,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u8 Z2067 8),Z5754,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z6967 u70 70),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z936,Z4268,Z936,Z936⟩,⟨(R Z1513 u94 94),Z5297,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2276 107),(R (R Z6042 u70 70) u82 82),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3102,(R Z7141 u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3447,Z7507,(R u65 Z29 65)⟩,⟨Z1093,Z4706,Z1093,Z1093⟩,⟨(R (R Z1672 u80 80) u94 94),Z5446,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2528 49),(R Z6781 u82 82),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z346,Z3680,(R Z7701 u94 94),Z346⟩,⟨Z1185,(R Z5003 u76 76),Z1185,Z1185⟩,⟨Z1939,Z5571,Z1939,Z1939⟩,⟨(R Z2756 u56 56),Z6865,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3885,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1388,Z5217,Z1388,Z1388⟩,⟨Z2155,Z5778,Z2155,Z2155⟩,⟨Z2973,(R (R Z7001 u70 70) u94 94),Z2973,Z2973⟩⟩,⟨⟨Z981,Z4352,Z981,Z981⟩,⟨Z1574,Z5329,Z1574,Z1574⟩,⟨(R u109 Z2323 109),(R Z6302 u82 82),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3153,(R Z7398 u82 82),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,Z7541,(R u65 Z116 65)⟩,⟨Z1109,(R Z4934 u76 76),Z1109,Z1109⟩,⟨Z1779,Z5467,Z1779,Z1779⟩,⟨(R u113 Z2602 113),Z6802,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3737,(R Z7769 u94 94),(R u8 Z363 8)⟩,⟨(R u8 Z1204 8),(R Z5021 u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1981,Z5678,Z1981,Z1981⟩,⟨Z2807,(R Z6883 u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z729 16),(R Z4083 u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1420,Z5256,Z1420,Z1420⟩,⟨(R u43 Z2223 43),Z5816,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3005 43),(R Z7023 u70 70),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z998,Z4514,Z998,Z998⟩,⟨Z1590,Z5362,Z1590,Z1590⟩,⟨(R u109 Z2361 109),Z6464,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7418 u82 82),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3559,(R Z7596 u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨Z1149,(R Z4952 u76 76),Z1149,Z1149⟩,⟨Z1849,Z5489,Z1849,Z1849⟩,⟨(R u120 Z2659 120),Z6821,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R Z7788 u94 94),(R u65 Z440 65)⟩,⟨(R u120 Z1245 120),(R Z5040 u76 76),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2032,Z5714,Z2032,Z2032⟩,⟨Z2831,(R (R Z6941 u70 70) u82 82),Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4206,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1448,Z5274,Z1448,Z1448⟩,⟨Z2242,Z5862,Z2242,Z2242⟩,⟨Z3067,Z7092,Z3067,Z3067⟩⟩,⟨⟨Z1022,Z4569,Z1022,Z1022⟩,⟨Z1611,Z5382,Z1611,Z1611⟩,⟨(R Z2482 u128 128),(R Z6625 u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3260 u128 128),(R Z7449 u82 82),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R (R Z7482 u82 82) u128 128),(R u1 Z16 1)⟩,⟨Z1068,Z4652,Z1068,Z1068⟩,⟨(R u16 Z1631 16),Z5417,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2515 113),Z6738,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3635,(R Z7657 u94 94),(R u8 Z263 8)⟩,⟨Z1169,(R Z4976 u76 76),Z1169,Z1169⟩,⟨Z1885,Z5541,Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R Z6850 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3868,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u90 (R Z1358 u82 82) 90) u94 94),Z5203,(R (R u90 (R Z1358 u82 82) 90) u94 94),(R (R u90 (R Z1358 u82 82) 90) u94 94)⟩,⟨Z2080,Z5760,Z2080,Z2080⟩,⟨(R u49 Z2911 49),(R (R Z6973 u70 70) u94 94),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z958,Z4296,Z958,Z958⟩,⟨(R Z1517 u94 94),Z5302,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6062 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3108 45),Z7147,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,Z7526,(R u1 Z38 1)⟩,⟨Z1097,Z4732,Z1097,Z1097⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z5451,(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2549 113),(R Z6787 u82 82),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3686,(R Z7736 u94 94),(R Z350 u72 72)⟩,⟨Z1189,(R Z5007 u76 76),Z1189,Z1189⟩,⟨Z1955,Z5580,Z1955,Z1955⟩,⟨(R u120 Z2763 120),Z6870,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4054 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1397,Z5223,Z1397,Z1397⟩,⟨Z2178,Z5786,Z2178,Z2178⟩,⟨(R u90 Z2979 90),(R (R Z7005 u70 70) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z985,Z4366,Z985,Z985⟩,⟨Z1578,Z5333,Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R (R Z6314 u82 82) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3171,(R Z7403 u82 82),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,Z7557,(R u65 Z126 65)⟩,⟨Z1113,(R Z4938 u76 76),Z1113,Z1113⟩,⟨Z1784,Z5472,Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z6806,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3759,(R Z7773 u94 94),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u8 Z1213 8),(R Z5026 u76 76),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z1992 u70 70),Z5688,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2811 u56 56),(R Z6891 u70 70),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4096 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1430,Z5260,Z1430,Z1430⟩,⟨(R u107 Z2227 107),Z5829,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3031 107),(R Z7029 u70 70),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1002,Z4534,Z1002,Z1002⟩,⟨Z1599,Z5368,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6540,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R Z7425 u82 82) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3577,(R Z7601 u94 94),(R (R Z192 u72 72) u76 76)⟩,⟨Z1153,(R Z4957 u76 76),Z1153,Z1153⟩,⟨Z1857,Z5496,Z1857,Z1857⟩,⟨Z2663,Z6825,Z2663,Z2663⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3821,(R Z7792 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1276 u26 26),(R Z5045 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2047,Z5727,Z2047,Z2047⟩,⟨(R u120 Z2869 120),(R (R (R Z6945 u70 70) u82 82) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4216,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1457,Z5280,Z1457,Z1457⟩,⟨(R u43 Z2246 43),Z5872,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3075,Z7110,Z3075,Z3075⟩⟩,⟨⟨Z1032,Z4580,Z1032,Z1032⟩,⟨Z1615,Z5388,Z1615,Z1615⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6686 u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3265,(R (R Z7454 u82 82) u94 94),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,Z7491,(R u65 Z21 65)⟩,⟨Z1076,Z4672,Z1076,Z1076⟩,⟨(R u16 Z1639 16),Z5424,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2519 113),Z6742,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3653,Z7662,(R u8 Z309 8)⟩,⟨Z1177,(R Z4992 u76 76),Z1177,Z1177⟩,⟨Z1889,Z5549,Z1889,Z1889⟩,⟨(R u113 Z2720 113),(R Z6854 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3876,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1362,Z5208,Z1362,Z1362⟩,⟨(R u120 Z2089 120),Z5766,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u113 Z2934 113),(R Z6978 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z967,Z4308,Z967,Z967⟩,⟨Z1528,Z5310,Z1528,Z1528⟩,⟨(R u109 Z2313 109),(R Z6088 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3137 109),Z7155,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R Z7532 u94 94),(R u1 Z45 1)⟩,⟨Z1101,(R Z4925 u76 76),Z1101,Z1101⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5455,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z6792 u82 82) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3712,(R (R Z7740 u94 94) u128 128),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1193,(R Z5012 u76 76),Z1193,Z1193⟩,⟨Z1964,Z5653,Z1964,Z1964⟩,⟨(R u120 Z2773 120),Z6874,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4064 u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1408,Z5230,Z1408,Z1408⟩,⟨Z2202,Z5793,Z2202,Z2202⟩,⟨(R u90 Z2987 90),(R Z7012 u70 70),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z990,Z4402,Z990,Z990⟩,⟨Z1582,Z5338,Z1582,Z1582⟩,⟨(R u45 Z2332 45),(R (R Z6346 u82 82) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3178,(R Z7408 u82 82),Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z139,Z3536,(R Z7569 u94 94),Z139⟩,⟨Z1125,(R Z4943 u76 76),Z1125,Z1125⟩,⟨(R u107 Z1819 107),Z5476,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3765,(R Z7778 u94 94),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1228,(R Z5030 u76 76),Z1228,Z1228⟩,⟨Z1996,Z5697,Z1996,Z1996⟩,⟨(R u120 Z2817 120),(R (R Z6900 u70 70) u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z776,(R Z4112 u76 76),Z776,Z776⟩,⟨(R Z1434 u26 26),Z5265,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2232 107),Z5844,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),(R (R Z7036 u70 70) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1006,Z4546,Z1006,Z1006⟩,⟨Z1603,Z5373,Z1603,Z1603⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6582 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3234,(R Z7429 u82 82),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3599,Z7608,(R u1 Z199 1)⟩,⟨Z1157,(R Z4961 u76 76),Z1157,Z1157⟩,⟨Z1863,Z5502,Z1863,Z1863⟩,⟨Z2669,Z6833,Z2669,Z2669⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3830,(R Z7802 u128 128),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1283 90),(R Z5050 u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2051,Z5741,Z2051,Z2051⟩,⟨(R u120 Z2876 120),(R (R Z6950 u70 70) u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4232,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1468,Z5286,Z1468,Z1468⟩,⟨(R u43 Z2250 43),Z5992,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3080,(R Z7128 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R Z1036 u82 82),Z4592,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1619,Z5395,Z1619,Z1619⟩,⟨(R u49 Z2495 49),(R Z6718 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3271,(R (R Z7458 u82 82) u94 94),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R Z7500 u128 128),(R u65 Z25 65)⟩,⟨Z1088,Z4692,Z1088,Z1088⟩,⟨(R u16 Z1644 16),Z5429,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2523 49),Z6758,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z341,Z3671,(R Z7672 u128 128),Z341⟩,⟨Z1181,(R Z4999 u76 76),Z1181,Z1181⟩,⟨(R u109 Z1924 109),Z5565,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,Z6858,Z2734,Z2734⟩⟩,⟨⟨Z589,Z3881,Z589,Z589⟩,⟨Z1382,Z5213,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5773,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2949,(R Z6996 u70 70),Z2949,Z2949⟩⟩,⟨⟨Z971,Z4332,Z971,Z971⟩,⟨(R (R Z1544 u14 14) u26 26),Z5316,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2317 109),Z6160,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3145 109),Z7168,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z88,Z3498,(R Z7536 u94 94),Z88⟩,⟨Z1105,(R Z4929 u76 76),Z1105,Z1105⟩,⟨Z1755,Z5463,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z6797 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3719,(R Z7758 u128 128),(R u8 Z359 8)⟩,⟨Z1198,(R Z5016 u76 76),Z1198,Z1198⟩,⟨Z1969,Z5669,Z1969,Z1969⟩,⟨Z2779,Z6878,Z2779,Z2779⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R Z4078 u76 76),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1412,Z5247,Z1412,Z1412⟩,⟨(R u43 Z2211 43),Z5808,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u90 Z2991 90),(R Z7018 u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z994,Z4488,Z994,Z994⟩,⟨Z1586,Z5357,Z1586,Z1586⟩,⟨(R u109 Z2356 109),Z6372,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3182,(R (R Z7414 u82 82) u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3547,(R Z7587 u128 128),(R u8 Z160 8)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4947 u76 76),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1840,Z5483,Z1840,Z1840⟩,⟨(R Z2651 u56 56),(R Z6817 u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z406,Z3794,(R Z7783 u94 94),Z406⟩,⟨(R u120 Z1236 120),(R Z5035 u76 76),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2018,Z5705,Z2018,Z2018⟩,⟨(R u120 Z2821 120),(R (R Z6936 u70 70) u82 82),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4192,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u90 Z1441 90),Z5269,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2238 107),Z5854,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3052,(R Z7078 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z1010,Z4562,Z1010,Z1010⟩,⟨Z1607,Z5377,Z1607,Z1607⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6598 u94 94) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3250,(R (R Z7435 u82 82) u94 94),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3606,(R Z7629 u128 128),(R u65 Z231 65)⟩,⟨Z1161,(R Z4967 u76 76),Z1161,Z1161⟩,⟨Z1873,Z5521,Z1873,Z1873⟩,⟨Z2674,Z6842,Z2674,Z2674⟩⟩,⟨⟨Z512,Z3858,(R Z7829 u128 128),Z512⟩,⟨Z1306,Z5193,Z1306,Z1306⟩,⟨(R u8 Z2058 8),Z5750,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 Z2885 120),(R (R Z6962 u70 70) u94 94),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z905 u26 26),Z4248,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1506,Z5291,Z1506,Z1506⟩,⟨(R u107 Z2270 107),Z6008,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3098,(R Z7136 u128 128),Z3098,Z3098⟩⟩,⟨⟨Z1040,Z4612,Z1040,Z1040⟩,⟨Z1623,Z5400,Z1623,Z1623⟩,⟨(R u113 Z2506 113),(R Z6723 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3280,(R Z7463 u82 82),Z3280,Z3280⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32665 ok32665)
