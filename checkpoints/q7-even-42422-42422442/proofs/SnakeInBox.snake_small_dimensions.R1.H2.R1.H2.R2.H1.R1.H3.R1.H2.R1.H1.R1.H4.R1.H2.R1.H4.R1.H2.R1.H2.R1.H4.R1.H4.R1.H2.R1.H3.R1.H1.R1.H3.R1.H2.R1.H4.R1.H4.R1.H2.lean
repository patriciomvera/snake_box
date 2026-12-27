import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s23259 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 79168327090192) (lf 90117) (lf 90117)) (node (lf 130303739125901) (lf 837764092986343468) (lf 130303739125901) (lf 130303739125901)) (node (lf 6241820749) (lf 1153052356020912142) (lf 6241820749) (lf 6241820749)) (lf 3244301)) (node (node (lf 109960827576452) (lf 7822347307946563190800) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466519) (lf 1144016568389730362) (lf 1466519) (lf 1466519)) (node (lf 15503777959) (lf 1071961175657136190) (lf 15503777959) (lf 15503777959)) (lf 3457353)) (node (node (lf 10805715081) (lf 138546787123228) (lf 10805715081) (lf 10805715081)) (node (lf 7822338331541218279556) (lf 116011094638640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13503584177088541573222) (lf 1044939579771912254) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 79169333723152)) (node (node (lf 10805829777) (lf 7822320294045380313118) (lf 10805829777) (lf 10805829777)) (node (lf 13893214353) (lf 1153025967338799112) (lf 13893214353) (lf 13893214353)) (lf 8523833403) (lf 1144001175226966046))) (node (node (node (lf 1597587) (lf 79168327188496) (lf 1597587) (lf 1597587)) (node (lf 11879669903) (lf 8855337969871575646252) (lf 11879669903) (lf 11879669903)) (node (lf 1810593) (lf 846774596413046804) (lf 1810593) (lf 1810593)) (lf 3473693)) (node (node (lf 42333143965709) (lf 927828389891653660) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010609527555859234970) (lf 1144024264971190336) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1080992019110461640) (lf 846773497975144484) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391829)) (node (node (lf 46732801187861) (lf 1080980466318344220) (lf 46732801187861) (lf 46732801187861)) (node (lf 13490512069) (lf 846754804398145544) (lf 13490512069) (lf 13490512069)) (lf 62129722695729) (lf 10939072540)) (node (node (lf 125355869642914) (lf 94561490010152) (lf 125355869642914) (lf 125355869642914)) (node (lf 696403) (lf 792721504743063564) (lf 696403) (lf 696403)) (lf 1711436585663037532) (lf 138546787147828))) (node (node (node (lf 13221568645) (lf 9297933711458680799248) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 1080966172666970164) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 1044925284241702948) (lf 1925315) (lf 1925315)) (lf 3227943)) (node (node (lf 918828891648401540) (lf 94561490010140) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819325087) (lf 7822338331533634011208) (lf 12819325087) (lf 12819325087)) (node (lf 62129722662989) (lf 846773498109362214) (lf 62129722662989) (lf 62129722662989)) (lf 3342697)) (node (node (lf 1261056275651919880) (lf 774706000816341022) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1679437) (lf 103364831543304) (lf 1679437) (lf 1679437)) (lf 9445818464107210014896) (lf 112155286855708)) (node (node (lf 26940786647049) (lf 138546787024936) (lf 26940786647049) (lf 26940786647049)) (node (lf 1098995421161226388) (lf 1153014972490792972) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884496544902398014) (lf 112163272884288))) (node (node (node (lf 11208351879) (lf 9297996761853464100880) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 1144026463994478644) (lf 1466419) (lf 1466419)) (node (lf 15638241445) (lf 140748898172970) (lf 15638241445) (lf 15638241445)) (lf 3506491)) (node (node (lf 1224988445433233416) (lf 131948911951900) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 614467) (lf 9372026969911710318676) (lf 614467) (lf 614467)) (node (lf 132507057627309) (lf 1098981674580869162) (lf 132507057627309) (lf 132507057627309)) (lf 3219847)) (node (node (lf 1279038238836817932) (lf 1134993975837884446) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130305886822541) (lf 8781397851398063046664) (lf 130305886822541) (lf 130305886822541)) (lf 16980549861) (lf 900827138461597726)) (node (node (lf 26941055131661) (lf 1144024264971190312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1007709) (lf 1062937482520002574) (lf 1007709) (lf 1007709)) (lf 17249050865) (lf 1135019269370642508)))) (node (node (node (node (lf 1138821) (lf 918813493921284112) (lf 1138821) (lf 1138821)) (node (lf 103915728511117) (lf 8855274919476792344620) (lf 103915728511117) (lf 103915728511117)) (node (lf 6241755165) (lf 882793497827508244) (lf 6241755165) (lf 6241755165)) (lf 3440913)) (node (node (lf 9597722763) (lf 9298113855443775946768) (lf 9597722763) (lf 9597722763)) (node (lf 104465551376534) (lf 9371873833230728282170) (lf 104465551376534) (lf 104465551376534)) (node (lf 62129453998121) (lf 1062977066146562152) (lf 62129453998121) (lf 62129453998121)) (lf 3342667)) (node (node (lf 82814444134824463330082835) (lf 954873077803057180) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1630279) (lf 17181409363) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 140750643232836) (lf 16175194343) (lf 16175194343)) (lf 837748699420712976)) (node (node (lf 352291) (lf 7822338308443889827870) (lf 352291) (lf 352291)) (node (lf 1695889) (lf 1153051256106614792) (lf 1695889) (lf 1695889)) (lf 16980598971) (lf 107214866432040))) (node (node (node (lf 1409359877) (lf 954842291477217296) (lf 1409359877) (lf 1409359877)) (node (lf 12819243151) (lf 8855355984270085161004) (lf 12819243151) (lf 12819243151)) (node (lf 843877) (lf 1098981673104474132) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 81000833945388945089052676) (lf 1144001175226662940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9224227823600260169882) (lf 1135019264605519936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 882808892064038948) (lf 7315742763) (lf 7315742763)) (lf 3539285)) (node (node (lf 116558232961156) (lf 1144052852273938460) (lf 116558232961156) (lf 116558232961156)) (node (lf 15638012101) (lf 6272559592575707807752) (lf 15638012101) (lf 15638012101)) (lf 1657386792527921200) (lf 10939170844)) (node (node (lf 1368103) (lf 918828887084204072) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1062937482385784844) (lf 1728707) (lf 1728707)) (lf 141304224653501) (lf 102265520652346))) (node (node (node (lf 11074183301) (lf 918813493921480720) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605713) (lf 112155286831156) (lf 35737416605713) (lf 35737416605713)) (node (lf 7315726437) (lf 140748495519780) (lf 7315726437) (lf 7315726437)) (lf 3244331)) (node (node (lf 9961593089371192508422) (lf 918828887084204060) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 140200551866527) (lf 9372026963314640552008) (lf 140200551866527) (lf 140200551866527)) (node (lf 68726792233005) (lf 1044938478783889446) (lf 68726792233005) (lf 68726792233005)) (lf 3342703)) (node (node (lf 1269787) (lf 7600833264370896437278) (lf 1269787) (lf 1269787)) (node (lf 12249052438445024641036) (lf 140748226887688) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1126034063570387122) (lf 116561319460892)) (node (node (lf 10920940892388331929608) (lf 954865381221548072) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 729111) (lf 1153018271025725452) (lf 729111) (lf 729111)) (lf 141304358985919) (lf 131954482479168))) (node (node (node (lf 2751537159) (lf 927820693310537744) (lf 2751537159) (lf 2751537159)) (node (lf 12550824083) (lf 1080980466318344244) (lf 12550824083) (lf 12550824083)) (node (lf 16443547845) (lf 1062946279820984368) (lf 16443547845) (lf 16443547845)) (lf 3440961)) (node (node (lf 79724190736521) (lf 900822184887795740) (lf 79724190736521) (lf 79724190736521)) (node (lf 1613893) (lf 950363984107126792) (lf 1613893) (lf 1613893)) (node (lf 9298240007368016167116) (lf 846774598292095024) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3441021)) (node (node (lf 1279072873654419468) (lf 7527109338470707314718) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12322920488879339946054) (lf 846773496096096264) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1135041812513980628) (lf 927848736225869854)) (node (node (lf 59926403964941) (lf 1144026463994478632) (lf 59926403964941) (lf 59926403964941)) (node (lf 1007643) (lf 7231862345302922264590) (lf 1007643) (lf 1007643)) (lf 3195139) (lf 1144027568137027662)))) (node (node (node (node (lf 1138823) (lf 1134986279256293392) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 927836086473326636) (lf 130303739076749) (lf 130303739076749)) (node (lf 2072797) (lf 846766899831537684) (lf 2072797) (lf 2072797)) (lf 3408153)) (node (node (lf 11476787339) (lf 9372080975723843518480) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957843482) (lf 9298239979323086733370) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13282128667113555558440) (lf 140753327358060) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490125)) (node (node (lf 12013723795) (lf 927853678659469340) (lf 12013723795) (lf 12013723795)) (node (lf 15503843527) (lf 6051162634893771505672) (lf 15503843527) (lf 15503843527)) (node (lf 16040943823) (lf 140753059151976) (lf 16040943823) (lf 16040943823)) (lf 107212047908880)) (node (node (lf 1400995) (lf 8855364983772758523934) (lf 1400995) (lf 1400995)) (node (lf 1974477) (lf 6493893502061884063756) (lf 1974477) (lf 1974477)) (lf 16846315707) (lf 10939269172))) (node (node (node (lf 2483134469) (lf 774698304234946576) (lf 2483134469) (lf 2483134469)) (node (lf 16040419495) (lf 9298086849239174463532) (lf 16040419495) (lf 16040419495)) (node (lf 1925349) (lf 1153049057888632852) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 95117487743109) (lf 4295295004) (lf 95117487743109) (lf 95117487743109)) (node (lf 138551150198956) (lf 1135020364117164096) (lf 138551150198956) (lf 138551150198956)) (node (lf 15906726091) (lf 1098981674178215972) (lf 15906726091) (lf 15906726091)) (lf 3318163)) (node (node (lf 253975) (lf 86865713889310) (lf 253975) (lf 253975)) (node (lf 1044945627757707400) (lf 7231790284410349322248) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507057856689) (lf 4295254044)) (node (node (lf 1368199) (lf 1135001672419213352) (lf 1368199) (lf 1368199)) (node (lf 64327135043605) (lf 6125057699778824273932) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513900345131228) (lf 927848738104918074))) (node (node (node (lf 1006706695) (lf 1134986279256490000) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446953) (lf 138546787123252) (lf 62126769446953) (lf 62126769446953)) (node (lf 7315693637) (lf 140748629737510) (lf 7315693637) (lf 7315693637)) (lf 3178801)) (node (node (lf 10671480967) (lf 1135001672419213340) (lf 10671480967) (lf 10671480967)) (node (lf 17114325151) (lf 9298113888429124780108) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091627) (lf 8781695105466144456742) (lf 139104396091627) (lf 139104396091627)) (lf 3457393)) (node (node (lf 3959660571) (lf 9371720695450234617886) (lf 3959660571) (lf 3959660571)) (node (lf 13758980237) (lf 7231862342004387381256) (lf 13758980237) (lf 13758980237)) (lf 64329148440629) (lf 131954482479132)) (node (node (lf 10994736881380117200906) (lf 109955995140136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 581655) (lf 1071960074803331084) (lf 581655) (lf 581655)) (lf 140754603065534) (lf 139651063988288))) (node (node (node (lf 40134926016521) (lf 1143993478645547024) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412517) (lf 1144046255204073524) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892455) (lf 140749435043890) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 9731956873) (lf 1080966172666970140) (lf 9731956873) (lf 9731956873)) (node (lf 97926681115941660810297348) (lf 103364025802772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9298226494919463764140) (lf 1071960077219250224) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359103)) (node (node (lf 10551960982613777399822) (lf 9371783745845017919518) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893197967) (lf 846774595607740424) (lf 13893197967) (lf 13893197967)) (lf 2105589) (lf 954870333990141982)) (node (node (lf 59926403915789) (lf 1135039055815114792) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728715) (lf 846770197963816974) (lf 1728715) (lf 1728715)) (lf 3293443) (lf 1144046255204073507)))) (node (node (node (node (lf 1204363) (lf 711647910256951312) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 1144008871808335916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 778319) (lf 1153014973027663892) (lf 778319) (lf 778319)) (lf 3522841)) (node (node (lf 15944059559947) (lf 837756396002066460) (lf 15944059559947) (lf 15944059559947)) (node (lf 103916399583387) (lf 927851479636181056) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638257865) (lf 8560036937906308562980) (lf 15638257865) (lf 15638257865)) (lf 3457359)) (node (node (lf 1946329093) (lf 1144026463994478620) (lf 1946329093) (lf 1946329093)) (node (lf 12101532535098123534404) (lf 7231754255613330292744) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1974385) (lf 140753864458356) (lf 1974385) (lf 1974385)) (lf 1135014318145765392)) (node (node (lf 88255274378863047984037892) (lf 9371900839435329765406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646737) (lf 1153002877862707212) (lf 1646737) (lf 1646737)) (lf 1711436586065756268) (lf 116553870237748))) (node (node (node (lf 4630814725) (lf 7527046280379342618640) (lf 4630814725) (lf 4630814725)) (node (lf 855780697633505422) (lf 9372080991117006307372) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1925351) (lf 765702107344224292) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 918813498284261508) (lf 116553870016540) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 69823350956091) (lf 1144030862041055296) (lf 69823350956091) (lf 69823350956091)) (node (lf 16040943787) (lf 8781695104366632828964) (lf 16040943787) (lf 16040943787)) (lf 3309923)) (node (node (lf 10671546503) (lf 954849988058611742) (lf 10671546503) (lf 10671546503)) (node (lf 99740291179273090748661770) (lf 1153002877594271752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17248952553) (lf 109955994902556)) (node (node (lf 57727112241189) (lf 112155286732840) (lf 57727112241189) (lf 57727112241189)) (node (lf 134704470204565) (lf 8781388846397831544844) (lf 134704470204565) (lf 134704470204565)) (lf 9335178535360133824700) (lf 109962102112320))) (node (node (node (lf 10134560903) (lf 7527109330774125920272) (lf 10134560903) (lf 10134560903)) (node (lf 11879686289) (lf 1135017065582231604) (lf 11879686289) (lf 11879686289)) (node (lf 6778560549) (lf 882798996190953514) (lf 6778560549) (lf 6778560549)) (lf 3506485)) (node (node (lf 9346855575561) (lf 109955995041820) (lf 9346855575561) (lf 9346855575561)) (node (lf 175926223028272) (lf 8855392031758801862734) (lf 175926223028272) (lf 175926223028272)) (node (lf 139104396091621) (lf 882808892466692138) (lf 139104396091621) (lf 139104396091621)) (lf 3277173)) (node (node (lf 10671579283) (lf 918821190502875166) (lf 10671579283) (lf 10671579283)) (node (lf 15906480325) (lf 6494001586253917896712) (lf 15906480325) (lf 15906480325)) (lf 13724936101522781798452) (lf 139651063988252)) (node (node (lf 15772115115) (lf 138546787123240) (lf 15772115115) (lf 15772115115)) (node (lf 14094483606) (lf 1153051256375050252) (lf 14094483606) (lf 14094483606)) (lf 2105599) (lf 1144024269602144328))) (node (node (node (lf 900799099506311300) (lf 9371846788543219826704) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1387172460461703188) (lf 927843783054721082) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16040927463) (lf 129754989854828) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 9731940489) (lf 112155286831132) (lf 9731940489) (lf 9731940489)) (node (lf 117111478853765) (lf 14161510560) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826572574823) (lf 1153029268558086192) (lf 69826572574823) (lf 69826572574823)) (lf 3506559)) (node (node (lf 855771900802187414) (lf 954849988058808350) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 131405532684431) (lf 1062952875280138248) (lf 131405532684431) (lf 131405532684431)) (lf 2056315) (lf 1134996726899245086)) (node (node (lf 130304007577771) (lf 954857684640104492) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663131) (lf 1062952875682791438) (lf 1663131) (lf 1663131)) (lf 3211529) (lf 1144052856904466556))))) (node (node (node (node (node (lf 90119) (lf 837748699420655632) (lf 90119) (lf 90119)) (node (lf 103915728511141) (lf 7379535393577343860780) (lf 103915728511141) (lf 103915728511141)) (node (lf 8389369941) (lf 765699907515662356) (lf 8389369941) (lf 8389369941)) (lf 3211535)) (node (node (lf 1006739467) (lf 9298086833846011674640) (lf 1006739467) (lf 1006739467)) (node (lf 1564839) (lf 7527172404258653405242) (lf 1564839) (lf 1564839)) (node (lf 1071984270166769830) (lf 140750240350270) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3490121)) (node (node (lf 11879587985) (lf 139646432968732) (lf 11879587985) (lf 11879587985)) (node (lf 8412634141899923931268) (lf 140751649767472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203907735787) (lf 140750240579646) (lf 140203907735787) (lf 140203907735787)) (lf 107212047613968)) (node (node (lf 10805821584) (lf 8855337962174994251806) (lf 10805821584) (lf 10805821584)) (node (lf 1695945) (lf 1153029265873731592) (lf 1695945) (lf 1695945)) (lf 17114833147) (lf 1144021518340046878))) (node (node (node (lf 7158066364012550996100) (lf 837748699420753936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243175) (lf 9298059827641410191404) (lf 12819243175) (lf 12819243175)) (node (lf 17248788641) (lf 855787293226024980) (lf 17248788641) (lf 17248788641)) (lf 3490077)) (node (node (lf 42334217707533) (lf 954849988058529820) (lf 42334217707533) (lf 42334217707533)) (node (lf 9224227824150620029098) (lf 927853678659469376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925227) (lf 8560081973902582349860) (lf 1925227) (lf 1925227)) (lf 3424597)) (node (node (lf 10000416900) (lf 1144030862041055260) (lf 10000416900) (lf 10000416900)) (node (lf 110514274869385) (lf 1152999579059339272) (lf 110514274869385) (lf 110514274869385)) (lf 1657386792662171752) (lf 13086556188)) (node (node (lf 1026915284114751620) (lf 837764092583575592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 942163) (lf 103364831576076) (lf 942163) (lf 942163)) (lf 139105067245805) (lf 138551552344116))) (node (node (node (lf 10000375941) (lf 9371720687753653223440) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605737) (lf 1135009369000722484) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925283) (lf 1062939682751217700) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 1171471) (lf 837764092583575580) (lf 1171471) (lf 1171471)) (node (lf 17114325179) (lf 9371864833728054919240) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930637) (lf 8560081975002093977638) (lf 68727060930637) (lf 68727060930637)) (lf 3178861)) (node (node (lf 153937533648916) (lf 6862963501421172195358) (lf 153937533648916) (lf 153937533648916)) (node (lf 59928551710789) (lf 882793497022201864) (lf 59928551710789) (lf 59928551710789)) (lf 7852679219) (lf 112163272884252)) (node (node (lf 57727649128485) (lf 139646432870440) (lf 57727649128485) (lf 57727649128485)) (node (lf 9003002017000365523092) (lf 846773496364531724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544365527102) (lf 113262784528448))) (node (node (node (lf 13355835527) (lf 9371783738148436525072) (lf 13355835527) (lf 13355835527)) (node (lf 11289668610479358230546) (lf 954876376337989684) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 16443613413) (lf 103365905481776) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 1225005488064806924) (lf 138546787024924) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1614019) (lf 9372081013107238862932) (lf 1614019) (lf 1614019)) (node (lf 139104127590605) (lf 140750106214442) (lf 139104127590605) (lf 139104127590605)) (lf 3375485)) (node (node (lf 10478164980977407000588) (lf 1144001175226843166) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 130306960629901) (lf 1153012773199069192) (lf 130306960629901) (lf 130306960629901)) (lf 16980549845) (lf 918821190502735902)) (node (node (lf 59926672416811) (lf 954875276826345512) (lf 59926672416811) (lf 59926672416811)) (node (lf 761883) (lf 140748226936846) (lf 761883) (lf 761883)) (lf 2105585) (lf 1144026468625399884)))) (node (node (node (node (lf 1204357) (lf 927820693310242832) (lf 1204357) (lf 1204357)) (node (lf 130304812916909) (lf 9297996777246626889772) (lf 130304812916909) (lf 130304812916909)) (node (lf 8389369885) (lf 1062937482922655764) (lf 8389369885) (lf 8389369885)) (lf 3457297)) (node (node (lf 10403029131) (lf 9371900831738748370960) (lf 10403029131) (lf 10403029131)) (node (lf 1531963) (lf 8855392020763685584954) (lf 1531963) (lf 1531963)) (node (lf 13282160193960349040712) (lf 1071984265401319528) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375437)) (node (node (lf 10134659219) (lf 1080973869248479260) (lf 10134659219) (lf 10134659219)) (node (lf 5302198343) (lf 17181597884) (lf 5302198343) (lf 5302198343)) (node (lf 17114734831) (lf 1062977068025610344) (lf 17114734831) (lf 17114734831)) (lf 837748700024881168)) (node (node (lf 417827) (lf 8855355976573503766558) (lf 417827) (lf 417827)) (node (lf 1679561) (lf 1153052355618258952) (lf 1679561) (lf 1679561)) (lf 17114816755) (lf 10939269160))) (node (node (node (lf 2483101701) (lf 1080943082922639376) (lf 2483101701) (lf 2483101701)) (node (lf 16040583345) (lf 9298077842039919706156) (lf 16040583345) (lf 16040583345)) (node (lf 942115) (lf 140750106034196) (lf 942115) (lf 942115)) (lf 3440927)) (node (node (lf 81000834017446539126980612) (lf 94560953106460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 139100906021037) (lf 1144026463994478656) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449960491) (lf 1044938478649671716) (lf 7449960491) (lf 7449960491)) (lf 3359067)) (node (node (lf 14228299908) (lf 774706000279437342) (lf 14228299908) (lf 14228299908)) (node (lf 13490495625) (lf 6493920521460625080328) (lf 13490495625) (lf 13490495625)) (lf 16175194349) (lf 13086654492)) (node (node (lf 1324114368224616482) (lf 927836086473162792) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1990867) (lf 1071944681640542220) (lf 1990867) (lf 1990867)) (lf 141304224522429) (lf 107214866481210))) (node (node (node (lf 13221666949) (lf 927820693310439440) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446957) (lf 113254932676660) (lf 62126769446957) (lf 62126769446957)) (node (lf 7047258181) (lf 765703206855852070) (lf 7047258181) (lf 7047258181)) (lf 3260715)) (node (node (lf 10671497359) (lf 927836086473162780) (lf 10671497359) (lf 10671497359)) (node (lf 1564831) (lf 9372081006510169096264) (lf 1564831) (lf 1564831)) (node (lf 110016824881924623630630988) (lf 1062952877293404198) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3375473)) (node (node (lf 2080612379) (lf 7822194193255813709854) (lf 2080612379) (lf 2080612379)) (node (lf 12249124504285601153036) (lf 6125057697579801018376) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2007157) (lf 131948911812636)) (node (node (lf 10994520700901422022666) (lf 1080966172666970152) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 680007) (lf 882808890453426188) (lf 680007) (lf 680007)) (lf 140204578824383) (lf 138549404860480))) (node (node (node (lf 1140924421) (lf 954842291477413904) (lf 1140924421) (lf 1140924421)) (node (lf 16308986035) (lf 1135023662652096564) (lf 16308986035) (lf 16308986035)) (node (lf 16443547813) (lf 1071953479075741744) (lf 16443547813) (lf 16443547813)) (lf 3473729)) (node (node (lf 9731956877) (lf 918836583665713180) (lf 9731956877) (lf 9731956877)) (node (lf 46734412161093) (lf 140751649439752) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298240007368016167084) (lf 882808892869345328) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3473789)) (node (node (lf 1302559) (lf 7822257243650597011486) (lf 1302559) (lf 1302559)) (node (lf 12322848423038629232654) (lf 8560081958509419560968) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 8523800691) (lf 954849988058570782)) (node (node (lf 26941055082509) (lf 1135020364117164072) (lf 26941055082509) (lf 26941055082509)) (node (lf 104576584825608356753915930) (lf 8781388847497343172622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227907) (lf 1080980471888609364)))) (node (node (node (node (lf 1204359) (lf 1143993478645252112) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 954857684640202796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832804045) (lf 1153011674492731412) (lf 14832804045) (lf 14832804045)) (lf 3424537)) (node (node (lf 11476885643) (lf 86864103194652) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124557991190806554) (lf 9372026955618059157562) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13282160193960348811304) (lf 140753864228980) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359055)) (node (node (lf 12013756563) (lf 954875276826345500) (lf 12013756563) (lf 12013756563)) (node (lf 8486430125394151096454) (lf 6493884492663606050824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 1071986466303623276) (lf 17114718439) (lf 17114718439)) (lf 900827137522073616)) (node (node (lf 1466531) (lf 9298086841542593069086) (lf 1466531) (lf 1466531)) (node (lf 1679505) (lf 846754804666581004) (lf 1679505) (lf 1679505)) (lf 16846250171) (lf 13086752820))) (node (node (node (lf 4630618117) (lf 6862963493724590800912) (lf 4630618117) (lf 4630618117)) (node (lf 16040419471) (lf 8855392013067104190508) (lf 16040419471) (lf 16040419471)) (node (lf 1990885) (lf 1153051256911921172) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 112711552868493) (lf 109955994943516) (lf 112711552868493) (lf 112711552868493)) (node (lf 16912982188) (lf 1144027563506122816) (lf 16912982188) (lf 16912982188)) (node (lf 15906726059) (lf 140750106165284) (lf 15906726059) (lf 15906726059)) (lf 3514795)) (node (node (lf 188423) (lf 900806791724859422) (lf 188423) (lf 188423)) (node (lf 1663051) (lf 8559955857719852957704) (lf 1663051) (lf 1663051)) (lf 17248952557) (lf 10939269148)) (node (node (lf 1892519) (lf 1144008871808172072) (lf 1892519) (lf 1892519)) (node (lf 102762974726248130400632900) (lf 846766899294666764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445872513900345131196) (lf 954870335869190202))) (node (node (node (lf 2617319431) (lf 1143993478645448720) (lf 2617319431) (lf 2617319431)) (node (lf 62125695639569) (lf 139646432968756) (lf 62125695639569) (lf 62125695639569)) (node (lf 7315693605) (lf 792727003643379754) (lf 7315693605) (lf 7315693605)) (lf 3162419)) (node (node (lf 13892837519) (lf 1144008871808172060) (lf 13892837519) (lf 13892837519)) (node (lf 175926223028272) (lf 9371900864724097204300) (lf 175926223028272) (lf 175926223028272)) (node (lf 139104127639757) (lf 1153049059096592422) (lf 139104127639757) (lf 139104127639757)) (lf 3482023)) (node (node (lf 2080595987) (lf 837756396002246686) (lf 2080595987) (lf 2080595987)) (node (lf 130305886871749) (lf 8560027915313891016712) (lf 130305886871749) (lf 130305886871749)) (lf 68727329300565) (lf 138546786885660)) (node (node (lf 12550774955) (lf 112155286831144) (lf 12550774955) (lf 12550774955)) (node (lf 974871) (lf 1098981672567603212) (lf 974871) (lf 974871)) (lf 140204511707326) (lf 954873085252239432))) (node (node (node (lf 4899282953) (lf 7527172381168909221904) (lf 4899282953) (lf 4899282953)) (node (lf 64324987412501) (lf 1144052852273938484) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449944167) (lf 104466222415934) (lf 7449944167) (lf 7449944167)) (lf 3195205)) (node (node (lf 10805715087) (lf 1135009369000722460) (lf 10805715087) (lf 10805715087)) (node (lf 97926681115943859833552900) (lf 116011094409236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9298240007367613317292) (lf 1098981674983522352) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3383707)) (node (node (lf 10551960982613777367054) (lf 900806791725056030) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16040714439) (lf 1153019370268934152) (lf 16040714439) (lf 16040714439)) (lf 2007273) (lf 1080953531370700830)) (node (node (lf 11068532859376786243596) (lf 1144046255204073512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 2056403) (lf 846773496498749454) (lf 2056403) (lf 2056403)) (lf 3514795) (lf 1144046257687216240)))) (node (node (node (node (lf 1335435) (lf 7822131135164449013776) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 7527172396562072010796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1040479) (lf 846773496901402644) (lf 1040479) (lf 1040479)) (lf 3375389)) (node (node (lf 42332338626571) (lf 86865713807388) (lf 42332338626571) (lf 42332338626571)) (node (lf 138001394393259) (lf 954873077803057216) (lf 138001394393259) (lf 138001394393259)) (node (lf 16175145189) (lf 8781397866791225835556) (lf 16175145189) (lf 16175145189)) (lf 3490127)) (node (node (lf 3557007381) (lf 954876376337989660) (lf 3557007381) (lf 3557007381)) (node (lf 12101460469257547055112) (lf 1152998479547695112) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129856946281) (lf 1153052359644790852) (lf 62129856946281) (lf 62129856946281)) (lf 1144003925214478352)) (node (node (lf 88255274414891845003001860) (lf 9298239963929923944478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16174882961) (lf 738678309214519308) (lf 16174882961) (lf 16174882961)) (lf 1711436586065756252) (lf 131954482479156))) (node (node (node (lf 9463472261) (lf 7600833256674315042832) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176731369638) (lf 102258876825652) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1990887) (lf 792723705108496420) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 7527046280383705464964) (lf 131948911853596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 69823350956063) (lf 1135039055815114816) (lf 69823350956063) (lf 69823350956063)) (node (lf 16846250155) (lf 1153049058962374692) (lf 16846250155) (lf 16846250155)) (lf 3178857)) (node (node (lf 1302679) (lf 1080950779504033822) (lf 1302679) (lf 1302679)) (node (lf 13893214411) (lf 738678308946083848) (lf 13893214411) (lf 13893214411)) (lf 141303419314353) (lf 109955995164700)) (node (node (lf 26940786663433) (lf 113254932578344) (lf 26940786663433) (lf 26940786663433)) (node (lf 1098999269653364932) (lf 1153011673955860492) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872510601273245884) (lf 109964249595968))) (node (node (node (lf 11208302727) (lf 7600896307069098344464) (lf 11208302727) (lf 11208302727)) (node (lf 16174686381) (lf 1144024264971190324) (lf 16174686381) (lf 16174686381)) (node (lf 15906709733) (lf 1044928582776586282) (lf 15906709733) (lf 15906709733)) (lf 3522869)) (node (node (lf 26939175854093) (lf 112155286732828) (lf 26939175854093) (lf 26939175854093)) (node (lf 175926223028272) (lf 9371900865823608832078) (lf 175926223028272) (lf 175926223028272)) (node (lf 132507057823917) (lf 1044938479052324906) (lf 132507057823917) (lf 132507057823917)) (lf 3252619)) (node (node (lf 12550660251) (lf 927828389891833886) (lf 12550660251) (lf 12550660251)) (node (lf 13758931085) (lf 846767998537875464) (lf 13758931085) (lf 13758931085)) (lf 16980549875) (lf 107212987334686)) (node (node (lf 8633913990596238000266) (lf 139646432968744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5973385289) (lf 1153055654421626892) (lf 5973385289) (lf 5973385289)) (lf 17249067249) (lf 954875282128011340))) (node (node (node (lf 900799099506311300) (lf 7822338300747308433424) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1387172460461588500) (lf 954865381221597242) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15638257863) (lf 134153036365940) (lf 15638257863) (lf 15638257863)) (lf 3375433)) (node (node (lf 97317584773261) (lf 113254932676636) (lf 97317584773261) (lf 97317584773261)) (node (lf 125908377247941) (lf 129756533358700) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856897103) (lf 1044938479589195826) (lf 62129856897103) (lf 62129856897103)) (lf 3539327)) (node (node (lf 855771900802187406) (lf 1080950779504230430) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1071970524325265550) (lf 1071960074534895624) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8523849851) (lf 1134993975838007326)) (node (node (lf 95119232770189) (lf 1080958476085526572) (lf 95119232770189) (lf 95119232770189)) (node (lf 2056347) (lf 140750105985038) (lf 2056347) (lf 2056347)) (lf 3293449) (lf 711647907975233552))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 79169132396560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 7527109346167288709164) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241820701) (lf 792721505279934484) (lf 6241820701) (lf 6241820701)) (lf 3375377)) (node (node (lf 2885787659) (lf 9371873810140984098832) (lf 2885787659) (lf 2885787659)) (node (lf 1564823) (lf 7822320309438543102010) (lf 1564823) (lf 1564823)) (node (lf 1908841) (lf 1062957274937262148) (lf 1908841) (lf 1908841)) (lf 3539273)) (node (node (lf 1204243) (lf 918844280247222300) (lf 1204243) (lf 1204243)) (node (lf 8412670170696942895236) (lf 116011094655026) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175194347) (lf 1044942878306795588) (lf 16175194347) (lf 16175194347)) (lf 878288798419763216)) (node (node (lf 303139) (lf 9298059819944828796958) (lf 303139) (lf 303139)) (node (lf 13893181585) (lf 8781695088973470040072) (lf 13893181585) (lf 13893181585)) (lf 16980599027) (lf 94568939094056))) (node (node (node (lf 1089541) (lf 79169132494864) (lf 1089541) (lf 1089541)) (node (lf 11879637135) (lf 9371846803936382615596) (lf 11879637135) (lf 11879637135)) (node (lf 2105505) (lf 1044938477575929876) (lf 2105505) (lf 2105505)) (lf 3522845)) (node (node (lf 42334217805837) (lf 1080950779503951900) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224227824150620029082) (lf 954875276826345536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449976939) (lf 1153018272636338212) (lf 7449976939) (lf 7449976939)) (lf 3473749)) (node (node (lf 116558232961156) (lf 1135039055815114780) (lf 116558232961156) (lf 116558232961156)) (node (lf 15638012103) (lf 720657313366704136) (lf 15638012103) (lf 15638012103)) (lf 1657386792662171696) (lf 94568939094044)) (node (node (lf 125355399856260) (lf 94562295316520) (lf 125355399856260) (lf 125355399856260)) (node (lf 679955) (lf 882793497290637324) (lf 679955) (lf 679955)) (lf 141304224719085) (lf 139646432870435))) (node (node (node (lf 11074117765) (lf 837748699420852240) (lf 11074117765) (lf 11074117765)) (node (lf 26941055115281) (lf 1144016568389681204) (lf 26941055115281) (lf 26941055115281)) (node (lf 8929278100447367282850) (lf 1071946882005975076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424553)) (node (node (lf 43432789811215) (lf 94562295316508) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325087) (lf 8855392028460266979400) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930605) (lf 1153018272770555942) (lf 68727060930605) (lf 68727060930605)) (lf 3244397)) (node (node (lf 153937533648904) (lf 7379472335485979164702) (lf 153937533648904) (lf 153937533648904)) (node (lf 59928551661581) (lf 1044923083607834632) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515) (lf 113262784528412)) (node (node (lf 57727112224777) (lf 102258876825640) (lf 57727112224777) (lf 57727112224777)) (node (lf 729159) (lf 7231916387398939181068) (lf 729159) (lf 729159)) (lf 14093884494345342271550) (lf 116561319460928))) (node (node (node (lf 1122313) (lf 900799095143661584) (lf 1122313) (lf 1122313)) (node (lf 11289920812058490978322) (lf 1135020364117164084) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 15906676933) (lf 855780696961564720) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 1225005488064806920) (lf 139646432870428) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1630403) (lf 9372081028500401651824) (lf 1630403) (lf 1630403)) (node (lf 139104127590573) (lf 1153029268155433002) (lf 139104127590573) (lf 139104127590573)) (lf 3391869)) (node (node (lf 1279072873654468628) (lf 837756396404949022) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8707854107422429315212) (lf 846770197561163784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547861) (lf 918821190502998046)) (node (node (lf 24741897609229) (lf 1080976068271767592) (lf 24741897609229) (lf 24741897609229)) (node (lf 1007691) (lf 6125057700878335901710) (lf 1007691) (lf 1007691)) (lf 3162371) (lf 954876383787122766)))) (node (node (node (node (lf 1335429) (lf 954842291477118992) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 900814488306450476) (lf 130304007577741) (lf 130304007577741)) (node (lf 1810645) (lf 1071944682177413140) (lf 1810645) (lf 1810645)) (lf 3391763)) (node (node (lf 11476770955) (lf 9298239956233342550032) (lf 11476770955) (lf 11476770955)) (node (lf 34638576115755) (lf 9298113878533520130106) (lf 34638576115755) (lf 34638576115755)) (node (lf 13282160193960349040680) (lf 1071986464424575084) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391821)) (node (node (lf 10403094675) (lf 1135017065582231580) (lf 10403094675) (lf 10403094675)) (node (lf 13893181639) (lf 140751649882174) (lf 13893181639) (lf 13893181639)) (node (lf 16175194319) (lf 1071984267280367720) (lf 16175194319) (lf 16175194319)) (lf 878304191582781456)) (node (node (lf 1351843) (lf 9298077834343338311710) (lf 1351843) (lf 1351843)) (node (lf 16174915785) (lf 1153055654153191432) (lf 16174915785) (lf 16174915785)) (lf 17114816747) (lf 13086752808))) (node (node (node (lf 4630585349) (lf 1134986279256391696) (lf 4630585349) (lf 4630585349)) (node (lf 16040468623) (lf 9371864818334892130348) (lf 16040468623) (lf 16040468623)) (node (lf 106994141370981130044981282) (lf 1153025968144105492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 95117487743115) (lf 3489988636) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685099180) (lf 954876376337989696) (lf 12685099180) (lf 12685099180)) (node (lf 16040960235) (lf 1062952877159186468) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 1237015) (lf 86864908582942) (lf 1237015) (lf 1237015)) (node (lf 128106595131529) (lf 846758102933078024) (lf 128106595131529) (lf 128106595131529)) (lf 16175194289) (lf 102265520603164)) (node (node (lf 10847144904496058220550) (lf 954857684640038952) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728659) (lf 1098966279404814348) (lf 1728659) (lf 1728659)) (lf 139104664527069) (lf 900827140340645946))) (node (node (node (lf 13221798021) (lf 954842291477315600) (lf 13221798021) (lf 13221798021)) (node (lf 62125695672337) (lf 116553870213172) (lf 62125695672337) (lf 62125695672337)) (node (lf 7047258149) (lf 103365234393126) (lf 7047258149) (lf 7047258149)) (lf 3326251)) (node (node (lf 13892722831) (lf 954857684640038940) (lf 13892722831) (lf 13892722831)) (node (lf 2089151) (lf 7822347340931912024140) (lf 2089151) (lf 2089151)) (node (lf 110016382146554406048989228) (lf 1098981674312433702) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408241)) (node (node (lf 1946378259) (lf 8855211861385427648542) (lf 1946378259) (lf 1946378259)) (node (lf 100344827939107644646129676) (lf 6493992579054663139336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 68727329415253) (lf 131952334995484)) (node (node (lf 10994736873683535806474) (lf 1135009369000722472) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 679959) (lf 1044938477039058956) (lf 679959) (lf 679959)) (lf 140754603163886) (lf 138551552344128))) (node (node (node (lf 2751602697) (lf 1080943082922835984) (lf 2751602697) (lf 2751602697)) (node (lf 1089973376418857106) (lf 1144030862041055284) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15369543845) (lf 140749300826160) (lf 15369543845) (lf 15369543845)) (lf 3522881)) (node (node (lf 88520417992841) (lf 927843783054671900) (lf 88520417992841) (lf 88520417992841)) (node (lf 55530505183301) (lf 116011094343692) (lf 55530505183301) (lf 55530505183301)) (node (lf 8855504637150434525356) (lf 1044938479454978096) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3506557)) (node (node (lf 10551960965571011592206) (lf 8855274911780210950174) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12322920488879339945998) (lf 8781442887394336833544) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8523800679) (lf 954852741804097566)) (node (node (lf 59926672416805) (lf 1080980466318344232) (lf 59926672416805) (lf 59926672416805)) (node (lf 2056413) (lf 1153011674090078222) (lf 2056413) (lf 2056413)) (lf 3252619) (lf 1144030866671910996)))) (node (node (node (node (lf 1335431) (lf 711647909451644944) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 1080958476085624876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16980353237) (lf 8560036929110215540756) (lf 16980353237) (lf 16980353237)) (lf 3473689)) (node (node (lf 13624500363) (lf 774706000279355420) (lf 13624500363) (lf 13624500363)) (node (lf 103916399648939) (lf 9372080998813587701818) (lf 103916399648939) (lf 103916399648939)) (node (lf 13282160193960214593576) (lf 6494001601647080685604) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408207)) (node (node (lf 1220629) (lf 1080976068271767580) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 846753704886501384) (lf 1646665) (lf 1646665)) (node (lf 17114718415) (lf 140753327587436) (lf 17114718415) (lf 17114718415)) (lf 954870333050617872)) (node (node (lf 1351717) (lf 8855392005370522796062) (lf 1351717) (lf 1351717)) (node (lf 16174915729) (lf 720657313635139596) (lf 16174915729) (lf 16174915729)) (lf 2072701) (lf 113262784528436))) (node (node (node (lf 2483200005) (lf 774698305040252944) (lf 2483200005) (lf 2483200005)) (node (lf 12819161231) (lf 9298239971626505338924) (lf 12819161231) (lf 12819161231)) (node (lf 1876163) (lf 1153052356423565332) (lf 1876163) (lf 1876163)) (lf 3195173)) (node (node (lf 112711552835717) (lf 112155286634524) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564735) (lf 1080980466318344256) (lf 1564735) (lf 1564735)) (node (lf 16846282987) (lf 8781532974780047196196) (lf 16846282987) (lf 16846282987)) (lf 3162467)) (node (node (lf 10671546515) (lf 918821190502776862) (lf 10671546515) (lf 10671546515)) (node (lf 5302231115) (lf 8707529810309797806088) (lf 5302231115) (lf 5302231115)) (lf 141303419347121) (lf 4496818204)) (node (node (lf 26940786663461) (lf 102258474123304) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762089264516544363790356) (lf 7231862344203410636812) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445872513900345000124) (lf 1080971125435793466))) (node (node (node (lf 2617368583) (lf 837748699823554576) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446929) (lf 918844280247222324) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852564549) (lf 801734202898137130) (lf 7852564549) (lf 7852564549)) (lf 3277107)) (node (node (lf 7600770206283894702214) (lf 102258474123292) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 175926223028272) (lf 9372026965513663807564) (lf 175926223028272) (lf 175926223028272)) (node (lf 139104127639725) (lf 846773498377797674) (lf 139104127639725) (lf 139104127639725)) (lf 3506545)) (node (node (lf 2080595979) (lf 86865713987614) (lf 2080595979) (lf 2080595979)) (node (lf 112713566560397) (lf 8781388844198808289288) (lf 112713566560397) (lf 112713566560397)) (lf 68727329300533) (lf 138546787147804)) (node (node (lf 15772000427) (lf 116553870213160) (lf 15772000427) (lf 15772000427)) (node (lf 1728711) (lf 140750105968652) (lf 1728711) (lf 1728711)) (lf 17249067261) (lf 1080973874818842696))) (node (node (node (lf 79791760605864921497911300) (lf 7822320286348798918672) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987297813) (lf 900822184887844922) (lf 64324987297813) (lf 64324987297813)) (node (lf 7047274535) (lf 107764757299268) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 11879456911) (lf 1144016568389681180) (lf 11879456911) (lf 11879456911)) (node (lf 117111747322053) (lf 140751649538068) (lf 117111747322053) (lf 117111747322053)) (node (lf 1957999) (lf 140750106263600) (lf 1957999) (lf 1957999)) (lf 3408255)) (node (node (lf 88521357582479) (lf 918821190502973470) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893165199) (lf 855787292420718600) (lf 13893165199) (lf 13893165199)) (lf 2105577) (lf 1080971123556745246)) (node (node (lf 103915728511147) (lf 1144052852273938472) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728667) (lf 882808890587643918) (lf 1728667) (lf 1728667)) (lf 3547567) (lf 1144046255204073539)))) (node (node (node (node (lf 1597579) (lf 9297870661063897497616) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 7600959372857044434988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 778271) (lf 8560081965106489327636) (lf 778271) (lf 778271)) (lf 3391773)) (node (node (lf 15944059559941) (lf 900806791724777500) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816351084699) (lf 1080973869248479296) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241481) (lf 1153012775078117412) (lf 15638241481) (lf 15638241481)) (lf 3539279)) (node (node (lf 5704491029) (lf 1135020364117164060) (lf 5704491029) (lf 5704491029)) (node (lf 12101532535098123534344) (lf 720654014831771656) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129856946225) (lf 1153055660998295662) (lf 62129856946225) (lf 62129856946225)) (lf 1144021517400522768)) (node (node (lf 88255274414894044026257412) (lf 9372026940224896368670) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1974417) (lf 747685508469276684) (lf 1974417) (lf 1974417)) (lf 1711436586065690716) (lf 138546787024931))) (node (node (node (lf 10000343173) (lf 7822194185559232315408) (lf 10000343173) (lf 10000343173)) (node (lf 1071953479747289230) (lf 918836583665713204) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1892547) (lf 103365100175396) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 918828891648401546) (lf 138546786926620) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 69823216705567) (lf 1144046255204073536) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772246187) (lf 1153051257985663012) (lf 15772246187) (lf 15772246187)) (lf 3211625)) (node (node (lf 1237127) (lf 1134993975837786142) (lf 1237127) (lf 1237127)) (node (lf 15772262603) (lf 765699906710355976) (lf 15772262603) (lf 15772262603)) (lf 16175145137) (lf 109964249595932)) (node (node (lf 57727649128487) (lf 116553870114856) (lf 57727649128487) (lf 57727649128487)) (node (lf 990909030104334484) (lf 846767998806310924) (lf 990909030104334484) (lf 990909030104334484)) (lf 2089087) (lf 112155286831139))) (node (node (node (lf 13355786375) (lf 7822257235954015617040) (lf 13355786375) (lf 13355786375)) (node (lf 16174686353) (lf 954875276826345524) (lf 16174686353) (lf 16174686353)) (node (lf 16443580645) (lf 1062942981286101034) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 26939175854089) (lf 113254932578332) (lf 26939175854089) (lf 26939175854089)) (node (lf 21475369008) (lf 9372026966613175435342) (lf 21475369008) (lf 21475369008)) (node (lf 139104396091597) (lf 1062952877561839658) (lf 139104396091597) (lf 139104396091597)) (lf 3449251)) (node (node (lf 12550627475) (lf 954849988058710046) (lf 12550627475) (lf 12550627475)) (node (lf 15906480269) (lf 8560036922513145774088) (lf 15906480269) (lf 15906480269)) (lf 16443662549) (lf 878304192522305566)) (node (node (lf 1417261) (lf 918844280247222312) (lf 1417261) (lf 1417261)) (node (lf 729173) (lf 738678309348737038) (lf 729173) (lf 729173)) (lf 17249050865) (lf 954875284275494988))) (node (node (node (lf 109960357789828) (lf 9298077826646756917264) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564851) (lf 1080966172667019322) (lf 1564851) (lf 1564851)) (node (lf 15638257831) (lf 17181409440) (lf 15638257831) (lf 15638257831)) (lf 3408201)) (node (node (lf 10805715085) (lf 116553870213148) (lf 10805715085) (lf 10805715085)) (node (lf 117111747289221) (lf 116011094540324) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574799) (lf 1098981675117740082) (lf 69826572574799) (lf 69826572574799)) (lf 79167186239504)) (node (node (lf 855771900802154638) (lf 1134993975837982750) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13893214409) (lf 1098981672299167752) (lf 13893214409) (lf 13893214409)) (lf 8389615723) (lf 1135014319085289502)) (node (node (lf 130303739125925) (lf 1135001672419278892) (lf 130303739125925) (lf 130303739125925)) (node (lf 1126020867216195738) (lf 1153029266276384782) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3178765) (lf 79167521783824))))) (node (node (node (node (node (lf 1106053) (lf 900799095143366672) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 7822257251347178405932) (lf 130304007577765) (lf 130304007577765)) (node (lf 8389369933) (lf 103364831641620) (lf 8389369933) (lf 8389369933)) (lf 3408145)) (node (node (lf 2885804043) (lf 8855391997673941401616) (lf 2885804043) (lf 2885804043)) (node (lf 1368215) (lf 7822338323837052616762) (lf 1368215) (lf 1368215)) (node (lf 62129454227529) (lf 140750643003460) (lf 62129454227529) (lf 62129454227529)) (lf 3244363)) (node (node (lf 3422724115) (lf 927851479636181020) (lf 3422724115) (lf 3422724115)) (node (lf 8412670172895966150788) (lf 129756533588076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735783) (lf 1062957276816310340) (lf 140203907735783) (lf 140203907735783)) (lf 107212047712272)) (node (node (lf 319523) (lf 9371846796239801221150) (lf 319523) (lf 319523)) (node (lf 1974479) (lf 1153049057083326472) (lf 1974479) (lf 1974479)) (lf 16980599019) (lf 107213926793256))) (node (node (node (lf 872488965) (lf 918813493921382416) (lf 872488965) (lf 872488965)) (node (lf 16040468647) (lf 7600977387255553949740) (lf 16040468647) (lf 16040468647)) (node (lf 17181671584) (lf 1062952876085444628) (lf 17181671584) (lf 17181671584)) (lf 3359007)) (node (node (lf 80999653353768227677749252) (lf 1134993975837704220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9224227824150619963546) (lf 1080976068271767616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742795) (lf 846774597486788644) (lf 7315742795) (lf 7315742795)) (lf 3490133)) (node (node (lf 14228299922) (lf 1144046255204073500) (lf 14228299922) (lf 14228299922)) (node (lf 13490512009) (lf 6051198663690790535176) (lf 13490512009) (lf 13490512009)) (lf 1657386792662138928) (lf 107213926793244)) (node (node (lf 1026915284114751620) (lf 900814488306286632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1745107) (lf 1044923083876270092) (lf 1745107) (lf 1745107)) (lf 141304224719037) (lf 139646432993332))) (node (node (node (lf 13221601413) (lf 79169132593168) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672361) (lf 109955995140148) (lf 62125695672361) (lf 62125695672361)) (node (lf 1876069) (lf 1098968479770247204) (lf 1876069) (lf 1876069)) (lf 3162411)) (node (node (lf 43432789794823) (lf 900814488306286620) (lf 43432789794823) (lf 43432789794823)) (node (lf 17114325179) (lf 9371900862525073948744) (lf 17114325179) (lf 17114325179)) (node (lf 62129722466349) (lf 882808892198256678) (lf 62129722466349) (lf 62129722466349)) (lf 3285391)) (node (node (lf 153937533632520) (lf 7527046288075924013086) (lf 153937533632520) (lf 153937533632520)) (node (lf 12249124504285601153092) (lf 1062937482117349384) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16846315699) (lf 116559171977244)) (node (node (lf 57727649128457) (lf 918836583665713192) (lf 57727649128457) (lf 57727649128457)) (node (lf 974937) (lf 8707655913298387664908) (lf 974937) (lf 974937)) (lf 115457101795695841518534718) (lf 131952334995520))) (node (node (node (lf 1140924423) (lf 918813493921579024) (lf 1140924423) (lf 1140924423)) (node (lf 92487031319405306755432466) (lf 1144027563506122804) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15906676901) (lf 1044931881311469616) (lf 15906676901) (lf 15906676901)) (lf 3408193)) (node (node (lf 1225005488064790536) (lf 102258876825628) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1663171) (lf 103363220496392) (lf 1663171) (lf 1663171)) (node (lf 139104127393965) (lf 1153055656434892842) (lf 139104127393965) (lf 139104127393965)) (lf 3416479)) (node (node (lf 1279072873654468620) (lf 7379535385880762466334) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1695823) (lf 1153014972222357512) (lf 1695823) (lf 1695823)) (lf 139104664461525) (lf 918841536971112478)) (node (node (lf 59926403964965) (lf 1135019264605519912) (lf 59926403964965) (lf 59926403964965)) (node (lf 614427) (lf 846766899428884494) (lf 614427) (lf 614427)) (lf 3187075) (lf 1135020368882270286)))) (node (node (node (node (lf 1597573) (lf 1080943082922541072) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 918828887084367916) (lf 103915460010125) (lf 103915460010125)) (node (lf 1810637) (lf 140748226986004) (lf 1810637) (lf 1810637)) (lf 3375385)) (node (node (lf 13624254603) (lf 9372026932528314974224) (lf 13624254603) (lf 13624254603)) (node (lf 11585104751532957909018) (lf 9371900854828492554298) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108807456308923179341512744) (lf 1099008062188847212) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457357)) (node (node (lf 12013707411) (lf 1144024264971190300) (lf 12013707411) (lf 12013707411)) (node (lf 15503794375) (lf 720652915320127496) (lf 15503794375) (lf 15503794375)) (node (lf 17114718443) (lf 1099005865044639848) (lf 17114718443) (lf 17114718443)) (lf 89619861864464)) (node (node (lf 1368227) (lf 9371864810638310735902) (lf 1368227) (lf 1368227)) (node (lf 13758963857) (lf 6051171644292049518604) (lf 13758963857) (lf 13758963857)) (lf 17114816699) (lf 107213926957100))) (node (node (node (lf 1409392645) (lf 1143993478645350416) (lf 1409392645) (lf 1409392645)) (node (lf 11476983951) (lf 7822347323339725979692) (lf 11476983951) (lf 11476983951)) (node (lf 1892581) (lf 1153029266679037972) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 112711552835723) (lf 102258474024988) (lf 112711552835723) (lf 112711552835723)) (node (lf 16912982202) (lf 1080977167783411776) (lf 16912982202) (lf 16912982202)) (node (lf 16846266603) (lf 1071960076413943844) (lf 16846266603) (lf 16846266603)) (lf 3490139)) (node (node (lf 188435) (lf 837756396002148382) (lf 188435) (lf 188435)) (node (lf 15638012041) (lf 7010429355525432049672) (lf 15638012041) (lf 15638012041)) (lf 16175177961) (lf 107214866432028)) (node (node (lf 1324114368157466630) (lf 1080958476085461032) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1744981) (lf 140748226920460) (lf 1744981) (lf 1744981)) (lf 139104664527037) (lf 918841538850160698))) (node (node (node (lf 7231862348606289805445) (lf 1080943082922737680) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35737416572945) (lf 131948912050228) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852630117) (lf 1044926383753330726) (lf 7852630117) (lf 7852630117)) (lf 3391789)) (node (node (lf 10671480971) (lf 1080958476085461020) (lf 10671480971) (lf 10671480971)) (node (lf 17114325151) (lf 8855392030659290234956) (lf 17114325151) (lf 17114325151)) (node (lf 110016824868412175078228012) (lf 140750106181670) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3441009)) (node (node (lf 1946378251) (lf 9297933719155262193694) (lf 1946378251) (lf 1946378251)) (node (lf 15906480331) (lf 846766899026231304) (lf 15906480331) (lf 15906480331)) (lf 68727329415221) (lf 131948912074780)) (node (node (lf 90068884532266470469812234) (lf 1144016568389681192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 974919) (lf 1062952875548573708) (lf 974919) (lf 974919)) (lf 140754603163838) (lf 139648916504640))) (node (node (node (lf 4899086345) (lf 1134986279256588304) (lf 4899086345) (lf 4899086345)) (node (lf 29140480991253) (lf 1135039055815114804) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003074085041038983332) (lf 103366039699506) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3547567)) (node (node (lf 97316511015049) (lf 954865381221548060) (lf 97316511015049) (lf 97316511015049)) (node (lf 97926681079912863791333380) (lf 140751649472524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9298240007368015970476) (lf 1062952877964492848) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539325)) (node (node (lf 10551960982613777399830) (lf 9297996769550045495326) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12322920488879339913230) (lf 1153018270757289992) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 17248985321) (lf 954849988058832926)) (node (node (lf 59926672416781) (lf 1144030862041055272) (lf 59926672416781) (lf 59926672416781)) (node (lf 1810587) (lf 846767998940528654) (lf 1810587) (lf 1810587)) (lf 3285391) (lf 1135039060579942512)))) (node (node (node (node (lf 1597575) (lf 6862900443329807499280) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 1135001672419377196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16980353229) (lf 846770198366470164) (lf 16980353229) (lf 16980353229)) (lf 3490073)) (node (node (lf 1155085) (lf 86864908501020) (lf 1155085) (lf 1155085)) (node (lf 103916399648923) (lf 918844280247222336) (lf 103916399648923) (lf 103916399648923)) (node (lf 16175145191) (lf 846768000416923684) (lf 16175145191) (lf 16175145191)) (lf 3440975)) (node (node (lf 1946329107) (lf 1135019264605519900) (lf 1946329107) (lf 1946329107)) (node (lf 57729259970569) (lf 7010393326728413020168) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372026984762366017742) (lf 140753461805166) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1080971122617221136)) (node (node (lf 29140078370853) (lf 9298113863140357341214) (lf 29140078370853) (lf 29140078370853)) (node (lf 1974473) (lf 846758103201513484) (lf 1974473) (lf 1974473)) (lf 14020088513050675347548) (lf 116553870114851))) (node (node (node (lf 4630683653) (lf 7379472327789397770256) (lf 4630683653) (lf 4630683653)) (node (lf 16040386703) (lf 9372026947921477763116) (lf 16040386703) (lf 16040386703)) (node (lf 1876131) (lf 747687708834709540) (lf 1876131) (lf 1876131)) (lf 3227941)) (node (node (lf 774698310208405636) (lf 113254932480028) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35738356244511) (lf 1135023662652096576) (lf 35738356244511) (lf 35738356244511)) (node (lf 16040943819) (lf 1153029267752779812) (lf 16040943819) (lf 16040943819)) (lf 3228003)) (node (node (lf 1237139) (lf 927828389891735582) (lf 1237139) (lf 1237139)) (node (lf 5302214667) (lf 8781316786604770230280) (lf 5302214667) (lf 5302214667)) (lf 16175177905) (lf 13086752796)) (node (node (lf 22542605918217) (lf 4295393320) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726248130400632852) (lf 8560027917512914272268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445872513899808129212) (lf 1144021520219095098))) (node (node (node (lf 9597689991) (lf 7379535378184181071888) (lf 9597689991) (lf 9597689991)) (node (lf 11216124826914660876304) (lf 954873077803057204) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 7852564517) (lf 103365502828586) (lf 7852564517) (lf 7852564517)) (lf 3424565)) (node (node (lf 1187857) (lf 4295393308) (lf 1187857) (lf 1187857)) (node (lf 21475369022) (lf 9372081008709192351820) (lf 21475369022) (lf 21475369022)) (node (lf 130307900154029) (lf 1153018273038991402) (lf 130307900154029) (lf 130307900154029)) (lf 3539313)) (node (node (lf 3959676955) (lf 900806791724957726) (lf 3959676955) (lf 3959676955)) (node (lf 130305886871693) (lf 1153011673687425032) (lf 130305886871693) (lf 130305886871693)) (lf 68727329169461) (lf 139648916504604)) (node (node (lf 129205167038635) (lf 131948912050216) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630359) (lf 1153029266142167052) (lf 1630359) (lf 1630359)) (lf 17249067249) (lf 1135017070347386952))) (node (node (node (lf 79174032212100) (lf 9298059812248247402512) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387137825643986964) (lf 918836583665762362) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7449927719) (lf 127555966599272) (lf 7449927719) (lf 7449927719)) (lf 3260741)) (node (node (lf 97316510998665) (lf 109955995140124) (lf 97316510998665) (lf 97316510998665)) (node (lf 125908377215173) (lf 116009886548010) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826572574827) (lf 1153025970023153712) (lf 69826572574827) (lf 69826572574827)) (lf 3473791)) (node (node (lf 105014031999119) (lf 927828389891932190) (lf 105014031999119) (lf 105014031999119)) (node (lf 16040714383) (lf 1044938476770623496) (lf 16040714383) (lf 16040714383)) (lf 17181868264) (lf 1134993975837745182)) (node (node (lf 97318390292621) (lf 94562295382060) (lf 97318390292621) (lf 97318390292621)) (node (lf 2056395) (lf 1044938477173276686) (lf 2056395) (lf 2056395)) (lf 3178761) (lf 1144046259834699888)))) (node (node (node (node (lf 1335443) (lf 774698303698042896) (lf 1335443) (lf 1335443)) (node (lf 11879669927) (lf 7822320301741961707564) (lf 11879669927) (lf 11879669927)) (node (lf 2105565) (lf 1153018271562596372) (lf 2105565) (lf 2105565)) (lf 3440925)) (node (node (lf 24740957921293) (lf 918821190502694940) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001260109995) (lf 1135017065582231616) (lf 138001260109995) (lf 138001260109995)) (node (lf 16175145161) (lf 846770199440212004) (lf 16175145161) (lf 16175145161)) (lf 3375445)) (node (node (lf 5704687637) (lf 1144027563506122780) (lf 5704687637) (lf 5704687637)) (node (lf 12101532535098123517960) (lf 6051171642093026263048) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 62129856913457) (lf 107212987154460)) (node (node (lf 94569074278532) (lf 9372080983420424912926) (lf 94569074278532) (lf 94569074278532)) (node (lf 1080977173958426768) (lf 765699906978791436) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 14020088513050675347548) (lf 138549404860468))) (node (node (node (lf 11074084997) (lf 8855211853688846254096) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176731369614) (lf 954865381221548084) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1990891) (lf 882795697656070180) (lf 1990891) (lf 1990891)) (lf 3211559)) (node (node (lf 918828891447050372) (lf 139646432772124) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564859) (lf 1144052852273938496) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 846770199574429734) (lf 1941613) (lf 1941613)) (lf 3309929)) (node (node (lf 153933104447496) (lf 1144001175226744862) (lf 153933104447496) (lf 153933104447496)) (node (lf 8634004080183119200394) (lf 792721504474628104) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17248952497) (lf 112155286593564)) (node (node (lf 57727112241161) (lf 131948911951912) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098999269653364884) (lf 846770197829599244) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14093884496544902529118) (lf 112155286855744))) (node (node (node (lf 10134610055) (lf 8855274904083629555728) (lf 10134610055) (lf 10134610055)) (node (lf 131953275011216) (lf 1135019264605519924) (lf 131953275011216) (lf 131953275011216)) (node (lf 15638241477) (lf 1098971778305130538) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 26939175837705) (lf 116553870114844) (lf 26939175837705) (lf 26939175837705)) (node (lf 565315) (lf 9298239993616737894484) (lf 565315) (lf 565315)) (node (lf 139104396091565) (lf 1071960076816597034) (lf 139104396091565) (lf 139104396091565)) (lf 3187075)) (node (node (lf 837756402512576650) (lf 1080950779504132126) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 130306960629957) (lf 8707610875103090622472) (lf 130306960629957) (lf 130306960629957)) (lf 139104664576213) (lf 107212987432990)) (node (node (lf 26941055131685) (lf 954873077803057192) (lf 26941055131685) (lf 26941055131685)) (node (lf 729161) (lf 103364831592462) (lf 729161) (lf 729161)) (lf 2105597) (lf 1080976073842098252))) (node (node (node (lf 109960827576454) (lf 9371864802941729341456) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466535) (lf 1135009369000771642) (lf 1466535) (lf 1466535)) (node (lf 16040911047) (lf 1062953976402378814) (lf 16040911047) (lf 16040911047)) (lf 3424585)) (node (node (lf 11879456909) (lf 131948912050204) (lf 11879456909) (lf 11879456909)) (node (lf 8412670172896167502018) (lf 140751649718314) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438324303) (lf 140750106279986) (lf 69826438324303) (lf 69826438324303)) (lf 89619861569552)) (node (node (lf 855771350710796430) (lf 1144001175226941470) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1695949) (lf 140750105935880) (lf 1695949) (lf 1695949)) (lf 8389615675) (lf 1144001175226703902)) (node (node (lf 103915460059277) (lf 1144008871808237612) (lf 103915460059277) (lf 103915460059277)) (node (lf 1810525) (lf 1153051256509267982) (lf 1810525) (lf 1810525)) (lf 3195149) (lf 774698303697944592))))))
set_option maxRecDepth 524288 in
private def p23259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb042e1859d0562146c63b4dcf9b4a35b41588c7c9b7f16342c58444935b010c0918019017d1a8e2ec86a287830e9c1e04787874e0efa17ac2f507751e161d383ba8d471e1c3c282c70aee22ac351892b1b9a26b41668dbe9b9b0474202814b02ca1874373861102620f740a146a391561a8c4d687870f0a0b1c2bb82d11b7f0e9c2e785d107da16342c584790776117c22246a387420f74202811d1b7e187c36e86a3076e0b3c2e789a10b06155c4d84dbf880a36fa6e5c15102c937260a18dc782ca37166b786109ac7052c0988d6302dd370e69281429b8304c46cb4dbf823a05940a581511256268c164c58f0592173a6dec2d11b77142c2e84081903e269c0378b6f00ff01fc00380809b6f0b442e74dab882216d2313c6270de6366e33282d89af70b3468149a98aba1594287c50f0a261112163c9a9136617641638507859a173a163cd7b135226cc2ec8507058e26b42b287870f0a15742068dab135e15cc6888db707f6366a6dbc5cd1a2e163428d84eb1a2936ae2ec85031b470b342e849ab80de0c6a163c3dd0a0e26c420183a10a960b1c6d183b6858f141c4d886a70d661bb41634507935226cc2ec8d7b0a961e143c385630ac2160c2088507135a26842db85cf0b9a12b427682b506fe26ac20c8dab059e24aa163c54b135226cc6db8db313460b1c2b885ce9b73142c2e64db78af2166a283c5d70ab615842c185069b6b04746bbc3a11aed36ce2bf859a8a0f1734281c5030a0e11126bec41b1af936c609d81789afb189c3788d7c935322ac6d889a9134936c6202840b135a158c4d849a9915626a44d181510a9636c44d88563135a26841d0812107ba35da6d8c9a913460ae42a58d650dca1b9c6d7c66705ad35fe2058d7e9b5b1acc31181649b4704744554d8587ba0e846c24d819b060eda4d4c9a9125626946d189ad1b0222aa6d5c3a107ba04c408f81430c1e184437986e70c4e1a840b783e3076d36a637986f09b4f03640b149a99b4a368c4d6854b135222aa6d2c2c11b49368e2b189b10a96368c0a4815b125622ac2058d7f134907660ec84449b47158c4d889a10aca35ec2a588ab1b4626926d2c13b1a45368e2058d650dd21b7432b86ed0d66188c37286e70cce368a6bfc2bb1afd368e3c287870236059413c82d70296098415a892b054a04ec25b8da183660a226bdcd7b135a158c1594d9f8b82367637886f30cca0b5a6cdc5130929366637386e49b2f107415b815702dd36563748d89076d364e35386b30dda166a6c8c0a100de2c3a6c7c0a109862ea26c6c6a11b171b9c33e4d898dba1a8a6bdc8ab1af626cc4d28d8112560ab4160813b1a4622ac6bd89b31b0224ac2a589a9935226826c0c2bb1b0126a609084050742060440f83dd076e1a8435186e70dba184430f814702d201bc05089a7071626a26c3c41b0af635942e086e50dce1bd26c2c3b70286360e35086e70c21360620d84050742152c0a589a10242059430e861f0dce1b7431486a302de0f241db4d7f883615ec6b286e50dce18a437a8d7d82de0f4c2e04d7b855a35e62c785d90586173a6bbc3b71aeb1a8c36e861f02c912561d38565092a11126b9c54b0b3535c62ad8561088935be373861c9adb10442ef84269ad70b5c6b4c6271acf1bcc3324d658af6166a6b1c1650c4e0666379861a807300e40cc4d6188260bd41de463d80ea18f436f85f6890312041ec4d5f8b1e173a30bc6b30c2d35760e982b29ab7116c27640c18966023410081da8127024c1fe40bd817a00240604d59832635626abc4ab1aad356608785449aaf021c0e64d55881a0efa1aac3fd1a420d5405f46798c8e18ca1b1c6b10cf10d5e1ab836307f9354e02181229aa30d541fe44cf8952133a6a7c2df07620bc26a6c08301b6029a362c51909d117fe37085fe8a23144422245e58bca00122f4c5e90009194e239851f09190d7e36d86c4860f0b8c1b08306834f063402481a686a70d7c1a983fc8c331b7c32945f5828a16ee2fa86188b6716cc1f685ba9a97018c1ec46d985c60c1a363c4790941083e36386d8833f0634022820f033d13ce36f863c839f02141a284f3039d19060c6804d08da0692266c6c30999179e31e85e70d7612322f6c5ed0c810de6172806306f211fc1894d4989d2195625784b107f9194631e86df0ca117be2f786548bfb191c2fe4d4785c6013423683029a8b0b8c026846d060906ae0c381aa8c8f1b7c3234d43896613b26a0c6010db619d22a2c54504d906be0c381ae9a7f06340cf4d3d831a013423681a28c6f1b6c31b4d3b88a600d40ce4d39897a02540ed46b78bda1adc21644f3899a191c36f86c289df13bc21884f29a6f1bcc3134d3588ca16c2699ccab04ea309225ac053096934c636986809a5f0e9c1ec4b53837a06d45a94d2d8bc6109a0fbc08d03ee02da695c4950a2d12de2c98591088912d623a81ac892b12dc25a83fc89271b9c3504429892a10a4249469b8d461b7430f4349866a0d222f9c5f30d3534a62c481d305560a9a693c58f0ba608cc15345478b1e151c1364d258c4e1bcc30746f98b8218be31786b30df10a3e0a8828e854712f41fe42a185460fec15044e3826a05640bf44d389a6138c22244e589aa13942224d2382b605e2690c08b011e0ff25dac18503312c665da803100562c625dacbb5004e2d4268fc0430171) (ReplayFast.packedGroup 6 0x97c1298a2e9467130c68a4a2f906a285450b8a0f09de02f426180a1178d287e1f5867b0de61aaa50cc45f05fd281e2058d7693ff371c09f461d8dce18740b446e58dce1b942cd49518726060a418c41d026205ba40fc405023a372a378c18d103d184e1288cf4828f378c1b88081028e20c450386f1146e09446b6861305a60adc4a881810276097c42182ad00da2c045b483d9134f0c9c03f461393fe19a436e86130cce1b9c30e811b1ba604fc204806d145a0e4c42146f18836160415c8a1904a20b4c6cf86650cd20f4c1e386f30dba1bc430985c309fa269c0a2814300e604541df8a1f070628ba50ccd6d143237d441f82d300da19a46c086dd1466184c1df8e21822a04fa50cc1810732253450c8a2094131a040a24a079412094416e86690dba184c503813f00da01cc41983991405387e08a87869b73161c2c284449ae30fbc1fd85b893ef1b7433f4949874204746e5869b076920c62ee8db9072e20c226ccd710aed134626c84d09063051c04089f710622894039839d072201fc05e8949055a2c52418c3710bba0ae4500837102a202040a3839d072201fc1568e1f106201b41658b749c3f093c41b82cb00e62dd24fbc5dd0102051c5018073073a27da503c115023a0efc5034df7878e367a312c66f0c49365e0398d81880a0474692c13f1b8a372a5b6c2ad0b6928661ef8073026205146928d969403104470b49f7872201fc41980bd1c3e2812268c4d108891b1e20885e1084d0eee379841b0de217021b8c0810bbe388450a83bb07160e6450780bd106a097c1b843bb9c42177c2088081141a01cc1dd85830b9a36042d8857708b61b1a1ddc0811c422854506848900e6177c2088147140228644fb84050812284c50783a70ac60e4c1bf83bb106a097c03f8a1106b2094c27e85b116da161c6fb8b6a93ef01cc4fb8dd30236187c340813e9c43177c0408397073a0e44506883500fe283c05e80731c3f028458d4de38b060b346f24db98b0636e237cc3c70df1141e2c1850699ef0b440bc49fb9bf219ea161c3a10769051e0408589028e05ac0a584111bc6177c6b681831c2e0e641c9810313f60b0c0988cf7056a37944ff8a2d144a046c2048dc987be372267bc131029635f2161c58904a20b0c51b49fb81020aec4fd8251057e33da4fdc41d145227ec204811b1ac538761dd82f505ee13b270dc11b1c3337c416e4e17884e38561ce818288f70f6423d84a0906320c441c8e17081238541694e17822a04841df883c9afb10746be4e1582ca384e6b786669c2319fc36e86089bc710440a3816b010204c42ef8d6d03060e641ce8a0d142a0f7c2448e111bfe378a708c42703060e641c48a0d142201cc707c30b0639383641a8081072e0e2c50a825f141e02f41b8c25306e1058e20481628d9f1b743674e0b84a20b6a704c47b07b1381e09081649aef04846bb45f1800a1ac42f84e058262050a701c2bb05ad252642180a11459051e04081471ada25044a481829c0335bc3034949873a0e241cc894d1292251408d830b00e60f7c244813f063a37fe69886149bdb10246f646a78d661a9a1b8c0a11791051e2ef8d6d0302051c0ad85890582375c09d8d5f06e137f6040807f00da2dba6fdc13f0d0218221b8c0810822177c1b8824f01862d8603680e51077182c369866b05b91a4e5c28b5503722d821b8c0c30102210c418841b023637ec12f883f04a22c0c16e83fd07b21994199837106121bcc41d869306d537ee1cb8387072220dc41d883900e60c2c19a813f06d6183c6fcc6f30d2537de23c85169beb0944127883e828f35b40408181106a01b42ef84110b1236042d889f7023615dc2978a1504a604fc1608dd70c26030c36e860901c904fe0a383c9027d36062a5856313ee284c08d83a1080a0f746c081469be70fa41f081649be3050c6f7c6810cd10efe1d383be85eb0e9c17a4d61874e3582368c6d30da137b605081689bd7125c2bb4de987b215dc24f83129bcf105c2d842c3858637962ea85ce9bc7050c08d89f69bc305240b243bf8ac60efa6efc3dd134d377608e8164936310744d84d69856e04c416b8d691b2d376e6cc86669bb3102c08d89a11b8a050a37cc41b0df1367e20d8d9e9baf04ec6eac15b02fd374e0a889a082c702840b1433b86760ff26e8c6230d661bb237cc6f902dd373e1f683ef054936c61618d5e9afb189c0b74d679ace0b626b5c3ef1b61197e373865e87670e8417583b28cdb19bc3364d558dee1a6636986989a470f9c0b349b380de05124d7c25505b9269e08e8142934b02f40508bae934712dc15f82a5054e09ac0ec48ab893622ac22249a182360592495c06f028122ae26885870b61207e23081a08333052c2bd82bd02ca06646be43bf882a0efa351c3a71aa918c633786308d031b743094081934a1a8c4d9841b1156020449582bb1a4502064d181810276109404042c78dce1b942ce40819156268408d881f058e15dc2428081093e269c03f83df00de2bac0a383d90c2a0c2436986810639020640f89a5135e097c12a808116060c9619283d89347269435189b3134624ac15d841b1156348e0a58131136335ac0b749a38d4626cc6b68dcf0bc626bc2ba89a5136204ec69182b313460ae46394d679ace1bc24d8c9b1134a22ac205857b08360ad416b86650cce1bcc37386f10dca)) (q (ReplayFast.packedGroup 6 0xedc354865b04f13aa603689fe9d4f01bc59c4ea59b3218a2751c26b0ad1369e0048078942304c40a583dd023a101450883b70d3e1aa469b86251b4e05b2750c6630c353a7e1ed86a49d3b011405b43398d6e0ce274dc64d03993a662bd86ce978f016c5e342e785ce0ff274bc07101c911e623c8dbe9d2b36fc2e64e93808a068a735c0c51cd60db2748c0c502d9398e0ab8e629d1f130c4644e8d89fa2832745c46506053a2609083189d0f37e41b54e858d061bb2741c4fd0af636a473485c301860ad40be4e8186260f6273fc0c51c5539f62ab8121185139ee23482fe9cf3022405b4e0d9ade36647064e7787ca0d2a180c047060139d60238469060939ce1858a0c9ce305fc266c0cf01a2008a216c42d0999129e25386629bc3034c6f0817e8a9309ac2a44e6f81a605fa736c46d0db139ae1f3816c9cd336a46fc857b09fa16fc1e7836e9ccf12b42764e65881a34b2731c2bd1061398602383029cbf36342cb4e5d86d235542df4e5b826203140a086c98d021b2272cc5bb0ddd395e04480ba82f304ec0bc4a1194220eda0bcc2cb02f13956201811f0aae0eda729c5630f09394617481150779393e1e881449c9b159417b87849c970b3c2e94e4980ae01e2723c0791c8b004c0914e438d3218b2720c57b0b7d38fe02180b69c7b0f942df4e3b87d2170200cc01902451b2631586970d9138e61df8563022a1e140a082e907a20c6a71bc03b0176004403c4e1f8a96387a716cdeb1b7216d2715c30b06d538a60208300867b0cf41fe46df827a1b7a710c131029605b2352c2eb05860d1c34686a4863310041758319058517ce1b485230be61b5209ac135004538762bd85c09c1b37cc2cd4dfd898614926fac2d11bc936d6374859a9b071aac2464d6388d20c0a69dc30b06dd349e1f3836a96a711345da4b3f881204746ef82eb0c391a262f88688946f117c1814a178a360da250ac40b1b6528466c18140941f023405f4a0d866a0da24d0cd6f0d6523161a383e50b3920d60258302800b001405546758196375a30ecd83058515be1b483e702c90ed627e8368800b0014300437186e202042b7883500da23141da839700fe0e4450780bd01422c3a1dac371010215bc41a806d118a285412f8253167e28dc03f4371918a0ed42b7840d010220d40368371142e102c2128e0d141a0f7c33a8391070e283c50880a11b160ba44d0861d077919d6462856f1c1a37f433a456f873a2314693837101020ed450b840b0732283403983df142a12245a982e9072613bc50784c319122d1c1d38c910de615bc03e803d0781187630881150c39349e1ce8101073228340408073118a0dc450b8a15084a0e4c7164b53863e19f43438393071238a24d0ce21077922ae01e804107791bce09e805d07b11b9e17d87848dc3118c2bb46df826e008a36ec4c30db70d1c1b48df90d151b4e24b88aa892b157424a46c9883238aa360c3a71c39073e22881ce8333102c0cc46b9883a358a35ac4051b691ace20589a08d630afc69346af848637d201cc45900711a3e0dd8b52896b06fc25a466f830a34ea0b8c41d02e109960c5826484cf062c13342638316098a0e6c1890399072e0c481ca83a306240e842ef85be0bba178c2df05e10bce16f82f2833b06140ce436b88320daa1dbc3a1076d170620d85c082db10740b64173883a05ca2e1c41b0b8516fe20d85be8b8f106c2e3436f88320dba1b4c41906d10db620c836c833706140cd465b8cde196a1f5c6b307d5188e35986228d071acc34140058db600122f4c6e10bd119ce37086728c6b1b8431a468d8da61a3a305c6d30c15191636e86448caf1b7432b460d8dce1832084c6e702111a1e373868c8c9f1b9c32746638de61a1a32ec6f30cb917ae33185ea8d5b198c36446ab8cc61b022fdc6b10bf510b636f842c8bcb1b7c2f2442d8d6a10b2344c6b908590fae35783ea8d0f1aac1f5460d8d5a0faa19cc687067117ae34483388213183408440058bd6001271ac475035b061c0d6416f883a05ba17ac41305e9171620d85c49aaf06246ab4545832615122a3c1930a8d06960c681a485ff0b8c17f430585c60c122a4c3ab0a9106860c681a0834706340d143c3874e0f0a1dec3a707790cfe173833e86030b8c1804d1f8116347a181c2e306050c4e172831283b706440ed426d832609b26ebc2c11bad37962c18de4818306440604d39832234e2719c04100ed38c609d82cb02fd38be18783d89c5b283c27784c3171138ae0b683e706d538a65078a1109860cd41a34e278bba389624f8576978f00ec03b4a2f820201fa509c30d07b11b3e2ab8bc68ceb28540a38a2f01010ed61da8397146d0d7e1af86748d43102c6e543b5942628341ed83a1028e285c2058081023a01cc7128a1509121b3c71386e70d420ed41758a0f084a37f650a8081072620d412f82531bf9389e33e861102821e3e1e8831c8d9f02045068a15091201cc5098a170f1e1b3c5078393106a097c03f8253167d38961c88e2505d6283a712c07307b60e841da8e238d421b9c50cc611027d281e2ab8a068d9f0d0426182eb09de322450c8c848cff149c367867e9b2b1bb4348c6b30d212f1e1d0840b178d363635386ec9b170c2c1a4831b1b161a326bbc57b0816166a5e3c59b0242365218ccd8d063128de50a814701020e641c58a2f906a) (q (ReplayFast.packedGroup 6 0x3e2a462c40711893e960e982169f47189434e4fa184a20b727cfc33506d5390e06283351c853e760fd80ba8c03101c76445ed8bda18027cdc24b1e69390e7218172897b12f419f43cd818a0cd4203841d02ae0adc2bf8171079618a41e6860c9f331b34294434d9b2a0d327cbcf85069939fe19a8e7e85030a041ec4f958986131c4204d858bc236127c9c60501c93e4676f8f6e9d8b1bcc7624f8f8bfe17e27c6cf4f13e13e2e16685d29b77176c6dd4f478146131c1a543cb883a0cd40628f4702da0f2c30686289f1301bc7c3cb1b084a2c3a7c2c2e90a962d7264cc11f19313e0e0ef8cb29f030cd4260463d830e014c31e4f7f85ae26c47bec66707d20b1a7bdc0451ead3d9e2178f669cdb01347364f7980e62e1a7bbcb5905fd3dd602481a4852706240c582929ee701247814f71821e09b221bc437088613b27b7c6a31ac61662767c4331d9d330e25981da8b27330c37544b1896211941fe859309d128de1948a369edb06c414444b188ca12c42744f6b88ce06927b4c4b309d13d9e21c84e89ecb01cc5bf4f63818a0daa02bc05700ed3a4e10884ee840b11ac1028e929ec30d0c3314f5f8afe15ec5494f5d841a13ba7adc433087e13a205dc08d01753d6632b827a9eaf11ac0d24f5583a608fa7a9c30d1a5d3d460e9823a9d7b119475e42a1854209fc11d4f4f84a209544164f4d9bb60b627a5c42518e53d26357824901013d1e19a80c502da390e721836a9e8b094412580809e87092416e4f41857626c41f48d9e9cef39dc2ce4f399e7231e273bc3e11ced3cfe26185049e7b318c79dc42519e93ce62128d149e6f1a4436a42e585ca0ea41ec4f35898e1492779cef31d753cce77681a108d616c23a4cceb19e60ec460d44c18742100430640238e8e1d2401142ed89820bb41a347798ef21df40114f0b858a05ea77cc13b059605f275bc4011d6d095e0de825690673be44194a178aae285a768c4071da10c661ed83189cbf12cc72f4ec5807a01da1d2c1df1d8904261d281088bd70b842f54d7f829635fa774c08d1e15395601f8d3e99ef04ec67b418587ba395201cc1850071364e27e8ee90b853346313817099871b4429446db866a1b6a36ec335080e1b72367ca0707d21b3a65cc15b0b12105c1fe4c9b866a38aa64cc5571b252d7620687848d272d7434981bf038a326a5c2c40f084d2dae1fd85b696bb2e1466881b719711a3e5a68b6b0d1e32640e08b5c99470af42e0816f87a605ba5b5cb4d16d6328c0db8cc29e6305442844f2f823e046c3a44e5f83f213b235ac7c105d61f12257cf1109d212bc2e646a5861610241ef82eb023a0b0c18c869f1bf21a922d0c4031cbe0eda2ccc40d077914261ee86b48a0b16641f085a0860f011c2328306896b14242828444830f061c25a4bc781ee2f1a796c00d017d3cae2308e92835706ac32442678a86099a0cec031028e0672794c15710613c9e01f81a29e4b17ec31c4f23887213b2790c53104bd0676053819c9e3f150c08382648c6f12a40e640a78c6e029a78ec2b9127d06ae2f681aa9e3712ac0e64f198a3e123e239848e9e2f035c05c4f1580aa11dc0d64e358a323c426a0c0551c691f7624786ab0c8519e633c81cc815300cc1778d41015119460188bb484af015423a82570ca206b23edc7dd0fb6008a789c0d31bad022601d80e901113c4625684e89ca710547294f0f876e1a6c0b146e188b61b82786cbc3194207c4677432d8082117c1968302991712cc23381fd09d931ae6468c6b0a42322a785c1fb008a02fa784c1fd1dd91b6620a84170db13c1e006801b016d2d6623284690b652d365a681c3037a071c5a54b4d969a07140dc8b58992b3c1c67a4b4d992a2d32783ccb303d62f52627cb45189e06dc6204efd9dfa32ca77bcf071dee2efc0f38bb29def07a477b4f07979e32b40f28cdc9e0b06e40de8ca0906720cc46180a114093c0e23381a29e030a346714eff8142039a77ecbd503ca338a77dc46b03413be677c80a5013e216277cc803014623aa77bc1f1193d34d60228d3e8acf10542b38d350f093bd63088d6f02c13bce354865b04f53bc61468c609b5b079c6054c95837e325232cc2791b5a1962777cd211dbe02da776c467034105a6206842682c305841f181688113022405c43c380920f0a775c049009a0ef2774c3e506d13b9e2068ee18f0a3b843c34ee589ca16da771c7870f0a043c770c04b02453b7e021804707793ae60228eb89dbb1aac31d417b82b605ea76dc4e70b6d3b6624780751daf17ec35f4ed5866a0db2691cd230695361626f85b6942f047c6c2413983a60a8209ac13902690ed619a830b07691a9619a8a170d493b462618ed09da7028420481669da315fc2ce4ecf887e13b2766c33f07f90fae1f586ec9b0b100c6c24ecb89860cd42f94e5b8616396a6c9cd93076d18de31b86009d9313242ce4ec39d863b2c7648cd49d97077c0f58bbe9d9307945e14ec399423b0c64f4ec783be07b466e4ec583ce33ba761c1e117653b060248ebf88d6068a6e1c1311b8620c275ec04b0db1396e0378e5a9d7710041db4c7b9a3233fc1388cb298df31bc63d4eb988ce08440d14eb785d60b0a75acd8d1ac931be637827118793ace0e982a69d63054420581669d5f01fc58d4ead8d02377a330c6230cc104ae036813e824f04ac00581269d57) (ReplayFast.packedGroup 6 0x28469386ed0c461a44691480d89fa15ec6fe86cb079f37e46d48a0d079e16fa337c40b1fd50e3e1c7886a8c97102c7fe428f8afe0a3a285c15b0cdd13b6285864a88af060c6b6438f88ae0e3c6b4881a88af21742768889107a222c1c7881b057620341dd82bf1052094444385e308ad20f66bc885c8e2b13f414644ed9ada0e3c276881a867b0cf4222466f858a34a21c7c66f111621d442e838f1112203438a8887109a3c4c440882909fa09447d086651b5239041e983c71c351c5643a885d101a04ec426811b024e0e3c444840b1bae19bc44587150bc62bd461583d90566018c12d8f131052307c6f4854b0ae6359461886e903863d6222bc80d109a049c08d8c2c871f21d442e85df109a049c406811b15e221341c8845710f60aac1c7883c95e3221c61582ab04be3d1460f48758cde222c15c880d13be35bc42682d71ba619942048df91b5221ec1c8838b06fe221c43a8fe11101277e15c8dae8cdf1764164885d059e36dc09d85d11bca0fcc1fd817f07b213d4444880d01860ddc184884d081622041b78fa31ba5192e2eb8da28bdf0f1c71d42a5858a0a922f0c589055616da276c16b0305115e208839110f62034204838711020cd420c8457107a36142bc8589109a049c42e811b1ba605445788ea088af203443d81dd014a02f4426812702362e5a1c7c127101a02941c78d6f0cce07741a080bd10d6115c7d5888688af046c2f08b98871f058408d884c851b0aec0b78d9a84c710344558f6e833b277c039806d10e9021e043819d18a1088e0ee84ec833b15d463840879e4231b467e8c51033a021a0e8c0ff017906762b985750446087c0ce810704c20744641826283a31864319866e833b09bc1398c46810f021c0ce857518f9021e112810708ba116c6478c4317c209d4043419d820e0674621826f044a2f842b98c8f010f0a0c1328c7f0bde087c113864b18ba32342558087051a07420cec22504c214c4653820b0ae615d406b821f071e13bc07f8c492022324c5f18c61175e115c04181e503390e3e23e853109420e3c6534c518aea3142790c575181d369e10181a099fb15d423081a1040631f2638c27f18e131b62ba8c6c8cdf318462481e70cdd329e1058f20985300446d34c21984230446588273194d308667e8c2104e230a267ec27504de33f280cc011001201da132c54304c9193622b8275006a066a01cc02d007201d2321c6430c9a06b400181cca02f0aec35c49b387be26ca80ac4c3081615ec1da82c70d29388e7118eb69de3047c71181849907320c7788c70a027079c2674cc5836e07046625011981e09bc638500f996630ac1378cfea01b2dfc18b8d089e4b13f48044d73927a24ec261893480733c9401c41cb9ae61a8a0d5c1ab0395402e7b582191a7d3c3601f8bb388c2069222cc44b030e0bbc339863e85e3116431a867305e2066a3c7cf0d17650f261e4878e897712ec0ed43bb8af60aec0a58d7d05b20f4c1dd50099bf236a41b6462f857615ec2e1862f1061401e2018f0e9f7f102c6b78d990d423efc6d94a158c361b8c3508a151f7f04547df5005877a15a2801c6f300f940060e186509e1b400478681eb179d40060f881ed17852ece6568bb31e193ffe2408e809ffb046c35c4ffb821a048a71ec3a7075615a21b6c36f06da0f3c71e42f1823e0bc27fcc02708920d147fbc31705dd3fd62ec84269b0f0f1c6c34f0f823a1ae274dc49d093236fa2f5c5eb1d352a2654482bd056e2aca544ca7905762a2274bca8109fa29f2372c24f1d2d05c60628d371bf205c415a86e50ba11b9e2b286e69d6f0f6c75b4de99bd637a271cc4151c713bbe2028f0e9d130e9c77746d38bba1b4a59fc3db1d11073e1ee8b3e831306240e74ff3893215da2e3c3cf0b8d328e0ab8da91a6e16046514e6b857613f40b7416d818a05b41b646e589ea39aa2e2c6e50ccd0eee1dd866482df34dc6d485c30b8a0fa40b74ff184323dac1094bb383de2eca4efc82900de277a7f7c4630ad1364e03789e09a4f15ec2ce43d18b8a0f3c6c941719bf234dc062817302e20f446934f9d826205ca1d4c0451f390b9e1d482e69fdb15fc7f5c4c50b393fa6124824f01013f9e17e83bc8a2308e411f81b30a213f961a883fc9fc719cc35e4f35849a3cd2735ce6b07a20dba7f0c30b1b250c4618883d89fbf13f447d4da1857e36827eec11d076d3f6e04b81609bbb35bc6ee4fd9801a007c0914fd79a4202fa7eac1e718ad3f4e6cf8fc59f8a0b5a7e8c2ab02713f3e12582d88d5b1ab43214d63877a358c3c34f55857e3d527e6c0491a7d3f2e33382dc9f9309640e982389f8f064c0c782889aa310541d385890b4e0a5c6a887849f8b199c6b78df29f8708b47c54fc1829626c27dfc54b0d453db62af8548827b04f47b64fbd91ca047c4914fbb87da173a7dcc30b06351a7623284630f0905b634e863102d93ede20584c91f5e37442ce4fb584c209e264cc403193114d629a84ee9c270b6470981669f67222443b82eb10f93ec670982d69f5f102405281669e93248412888b89057095416c46af8d5e3d247a2882a9f5b027c0b34fab84960b727d4c2c70ccd0d1e76f80b885f30d1c7c28596809f0be44558edf1dd6013a73bc4c3081602840b386210c4a1a343778e769e9b15fc7a6859a99a309540628cd085f70bec5ae4fa78a16)))) (q (q (ReplayFast.packedGroup 6 0xac0ee847d004a02dc378819f174d02de61d8b9b188214f4082402588fa09940f481e3005607740128315062e02dc0cf8d3f007e2c3a05bcc3b17362cec07f803b033500de00c80b6804b11f413281e903c600ac0128c3b033e2e82012c47d004a067c132847d004a11440f481dd1dea34fc4148bad00922c3c5ca80370ce20d8c27986bf030e2e741138bab0a3611cc245402584ca07a401581dd17360744015826503d22e6c0128c3708a20d041138c4501ee0bbc0168bc7167503de239851b06c60d52012c02b004a2cec02ac1bf08b100960128475005609940f48b9b08a2077407b84cb17ba02f41a0805505de19c427981ae804b00ac13281e917360774012802d167603dc80c80b68a6b1aac24844cb807603dc73c445988ea0c5c016845108b2061c26387dc88fb12fc0158c3d18ba118602281dd1a7d0ee629f825e86ab1afc245426598ae11f462c8355005630e40ee8ef518be114418a8d3f033e0684024803f173e11846018b3d068a316c1d880370ce213cc30c83b918be132c0df8c4b04fe0992265c9b905ea26f201bc0371a9d11f60158c3906bf077469e4355805630e40ee83550de2316a1aac02b187207747e68355167a00ac61c81dd1a7a316418b8c031a6a2e7c1a28ff90ce213cc69f8efb18be0ec41af83b984e6315413f818718950d7e52b8a55082601321aac02b1872099e0ee8e54833730a405b402b83da079c0f88b9f00562cf401d8c5301ee07740cd80b6834f016403b419b98a603dc80c410788ea01542f3402b83da079c62981f1173e077401581050a763182043c35f099500ae25f8195010e2ebc0f381f1173e07b46298b47020e03fc0158341034d00ae18b81c50056114c71d82ee820f07b40f38c5303e22e7c0ee8519020b03fc12f408783ba12fc29a81ed03ce07c45cf8087020a2ea40cd81071891099678f8c54820f1934319861904ea079c0f88b9f008e12fc57d853503ba0acc156828b0b12041c62a829718c216ac1aa4107820e099a0cdc5a7056504160ee84bf0a6a07b40f381f1173e021c023802b08a632140cd8633020a0ee462f41058c32048c082810f04ca3152043c04705c607140db808718b6312c22f818f08fa0acc15683b9096e1b642ba85b0990b14d40238afb03ba0ee4624827118aa043c15982ad025210542c485b11a42354405f43b98772049a043c1c5036e021c62d45a78b4e31825d7cbaf187d31767258ba29893317c0f38c8e95f72bdc0f38afa975f32140f38c58975336b46014b4798b6079c64445359faa31e2298c5311ab5069e0d38de503ba14d45a342f185e21af229ac1e703ba14d405e8ba28a6b02f45d48535175d2d1e05e8b9e834f37940ee81a7181631240f28c5c834f069c0ee8dfd1caa2d1c0f48b3c9bfb069c6f281dd08ce3c9c5a08535169131266f28c0b187207740f48c489b4f010474541a79bca07740d38c0b1b4e07a40f28c49988614d46244da7834e302c6f281dd187231760f88c5d0a6a3182605cc5703ca30f20d3c1a71c9616a60ee8eec834f3c840d38de51e163b1c60545358b5214d22b4c43f0ad1302e605846b1b4d302e0f48c0b1cda32146fe8c8e9e43315c0d38e6d18b2009c6f28da708c2119c2358f0b18b6317462f8c03062e0d141d88a5d08b209cc625827f18a93c2e0ee8fcc834f069c77ac46b1ddf07740d041a783ba069c7258f731a7a0f02764c1dd05653b1e2338da6834f077415984150f0e069c2368e529c9731e40f48c569bcb37bc7258ec703ba3bb46f24ec79d8e2e7c0ef8b9a9d8f07ac0f08c389c9737bc6f28c53174207740f28eed187538ee7f184289c0f10fc2784dfd87620e3c04f80a3122537be0ee80bc9bcb07746f780bd1bc937be6f781ef03d2314a6f7cc5d03c231a26f2cba11752078c5cf41b183623ffa6dac1810ab1366e7a58d029b2b19a44fb868107930f244d94d6b849e27a26afc2cb1ad51b4e2c485631eda105436985769a733efc333416f857605ba1b6c6310df618b434c80c509fa0db234fc3d30cef0f1c0a243c38d3e3ada026c04d0785179667b83fb1c9515660658ef88a87101408e842b856e1ae216fc13507b1083e15d8ca31b35042616f845505de19c433b820f0ab210ac2a181090bc9348e2058ec88bc3105c27385e0858704741614353882a0e9c1df85631ca616c402583531d151a7e34f8df91ce533f62ec8d5e993f36542ce4c938c42189434686ef0b3a14141f28f968c033ebc1f48600991b10147ee4c839b120fa46da4c7f85ba31c66f7813e98db0ba418d488b82c2222c09f4c519dea04fa623c11d07ba3bba618c0990bca19c41794011807601e400880b897c7093c07242c98bb20b2258cc41b080a0e840a8881f0b023a82578c41507f9222e06f82dc9113032c785488788be15da440c46b1ee921ee7dd8ff490eb112c7fb45e78bce06b22e9c2bb0262390a1fbc02d16310f5e22d84e886f70b4406985d307ee0fec1bd83d702fd206e08e80731c45024e69c84b30126076a33cc4a91036021433c42478d5e0dc412389d7049a2092123c245048e21b2054c317015121ae193805d06250ac61588c6290bb0aec0a5857b1b3e21361e989b0874b213476383a519a921366508cad03c6327a41ec4051c0d17362ea85cc9053080c72a40ef807a03bc02b481b88a607c432846918816) (q (ReplayFast.packedGroup 6 0x4746048b9505d60284389462b88161a8431286ef1b6517f612a85e78b020ae427e883887d715fc20c833507d517360378b7e8797338c67a81e31a2905b62cc8ec116b9057e171800f0042007400b87711ca61de2084c5e70212286c3af41098bce1d1417181090796394c3e2815f0e220e641ce87370f761a943e4415f85c6394c3e2840102620cd40ab815f02da15e42c084f50b9a1f422e3c7590fda1fdc35287d887971f3420c8157066a15fc203815f0e220f2c314816b0516398c41887d1056a17642e88dbb09ea1f243ca83990e4e1f121e5c57f09820cde3ca87c482bf04c41e5410982ae05ac2f38745001e007400b810902be035c06280d5066e0e443e487cd026215fc74885c70fa217641c580790c610cde0af8157001e008400e80170fc204c474887950e8618a43ed840b1bb904262f3810902bf1f041c98710821310441718e530b2a055c0b5828b0e8a10640078021003a005c2fe87db02620e841ee8e9102be1d0c314862b0af21014508811d1ade124c3408dd30c1a0b0c72d8141066e00b408445fd8b2a055c1c8838b02623a4431586810bfa1f543f48829023a1d422fec4110bf918c63dd806f164517f60ab81311d2218ac34080c50b2a05ac145815f0af2160c2e387590f86253c3ec45c78c621bec316869909fa0af42e3836e815715fc2058eb10d4216740178085015617f431b4a1d8bb2178c3fb49df85721f923f4c2e30fd6394c3f747d587220e2c3ea47e780da2dfa3f2c58109fa170a395cf2f0e551f0e17187ed1ca61fe23d8c81f1ade277a2f3ca1b1ad21c7c1728795025a179c3b845d78bae36f23cac2e3001e008409185988e8b28743a287e90bb236c43d88d690f851da60a58dc71c091d1650d876914461f9c3e182e31ca61f943a287950242101480b4a238f861d1442e8a1c94430f7464c4a1d8ed2286e09d82e494170fcc1ec4a0587de2daa501c07313fd26f607e80bc906717642bb47278dba1c9c47b46dd86160bac36e47278742101c19a8419023a1a944b98a7502963a84350410980ce0422392c30b05d60cd47dc89fb06d50b9e17382e31ca51c5627e83ce8d5f1a64739447d8ac616d2082c6af020a11f2369c11b18fd11f66f1814711a504163578d6d028e177c1b88411020a060c70b88950712233c4658f450e2904160a385df0e4a1c9c040837108220b2c6da87ff00da04141cb839100fe231c05e8b8116360ae423e86d310650416040806d06e23fa412f89bd16de2c0c08289fd8de622ac03b49f986162cfa4a3c4fd128e26ba4dec08104be01b45818b6f1d8a307a4d2c06f08b1253e08e8828928b160441c48d19dc60a22444c24f05b9210612f8bc88d5f23441b888890bb2178c51c8a350d5e253c4a2860f0d0237e433489a5135e21024d2c18107120e4c0e88a31076a28aa444c889129e1abe6b4813114161abc7e04889856631f444489450302184434088411ade19a40b089af014228d41c88a2a928b222409f8945030221040368080928b222409f81d100e60202444c11b13f920fe0698ef887a336a46fc84fd07a11abe15a8cfd14721abc1b882bb129e20de2128da48d5f1abc15a8cfd147220dc420837111a23fa46eb89fd0566020408d806d19ea30ac0778b7e8d5f0ad467e8a390d5e222441bc94f05760dc2357c181129e0dc415d8d7914711a46261857b1a4e13f420fc3cf0dc50fae1f58ed08563130c34841d18d5e074451085e3073a0e4441b8a1b134a231a0e8c6af06e2107c50d883f106e07444a282b1144a0dfc1b68a1c85631abc20f8a1b081e3fd20e8c6af107e0dc441b825503a236946fa8cf71df20fec7e182b083a30dc4357883f106e095420f8a1b144a35b4511837f143a13f40e8857b057220e24dcc4fd128f4024332483f8d5e107c1c98a1a883f1abc41f89451b6a107a41fc41f0d5e35b451184c30a320d042778371192217645128389143a13f4317814b118d107e3578d6d1446130c28c834109de20dc648841f1fea289434888c686db04c406282bb06da05ca41ccd670b851abe41f851907160dc44dc842707060e6405e8d6d09de26f435785d9107209546c78a27145a0eec4a3813b1b4a3a0c502866505720b6241cc51909de20e47ca82b31e7126f61b888c911961ffc12a88d1101a176446946af817a14641b88a2b11a2210405086ae9373104420f82b318f920fe41f8397119d1abe12f86af174124ae15d8264907f0e5c1c583991ada28a405e883f01420acc5d141d19b4a280a082c1d1020921d608f8e0490530f7c49545d38616174a3eec2cf0ba11b26062830b02621b244d94671801a3f647b742a385460aa20ecc1d9047d18ce01e8e468c330af47fe45e7903e16ae6e28dde8b4f00b443a44798ba211e42e7453f86f205fa265c2eb1b15122e51b857688fb232446681051c45116608f8e22885301b46c0436380da3e4a082c10511810b9e7298563082a2d64716415f803a00840af82e686ab3bb477d85b283a3046c0e842ef850e06c2026cefb009a34fa132c4051e1d074608e89f8835f052c0988dd8833f052c6e1419b9c2a05a2082c11f0236233207bc4091ff902de028831700ea3b5c214402b88be3982012c02504ca07a40f1802b03ba02dc61e8d3d18e902de05b819f1a7a2e9205bcc3b173630fc07f835b0179009613281e903c6) (ReplayFast.packedGroup 6 0x31c0c0879a818f015c1ba858302be21442c78a4311c615e44b082b704ca29bc15b841d02a21e843ce839914b23ca4314862d1ade197c343869907260e241488a5f14ca102419a8e73061613ec6e581670c1a0dac17684ab022e046404183a3018e1a22132c96111c6176c0cd826514d5057e166858300ae0dd42c78a43055e057c4b082b70bb2340a0afc5d90b06015c1ba88e30b06057c06b858f14861e7c3d1858b0bae1744287858d14b20e7c03786311b0229aa2c6c5830b1e290c0a8879f0f460fb474d838b1c9a20cc52f8a6b0a96311a1bac5c9056a17642e8858f00ae0dd428a84ed09ea160c15783ed1fea060c08183990726163433082b70c262902330c95f12b6255c4ac830b09123b2a2c6c9b5056e24b21bac5c9056a17642e8858f0b060abc2c5858d07f60fcc09d817f1f8e08cc17283d906ea11fc1bc844510d63a6c11b86e1106611ac116868f074a085404045c98b1e160c15785d91af5015e2ec86610b06163c15780570b9204f41428d02827b0b343d6813d030519862c1858f055e015c13e8d0288f30b3423c428f8d42198414747838f0633222e4c0570b06163c15785c918e5015e1f680571fe91e264d485710ba1015e2c1858f055e015c1d78127023e1f1202bc7d70a8e002c15a87d50326163c2c58f71004204443ef84e300ae060415a85470042163c2c58f710326160c15785d90ba208dc287822d0fb20e3c45c824f0f111f7e15a858b0b1a163c3ef86a30b3234bc23484450bb211fc2e847d78faa0ad42c1858f055e1eb43eb87df0b3219042ec900e8fbf23bc15b88a28fb31594351413d827a0a240d985d9141617441cc837306251eb61fd813b0f5a05fa3eac11b0faa1f5e15a83ed024e3f642ec87c90f2a26a42e847d58b06163c15787c4877b008400782e302460ef23e4c5d90f0e1e1441982e308be3f6423c45c58b8a26ba3e2c5d918551f0e205857907da35bc6cc81651c3e166a3e0c39903051ede1f68ff48f6b190423590048f6701245d947ad859e04ec3d647af84423bda3c4c5470016163c2c58f7118362da466081bf0f122ecc67647ad851208dc2ec85d08f370fec67b45c98b9231f23c4cca11e0a09d4676857319e51e0e0e28c968b27130c2c98ed08efb14743834779858a39c23b3cf31071d1d761958e288eb706f46a045ed837a17b46a047598a323a4a02bc0ed00ad1d1618a807e8e5f2bfc2128af68e4f014406e80748e3f33bc5e181e919a91c766a388810f0916861ee85a08e33183c09f43b387b60eca38bc28514151c4e17f8e7b110d1c360378b8881c7093407147078816349a173c5dd05cd0b0e1ee82c288a7114c809470583d640020c4c1e903110fde03283f68dcf0f7464645918b223db209ec2cd02791a461c4801c897b00fc7ab4095812a12f2318c4130dcd174e00e8de88b8f0f7c71c42a1857e0a822b4c4011d3d062625481888a9310446c244e9881a3e42220c5bf1aaa34ea0e5c0a1080e35bc6cc8ed302c20fa408a81ca886300ec73c437b823a2392179c5910a9107fe0ff80bc852f114c5da4113852e044c2a241db88263f9a0d0c4310ad105ce0d08d3f086200240ed408788a2021c179417198d605c428e851f191105c6634851b18cd02ae76880aa82bf14541bd41298106031c0024109882216241558d8481c7027c07140f780de2c6a011cd1d1a360ec461a401d9436042407b875d0e8a110421e801d1af2145c3c1871f003a1dd427e82e3001e008401181710efa057c72985df0eb604a439341718e0a003c010801705621d9c0c187950716049403c875880471dd427e80230bbe1df4205869107261d9a011c00f00421e543bc8770803b0e741c88767072e178c007801d0172060c01140f781ee05c40b98d790fa105ce2de80f70e8a110421e81730bc61f2428b84fd066e1cdc1d7800f00420474092863082e703dc3a287950f8a05cc1ce839907261f2439b87bb0d4a1f020b9c7950e8a03dc38880c5002e286c00e80d505c605cc1c883970f761ad45fe41738b7a1d14220843d0f92145c27e8c0082e31f0c07bc1090e8a03dc0b987b702e213b43da41718bb20b8c007802102e21c343ca872f024a1ecc08e8399185e0e4c3d682eb0f5d05c6062825502e21814072806d0f1105ce07b8a1b0e8a110400e8435002e05cc28c8d790b8e035438e8457018a1fe42e987e309d2130c5ff842517c1174e38e800f002e0e2c3ec807900de2c742128b228b8f1f541cc87950a32171a0b9ca1d1b621fdc1cb87d90d920e7438e40f794361d1415d8a1102e6174c3f7845707261d443cd80f70fbd174e1ce83970722115c38c87e10ba61f5a0b9ca1102121d140b987b507220e5c3d787ad0ba60e743864173942205cc15d839d0f2a1d4480387ea82e7284415d82e5025a1d1438380c502e634dc43d47078576003c00b87170bc60e5c03c87130e0e01cc15f8b8094231d144a7ce6b10f7199470147ed884a30d23e9c7d305b91fa6168887a8fb7101c34847d587261f8a3e9cead0cd11f0e08487aa8ef3049408e8c348ec3052c359475f813e2e623acc7610e3e1dc4037811d16491d0e2448e0e8e4f048461a46fb80da2f8a31bc1150a9618aa318cc35084a3032011c00f002e01e41718021003a05a409286310e7a008c38182eb00de2d0a318c631071e36443e9463185c6))) (q (ReplayFast.packedGroup 6 0x377c0a7814d006611541e981330b7e258427b84f90aa21a223f5c99f14e61f760a583dd0fb91f8e6ba8eb68f831f8c3f587c10576401a3e0c67507ba1f021dbceb5076d1fae42e857b0cea0ebc08e83dd1932049c49682510d0a250412c87a08fc71ed43f147e5898600123f1c6751b9a0f7436789628d0b1a143374417882e1f245b647e18aae11ba3efc489063d0c6618583188fbb21d46e2883c859f35bc6cc82ce8faf085430682188fab08547bd82188f9b049c1578c2a8aff093c7c686cf137d02ae2bf815105b21994333865d1ade36641488fed01550b462ec82d08b8b152c2e242d185a2113a3e4c4e71bcd1f161a282c28f83266c367895e8f6f16ac0b247b58bb20b36166844e8f5b1b8c2ce47ab80de03923d1c7c1084d1e8660285e5884a307a29fc66907a62822243cf351e6e3d1a167c40b090d05f6167813b071614fc67b85e502fa0fd41bc83d88a7f0b3c09d838b084a36dc3ee83fb0a7e282a342cddb1f5517d633080730bea1a123cfc19d1d5d18066cc8d6f0c011e6e03f8b7e81cf058470080e68ec3102c3378dd11f591c7e04f82491c251c762a5846e8aab2b8c4cc876114d9121e7d683e90cdd04be1ad821c823326bc335860b0cd21a0412a806f0e3a26cc09f80e706e6121c0978133023230c2043c08713121c7c5524087954a021c3cd8ad2810f021c2aa8ad08f37244c29682b5056e33f4543452d829613fe09889b0810f021c1c7879b092a0e644c4891314ba2b040a5811b07be370a043c0d70b2a177c6b6891314ba049c08d879f159e0e5c1c38ac10e26278c517819d159a093c5958b310c5214b429b8033166e2cd427f80868f3f0954369806d13c51e7606b81828aab1c7c4c4885d1225153e09882bb0af6380c2a785550cca199c3348d9f136234dc0b78d990d020f1c2b6815302aa3e7469381451c0a129402880290d111e6e15c82bb150e19d44c4471f92261c7c3c4cdb5071d1e0e127806d05b2367c33483d3078e282238fc71f13c629743a1c06d0da51c7e12789e28e3b01bc6ca82dc8d170874109869d1ed10be627e857b080e130c19a83cf0d161b8c17c469b857a1f92330c3df00e61d0a14cc2990cbf02541fe463d9dd61c747ab87868c5301bc6fd80e68c270d6c2cc460d808a2eca1d1c11b0745180e03986d28bd32dfc65981c51a2117465ea8d1503d2338a2e7c4dd1ca6012c7138e8a8b973c0c75f85b28b93014c23a8ed8816f00b405b458f862e0c720f0ccf503c2338a2c6c4b50475162e6718f8319e90ece20083b28abf12d42a0450d882a16142af85b4896b143400e84b48037006c796458388323e020f0c1e117a915f638f857d0b0607845e7458399ba15f60f781e3177d15a61d38af08a27144c6524547832e3292289ccd703ca2f2201ec03d0245143e19a85688a0700647fd8ecc89f70fec1f78eda895f27a44f984c313e912ae376862302c1113e02b85ce885b113c216434b87de0fb4141834a84ef130c13b44a78bd2180a24ac1811ad901a62be84a70b3900160b08165027e009c0a7814d00da01a4002447982760b2c738446f8816383222ecb5d106a1a8a20ec69b1d6d0dce1ef89f70d02393c18d434b84fe0aa219bc42f1e450c760df80270c7909de1f383e9193e0d2a0e7cd031e0233fa0afc0071c8904f608d8ea8825b22043da41118f062d6a02bc05702221e443c985830b1e0abc0e7815f063a054420583ed0bb23fd40968a4d06ea04f44198277149e0cdc0c18393083a292219bc2cf0f1109de2c583ed1c2e140c3ee413d80ae04443c8879307da17640e7815f08160c740a8812d149a0dd423c412d8f221e4c08e85090a9620cc74d8a47140626da088c15f039e0c740a883ed1fea1acc30f811b0cae044409e805702be073c18e815107da3fd4359861f1b12061419b8277025a37641ef83731b7e176414285130ba10dce3dc83990276060a13bc1cf02360fb42ec85830b1e0abc1ba8127185504462ec83f3032609842a3828f0026008408882b507b2174423f837304f209dc6df83130a960654370849d064211ba20ec4af146500660048018863b0c7402b858f14fa073c51d8397072229d41ce8a7710aa0ef6050811b06ef01bc628431d80ae163c51d805702be073c18e814b0b1e192c35982b50c3e36240c28a7b0bb2163c3d587a90b160fb42e883750a1d0c7602b858f12ca0b4418e437586ea15942bb431d80ae163c1f68ff5030221542ec8583055e0fec1f985d102760f640bf89c508fe0dcc036825310d608b45b441cf8f6e057c2c7805711ce160c157857907da22c42ec81cf1136060c70b841d02ae0e641c48393020223fc47b88fb11f20f7c24480730616101c19a831d15ce287a0e7c5d90f6e015c4588733077a057c1fd8181059e04ec3ee880502fe01b41bb8ef111fa144c00e858b07f60fb42878495039e1e1a1dec05711ad0e8e08f88fc82bf160c0af805712010dd622f845d0f09057e0af82658bb2368a0afc0570b06163c0af8a7e839f10bc1f983ed1dc21e14009810b05ee3a020afc15f07da172c3e483bd00ae160c3e589a882bf015c2c1815f07321edc0c08ab7153e25f40988393039e2aa20afc58302be054408d80570f961f3455b886f080a14242a589ff106601bc74d8a9e82bf015c2c18a50818f025c7f8405780ae0dd42c1815f10a2) (q (ReplayFast.packedGroup 6 0x2e8a073c06703ae0e1c20883970bc60e741c883af023a042409d8713024e01fc0a3854b0dce1aa4312881f01ce37b442b881b1045039e08e80e706a1051e00e8deb0aee126c29785b107e636e400a85d281cf14645418a3d138e01bc127814716622cb40738b2b09be07d459a818916510d4643988591b2e209a084c11d08220e5c2ca85e3073a0e441d785890212056c082812700fe3ccc1a880a507410d461a88fe9013e039c037806d13b90d464398849104e065c0398b2683af075c03385e3023a0ebc3e6412182420b9620e816083af019c3da83af024e075c1cb83af024e04741ce839105ca152c37386a91b1216ec31286e91aee12642cf835102c2028443b459f9382206c52c449993ce04ac43e43519036269441642e5823a178c6eb813b15ea0f640318f130ba5075e09d82c11f8e0b940ad839d0722075c2a586e70d5218941cb835086f735741544351823a0d446f68879103620ba0ebc3dd023a178c1c882f31bd6058c2bb849b088a12dc1a8837b03ae22444d28aca83af10142ab8e7d1d560acc13081d705510dee52d881b13850d4656b89e9158621fc53080711de1058e2f18e24828f0ab40a38355032e304204cc351017901a61f4816280cf019c6b684110bbe02643da83af024e047403481830f4612641c9838902022ce43898c2f1256257c4c1898b13220c5c4fc4069823a0ebc09385df092a0dec03482cb185a0ae442f857f9482272c24ec24f0e8501a624a83af024e142c123806886f712541d781270bbe1014538837b111e12745498151095704f44f9449d882216542c4815b0a160e8404f8104893326743ee8a7088ab01b46c94203893212741928db9075613942d840998132035c03385df1ada060c22a83af024e095408e87a1058630ac15682090406082c0ee81f51732304c6198679183111561d781270822035c2ca858902b6142c082809f023a0e82071c0e3085313f4804860487432e6457a83399fca02f2170cfa1139d0a5e7d0893e85230944146409980ce02643da811d1ada10442ef83af0522060c3d1839302061c4c0938c2f0f42094414b881f0a8635bc3338f1d05ad0a5e08e84050526405c4b382eb12d10a4e4b887dd14890a4608e8d6d0bbe0ebc24a82cb024e30b4148881f057215fa148c11d18560ab40ee84050e161c2441182511f42179433386690412082c6b784930d022e6461987c50009026603383af0bbe35b409380990306040c148811d183d0a461d781270b2a092c08282ab051f04746154099875e049c2ca86750a1604141258069823a097c3d04067813201a425587b500d2019c04c828f05220ae41498455052d0a4e15c8455109d0a46447811d028227ca147c85f023a272c0a0c24f013902660a0806700d21ed420283a1051e0954149815105c2106c15c8581128a384c16c871f09ee13f405080990cca197433185eb05210b8621489f485271ed4147811d05862732147c89110c2207c15c8d6f0cce3d3c16c414180ce167c0a0828f056209542bd841b080a0e840a882b9128a3d3470982d909ee13e427e854d0aa60264332865d0cc60a4c1708338851f0edc14785f1136915462bd861b0c4a15420a0c59f00ce01a43bb8405023a405c40b813b0596208c128814105ba13f4333885b1ade37822cfc59f00ce1ed41bd86390c56155c16189c28c73273c2f8c11d0585167e03487b500ce218c40f857f9ade199c7d0882e863f0f6c038848905d63bfc708831e80d70944410406780d21ed4033806b095729bc1ee888d13e215fc3a1441993723e82035c7b500d2019c202811d00d610642169017058624f2216c2c31bae030c789894713d510661ee811d10a21f7440e8f131e9e220c70d82dd09fa0f4c33286671b5235bc6f985be80d704740358890868737ec3d5406b858627d2033c06700d615ec510884f052f0f7408e857f013a26fa035c57b080a0ebc08e9017144201ac12a82c3024e24b46eb8da51e2626ec27e87a1045a1fb2035c57b1442101408e9017102a3c4c410884b04a213f40a04067880a0d0c44787f50fe204741ee8a710aae061450386a91b123bc41f4865b0c4a019c374806d00d609ec0b086390b3e027c14b43b78cce26ba099c40502650d0e1ee86cf10a6095408e809d13850b0e036814f98e226ba09acb41084a2dfa057c0af016a04d4738414d813e12ac337414185ba1f4c33283d31b523902099c50919061b9a04ec06d18fd019e2dd862502ca05840a7814d013a17c4099806702810a3e09087e08317056c1628eb280d310643d8811d0586106403484051b6a405c4b740698af6106c06b8405074204741ee83b70a9a1dec0a8881f05722c643bb89490c3635bc312828f05c219746d486670dde062c1488e1d05b21c1c03481e30ada0d0c216477b9b6a101408e90170af628844a9441985861ed420c8a950a8636d44cf441985861ed420283a10ef62a4c7af8151103e0f7430d862512920e243778add0726167420c8f6115a91dee16187b50ef6150c40f86250dde3b446da8393131d1dee1ee86cf14891dde2bd8405103e0ae430d8625015615466d486ef0efa170a1bdc11b06f5115620285571b0e3a62161c7c10cea1ed43f5892b0f6a19d43e087eb133619d449e8251023a1dec3bb840505ba199433386691b5235bc24986811be605940b082c30dce) (ReplayFast.packedGroup 6 0xb446da8061019e0ae47df8dae819f15ec20588230e121c2c42f88451f42046c34286670cd235bc6cc86810fca1c1a030c863111e20bc69c8fa0809f019c6da8011009e2a34157812714d6046c16882cb15c60ae4611404f80ce36d4027838f0722021c05085e30022175c16582af00c101ae5478a6d08fe27ba030c38f17aa340c05e825b19ea093c4f782b91391013e0338db500220abc0338db5071e0b44165804f071e05041c782b1010e04641c5819d00fe2a1415c8b74809f2b84536811b0a850046070801100d610341d3815b058a013c1c885e3072e0e1c338813b1bae0dd469780d10c7a11741bc831306d6018421c8333020a0acc05e84f10f5d01862b2855d096a10341c385e3072e34b41c882c5074e056c12d81d3047608fc030817506d60cca027c15b1e260b1409d8fc71bae030c1b780cf0f2a10341d382c9077a16ec1cf8e4d1c5e0cec4d184b705660ff40e9833f0552120421f826104d2152c09687791dbe22ac0278217022a08942b98278877b056c78982c502763f1c6eb80c306de03446978795081a0e9c164838b067606c403f8313051210ec704826104d23b8c3bc854b025a076c08a827984f229bc24e89f084f30ef44d782790cae19a21deca65138213f4349436f911a220c20c882c80d7038420683a70022056c03583910bc60e5c1c3813b0582375c1ba8d2f08ba018c1bc854b06d635dc377866d05ba0904199c3330a810dae1c38397092e0c4c69743338caa13c40d88f50813b093c41d86e480d70044070813b05823f1c6eb806b0f2a10341d3815b1e26033c199836b0b760e7c7268e2f096e268c1fe82b3012a0cfc24082a9087e152c09682691aee13343768edf009e188c10b811502c20904050809d13c90dae7898dd7027634bc03182c11f8e1e54206838b062636841348ee3099a152c0ed8d77022a1bb437786230c2e19b444543339e26375c09d8d2f00c60b047e3857b08161e5420683a702b60ccc726838b1c5e12dc1fe80950b8a1202199c40b062636842e28ee280d704ec1608fc71bae1e5420683a702b63c4c067806b0b760e7c7268e2f096e268c1fe82b3012a0cfc24082a9087e152c134812d1aee11e43778edf0cda085c12082dc80d73c4c09d82c11f8e1e5420683a702b60e2c0d8828904c209a477184790a96076c6bb81150dd21bbc32b866d04f20b74035884e828715ec1b790090d2a183c199814307a63972070c36b0722021c2f1813b1bae030c1cb8f13024e0e3c050807f033a2bac59c80e107b2046c30283090c06298a1b5c38f00220dac04383bd056205021b5c38f00220dac1decadf14d6046c216436b87160daa0a0ca69023605044f643778cda3e821b5c37f08160e3c1b58ac515b201bc1858dd714d2030c08d89ff027e0f9c743860e86d70d041c782550232295c08d819d18fd0466037814f02361e643cb8118802300441b582c906ee0e441cb848314e62b5c1de8aca89070e1c1cb8391081617c408a811b0b32296c5308a6705d2120a2f8c39708aa04fc1c886110d0235bc334816105ba02846b5437785920ddc2cfcae514e6095408d82dd0da6199c0378d6f159605841c580a115ad0dde164859f0be2046c1bb860115aa028409d8dd702c234bc7a980c30c360c2456e86039bf23e7a300c40b058609dc4f443778c022b5456480a106ed1806205825504ee31fc0378ac28b3f0b24206879507160d042cf83a70c62102c0ad86010fe62b2409d8dd700de0c44061813f13fe2b7430783e71bf238aa300c2550586364c63f45f1881629c413b8a608b3f046c3d387a514e2046452d4483814201bc1ef8d8a86d70b24429811b112210341b583910bc60e5c43f838710f2221419a8dd706ea030c22e86011c550dae16488530236224438d83a7111e17c443f859f108604ec6eb83d901860c2424188791ea6221419a81d306d61204300c71d0d29120e41782510c0512062068e4d058a1e541d3815b05921a8c7708ee302160aa41c1833b096e38241878481090517c6164871b081a1e541d3815b0c620e2c43c813b0582375c18883d90362018c18982891c123b8c417807f0ae212247bc4011859229b4093811b071e150c57083910bc6021c050839717322b1c0088ea68a870b0c4f744178a86105a23fc15102790cf61d38631082612dc19e4333874e0f9c19987c307f90cee695847f07b10c4619d8311096d09de05082771ced17ae7e285ce8bbb046c2e7cd9f05ae0f4c1e38df08b770e9c34e8d488b6b0efc2b18415074e056c2c483530b6a16c415586550b9e1b022cfc6010cce3eaa121c2430c023f2a2a1c3bf0ac60e9c7708fd9021636e4704857686a7056c2c483528933358431b82f48473063c0c88238883b19a44fb8660874319542754351880a1f8a1a5c3db0e490a4e1e9882883eb092c3d040e78af62882033c7b500ce039c0fa829312560b941a5429385ca0f74149899f12e20544503896283eb019c07382e501ce019c3da81f512560d2e03380e707220d2c4c6893d10360e5c4c2434b87220f7474c813312b224b42a5881b02c6255a0fac3dd023a10143b483dd023a0ebc4cf83910bc6385c4c7812712c624fc0fa8ef10aae3bcc24f81b7038a070460a8c1d043e0d2a149c54305250b962ee8a0083eb24fc4c7881b130d075e05082e48313079c5ec410983e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce40c182b5055e03b41798118809f178c70b83ed1f4e0fbc0cd826d05ca2664571814b009e152c536864b02360ad415b8659151e09841bd8dce809f15dc24f82c6805f00440fa80ab005e085c3da804f0ac6152c055814b15ca29c420586b30236187c6b789ff0cae199c13d89f303820b72027c0ab04f204a42ef86a3022a01ac3518b5d009604543ca814b081a0e9c57287f30816059435c861f056e1a045498ee11dc63fec08581171c0a0bdc1ef8ac8805f00440fa802f009e02ac0ec8217857614b20ecc7b50ac629cc08d80ab026210344fa82511c320f7c56581af8ae21e8a094c6a316ba012c14b404f83ea1a8c08a801104f200bc055804f00d70aec0d7404f8d461034770810b16ba012c7fd8fd91dc61e540a583a7009e045c03589f5152a094415b81d880d71a8c5ae804b0f2a10342ef806b0915045e17982bf019f368410b404f881a0dd417b85df159629cc4fa83df0262094470d402f802207d406787b50156152c6bf840b02960a8c14283411ac2013c33286671a6e35bc6cc846f02ce14141bf84c5005e046c08b8e210f4a1e9c52d8a670d9204a2027cfa11386013c4f04285850a0b0c3338d6f1b323cfc15842c39f42046c4e142b18d662982142c40b0b2a059423786250cce1bbc1428504854716543da80ab0a9635fc205814b022a059423786250cce1bbc282828505ba26bc1c98251105d0a167d084ae819f07d400880ab0d46045406780ab0296102c351811502ca35bc33382b116ba012c13c85950f2a10347708ee31fb23fec08582e10c820bcc6d0833d0b760b7412082511e8a27a42578fa5012e324a067c40b085502ae055840d019e266c2ef8d6d077e394c3d1837503060e4c41a4279881a0e9c2ec88330f460dd4227828508f5033e20580ab0f6a2674067854b1aca257c37686e90dde046c30b86570cda04fc13d82dd038224ea067c0ab0f6a26742ca87750ee610343518b5d022a012c4af8ee11dc63fec08585eb1276190415a82b9051225b40d982f3067a262c2dd8243129a074c15484b705ee260c03986d3027e09043088fa51ade3f6a055c0ab081a09e42b1896102360a8c0b487a3059a060c1c48393130a267c4c9898d09fa0c2c20482c3019d0a8e2b882798d462d740258279052f05a42bb8183072628da13cc6a3081a3b84086810b1fb204547718795074e17642ef899f12c224f42f58251056a0ae4369828912de01cc0d982f3130a393410bc4b705461112055c0ab081a0dd40b4818307260b343d1845d0a960e2414b8d770dde19b416e8251126624dc80a893481571034055801f0ae23b82055c5d9066615c42bd85950f2a10343518b5d1dc23b8c08a804b1ff6042c320821704f20abc0558183028231bc5a0892d00da2052055c595055e15ec06b80ab12a624bc16e86d30d0a199c03989431ade259c12c816105ea025c3454279881616541798da1067a1a1416e86670cd235bc6cc86810b3a130c6b987630eca001210bc6a3022a2d742058595081a0e9c12082511e8a0b3c49781d3057e09e42588217126a35cc04b8c9302c10cce2ec829792c6046c3bf8781081624fc14b86670cd235bc6cc86811be616747f587e48157102c15c80aa859f0ae42a886a0858719943338df91ade15ba158c2bb0aa20eea13cc40d074e18c417a831103620cec7a841f58022019c13c85df1ada104413681830f460e4c1c48103010e07d40a582b114d20b0c56242b19bc60b1c15d8ffd14c613f415842c7829629b456382c38262046c6e441f5824e26544ae811b1bc626642f581f518560ae44a582ab12d50ac60a588311ffa18b452b86af14c509e6033801104f2052c3da84ff05762b842aa8d6f0cce3e844f74279932a265c3b5876f08161ed44cc857b12ba046c342827905ba199c3348d6f1b321a0438384c3000a24e213cc251127109b61ff8409084e254404341d98c4e20c20d7c14b109a3f4a08cc4b503b1038626480a51f6e348c1f3834c81a3148c2f986cd07ca0b1a067cfa11279013e1ef81ae8023019c6da8011009e031e0308e530ac6177c3ca8411027634bc1ba806b06421172035c5630c62105a030c5df0b69013e1c785df082237d4027806107220e5c1c380870812028409d82cb028e067403f8fc70ac2156c25a806b018e0ae458b8b7515d202f40ff8209036208ea063ca3f150a272408d824f0c5101860278df5071e177c09d82cb00c2031c0a882b9071e2c341ec89a7170206741c580871f623b4a063ca3f151603444e4406195c22a3c53689ef02a2046c036813d027e102430a80871a620dfc1c58adb0cc22b1a027c38f0bbe10442ca815b0b12142c082809f009e0e441cb80bd0f3d013e1c78105013e092412f8bc916060ce2008c0671b6a00440278061081a0e9c06782d1018e0b2c2cf82af023203820a0c3a713f9038654889cd01a2290a063c2d1112221842c082b90bba2142030c04f081a0e9c0338db50022018406782d100220abc16580e1018e046615c8d9a818f15fc165813b081a095416e86671ade36641678d770a961a8c5ae8ee11dc6045402584e305120b0c0b08225045e031c04040e1881603840a881191a7226ba08cc4ab14e1038654989cf148a034608d82c280c310341d38061019f0e442f18397070e04ec165837503621174144855d1ab209b40058d6280c3) (q (ReplayFast.packedGroup 6 0x96415f8fc9036609aa0e5c00502d600440e58abf0822177c6b682e502521e8c0c1838907262af455c8aa115661a9455541cb8022294c08d8131029605ac16386b31572186c30f81331a6e1a0455e81cb10e200446ec83df07322a820e5c1310296004473b8e9110522aac559837d154105865bf80df17a905466518a1481ef13f476a4005800a00441b880f712aa36d420880110f221e4c42380c7024e2934202811d0bbe30ac1558a3b02a214242a5813b0aee080c0b089fe81ef001408d8011082203dc22b8129024e177c6b687a3020224c44b98073167104a62ef8563025103de08d80f7018e049c0cdc5df185503de09d811b00220dc415580c7024e177c57a849507b2269c59c816307160c942bb854b01ee004403689d3138a27540a88c4682c70584412807310c90586037806d13a104d674b8a7881ef1d9c42a4067848602e458d4005802200144aa897d12fe15ec510897900ce206407b8975026625ec17c838912ed04ce2f1819a81ef00444aa801100ce0e4c40c4067802215ec5108979081a102c06b81831a5a25ec13b897507160dfc4b9806712ed0016008800514a2294c205857b01ee211c1c48393073a292c5248a4f09fa130c1e787ac81ef0044528840b026a292413b8a4f0bc603dc526811d0266075c2a58163148d03de0088a490142035c1cb8a47048602e407b41358022294c1c5801114a215ec09a8a4d023a0e4452780d7148e01bc0e582af1bae030c0b0837f149505862bd84fd1cd211043078292826b0e2c09d8d2f0612004406b8a510816291c1ef806f026a045416182af039504d635185990a960ba42cd8e85063500160088005026a2adc0b0886f07120e4c1ce8ab115522aec3528399153d05860028011026a2adc08d82b1155202840eb8161153e187c3108d890c161b9c2a5816313b22aec129806d1dfd0ac600281350552046c1bf83910716004455d8ab109fa035c54f806f03960abc6eb80c3201219ec33089d8826b0aa42bd8a210f120aa42bd8a210236004409a80870142058430f89d50d0204aa09ac2a9071615ec510801107222ad454d806706fe2ab2033c30b00cd00160088005026a36d44374135827634bc18482a90236004409a8aa90142058430d8df905463d4c5588a0d09fa0e5c55d42a380222aa405080d7153e090c05c8f88826b0e2c0088391157618c406b813b0f961e5420683a70552046c54f806f03960abc17d813509fa2ac20e5c2a3084a05665a08633180d04d61c8813b081a0e9c0ad8da50676109416640058552004409d800502b2072c09a83991ea6219c17c8868826b0aa40e5857b026a36d4205801110ce21a4261859d0dda188c6e98f1310a904d66da8134839700440e58399072e21b20e5c011039636d443641cb881a046c00885e3073a0dd4432882508ba01cc15841598716050e00883930e1e0e44436863102761e5420683a7023604d443482fb10aa18ac2a58ee102b20b2c7374135802221941ef813b1a5e0c24206811b09fa0b840a183d305ea2152002c13b1a5e15ec205840d0236004400282f1039609dc09a8f53154613f417b8a7702a204f44e942f786120b841e3811b028504d6205827701ae04ec69783090022090c54b806f00ce2a8c78982af0269072e184840b00222a9c0e580a10cfa058431086250d1a1bbc2cd854b16ba0ba41a48aaf061a2a741ef89aa85e30b3c1c586310276102c3ca840d074e004417887b905ee2a6417d8a7502a204f44e842fb82b60c4217bc13b1a5e0c24206811b002213f417083d3078e050c53a82f582a237620a1c15b1bae030c0a142f1827634bc184840b0236004403782c300ce0dfc6928a7880cf046c27e82e107a620a430786111bf235bc033836885c315ec72e85bf07ce268437a42c382761e541608fc705850b3e09d8795074e00443e382cf093238bc17a8a7d0aba056c19e42cf80221f1c205879502362a7403782c31a4a29f2002c40b081a046c00883910bc60e5c1ba845d0a9611bc2cd86110dda188c0b080a10f7a1efc00289d2859b30d43198b8a8553004455f82a915720b1e1ee86ce8553004455f8011055236d443842a9827634bc184840b00221f443e7811b05522af413b8aab07162a841ef806f05862a046e9862b0c3e152c4fb8c6d16b90b0e160816d0563152c2378a188553035c20680110722178c6968aab072e28bc05080b908aa2c6a151cc2b0c662dfa14cc1b5196509ae15f82ab03a63f44694826b09ca1f546b8429796d203645f9428582b61de20d6c477035a1ab4280427b817a104c7444279868a34520e6c649039909b62028409010d09862c48bd5177616bc5ec81e705322f02121c63304c502e62068edf0172006427440e981d210c211cc44d0e09085e11c8510806b00d417841f5881a087410a81d9811a0d1a0b6c40d074e3b8c77082f305f6057409b80ce8233096c7a84117884a3442076cd3d02d900de76f80370c2502ae1658d0280cf0f9c359404f86b23452017cf851e7d00460338011009e00ba035cdb90a91013e2f1819b04da0e440438e1705ca013c03582bb10ba3ff4535406b87de0fb44cb89390486252c12d806b0a9635dc37486ef0cae19b416b82b5057225ac0e9895d0552046c7da406b9272265c2bd876d0ee237ac2bb849b093e049c4ae8981023601cc60785cf1856) (ReplayFast.packedGroup 6 0x1d2062c0c506950a8e1518b1501b62c82151c0dd01be2e4a02fc05f01a901ee0f68d0a80b7016c01d80f900f507060e08b4f038e32aa0e0c1c303822dda14ac315073d0a4e18a8302834f0c5c0d3425781b6095a147c46b096909e60ee86f0834707740d142778a56399a0d3c02d08961c9c76b8f1880f7069c03d832707b109b628d848e815311241a280a884d7119473042618ffa01bc4594217837234420fbc28707b1079e407806f1215067e2a78d651bb6380a0ccc0730ff905ee7ef890282cf077412f4159a01a34420a6cd0904f22f52055c2b90155052e72c89b282871ff445b86c9116504f644f889d05d6228a09bc11f07ba3aea084ced11d4a3702070c18318f902962038d26809f013c467891509922492027c04f020a131c48b404f898a3a3a00cc5810b061bd434d4005800a02640708019009e0344093404f8212038401b8099185604741df80111499006608480e1006e026400281dd009e049c00c8e3f17aa027c052813710920d64729404f98560474008804f14990426002809901c2046c6158127006e0344084413783ba34542d981f1026d042608d8c2b024e00640ee8e3f17aa105458581dd02d203b46598c9503e2079468a8ce30a6e1a7472f8cc3069e038e65c8182804b009463c40e18bbe00da067cc79021230f2027c1dd01da32cc2cc804f17aa184c05e404f813e02940f8804f109100de07180cf01320014008803701a2049c1478a4c81a3077407680e0806f0774008884701a2027c6158bd5023a02f4526840f006d038e0028099019e046c615812703ba03b406880e1881a05a41c9839d01fa040c0a840d183ba049c0768cb30032004471f8bd5013e059c0f8887110de0e2c1c8837f1a2a102c319886510da21a41ac900d09fa0c2c06840cf813200140678011027a03840938a4d023a178c1c980e281c304f400880cf14a629440ee85e3149e13140708393149213bc07189ad014a2f3a070c01114a215ec20581150b320ba41c980e1149104f600880cf14a629442bd8847027a293408e814d0bc6293a09ec0cf0022211c5298a510af607741d3840d0bc6067c5278631098a1d840a483a11e71033e08d80cf024e109460340cf83ba03b408d80110bc6033c0d784ef01c626b45e78cad014a065c4e940cf819e0e4c0cf81830716046c008816302b1033e1548db5023604f400c85e303ba00440cf80cf1c7e050c55d886f049a027c12f8bc2828700442bd814b0286126442a414b82360534167413d8ae21a8a071c1dd035e0662067c5e302b60774076840d074e067c31883a1019e006471f878f1dee0884162842502f5033e6088c2703b607b40f881e718362e5c0fb8c16813300140ee80110132085c52982ad0822177c0678127149a047407189550f46052c5238351181e254452440e383ba00446eb867501c6211c1cb809f148e2e6403780e91671033e0ee82ad0b12104400883a702d203b42b380cf0f46060c07e839307122924052813c819f077415685890ace03b42c883a7082200443c88793058204ec0ad8675019e211c74482951dc6027c5dd8bc10b5e0622071c011149e375c33a80c301a6211c0718a4a842f3b2400241bb8d3a0e82063c1bb1939026600281dd055a0acc08d85df1ada10442c481dd1e6602640c1812901fa040c0938b99183e07ac609409983ba177c20885891e6600440ad8675018e049c57a8c1307fa065c04c875f1049080e789809482a307740a841cb8866381a0cfc1dd0022067c05e816709de2f3c0d7c1af098a131c55441af95761324553419f83ba0e442f180bd02ce2f520ccc4ef184d059e008809f014a219a0b2ccaf17a2079466f41518f1e3b0c34e8d42827b098422e41379d8232ca002c005026700441b84005800a072c0b58011026e04cc52884110bbe35b417281290f46060c1c48a4f149a291c1c98a4b0d4a2922099c011026e04c40a5840b0266293408e87b6826715ec2058011026e1e443c9814b02d604cc0a88a4f14760afc09e811502ca18943778d770b3a152c261816d149104f609b801102a228ec098816b0266293c15f81d3081616543c9814b0d461f642cc854b0aba19046bb86e30dda34dc3118e2102ce030c04b813d04b23f247aa82171f4a06cc28b84d71e2104f60a58011108e3a4473b8a4b06fe292209bc16b0022046c09b8127027a066420885df1ada0b943d18c2b03060e241c982ab04da3ff430c8a8914f629d409a83c314ed0666098814b00222adc2d5883c827b046c098814b0022102c2bd82c70d66066430d8a7b1a6e36a471080c3027a0e3c12c8f5509ea16fc1e38dd8827b004409e89d4826f046c0a5816b002204a4101813714fe0af40cf4137825200443e58795081a0e9c08d82bf04d606bc3c38ee11dc605b41798137021a2aa4067840913b239344ff8073153d06be0948011081a27640d7840907262aa20d7c11b002227fc03981af153d067e098814b0d72067c1f086f884d70afc09480110f961e5420683a710de09ac3c38ee11dc605b41798137021a0a8c72680ce84d7060c2b88168840705ac0998795081a046c098814b0022102c2bd864b0d66066415a861b0c4a34dc6d486ef1c4235dc061854b0f0e3b847718fd9026e04346ec89ff078e0f7c2df84f5040629d41c1813484070e9c17980cf1eaa393412c816283af))) (q (ReplayFast.packedGroup 6 0x166455805900f1017608f8c7080b3016402e8d2e802b178c00a40a58aae0c446b240659bee052a00ac015002201940a185d9124e029420f86750022177c4928da511c2108c07381411241029603280150022176449385df02de249200ac065082e0292009c0790026005402c8778814b178c47f407d9ac2098a032c5df0bb20194052807d058e0abc33a801111520e4c1c4842a858f004449488a707120e4c48e8917058e19d447942c789fa004415c8581079e199470588bc82970b5c29f8d9e80cb17642ef82af014a004403e814300ca052c45388111bae095406189af0cd6182c072414b82860294157801102960ddc4098255078a26bc163891886ef029400883c706a21f6c19e8f130dde0ddc45b42c78692199a052c0a507ba0f92052c07d02860f7439987371136176448180a511ae039c47e816b11f2090c17c88fb02763d4a0b5c40d11560e9c1c58c29058e01e2052c393014901f62ec807d086201f41c2816b07260dec2198399085910ce20384c302620aec7bf438580fa0e14218c5df028b00440a28928883f177c157438580fa05ac0a1814b869a0e2c03f407d8bbe050c20f841711ae176448180e711fa0e9c20688ab029610c447c82f911f61bcc1c2807c88630e2c20688ab074e400a0a5c5d91206039c0a588fc885b004448c88bf121e130c128848906923e62215c011113e1f6c450441f9202105e2ec800484c7166413183231a5d102e4bc8011114510260088898880b2154008880287ff206400887fa87db25cc008889c87d3219400888068033055c00c4135950229dc09a83cf14f10f962ef890087c7094c1f0c4890cfe19820ddc3a70375050e2ec842502860f7448188d70bc623fc2ef82af120215ec51088fd07c20e4c1c488f905f223ea1f0c8d70bbe24042bd8a2111fa23fc1f0814b900a04c41f188fb06fe0e0c47c88f702960cf21f1c6c905f223dc1c588f887c3369444d43dd8bb202620cfc0711689029647c89030712130c052857b11f605ec20f4143833e0e4c0a143bb898a092c7e783bb1af905be008874f0e960ef447041438bb2067c0a1816f002222a4409838b06fe243c364891e82df050c0b78595055e067c2f180110bb2204c4938255078b00446eb80c305ba19ac305838b0f56243a0a1c3dd078a05bc0cf801102861c0437e87fb05da20020a1c18306fe0e2c00882550aea050c03682d9168a122444e43dd878a05bc0cf83c78af616541578011143604ec1608fc707ba200451083c7071d0f762ca82af1bae030c160813b1f8e286c008837f0ae226bc0b686650cce3c9424988dd030a246a1e3c57102d90f160b78595055e00442f1874f0e96238441b83bd85da22921ddc3e31ef90e86008824b04aa1ffa1a3c01104a209543fe419f8bb205bc2ca80110bc60d1c157819f0cea0e8447288a9076624621a4cd99005e0d221d9c0110262285c4918011005e199c7d088be87430dec1b7c33d0dde19b40088fa11c06224a0cfc0110e9e1d2c49388e1122a101c33a819f11490d1e0b785d90b2a0abc1b7834d00220d441d083490dda1bbc353866d135e0d1c40043a182de17642ca82af06de0d341a8802f0cce0df67d08011135e1ff21a8c011123220244d786651bae3c4c0618f2512210d26008833d1e7e23942ab8922805f130c6cc802f06910d36008837b080e130c1dd813106fa0e841a8834d142e248a1a6c4c306fa101c1d089af0cca37e41a88255026200441d98383123e0d3419a83c51ec50eee00888a90ff60cf46ed89ae8767130c203801102620df41d0825506a20d341ef890e8743004440987010dfa067a1bec01111ca0d44400434d9c320b7408a8667069a16621bdc01112321d0439f889f05da236a1b7c16f0b2a0abc00885e311c224541b7883711490dbe20385d90022249c3a5874f033d0d462bd8255057604c46be882b07c63ea21a6c2e906931a1c6cc88c485370a6c32f4347830a0e3a176c2bb05d90cfe0618f24867b130c05243399056130c3338d9901490bb60cf83e309fd05be2ef80110bc624942ec8929028a229c0b7801105da19d440842ed80221764494825505ba19946eb80c31e4a034c48e416f8022249449488f3002205bc40883890726247448b89df0dee1a641da8399121905be2c082b9002209544158d9f107219a41e984fd0d0226cc48e83831219051615d813100221d543a98f4113620b5c1e3856b0ada0f8c1f383e902a6055433286670cd2173c69b8e6b02de1a1c3408f9d123a13dc0a2805100520e0c1bf8689121a0bb448b433391ea3a34476431b8802132a188cd8d07650c0e15d811f09fe0fa42e742fb880e021a16cc13105760b6433486810cee3d02178c4e505e10bde5f881e517cd0bd658a8b6503ca2d3a01fc03f03490bce2ae857683d72bf458081eb15d90bc678384d301790b966558bcd03ca336a167cc0b174507c60f88bd4838307046508b69038a33b2151c2cf16810a5e151829685c32fe40f18bf085bf02340fd8e9c859f2e8c06c8bde859b203c008886c858f017416f402780a6009a161c22917f50af64eb801111750ac60368fb2855311d4226848d1dba1942088c111055206e40df8b4e855332ac5bb81b7199102a604180d901510a5e14b8bc2851f01bc48741438286224a06ac18d051d0246048805f81aa017c6a54027804e) (q (ReplayFast.packedGroup 6 0x1946b6818302760ab447f8119002a0ad406988b100fe138c0bf825316722dbc0918d1f0416012c04d40bd87060b1c47d88b1079e01b438c4065822a0efc1d140638b2a005415581890b6a04141c188fd080205f2030c05d005e046403082cd1ada00540c18063080a0ae42c0813b05961ff41a38b0d00ca179c1ec807310160c341f440639ada165400a82ab0b6a200408283a1071e049c263811f186617942d78ca70aed0186030802f00ba0464009801500c602f40728e530ac60efc025848a81cb246c4778383057216040728908817b02f41c18147134a047c47482b90601051e46c816b11a902f647688dd00f30ae42c0811f0b9d018e2ca8013002a0aac05e81050146092442040618026017401783671ada060c08c801500c60e9c2b183bf00c20454156814702f615e42e74063805e01746b68183024e018c49082550bce0b744778665067e375a031c119005e017400983671ada060c2ca801500c60aac03c811f15ea051c16b85cf0cca16041e888f0828f0ae4478813b135e0f6433283091bf20cca03cc8e10bfa2352031c401017a041405180791732047c470405d805e0e1c031891f072e243c409811911ca01bc1ef89a51246158c02e4063805e35b40c183970232018c40288f700de051c0c4c8f700260054155806103ce23f2031c02f1ada060c1cb811900c60fa40c48405057216043fe807300c906260308801071e066422c4063805e35b41cb81190306018c0c4806f028f0ab426f8387072e104400980150276051c03f85610ab6158c73d8aeb1706026c0d882eb03fe08243a382cb0b19062647482b90b020d0c032416981462c6a031c3870822165400980150b120aac0ad80bd020a028c577829b1e66018a052c407014903161ef82e8813b0ae419c409b97062c6c1a28b8880c7028c124851317762f0429b8188805f046400a802f1026240c494809d124e026c0c18063115102761a483b6813700bc48182af1026375c0618397117e0274487406382d2248c1cb8387051e243c062891e805f04640098015005e201448082af11ae039c47e8169081a060c0ad806311fe16ec26182f911f60e0c47b82430e19018e00a890111ae039c47e8169030620140098397070e23dc121806f081a0e9c009801502760dd40d888b10c7a11745b18b570ae606e45c3402f80260054017818300c6026c0a2c925028a229a04dc34d02dd018e0b4839700fe1c4c04d8b49190e0ac40ce806d01ce2002017c11900c60abc6eb80c3005e204416687fd067a376c7d0402f835622ec45e802f013506ae1278b60813722b445e80e71171018e1578013002a026c400881101ce04ec6eb838f1a5e0e5c3fe807f074e103431e806307d201cc1c38b5706d62e1c17780b983722d8a04dc2b3055e04640ad81dd0516004c00a813b1bae0e5c03f834315d60f64031833b081a02e431e838705362c6c5ab81b106262d9c04d836b16c611c45c381b903550cee57582c11bae04ec1c3833a868701b4130433b87b206c403182890ba60c4c2178ea2862315ec2c088f2860316042e7411982321044009801510122464180890500de236c1888e530ac6090c7718d47171a2dcc1388b568623021c093811f00fe2ce2180c013101223e42088015072e0e0c48a891104aa179c47585890556236c45a8f3304be151c4644119802a004c180808702d20e9c47c82af0566060c1a889150276375c1608397070e34bc0d8837902310c0600989171232039c46d42fb86161b6a174c401023e0bac30e887485a70c2c73f8e430d320f4c37b8e1c858f0e5c1c1814a83cf0bac03780d706e2028c0f38e3706022e0a0f3c06f05d62c6c7148bd682fb23fc03c88fa80bb2d7435182e9022a01747dc417b874e104477086a30b62002c26a8502805f00bc1db40138726004a0b6c91d00222ac2096cabb00222492089c97d0022229a072c06f00c9004e00a840f084e060c0be8099002501766ff813e8027004c402838b11ee0dfc47d839111fe05ec1f188b08027005400980e5081e109c0c1837f071604ec02e82ad025a243c409828f04aa05b4334860905a61eac15a80c302fe0fd41fd81b10f92044c144416d93ee1a042e38fbd027d04b6096880b080a277c15c8d9c825b04b448388ed02d701bc15c858100c904b612a84fd025a23a44d7841d115d04b615c894480bb16541bf838b0bc20d4c6eb81050742030c02e890f10260a3c7de834280bb01744058f250cca3eaa02ec94711ba241c48d8f4300de0172072c391124e0e44470838b03ce0dfc166840f084e060c09d80e511e20ae416588e103ce04b449083a70ac606c4468412d875e047c093807f165d03961c58391121616542f083531bae041449080c30492047c1a1401381320054207842703060abc0ad837f003a0e441c5801301ca240c0bd890111ee1ccc40288d700de039c47e83a702d604ec19d8b8a81cb0abc1bf8dd70186039440588131e4a19941be40e5855e375c061837f071609541e28255025a05b403780e50c0a182c734866b1f4222da0b6c907083222ca096c90d123a10a43d54013881e109c0c1837f003a0e441c5874d124a079c4708ef1058204ec49083a7002605b40d885730aba22ec0968b63170e06e45ab426389122cca0a5c17b11fd004e0ad840f1156004a0a1c40305f501e619a84fd090d) (ReplayFast.packedGroup 6 0x35c3cd434d873a00441cb83e90bc6004c03f8f650ff9097e00981930b6637ac2c2825e8697097c10d85b681b70d2c06d805c843b1e3c10e4349806e240a1a1c0d702c600441a1434595fa2c1c0f68b0085832de45b481ed169d0a0e65a831716a9029e0538bb484fb09fc13e823a847f0a0c11f420984122a8a141c28304790aae46a80111475077622884ce83370b04153411988960c5c08c414185560ab40cd8013081a004401081dd01ae15c445d81410f0a3b8c0368b7d0c822dc41388b4e83bb035c45d81410fcd06762ef819c839707741dc413983ba072a00ec1dd003901360ee804c80fb04e403e412f825e01f219fc1dd1cad06ee0ee81ba8677077471f427783ba09da027c1dd009d09ee0ee827a83af075c03e40ed83ba03b2035c06b00f907d60fa807c815f02bc03e418b831601f219cc7d700f90cde3ea807c866707747eb431f83ba172a00dc1dd00350c6e0ee833681d30774074409383ba024a123c1dd048d05ce0ee8172861b07744de430b83ba0d52181c1dd0a610c060ee84ba85f73d5403e42f183ba3b3a177c1dd086d02ee0ee80ba85d3077479542e383ba3b0216bc4d700f90b3626a807c8423084403e4207840e01f20fdc1fb00f90836106807c8403080403e40b5816a01f20fec1fd00f907e60fc807c83ab075403e425b84b601f2163c4e100f90ad60ee84ee8567077427840bf83ba02fa10ec21d00f90ac626d807c8427084c03e42af83ba13aa056c0ad00f902c6058807c8553139c03e419b855204b415780130042049c08f819a85530abc154857b144200820cec40d00260efc2b18e530a1a064c2d9804b0b0e0d64745819d0d8106ae0d5807c82a30544345807c855f24840088ab4855b0b3415580110e961d3c49382ad025a00846da83bc855b004400984110bbe12541cc8393114a242c48a8021002235a406288f11242162423e40b3816601f2155c00511fd0aa655e8011124d0a6e285807c851f0afc08341df8e5e2c040ef8afc836331e461e81ed18c5003e00781b08357003c0d5419d801e0672142c00f05e109b600784d884d7003c74a41d7801e075a035c00f00d502be00780ae84c7003c142425f801e134212cc00f0dbd086e0078db88433003c222407b995601ec67641d383a601f210ac9750022227a105c315094107fe5ed8bd707622e620e8cce718320ec46724193802636aa0bec4df00f904ce008872c823713ec03e401f8a6e02aa006c1ff0026063400f800d0326048c08d41258f9e00443ab411ba01e15c46104105842a0e9403e40778cd21a043328da91a6e20c42f78e048043293c00888e0803b3bb469f804501dd005e12c807c801f1a4400783870039003e00b800f00421e5439540218022046c3c940178e060044388400f803a003c010843d086a005c03b81050ea21c8c03687950706049439e84a104c5041600b800f00ee00443c6806d003a0b8c00780210f2a0e0c09287bb16620dfc35a40ef8afa086403e40c78402283a055c21b1dee01f204dc2bb0af613f418585c30c5e1bdc1f3869906d102060be80c680fb04cc04088cb020a1654009807d07320e741c988c7119e13bc02788c90136234c2ec8d148137041417c84fd0dba082a040c38900fb04142ca807d070e0dfc277804f02d501f63ff807d112a232c0c186c903a101f61b887ff04d601f42f18fe904be026a03ec013020a0dc43da88d30156230c2bd8dd702761ffc0408fe9118201b467a8a2116fe082c077807d00fd09ae1b888cb03a209ac2f188cf0742176446788d309fa0f84040426b8fd2234c13588cf1abe34b2135c10506e2232c1d0880d170a2322105c37100222332104c011122107fe3c880110e5107c63c580110e4106de5c381b719a5079e49880111125072668a81f1196506c61f98e091b7106ae6dc8ee4834f155c08f85a0833b3fcc27240c7834e067466280c6834f06745ab81b516c506765b78cc5194904be1ac812e8333246449384c31251062603887de82fb15d4347417b81ae0d0a0b7c1b90551045e009811682d7004c79c40d1802603420a7c1c7034d051e224826c828b0d84135413d87be17d2035c01300d504a6129831e823306fc2e441078026366a072c0131e7902f60de81068137004c79d4099915200444bf4065802223d2031cabf002224a2030c48900e60722017c40707d50056175840105f5004e3da8099002600bc03084950732005448c88a9121e239406281291245005601780610712005424a84111c2e0e64009806311f2226c47b814b11f60f7c73986970d02235c0328e0480c701846b6802f02060e2424a8399002a104470b801302521c4c0098063024e165400980150136039418180bd11c22374082801905562352072c921129e246a05ec30311b22384175824b19f1026e44b840b027a047c6174063913e236c181808680c300bc03089290136249c0098919120636d445483b311c90186017801300c223e4480857b073a23fc46b8a2111fa0be41c488fa80c3004c0308063013605141b7816e81370e74017406386f6245a030cdb5005d01761ed831a805f0184481802f00ba249c4098063029e01b445f4063822a0efc7de406180ba0184402802f1ada046400a818300c6239c2c088d700ca02f447b806f013601fc1658b808137201447b806f00260174017839f11ae)))) (q (q (ReplayFast.packedGroup 6 0x37bc0758013192a010c2c5808d017e011c0a78dee8087004c1638c950b1604e4021829d0181010e00980210b5231ec021900e83231ed40c84161802614e40b08cf48363004c0d841cb80260a6467a41b580263c1467681b5195506c610b8cb2832f004c5de81e9197d064e3da825c83230d3412e416786b6011c19f40c780263252021c01305c6010c2b88c9480870b8c2318043018e059c2d185ad03260c6c0c883328327059c2d18d53075a04341ab416780260b8c0b38192818f031c00982e3032715c42c540c78086059c26e80c68323004c1d581df032212cc10c416788c612cc15782b3011a0e5419d414f802614cc295852f01f2342467a8bfb1a22345c0a78b7e8273004c58540ed80260b845f940e3802631da012c0130049034600983ca819f004c06740bb802631f2054c0130361029e0098362807b043c01e40318062029a049c7b5000900be1ad80470175009e01787b5001e02540028067004e0e241c980d7055a004c0278cad032e024645a88b7117a1f6c45f4027801e0254017809100260d7c1c98279043e099c0278ccb16f22f3c6838d0b037e009a048c7b5001e025406b82ad000a004c10e80ed0726013c0338cef04960d2448088fd11f202941cc88f6805f00bc17b800f012a1ed40098141009e0994677402f8026024c3da802f000a0dfc207809506be0d941f883f9028209e41338265084a004c0e58179012202a2017c02f039209e42bb409385ee0872017c01305ee3bd410e400f805e177c6b68095001a004c04985b3032615dc25986e1001e088c09d89508127003404a802f01a2177c6b6801301260dbc004831f053e0872049c561001a025401780d11ada104400984b30b46088c1c9834f02ce3bbc0f580e3012503462ef808d01a20c042b084b306ba088a068c5df002616cc0c9835d0dc20c6c10d402f805e0a7c6b6402f8bbe004c01740958026034409c8095003e178c18540958272003400985e301a2097c2b084110ab60d2c24b8387073a1b1c1c8809506a614dc2d1837103d60ff4049815b030504e606886c707220c32068c17307220b5409c83710bc6004c1ba81f506ee3fbc0688dee86ef178c297857686eb0e4416a85e309661b8415942d586e20e7400982d504390dc62f182791dea15da1b7c5df06010abe23182ae8603004c2088300855f12cc15741c9802607221b1c36319e90a7e08182f68183030414f8356853b0fec1fa83ef053a024a1b5cd830c850b4662786930a360b4462140278896009a1b4c3b1071d0d8e1b1836780262f521b1c1ef002634521aacd1303da32ba026c4130099009e18b802686a705cc2af425984b20a2217bc17302cd09be67081e517a5000e001803884cb0934125825c835f0d7415a404f835e0044027425d800a201212dc1510b4a08720b9c25b04de16a413282210026097417b81731bae060c5a0839702c505ce132826f02e6096a132c2650bc60bec12d426196fe058e1a1816307d20044039826086a3011419f43018b6e1624180426f84ca178c29b826e85f7004c2e842f7872e01fa16ac3911bdd0b460e281b916bd09961c88264856f0ec4043426f8026072412d426584ba37bc12d4243997632740df8b568257047c095402788ea124418b86bd0d7e19cc2fd85a70146009a054cb69178633bc6768bf3015233aa0f0c4b9095a04120ebcb0515fa09bc57941698022004c3da87fd10260ae41a68d03101e15d41a38d0105aa122433283e91b520e0c4ef880a82af14bc0b440cd8c82004c06684bd019a3c3457c84250aed033600983d5019a0cc2084cf4911f903362ba8b0a8143305c0f28c1081370bdc5c9401f803e07d2033c01911ad00be017858a80bb0d746f740578a7a14bc10e4021803200842ed800511ad00861c383970032291c52588d700420e4452480a101ae01bc02e8067149900861ce8020805f0f2c75c81e08043211c00cc01105a2225c04d82ab02ae0adc1218021005e200400c80571f16145466888dc813735e400c402f803200bc2768020805f0064008802f1bc6238a017c0110136006428a88dd05a2225c00985d91af20e4c15588db02ae2c24017409b84ca006600c80110486008447282d1112e026c1b6838311b9026e00880190732200200cc01900222004008824300422394168889704aa083c46a82bb051d0066008801911c6090c01082d1112e239415d809b09ea13f446e80cd0702236c09881090776235400b82fa8137004446c801111ca0064471857b05a2225c15d85c30dea36641218021067a236c1bf809b11b900660088243004223941688897001a0d4446e836d09fa200473586cb1ada06741c980f311be236c00c8f9b03ae23521a8c38908ae0b46121802100220b4447283511b6a200412a8dd701863c4c46e88ad1e4a0d8a1a8c2d100220aac47285810572090c0108db510020954165813b06a205fc1fa883905b613f4332866911ba36a43408a130b8205ec34f4351855600444728243004236d4400825501a6179c46e4243802600441cb83910bc60d3446c80d701b6090c2e64059881a0162109d00b03e90466016811883eb3b0c1094169802607d206dc397069a178c1c8835101b6035c1a1807f16de096c6f7816881b70d341cb838706a2093c00888b3116e0d0c06d88b886a30d341cb85e30722004c008890500de) (q (ReplayFast.packedGroup 6 0x17e02b8011121a23a402b82b900221ce439d802b06660b2c03382ed07d9016603682d8805700ac02b801100b20a3c474402b80ae0aec1f681810055016602b80110572019c6b4807907da24240c0805905960fa41a1830c80b71e0c00440578f6a001447b402b82c601fc015403b85760cca015c289004310940f54013824e2ce2004c0130b7a00140044013801200443da89da8013002445881f10f6a177c45f8013057a067445c803b116a100401088b307060e6445b87fd068e13f41b683350bce224c243802a8077004c15e87b5116222fc00485df06fe0e4c45b87fd068e0db408885e711260bdc015c29b115d008618a834105d60f441d040138012177c0f8839705ce0e4445983d1117222d417583a080131ed401580b5117a22c445f82b9001222dc0098391069a178c45a819b079a0b2c449400980420e1c00440219162035c1a6802080571ed401088b10f6a22fc01582bb117a0e441a68397116a22cc1698387116d00ae44987b50cea0004004402180120e24009c0090726024415e40098026002445a82bd11620d1c3fe88bf116e0db444980211bae030c79286050f560e2c4594021916222fc45b85e70169004e004837f1169002615e88b1068e22fc45e880d116e002406981e70576083c14788ae80130af445887fd117e22f41bf88b50012027405a40099162375c15f81e70576041a003c1b5059e070c1de40018bc60e44000800700ae00040038173004200240098011093e00ac04b802113a2274c04a803b0242275201dc40d16ba14bc1ce81d9066d0026000800702e6002401d84ed117e22d424f88b3092e126c010800d012a01ac1a688bd01ae02940ab88b88077001c00081730042004e0e582170ae609fc1e740098002127c47b88b1092e126c0038173001a01cc021852f020a075410c83ab03d600ec8014001800e05cc0218009000e05cc28c811104460d8c0e18013021e0004295814e8013001c0044001889a194c35d86bd0c8e18d478d800116a5004e226820106ce08e40b7863b042e1aac1188653029d00261118363089a05cc0888519020a15041188233042e02f40ee400787d605cc00380090a82146400980ef008a0694320844701de04e4088816b021e088c1d084a900be085c02d823703d607740e380dd016d017e23a81bd06d5004e0fd8231046604441118367042e095c0ee40098012001c0b98f0d0c8218343d9816107420d242b9801303be0e541b44009800e0fac0b9800d0012126c24b83390c821ecc0ea83c10aba0862004c00702e6150417980d50aed001e1f5817d058e14bc2bb8fef08760ac471e8173070e07f41cb8f6b000e002418983d9050e14ac1ce823d047605dc02f42c787d60b1c20683970c790fae2d4817308c2029a1f3c11101be0d9a1f2c23102090abe06381f5043a16941574043808604440bfc17f06c50ade0b582230a36053a0a6cbd917fe03645c4401383be0e841a482b70026053200fc013003d05960098164854b004c15241d78026075a050c01301410d16009834486ab004c1aa425b8026096a137c01304dd078600981e085cb004c17240578026015a17ac01305e90b0600982c082b3004c0ac418b8026062a03dc01300f50076009801c8357004c0d5407d802601f2097c013025d070600981c0852f004c14b42a380260a8a1f1c0130e910ce60098338866f004c19b43dd802617a20a8c01302a1084e0098212839f004c0e740ef802603ba1edc01314090b9e00982e687ab004c60543d38026403a10ec01304390f460098f768543004c15043cf802631ea0fac01303e90f2e0098d32878f004c35843c580262ef21dec013192d0eee0098bcc8773004c66443b7802632aa1d9c01319990ec60098bca874b004c5fa43a1802634221cfc01319b10e160098cea8703004c63a437d802634121bdc013198d0de600985b886ef004c2d94375802616da1b8c01319e10dbe0098b7a86cb004c6864363802632ca1aec013195102ae00980aa86af004c61e4105802604121a9c013172d0d3e0098cfa8697004c5804349802630aa19fc01316590cce0098c72854f004c153431f802633a2186c01316e90c2e0098b768603004c67642e38026343a170c01319e50b560098cb0859f004c66042c380263282159c01317450ab60098c24853f004c5f7429d8026313214cc01318c50a260098b4084cf004c5b4426580262fda130c01317cd097e0098b9284bb004c66d424b80263382115c01316c908a60098bf28447004c68842178026333a0f5c01316fd077e0098d1883bb004c5fd417f83da05aa08dc4c502d504460098cf48137004c04d40eb802603aa070c013022102ce00980e10166046c0fa8103059d046e00980e106ba03fc08240e1802602cc070835d05ee0412070c01301660bdc0fa40c180263bf2059c5df016502d64e28011115d02ce00982a90182046c05580b501660e2c070813b02fe392413040e1802603820cdc0131a05030600982a90bbe02ac2d9838b0182184c73a8341002604141158595021e053c0cd816b08a61b0c3238d570585066e2ca8cb7197a077436186471aae08a45f6414f8026345a087c01319c504360098af881d7056c0cd40c180260aa405580c1016a048a060c013021a0aa4087810b020a02ac0598d6d03060b2c71882250511010e0098c950086) (ReplayFast.packedGroup 6 0x4b448087b500c60db4089825509fa00a46d288f305720b2c77c8c81045a3192021c043009b0e2400c4043825a1ed40318029107e044c480825505b20e0c0bd4035870600aa014c0350226060c01487b500c500a648080d7069a04b43aa87530576010c7ce883102a6055402f828d05b20b6c27e805100ee032401484a68087240415d8d370cca017c16d4035808624040c08dd702b600640618f13078e05b40318035128e04b201ac90107220e5c06d8917005610340378c9b006a1a5a021c7b5120223cc0318311008635a408940438572060402d8018804f075401340358d020dcc728813e805f2edc5c7875b1761009e0f081f5020a009c11f808901d20b5a013c02703c208fc13e82a103ea04140048081016e08d40e783cf0555009e2b980e4803b01340b5401b80360bdc00e80ff003500961458f70803b002401380250966007400d82f7043e03841c98302804b00940178035003a026c06c80190036040c1ea4035803603d417b402580360094016c0d705ed009600d80250031009e00e80270155009608182b2803b010c00d8241032a00d425f804f03e6193c366802f004a0f14029801d076200b406b80f504be09e41dd80d5062e06fc03a85f709e63c54292404f805e00940278279003a006c17b80d701ea0e94132858f053d013e01780250036036400c82790206013c14e80d9063a038a027c01b003200740274035804a00bc00e801b02d600d413c8055009e0bda02ac05507620dec1be805d01ae0c7202ac2f701ae040c02a80e30b1e0a7202ac3bb00aa0f1202ec01901b208841d2404f820603ba01ac01b02d600d417b805d0726040c6b6804e80bb14ec17d4035803a05ac02e8025032e00bc02a803480bb0ec40f4839e804b006c10f82f70b52040c012403584ba07a41dd402f80360bdc00d81030511007600d82f7003603fc1af801d0036040c067401d805e007401a804980960efa01ac043006a0e647454035805e00d400e846505fa068c059402f805e0d6415a404385ee006a01ac465003600bc1ac8e5e803b119400e835905fd0076017801d08ca006c1ac83291d7a39b401a82f70036040c1ab40358036397c13b803506a60e6400d8e5f05ca0bd40e282b5008608941e281870c7e030431a85a50c9a09ba021c01905461094060403582ca0b9423982f5056a0c5405081e5006a092c2d280c0806b0714226864d0a6a18ea017c1730035007600d83610a6e006c15a831b05e20bbc07f8284803700740178043008e0d842328307003602fc045808f006a0ad418d821b0ad100d600e802f008605141b0839b00690116198802a8087010c022802f003a03f46b681ae808b010c017806b0091010e017805d003900d62998120805f00bc022801d006a0ba403e802b0716010c6f7801c808b010c00e835b1bdd00be00e803505d2010c00c80af02ce0d6c01780ed01ba03aa01ac043003205ac00e82c1020a00bc01a824d048a07b406e80af04c208cc1aa84a5045e0ef402981ad0b7a05fc29c8140806b041400e80a304620dc4021802f070a0b0c046816b06761e84022807d00f6070401a8146808b010c05182c1068a00640048071050e0c940154043808a0e5400e809f00863ba40684045808a0e641c980a6808b007407e8045072602fc04682e90209011600e80450151029e015816b003a025c0538ee91a8e041c03e40a782d6007403d8521016a044204fc0b5003b00740b5809f07260e7402785df014d0076063801d03e9031e066809f01be031a072c1c10011037e1c985df0569031e066809f0726322c06340cd813e14cc1cd81190056010c6a3806a813f006404f83e70032027c21280e501be0aca051c0810011027e1338f87019a0924126809f014605ac47c88ff02330d642978533023102be057813881d705ac16081e3075208aa057c0d71bde01741c6816b005607b40f180eb015d04e606b82468243006408881eb008603741a881dc82330e340ac802a821f0384004410783c6148412e404d809a0dc4290836481df0a240718317070101f6133807d060103ae07582df045503ae16f825d062e0e7a06ac3b102320eea066c26703de3e1a05ec881043a118c01d40b581fa02d205bceb90aea070205ac0b501f20a2205ac0ff053200240e3857501c502be160807b062e0d72052c1bf059d01f618b8384800f06d400383b880d714bc035404d8a3a146c1804049873600aa01dc21d1ed207d200cc193009a004415f87b5102600641ff8183007500660088049071e0064093811f01ce0d242ef881080930124026c0b50809012605b815b0322025c20680110dfe0b141bf880b0592204c27e804d0b1202f403e813b1bae09a413180af019a22ac0ed8049014a058c1b7404d82b610340c882a5031603ac13d8ee31bae013411082ae817b064404b840d002220440dd811a816f02dc0c88097002220240ad840d017903360ad8191012e103400886ff071620240ce80bd8b76015c40840b7858a056c20683a70b120ff410182a6816b35a41ff82cb02d10296119822d03e902764bb80111141025e3da8140812b1a3c0044091874e03346a2407f8a1e0f0c28d831880f323b40088a7880e70e2c015406b8a66056202fc2510011015e261816a8057015c01580110f6a243a015c02b1ada015c02f802b1b4a0fb415d82bf0665))) (q (ReplayFast.packedGroup 6 0x200cc019000101de03b800080bf008402f406b804201aa014c021005102860008021014100ee00080210075043615b800080ff01fc000410b827a000204fc021013e000204bc097000104260c4800081270084049800080c30184000409181220002083c71500010416010814282070cf400040f781ee0002080cfa10001022e0008021011503fe330800081fb0be400040fb8b260002044c0210112000207cce6b000101a6000802100d101960108065000103d600080210eb1016e010805b000103ce00080211c6903b6768800081d70ed400040e98a3e0002071c25300010386128800081ab13f400040d389f20002068c4c30001033601086c50001021e01080868193008410440c18a46000205ec525000102ee2448000815b008406840ab8a4e0002054c529000101be010806e814f008410a40738042000404f811a80b316042bd805880e3093c004402d8cda00ae4448008804301cc004802d01a6033400cc019001201c40f584250aea0064015401180420042051c5190415028628c80bc8077146401d409f8a3202a204bc51901d9024e28c80ea81231464074408b8a3216ea044c51907ad01d66ea801080d314647b340658a323d6a02dc5191eb9012e789801080930574008402d805a03341c880730126025a016c0cd003201ca015c0090912067a00fc1c9005a02ea00ec1b1042d002e004801f001600ac0488641003a0384021c22707c900760058043012e0074212801f0056024432082d1003a1094086800b011207da023c3ad0bbe00842bb80670a8a075a00fc00b005602443208009003e177c02d85df014e063c0d9826c803f002c021804f00e600ac0488641003e0834070822507ba1094151404181a2036c40680c6804335b4056879c803f119401d8047060e3c5c045840d0b750076004800b0056024432083dc80273694008400b8c82007400f8097008204bc014800b0026087408280b101aa0324010400b803a1904020812f003e10442328293013e002c023804b03ea1a8c12d806700ea0f4a020c01d0082119405182930092027a020c01d008201a40324041802e010400e800900e2177c0f5401f803a19041c880a1018205cc009401d8c82007404b8391018202ac00982b10a5e0a4c0238041003e02541178296815700740694013843a04140238012804302541188170803b14643208021019a0074149809f008e103400b8150803b1904232845f002e0874082801d016e014e11880948043014c004848900e2008405581eb0aea0c2a055c00909120cb4071402180420cb408b40538c820d641ad812f0156002403882210032014a078c0c701a20be406d40ef84461484088409384a601c4133405d801a0172018c0930061019e049806681db024c08440eb81260662074c0930295039e0498fbc81bf024c6a640dd81261cca06dc09311f50366049891a81af024c49140d1812623e2067c09311f9031e04989028137024c39a408d81261cc203cc093113501de08d800480eb074c2a2406988d2158c04d40658bbe0dda031cd6d0009016600880ad000900de0e98010805b00b40634013811a3c5a008c0d70002004c12a87b500ca036c031803700ee016401a807906da203403a80050276177c05780110556049c08f8af51672023c1ec40598012004c3da806501ae000412a80370a32033c03b80db00b2122403a80690daa14a425f84c301a220fc002842507b501a630b8683079100de06b8001002609543da806500e60dfc03c84fd07c20022009c0d701b6018c4738037000a177c05780110012047403480730032004a034c00104a6239c08e87b501b6146403b81291dfe00d43028607026a35bc03440378f6a00dc47340d78f6a019400080d901ba001406f80d70021037e06c80dd0f6a019406f82aa81bb02e46b640d981b61ed403280d900220aac093811f01be177c59c40db8002037400880db0556047c02780cd009a01dc03f807881bf039c00240dd81b2036e036800881b31ed40008063015e001406b8064816b02cc05a40018002025a008c8ef002229ea06bc04d019a01e417c807681ab033451b40b5816a3be2069c173012d0166127805881a3034c71840cf81ae0a5200cc0d70e89005e00b8018819b0e4c00c40cb81e60062064c0fd0031031e07d801881830e7400c40bf81e2006205cc101003102de07c8018816b032c00c40b383020062058c0b1003100de2ca8036815f0b9c0ce40ad801e0a6a054c00f0569029e00782cc8147003c15440a1801e05f204fc31505fd026e18a830480570ca40154091865600aa047c32700550226190802a81030cbc015407b861e00aa03bca77002223aa03ac40912c901be5558011123101960328a8080d71ef4008873e80c704cc3d4405f8f7e00443a0405d801e06aa02dc243036e071405c40559ada0e240c1405380420a8a027c02b07320062021c397005500a63ae8043001e013c01480ad0ac610541d3800d00820de4801832303ee1c5c1408258805300a4021804f001e005c10e404f9c66057c1df40438656369a014c00f005207f410882070082084a014cd47008211b436c8e6d0122158c0c683790f0e086c091810b1c5d00163da80051202010c0148e6501b5010e014804f0032010c2ac81128087010c0b6812d0f6a018c27e890105220022027c04302da) (q (ReplayFast.packedGroup 6 0x1c08f80668003003c00280030016394c000800d01b1000600a80010cf603fc00440158006004c00787b50016026472980d7001b00340334005800a0132009c00501690046002804e800f01fc003400d818a001a000c0f90001001600880018006000406385d50002141c06340018b7a004c04880db0002000c00384110612283434a849301ba177c05780cf000a12fc1bb854b026e019a002c007061228346fc86cb01820054242802c80030034212800d000a032c3ce8175141600040044005800e004c06d800d001200042bc83fb020e19ec07f804f1c621e72000c0070026036c000804f01d627ec07f4001800e0034210801301b616f4048879d0032038c02c8001020e0014365804106e9004e00380dd009a00d400b80cf002619f42498eb70746019a009c3df0025005e05780028027001c06782eb02120022006c00d00f216f46b680050af6019c003840701a204c403981a70016033c5ae859901e2152c08a8035009a165c72c8828801b20fc009858101b6001c19a841b02f23be40a480c301ee1a5426080cf01fa018a003c0ad001a001c031400d801a001c01080b2801b029c0088131000e001402a80090192042c02740078b2a000e001800700ee002a000c7b5009e00d40718000800f000c002801d000a000c006816b01a2001c5ae8086800f0ebc0938005001a002407083e3002201cc00b4003800a003404f801f0046000c2338207000e3dd432083c10012025c00d827f007e099c05283008037025c03387a104e60c7a003c55700cd000e003801b005e006c04f81f5006e000c011801f00ca019c1e5802500620eda00dc01b000f000c25f80050052004400480e301521b346cc87b50206031a001c067000a007c2ab800301d2008c006802b0072001c04f80170585001e2ab803904ea09c4013800700361e82013c01b063d001e01e827f021d000e015800d000a007c00180670aae00e2001c01b001a001400f8023004e027c100803b088e1194033809f0402155c01c800300660eec18083b706ca0384119800704c900e6008803396ba033a018c271069d00be01180b701c9009e0fa802700cd00ae04f800a804f001400f8557013e003401380cf00162d72013c005003e155c04f84bf001a00440588027081a1a8c7fd808a804f1ed408280d71a4e1bbc336809705b9008e04f80890046016c07a802680470224256844308b601a404f8005014615d413580230482005c00880350001008e0348089096612b4221845b0aea09ac00484a3003e027c002800d00761ecc32083c10222038404b808d0136031c2a9854d004607440ff80d30d6e02140e6401f8012003400f80ad01c20b84014801a803f003400f857503bd007e0028407097e007c07180e10f6a031c2bd85970dc6041c02680da803f003400f809f05c20b8c1d9820703720b5200fc005001a06a420384bf0f6a007c0088001018e15ec2cb86e90c8a018401a401f80360b8200ec0570159006e04f8016801b007401785730ae2003410283dd0011003600e802f0ae615c400681a10056043400d80310009003600e800d003d00c600b822d005203440a6401f8036002c2cc401d8ae2003425e857300ce00241e9827f003900362b8802f1102007c0068565024d007e04f801e801b15c42b98881001a03cc0048043003900362b88573001a0334086400d805e00342b8854b087209ac00b8241000a0024014801101a2101c06380010af6165c37586d1015202ec01a402f805e027c23180cd00623ae40134031805e027c00580651fde02842cc402f8ae615c4077816a8057118c0664029802202b2003c0830061000e001800703860022003c007000603a478480b9188a001c05c84b300523c2461f8231000e02e4001809f04023c240158c3700662e6a015cf09000e02e405f8bdc800f000c074809f1e1207e4003800b00560a0a003c00301d2027c1008f0903f212140058007007208c45a6802f163e2d445888b4b006700cc2f680de805f12141fb802f171e2f942c78be8805f1c9c2fb85f909e617fc06f802e807303a465a8b5517d62ee401981c70e4e3e3c06f4007813e3c240fc80cb012a08dc6224003813e3c240fc82c3013e080400181f9000e2c4c05c8ba0800f027c0fc80030402002c5e28317038a00e40288b9101962e82001c007089a3c2404f81f9090a002c0e0826700fa0e140018030800f1134784809f03f212140228083006202ec1a58007011e07da022c09f03f202fc114402b890a014a014c02908ca0332008c011000a019c01586670cd6124c6cc860b030a01142bd810300be01ac1768009014e1bec3c1813b0596030c15c8074808b00143da809301ae01bc0b58505081a03b4045854b00923b9a008c011008a02ec00440458bbe00442428577001e002c729812700ce004424284110bbe00b402284bd07a6011c140402d8aee01ec2b0855b00b90046008800500da01c43da802d015602a404980d101aa017c03580c90096019c17680a6805b00b436b4011802201b600480bd00e21ed4092806f00da03ec00280af01ae01bc03380e7024e269419f8081055902f600482b90b021e0a007c00f00e60012020c4bf01790086002800f0016394c0438067001204ac34086690201000600080210081015e02b800081e30084078800081df03bc00040a38146) (ReplayFast.packedGroup 0 0x11001e001400980030016394c000840b013a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23259 : (runProg 6 (evenMask 217) (s23259,get4 s23259 0) p23259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h30 h64 h78 h87 h91 h92 h104 h112 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u92 (R u91 Z1443 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1446 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1448 91) 92) 124)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23259 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4755 u78 78) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1131,(R Z5454 u96 96),Z1131,Z1131⟩,⟨(R u45 Z2334 45),(R Z7171 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3375⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4883,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u92 (R u91 Z1389 91) 92),(R Z5716 u96 96),(R u92 (R u91 Z1389 91) 92),(R u92 (R u91 Z1389 91) 92)⟩,⟨(R u113 Z2617 113),(R Z7374 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3656⟩,⟨⟨(R u104 Z397 104),(R (R Z5155 u78 78) u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1779,(R Z6458 u30 30),Z1779,Z1779⟩,⟨(R Z2809 u23 23),(R Z7771 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩,(R Z3979 u78 78)⟩,⟨⟨(R u112 Z812 112),Z5279,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R u104 Z2079 104),(R Z6862 u64 64),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u45 Z3121 45),Z4251⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4786 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1177 87),Z5477,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u112 (R u104 Z2476 104) 112),(R Z7239 u30 30),(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,Z3455⟩,⟨⟨Z262,(R Z5066 u78 78),Z262,Z262⟩,⟨Z1513,(R Z5760 u96 96),Z1513,Z1513⟩,⟨(R Z2677 u84 84),(R Z7425 u30 30),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3708⟩,⟨⟨Z478,(R Z5179 u78 78),Z478,Z478⟩,⟨(R u104 Z1864 104),(R Z6739 u30 30),(R u104 Z1864 104),(R u104 Z1864 104)⟩,Z2853,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z5314 u84 84) u90 90),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6920 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3184 u30 30) u64 64),(R Z4463 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1201,(R Z5604 u90 90),Z1201,Z1201⟩,⟨(R u113 Z2516 113),(R Z7302 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3501⟩,⟨⟨(R Z299 u78 78),(R (R Z5089 u78 78) u90 90),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u91 Z1610 91),Z5790,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨Z2746,(R Z7503 u30 30),Z2746,Z2746⟩,Z3800⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5209 u90 90),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1943,(R (R Z6770 u16 16) u30 30),Z1943,Z1943⟩,Z2888,(R Z4159 u78 78)⟩,⟨⟨Z1001,(R (R Z5350 u84 84) u90 90),Z1001,Z1001⟩,⟨(R Z2205 u108 108),(R Z6970 u64 64),(R Z2205 u108 108),(R Z2205 u108 108)⟩,(R Z3234 u64 64),(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4857,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R Z5631 u90 90),Z1254,Z1254⟩,⟨(R u113 Z2552 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5123 u78 78) u90 90),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5859,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2776,(R Z7603 u30 30),Z2776,Z2776⟩,Z3868⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5245 u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1988,Z6803,Z1988,Z1988⟩,(R u124 Z2983 124),Z4220⟩,⟨⟨Z1098,(R Z5389 u84 84),Z1098,Z1098⟩,⟨(R u45 Z2300 45),(R Z7064 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u112 Z3304 112),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4760 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1135,Z5460,Z1135,Z1135⟩,⟨(R u45 Z2338 45),(R Z7181 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3394⟩,⟨⟨(R u65 Z221 65),Z4892,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u91 Z1412 91) u123 123),Z5737,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨Z2647,(R Z7388 u16 16),Z2647,Z2647⟩,Z3670⟩,⟨⟨Z429,(R Z5159 u78 78),Z429,Z429⟩,⟨Z1784,(R (R Z6597 u30 30) u64 64),Z1784,Z1784⟩,⟨(R u87 Z2820 87),(R (R Z7781 u30 30) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4005⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5286,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u112 (R u104 Z2084 104) 112),(R Z6880 u64 64),(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,(R u109 Z3141 109),(R Z4272 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4793 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1182 87),Z5484,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u49 Z2490 49),(R Z7263 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3462⟩,⟨⟨Z269,(R Z5072 u78 78),Z269,Z269⟩,⟨Z1518,(R Z5766 u96 96),Z1518,Z1518⟩,⟨(R u49 Z2688 49),(R Z7454 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3715⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5192 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u104 Z1875 104),Z6751,(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R (R Z2866 u40 40) u64 64),(R (R Z4138 u78 78) u90 90)⟩,⟨⟨Z936,(R Z5319 u84 84),Z936,Z936⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3199,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4830 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1215,(R (R Z5609 u90 90) u96 96),Z1215,Z1215⟩,⟨(R u49 Z2523 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3521⟩,⟨⟨(R Z323 u23 23),(R Z5094 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1614,Z5813,Z1614,Z1614⟩,⟨Z2754,(R Z7534 u30 30),Z2754,Z2754⟩,Z3825⟩,⟨⟨Z618,Z5215,Z618,Z618⟩,⟨(R Z1965 u40 40),(R (R Z6778 u16 16) u64 64),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R Z2942 u123 123),(R Z4168 u78 78)⟩,⟨⟨(R Z1014 u28 28),(R Z5367 u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u43 Z2214 43),(R Z6981 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3241,(R Z4576 u96 96)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4861 u96 96),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u91 Z1292 91),(R Z5639 u90 90),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u113 Z2556 113),(R Z7339 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3616⟩,⟨⟨Z380,(R Z5139 u78 78),Z380,Z380⟩,⟨Z1731,Z5998,Z1731,Z1731⟩,⟨Z2781,(R Z7634 u30 30),Z2781,Z2781⟩,Z3876⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5260,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z2017 u40 40),(R Z6820 u30 30),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R Z2997 u90 90),Z4228⟩,⟨⟨Z1105,(R Z5396 u84 84),Z1105,Z1105⟩,⟨(R u45 Z2311 45),Z7075,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3319,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4766 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R Z5466 u96 96),Z1140,Z1140⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z7193 u30 30),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3433⟩,⟨⟨(R u65 Z232 65),Z4903,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1490 u30 30),Z5748,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R Z2652 u60 60),(R (R Z7394 u16 16) u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3677⟩,⟨⟨(R u65 Z446 65),(R Z5165 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u107 Z1827 107),Z6716,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u87 Z2829 87),(R (R Z7790 u30 30) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩,(R Z4012 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5294,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u112 (R u104 Z2089 104) 112),Z6889,(R u112 (R u104 Z2089 104) 112),(R u112 (R u104 Z2089 104) 112)⟩,(R u109 Z3150 109),(R (R Z4430 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4800 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1187 87),Z5492,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u113 Z2507 113),(R Z7286 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨Z285,(R (R (R Z5078 u78 78) u84 84) u96 96),Z285,Z285⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5772 u96 96),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2713 113),(R Z7459 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z5198 u84 84) u96 96),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R Z1887 u108 108),Z6757,(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2879,(R (R Z4149 u78 78) u96 96)⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z5325 u84 84),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2175,Z6932,Z2175,Z2175⟩,Z3205,Z4528⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4836 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1219,(R (R Z5615 u90 90) u96 96),Z1219,Z1219⟩,⟨(R u49 Z2528 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3545⟩,⟨⟨(R u87 Z343 87),(R Z5100 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1618 87),Z5826,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2762,Z7558,Z2762,Z2762⟩,Z3829⟩,⟨⟨(R u45 Z628 45),Z5221,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u104 Z1973 104),Z6786,(R u104 Z1973 104),(R u104 Z1973 104)⟩,Z2956,(R Z4176 u78 78)⟩,⟨⟨(R Z1068 u23 23),(R (R Z5373 u84 84) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u43 Z2223 43),(R Z7006 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3262 u111 111) u123 123),(R Z4588 u96 96)⟩⟩,⟨⟨⟨Z160,(R Z4867 u96 96),Z160,Z160⟩,⟨Z1316,(R Z5649 u90 90),Z1316,Z1316⟩,⟨Z2575,(R (R Z7352 u16 16) u64 64),Z2575,Z2575⟩,Z3632⟩,⟨⟨(R u104 Z386 104),(R Z5144 u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1755,(R Z6197 u30 30),Z1755,Z1755⟩,⟨Z2785,(R Z7657 u30 30),Z2785,Z2785⟩,Z3880⟩,⟨⟨(R Z748 u16 16),Z5267,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u104 Z2026 104),(R Z6830 u30 30),(R u104 Z2026 104),(R u104 Z2026 104)⟩,(R u124 (R u92 Z3091 92) 124),Z4232⟩,⟨⟨Z1114,(R Z5413 u84 84),Z1114,Z1114⟩,⟨(R u109 Z2322 109),(R Z7098 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325,Z4717⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4774 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,(R Z5472 u96 96),Z1145,Z1145⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7226 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3439⟩,⟨⟨Z249,(R Z5062 u78 78),Z249,Z249⟩,⟨Z1500,(R Z5754 u96 96),Z1500,Z1500⟩,⟨(R u124 Z2662 124),Z7406,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3684⟩,⟨⟨(R u12 Z470 12),(R Z5171 u78 78),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1858 u40 40),Z6724,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2840,(R (R Z7796 u30 30) u64 64),Z2840,Z2840⟩,Z4044⟩,⟨⟨Z906,Z5302,Z906,Z906⟩,⟨(R u112 (R u104 Z2093 104) 112),(R Z6916 u64 64),(R u112 (R u104 Z2093 104) 112),(R u112 (R u104 Z2093 104) 112)⟩,(R (R Z3180 u30 30) u64 64),(R Z4447 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4805,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1195 87),Z5508,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u113 Z2511 113),(R Z7294 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨(R Z295 u78 78),(R (R Z5082 u78 78) u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1576,(R Z5778 u96 96),Z1576,Z1576⟩,⟨(R u113 Z2720 113),Z7480,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3773⟩,⟨⟨(R u107 Z556 107),(R Z5202 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1913,(R Z6763 u64 64),Z1913,Z1913⟩,(R u104 Z2883 104),(R Z4153 u78 78)⟩,⟨⟨Z993,(R (R Z5344 u84 84) u90 90),Z993,Z993⟩,⟨Z2201,Z6943,Z2201,Z2201⟩,Z3209,(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4851,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1230 87),(R Z5623 u90 90),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u49 Z2532 49),(R Z7325 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3569⟩,⟨⟨Z354,(R (R Z5118 u78 78) u90 90),Z354,Z354⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5839,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2771,(R Z7598 u30 30),Z2771,Z2771⟩,Z3847⟩,⟨⟨(R u109 Z657 109),(R Z5239 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u104 Z1981 104),Z6794,(R u104 Z1981 104),(R u104 Z1981 104)⟩,(R Z2968 u60 60),(R Z4188 u78 78)⟩,⟨⟨(R u87 Z1083 87),(R (R Z5380 u84 84) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R Z7033 u64 64),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123)⟩,(R u124 (R u112 Z3296 112) 124),Z4620⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4875,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5710 u96 96),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u113 Z2602 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3639⟩,⟨⟨(R u104 Z392 104),(R (R Z5149 u78 78) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1772,(R (R Z6258 u16 16) u30 30),Z1772,Z1772⟩,⟨Z2792,(R Z7672 u64 64),Z2792,Z2792⟩,Z3885⟩,⟨⟨(R Z773 u111 111),(R Z5271 u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z2041,(R Z6852 u30 30),Z2041,Z2041⟩,Z3105,Z4246⟩,⟨⟨Z1125,(R Z5437 u90 90),Z1125,Z1125⟩,⟨(R u109 Z2326 109),(R Z7141 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4757 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1132,Z5455,Z1132,Z1132⟩,⟨(R u45 Z2335 45),(R Z7175 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3384⟩,⟨⟨(R u1 Z195 1),Z4887,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 (R u91 Z1391 91) 92),Z5717,(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,⟨(R Z2626 u123 123),(R (R Z7376 u16 16) u64 64),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3658⟩,⟨⟨(R u104 Z399 104),(R (R Z5156 u78 78) u96 96),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1780,(R Z6490 u64 64),Z1780,Z1780⟩,⟨Z2815,(R (R Z7775 u30 30) u64 64),Z2815,Z2815⟩,(R Z3980 u78 78)⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),Z5281,(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨(R u112 (R u104 Z2080 104) 112),(R Z6868 u64 64),(R u112 (R u104 Z2080 104) 112),(R u112 (R u104 Z2080 104) 112)⟩,(R u109 Z3134 109),Z4252⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4788 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1179 87),Z5479,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u112 Z2477 112),(R Z7257 u30 30),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3456⟩,⟨⟨Z263,(R Z5067 u78 78),Z263,Z263⟩,⟨Z1514,(R Z5761 u96 96),Z1514,Z1514⟩,⟨Z2681,Z7429,Z2681,Z2681⟩,Z3710⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z5182 u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1867,(R Z6747 u64 64),Z1867,Z1867⟩,(R (R Z2861 u40 40) u64 64),(R (R Z4128 u78 78) u84 84)⟩,⟨⟨(R Z932 u84 84),(R Z5316 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6923 u16 16) u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3189,(R Z4464 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4812,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1212,(R Z5606 u90 90),Z1212,Z1212⟩,⟨(R u113 Z2517 113),(R Z7303 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3506⟩,⟨⟨Z300,(R Z5091 u78 78),Z300,Z300⟩,⟨(R u91 Z1611 91),Z5795,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨Z2748,Z7507,Z2748,Z2748⟩,Z3810⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5211,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1949,(R Z6772 u16 16),Z1949,Z1949⟩,(R u49 Z2902 49),(R Z4160 u78 78)⟩,⟨⟨Z1002,(R (R Z5351 u84 84) u90 90),Z1002,Z1002⟩,⟨Z2206,(R Z6973 u30 30),Z2206,Z2206⟩,(R Z3235 u64 64),(R Z4564 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1275 u27 27),(R Z5632 u90 90),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u113 Z2553 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5125 u78 78) u90 90),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5862,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2777,(R (R Z7604 u30 30) u64 64),Z2777,Z2777⟩,Z3873⟩,⟨⟨(R Z693 u16 16),(R Z5246 u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1989,(R Z6805 u64 64),Z1989,Z1989⟩,(R u124 Z2984 124),Z4221⟩,⟨⟨Z1099,(R Z5391 u84 84),Z1099,Z1099⟩,⟨(R u45 Z2301 45),(R (R Z7067 u16 16) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 (R u112 Z3307 112) 124),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4761 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1136,Z5462,Z1136,Z1136⟩,⟨(R u45 Z2339 45),(R Z7184 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3395⟩,⟨⟨(R u65 Z225 65),Z4893,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1466,Z5739,Z1466,Z1466⟩,⟨(R Z2649 u60 60),(R Z7389 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3671⟩,⟨⟨(R u65 Z434 65),(R Z5161 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u43 Z1789 43),(R (R Z6598 u30 30) u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u87 Z2822 87),(R Z7787 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z4007⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5288,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u112 (R u104 Z2086 104) 112),(R Z6882 u64 64),(R u112 (R u104 Z2086 104) 112),(R u112 (R u104 Z2086 104) 112)⟩,(R u109 Z3143 109),(R (R Z4274 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4795 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1183 87),Z5486,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u49 Z2503 49),(R (R Z7264 u30 30) u64 64),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3463⟩,⟨⟨Z270,(R (R Z5073 u78 78) u84 84),Z270,Z270⟩,⟨Z1554,(R Z5767 u96 96),Z1554,Z1554⟩,⟨(R u49 Z2694 49),(R Z7456 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3733⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z5193 u84 84),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u104 Z1876 104),Z6752,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u104 Z2869 104),(R (R Z4140 u78 78) u90 90)⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5320 u84 84),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6929 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3200,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4831 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1216,(R (R Z5610 u90 90) u96 96),Z1216,Z1216⟩,⟨(R u49 Z2525 49),(R Z7307 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3522⟩,⟨⟨(R u87 Z334 87),(R Z5095 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5816,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨Z2755,(R Z7535 u30 30),Z2755,Z2755⟩,Z3826⟩,⟨⟨(R u45 Z622 45),Z5216,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1967 u40 40),Z6779,(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2946,(R Z4173 u78 78)⟩,⟨⟨(R Z1063 u23 23),(R Z5369 u84 84),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u43 Z2216 43),(R Z7002 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3252,(R Z4582 u96 96)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4862 u96 96),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u91 Z1293 91),(R Z5641 u90 90),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u113 Z2557 113),(R Z7340 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3617⟩,⟨⟨(R u104 Z383 104),(R Z5140 u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1742,(R Z6026 u64 64),Z1742,Z1742⟩,⟨Z2782,(R Z7653 u30 30),Z2782,Z2782⟩,Z3877⟩,⟨⟨Z724,Z5262,Z724,Z724⟩,⟨(R Z2018 u40 40),Z6824,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u43 Z3011 43),Z4229⟩,⟨⟨Z1107,(R Z5401 u84 84),Z1107,Z1107⟩,⟨(R u45 Z2312 45),Z7079,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3321,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4767 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,(R Z5467 u96 96),Z1142,Z1142⟩,⟨(R u109 Z2360 109),(R Z7201 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3434⟩,⟨⟨(R u65 Z237 65),(R (R Z5057 u78 78) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1492,Z5749,Z1492,Z1492⟩,⟨(R Z2653 u60 60),(R (R Z7397 u16 16) u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3680⟩,⟨⟨(R u65 Z449 65),(R Z5166 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1833,Z6719,Z1833,Z1833⟩,⟨(R u87 Z2831 87),(R Z7791 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4016⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5296,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u112 (R u104 Z2090 104) 112),(R Z6892 u30 30),(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,(R u109 Z3151 109),(R (R Z4432 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4802,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1190 87),Z5495,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u113 Z2508 113),(R Z7289 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨Z289,(R (R Z5079 u78 78) u84 84),Z289,Z289⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R Z5773 u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2714 113),(R (R Z7460 u30 30) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z5199 u84 84),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1890,Z6759,Z1890,Z1890⟩,(R u104 Z2880 104),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z5326 u84 84),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2176,(R Z6937 u30 30),Z2176,Z2176⟩,Z3206,Z4532⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4837 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1220,(R (R Z5616 u90 90) u96 96),Z1220,Z1220⟩,⟨(R u49 Z2529 49),(R Z7320 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3553⟩,⟨⟨(R u87 Z346 87),(R Z5101 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5827,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨Z2768,(R Z7560 u64 64),Z2768,Z2768⟩,Z3830⟩,⟨⟨(R u45 Z631 45),(R Z5236 u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1975,Z6788,Z1975,Z1975⟩,Z2963,(R Z4181 u78 78)⟩,⟨⟨(R u87 Z1070 87),(R (R Z5374 u84 84) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z2224 43),(R Z7007 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3263 u111 111) u123 123),Z4600⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4868,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1317,(R Z5652 u90 90),Z1317,Z1317⟩,⟨(R u49 Z2576 49),(R (R Z7362 u16 16) u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3633⟩,⟨⟨(R u104 Z388 104),(R Z5146 u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1756,(R Z6198 u30 30),Z1756,Z1756⟩,⟨Z2786,(R Z7658 u30 30),Z2786,Z2786⟩,Z3881⟩,⟨⟨(R Z749 u16 16),(R Z5268 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u104 Z2028 104),(R Z6838 u64 64),(R u104 Z2028 104),(R u104 Z2028 104)⟩,(R u124 (R u92 Z3093 92) 124),Z4238⟩,⟨⟨(R Z1121 u30 30),(R Z5414 u84 84),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u109 Z2323 109),(R Z7109 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337,Z4718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,Z5473,Z1146,Z1146⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7229 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3451⟩,⟨⟨Z251,(R (R Z5063 u78 78) u96 96),Z251,Z251⟩,⟨Z1501,(R Z5755 u96 96),Z1501,Z1501⟩,⟨(R u124 Z2665 124),Z7408,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3686⟩,⟨⟨(R u12 Z471 12),(R Z5172 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1859 u40 40),(R Z6730 u64 64),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2841,(R Z7831 u64 64),Z2841,Z2841⟩,Z4046⟩,⟨⟨Z907,Z5308,Z907,Z907⟩,⟨(R u104 Z2094 104),(R Z6917 u16 16),(R u104 Z2094 104),(R u104 Z2094 104)⟩,(R (R Z3181 u30 30) u64 64),(R Z4456 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4806,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1196 87),(R (R Z5598 u90 90) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u113 Z2512 113),(R Z7295 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩,⟨⟨Z296,(R (R Z5084 u78 78) u84 84),Z296,Z296⟩,⟨Z1582,(R Z5784 u96 96),Z1582,Z1582⟩,⟨(R u113 Z2725 113),(R Z7482 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3793⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5204 u84 84),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u109 Z1918 109),(R Z6764 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2884,(R Z4155 u78 78)⟩,⟨⟨Z995,(R (R Z5345 u84 84) u90 90),Z995,Z995⟩,⟨(R Z2202 u108 108),(R Z6945 u64 64),(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z3210,(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4852,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1231 87),(R Z5624 u90 90),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u113 Z2549 113),(R Z7327 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3570⟩,⟨⟨Z356,(R (R Z5119 u78 78) u90 90),Z356,Z356⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5842,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2773,(R Z7600 u30 30),Z2773,Z2773⟩,Z3854⟩,⟨⟨(R u109 Z660 109),(R Z5240 u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u104 Z1982 104),(R Z6797 u30 30),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R u124 Z2973 124),(R Z4204 u90 90)⟩,⟨⟨Z1093,(R (R Z5381 u84 84) u96 96),Z1093,Z1093⟩,⟨(R u43 Z2244 43),(R Z7036 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u112 Z3298 112),Z4626⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4877,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5711 u96 96),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u113 Z2604 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3652⟩,⟨⟨Z393,(R (R Z5150 u78 78) u96 96),Z393,Z393⟩,⟨Z1774,(R Z6278 u16 16),Z1774,Z1774⟩,⟨Z2793,(R Z7700 u30 30),Z2793,Z2793⟩,Z3886⟩,⟨⟨(R Z774 u111 111),(R Z5273 u96 96),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z2048 u111 111),(R Z6853 u30 30),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u45 Z3108 45),Z4247⟩,⟨⟨Z1127,(R Z5439 u90 90),Z1127,Z1127⟩,⟨(R u109 Z2327 109),(R (R Z7144 u30 30) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3357,(R Z4751 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4758 u78 78) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1133,Z5456,Z1133,Z1133⟩,⟨(R u45 Z2336 45),(R Z7176 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3392⟩,⟨⟨(R u1 Z200 1),Z4888,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 (R u91 Z1392 91) 92),Z5719,(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,⟨Z2628,(R Z7379 u16 16),Z2628,Z2628⟩,Z3660⟩,⟨⟨Z406,(R Z5157 u78 78),Z406,Z406⟩,⟨Z1781,(R Z6498 u30 30),Z1781,Z1781⟩,⟨(R u87 Z2817 87),(R Z7777 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3984⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5283,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 Z2082 104),Z6875,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u109 Z3137 109),(R Z4254 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4789 u84 84) u96 96),Z35,Z35⟩,⟨(R u87 Z1180 87),Z5480,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u112 (R u104 Z2481 104) 112),(R Z7260 u30 30),(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,Z3458⟩,⟨⟨Z267,(R Z5069 u78 78),Z267,Z267⟩,⟨Z1515,(R Z5762 u96 96),Z1515,Z1515⟩,⟨(R u49 Z2682 49),(R Z7433 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3712⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5188 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u104 Z1869 104),(R Z6748 u16 16),(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R (R Z2864 u40 40) u64 64),(R Z4130 u78 78)⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z5317 u84 84) u96 96),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6925 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3195,(R Z4465 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4827 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1213,(R Z5607 u90 90),Z1213,Z1213⟩,⟨(R u113 Z2521 113),(R Z7304 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3510⟩,⟨⟨Z309,(R (R Z5092 u78 78) u96 96),Z309,Z309⟩,⟨(R u87 Z1612 87),Z5803,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2749,(R Z7511 u64 64),Z2749,Z2749⟩,Z3813⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5213,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1962,(R Z6774 u16 16),Z1962,Z1962⟩,(R u113 Z2928 113),(R Z4164 u78 78)⟩,⟨⟨Z1005,(R (R Z5363 u84 84) u96 96),Z1005,Z1005⟩,⟨(R u43 Z2212 43),Z6975,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3236 u64 64),(R Z4568 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4859 u96 96),Z141,Z141⟩,⟨(R Z1278 u27 27),(R Z5636 u90 90),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u113 Z2554 113),(R Z7335 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3614⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z5126 u78 78) u90 90),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5871,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2778,(R Z7617 u64 64),Z2778,Z2778⟩,Z3874⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5258 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1994,(R Z6809 u30 30),Z1994,Z1994⟩,(R u124 Z2986 124),Z4223⟩,⟨⟨Z1101,(R Z5393 u84 84),Z1101,Z1101⟩,⟨(R u45 Z2309 45),Z7068,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3317,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4762 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,(R Z5464 u96 96),Z1137,Z1137⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z7185 u16 16),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3403⟩,⟨⟨(R u65 Z226 65),Z4899,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1477,Z5741,Z1477,Z1477⟩,⟨(R Z2650 u60 60),(R Z7392 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3672⟩,⟨⟨(R u65 Z437 65),(R Z5163 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u107 Z1815 107),(R Z6626 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u87 Z2823 87),(R Z7788 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z4008⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5290,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z2087 104),(R Z6883 u64 64),(R u104 Z2087 104),(R u104 Z2087 104)⟩,(R u109 Z3145 109),(R (R Z4276 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4797 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1184 87),Z5487,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u49 Z2505 49),(R Z7271 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨Z276,(R (R (R Z5075 u78 78) u84 84) u90 90),Z276,Z276⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z5768 u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2708 113),(R Z7457 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩,⟨⟨Z512,(R (R Z5195 u84 84) u90 90),Z512,Z512⟩,⟨Z1879,(R Z6755 u30 30),Z1879,Z1879⟩,(R u104 Z2876 104),(R Z4146 u78 78)⟩,⟨⟨(R Z960 u27 27),(R Z5321 u84 84),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6930 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3201,Z4520⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4832 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1217,(R (R Z5611 u90 90) u96 96),Z1217,Z1217⟩,⟨(R u49 Z2526 49),(R (R Z7311 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3525⟩,⟨⟨(R u87 Z336 87),(R Z5096 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5817,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨Z2757,(R Z7537 u30 30),Z2757,Z2757⟩,Z3827⟩,⟨⟨(R u45 Z625 45),Z5218,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1968,Z6781,Z1968,Z1968⟩,Z2952,(R Z4174 u78 78)⟩,⟨⟨(R Z1065 u23 23),(R Z5371 u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z2218 43),(R Z7004 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R (R Z3258 u111 111) u123 123),(R Z4584 u96 96)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4864 u96 96),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1305 u90 90),(R Z5642 u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u113 Z2558 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3619⟩,⟨⟨Z384,(R Z5141 u78 78),Z384,Z384⟩,⟨Z1743,(R Z6066 u30 30),Z1743,Z1743⟩,⟨Z2783,(R Z7655 u30 30),Z2783,Z2783⟩,Z3878⟩,⟨⟨(R Z746 u16 16),Z5264,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z2020 u40 40),Z6826,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u43 Z3016 43),Z4230⟩,⟨⟨Z1108,(R Z5404 u84 84),Z1108,Z1108⟩,⟨(R u109 Z2316 109),(R Z7081 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3322,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4771 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1143,(R Z5469 u96 96),Z1143,Z1143⟩,⟨(R u109 Z2361 109),Z7210,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3436⟩,⟨⟨(R u65 Z239 65),(R Z5058 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1497,Z5752,Z1497,Z1497⟩,⟨(R Z2654 u60 60),Z7399,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3682⟩,⟨⟨Z459,(R Z5168 u78 78),Z459,Z459⟩,⟨Z1837,(R Z6722 u30 30),Z1837,Z1837⟩,⟨(R u87 Z2833 87),(R (R Z7793 u30 30) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4028⟩,⟨⟨Z883,Z5299,Z883,Z883⟩,⟨(R u104 Z2091 104),(R Z6901 u16 16),(R u104 Z2091 104),(R u104 Z2091 104)⟩,Z3158,(R Z4444 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4803 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1191 87),Z5504,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u113 Z2509 113),(R Z7291 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩,⟨⟨Z292,(R (R Z5080 u78 78) u84 84),Z292,Z292⟩,⟨Z1572,(R Z5775 u96 96),Z1572,Z1572⟩,⟨(R u113 Z2718 113),Z7471,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3765⟩,⟨⟨(R u107 Z551 107),(R Z5200 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u45 Z1892 45),Z6760,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2881,(R (R Z4151 u78 78) u96 96)⟩,⟨⟨Z990,(R (R Z5341 u84 84) u90 90),Z990,Z990⟩,⟨Z2177,Z6939,Z2177,Z2177⟩,Z3207,Z4540⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4849 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1221,(R Z5617 u90 90),Z1221,Z1221⟩,⟨(R u49 Z2530 49),(R Z7321 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3559⟩,⟨⟨Z348,(R (R Z5116 u78 78) u90 90),Z348,Z348⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5834,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨Z2769,(R Z7569 u30 30),Z2769,Z2769⟩,Z3831⟩,⟨⟨(R u45 Z633 45),(R (R Z5237 u90 90) u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1976,Z6790,Z1976,Z1976⟩,Z2964,(R Z4183 u78 78)⟩,⟨⟨(R u87 Z1072 87),(R (R Z5376 u84 84) u96 96),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z2232 107),(R (R Z7008 u30 30) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3291 124),Z4608⟩⟩,⟨⟨⟨Z164,Z4870,Z164,Z164⟩,⟨Z1327,(R Z5708 u96 96),Z1327,Z1327⟩,⟨(R u49 Z2579 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩,⟨⟨(R u104 Z389 104),(R Z5147 u78 78),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1768,(R Z6230 u64 64),Z1768,Z1768⟩,⟨Z2787,(R (R Z7659 u30 30) u64 64),Z2787,Z2787⟩,Z3882⟩,⟨⟨Z755,(R Z5269 u96 96),Z755,Z755⟩,⟨(R u104 Z2029 104),(R Z6848 u30 30),(R u104 Z2029 104),(R u104 Z2029 104)⟩,(R u124 (R u92 Z3096 92) 124),Z4240⟩,⟨⟨Z1123,(R Z5417 u84 84),Z1123,Z1123⟩,⟨(R u109 Z2324 109),(R Z7138 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1147,Z5474,Z1147,Z1147⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7233,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3452⟩,⟨⟨Z258,(R Z5064 u78 78),Z258,Z258⟩,⟨Z1509,(R Z5757 u96 96),Z1509,Z1509⟩,⟨(R u124 Z2668 124),(R Z7410 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3688⟩,⟨⟨(R u12 Z472 12),(R Z5176 u78 78),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1862 u40 40),(R Z6732 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2844,(R Z7852 u64 64),Z2844,Z2844⟩,Z4048⟩,⟨⟨Z908,Z5309,Z908,Z908⟩,⟨(R u112 (R u104 Z2095 104) 112),(R Z6918 u16 16),(R u112 (R u104 Z2095 104) 112),(R u112 (R u104 Z2095 104) 112)⟩,(R (R Z3182 u30 30) u64 64),(R Z4461 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4807,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1197 87),(R Z5600 u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u113 Z2513 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩,⟨⟨(R Z297 u78 78),(R (R Z5086 u78 78) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1588,(R Z5785 u96 96),Z1588,Z1588⟩,⟨(R u113 Z2726 113),(R Z7485 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3794⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5206 u84 84),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u109 Z1924 109),(R Z6766 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u104 Z2885 104),(R Z4156 u78 78)⟩,⟨⟨Z996,(R (R Z5346 u84 84) u90 90),Z996,Z996⟩,⟨(R Z2203 u108 108),(R Z6950 u30 30),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3211,(R Z4557 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4853,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1237 87),(R Z5626 u90 90),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u113 Z2550 113),(R Z7328 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩,⟨⟨Z359,(R (R Z5120 u78 78) u90 90),Z359,Z359⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5849,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2774,(R Z7601 u30 30),Z2774,Z2774⟩,Z3861⟩,⟨⟨(R u109 Z663 109),(R Z5241 u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u104 Z1985 104),Z6801,(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R u124 Z2975 124),Z4212⟩,⟨⟨Z1095,(R Z5382 u84 84),Z1095,Z1095⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7053 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u124 Z3301 124),Z4628⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4881,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u92 (R u91 Z1387 91) 92),(R Z5713 u96 96),(R u92 (R u91 Z1387 91) 92),(R u92 (R u91 Z1387 91) 92)⟩,⟨(R u113 Z2605 113),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3653⟩,⟨⟨(R u104 Z394 104),(R (R Z5151 u78 78) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1775,(R Z6314 u30 30),Z1775,Z1775⟩,⟨Z2795,(R Z7703 u30 30),Z2795,Z2795⟩,(R Z3977 u78 78)⟩,⟨⟨(R Z775 u111 111),(R Z5275 u96 96),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u104 Z2076 104),(R Z6854 u30 30),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u45 Z3113 45),Z4248⟩,⟨⟨Z1128,(R Z5441 u90 90),Z1128,Z1128⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7157 u64 64),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3372,(R (R Z4752 u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4759 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1134,Z5458,Z1134,Z1134⟩,⟨(R u45 Z2337 45),(R (R Z7179 u16 16) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3393⟩,⟨⟨(R u1 Z206 1),Z4890,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 (R u91 Z1394 91) 92),Z5726,(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,⟨Z2640,(R (R Z7382 u16 16) u64 64),Z2640,Z2640⟩,Z3665⟩,⟨⟨(R u1 Z414 1),(R Z5158 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1782,(R Z6586 u30 30),Z1782,Z1782⟩,⟨Z2818,(R Z7778 u30 30),Z2818,Z2818⟩,(R Z3988 u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5284,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u112 (R u104 Z2083 104) 112),(R Z6877 u64 64),(R u112 (R u104 Z2083 104) 112),(R u112 (R u104 Z2083 104) 112)⟩,(R u109 Z3139 109),(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4791 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1181 87),Z5481,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u112 (R (R Z2484 u108 108) u111 111) 112),(R Z7261 u30 30),(R u112 (R (R Z2484 u108 108) u111 111) 112),(R u112 (R (R Z2484 u108 108) u111 111) 112)⟩,Z3460⟩,⟨⟨Z268,(R Z5071 u78 78),Z268,Z268⟩,⟨Z1516,(R Z5764 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2687 49),(R Z7435 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3713⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z5189 u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u104 Z1870 104),Z6749,(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R (R Z2865 u40 40) u64 64),(R Z4132 u78 78)⟩,⟨⟨(R Z934 u90 90),(R Z5318 u84 84),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6927 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3197,(R Z4467 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4828 u90 90) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1214,(R (R Z5608 u90 90) u96 96),Z1214,Z1214⟩,⟨Z2522,(R Z7305 u16 16),Z2522,Z2522⟩,Z3517⟩,⟨⟨Z318,(R Z5093 u78 78),Z318,Z318⟩,⟨(R u87 Z1613 87),Z5806,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2750,(R Z7532 u30 30),Z2750,Z2750⟩,Z3823⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5214,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1964 u40 40),(R Z6775 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u113 Z2937 113),(R Z4166 u78 78)⟩,⟨⟨Z1008,(R Z5365 u84 84),Z1008,Z1008⟩,⟨(R u43 Z2213 43),Z6978,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3237,(R Z4574 u96 96)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4860 u96 96),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1279,(R Z5637 u90 90),Z1279,Z1279⟩,⟨(R u113 Z2555 113),(R Z7338 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3615⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5138 u78 78) u96 96),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5993 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2780,(R Z7632 u64 64),Z2780,Z2780⟩,Z3875⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5259,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1996,(R Z6817 u64 64),Z1996,Z1996⟩,Z2989,Z4224⟩,⟨⟨Z1102,(R Z5395 u84 84),Z1102,Z1102⟩,⟨(R u45 Z2310 45),(R Z7073 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3318,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4764 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1138,(R Z5465 u96 96),Z1138,Z1138⟩,⟨(R u112 (R u109 Z2357 109) 112),(R (R Z7187 u16 16) u64 64),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3432⟩,⟨⟨(R u65 Z227 65),Z4900,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1489 u30 30),Z5742,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2651,(R Z7393 u16 16),Z2651,Z2651⟩,Z3675⟩,⟨⟨(R u65 Z440 65),(R Z5164 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u107 Z1818 107),(R Z6715 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u87 Z2828 87),(R Z7789 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4010 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5291,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 Z2088 104),Z6886,(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u109 Z3147 109),(R Z4332 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4798 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1186 87),Z5488,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u113 Z2506 113),(R Z7277 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨Z283,(R (R Z5077 u78 78) u84 84),Z283,Z283⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R Z5770 u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2712 113),(R Z7458 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3739⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z5197 u84 84),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u104 Z1882 104),Z6756,(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u104 Z2878 104),(R Z4148 u78 78)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z5323 u84 84),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2155,(R (R Z6931 u16 16) u64 64),Z2155,Z2155⟩,Z3202,Z4524⟩⟩,⟨⟨⟨Z87,(R Z4834 u90 90),Z87,Z87⟩,⟨Z1218,(R (R Z5613 u90 90) u96 96),Z1218,Z1218⟩,⟨(R u49 Z2527 49),(R Z7315 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3528⟩,⟨⟨(R u87 Z340 87),(R Z5098 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1617 91),Z5824,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨Z2759,(R (R Z7538 u30 30) u64 64),Z2759,Z2759⟩,Z3828⟩,⟨⟨(R u45 Z627 45),Z5220,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u104 Z1972 104),(R Z6784 u30 30),(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z2953,(R Z4175 u78 78)⟩,⟨⟨Z1067,(R Z5372 u84 84),Z1067,Z1067⟩,⟨(R u43 Z2222 43),(R Z7005 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3260 u111 111) u123 123),(R Z4586 u96 96)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4866 u96 96),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1315,(R Z5648 u90 90),Z1315,Z1315⟩,⟨Z2574,(R (R Z7344 u16 16) u30 30),Z2574,Z2574⟩,Z3620⟩,⟨⟨Z385,(R Z5142 u78 78),Z385,Z385⟩,⟨Z1754,(R Z6098 u64 64),Z1754,Z1754⟩,⟨Z2784,(R Z7656 u30 30),Z2784,Z2784⟩,Z3879⟩,⟨⟨(R Z747 u16 16),Z5266,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z2021 u40 40),(R Z6828 u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u124 Z3089 124),Z4231⟩,⟨⟨Z1111,(R Z5407 u84 84),Z1111,Z1111⟩,⟨(R u109 Z2317 109),(R Z7086 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3324,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1144,(R Z5471 u96 96),Z1144,Z1144⟩,⟨(R u109 Z2363 109),(R Z7218 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3437⟩,⟨⟨Z247,(R (R Z5060 u78 78) u90 90),Z247,Z247⟩,⟨Z1498,(R Z5753 u96 96),Z1498,Z1498⟩,⟨(R u124 Z2659 124),(R Z7402 u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3683⟩,⟨⟨(R u12 Z460 12),(R Z5170 u78 78),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1853,Z6723,Z1853,Z1853⟩,⟨Z2834,(R (R Z7795 u30 30) u64 64),Z2834,Z2834⟩,Z4036⟩,⟨⟨Z894,Z5301,Z894,Z894⟩,⟨(R u112 (R u104 Z2092 104) 112),(R Z6908 u30 30),(R u112 (R u104 Z2092 104) 112),(R u112 (R u104 Z2092 104) 112)⟩,(R Z3179 u64 64),(R Z4445 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4804,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1193 87),Z5505,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u113 Z2510 113),(R Z7293 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩,⟨⟨(R Z294 u78 78),(R (R Z5081 u78 78) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1575,(R Z5777 u96 96),Z1575,Z1575⟩,⟨(R u113 Z2719 113),(R Z7473 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3769⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5201 u84 84),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u45 Z1905 45),Z6761,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u104 Z2882 104),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨Z992,(R (R (R Z5342 u84 84) u90 90) u96 96),Z992,Z992⟩,⟨Z2178,Z6941,Z2178,Z2178⟩,Z3208,Z4552⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4850,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1224 u23 23),(R Z5619 u90 90),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u49 Z2531 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3566⟩,⟨⟨Z353,(R (R (R Z5117 u78 78) u90 90) u96 96),Z353,Z353⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5837,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2770,(R Z7577 u64 64),Z2770,Z2770⟩,Z3832⟩,⟨⟨(R u45 Z634 45),(R Z5238 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1979,(R Z6792 u64 64),Z1979,Z1979⟩,Z2965,(R Z4186 u78 78)⟩,⟨⟨Z1077,(R (R Z5378 u84 84) u96 96),Z1077,Z1077⟩,⟨(R u107 Z2239 107),(R Z7021 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3295 124),Z4616⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4874,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5709 u96 96),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u49 Z2588 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3637⟩,⟨⟨Z391,(R (R Z5148 u78 78) u96 96),Z391,Z391⟩,⟨Z1771,(R Z6242 u16 16),Z1771,Z1771⟩,⟨Z2789,(R Z7666 u64 64),Z2789,Z2789⟩,Z3884⟩,⟨⟨Z767,(R Z5270 u96 96),Z767,Z767⟩,⟨(R u104 Z2032 104),(R Z6851 u30 30),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R u124 (R (R Z3099 u108 108) u123 123) 124),Z4245⟩,⟨⟨Z1124,(R (R Z5433 u90 90) u96 96),Z1124,Z1124⟩,⟨(R u109 Z2325 109),(R Z7140 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4784 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1175 87),Z5475,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u112 (R u104 Z2475 104) 112),(R Z7237 u64 64),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,Z3454⟩,⟨⟨Z261,(R Z5065 u78 78),Z261,Z261⟩,⟨Z1510,(R Z5759 u96 96),Z1510,Z1510⟩,⟨(R u124 Z2671 124),(R Z7414 u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3707⟩,⟨⟨(R u12 Z475 12),(R Z5177 u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1863 u40 40),Z6733,(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2847,(R Z4124 u78 78)⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z5312,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u104 Z2098 104),(R Z6919 u16 16),(R u104 Z2098 104),(R u104 Z2098 104)⟩,(R Z3183 u30 30),(R Z4462 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4809,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1198 87),(R Z5602 u90 90),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u113 Z2515 113),(R Z7300 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3500⟩,⟨⟨(R Z298 u78 78),(R (R Z5087 u78 78) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5788 u96 96),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨Z2734,(R Z7492 u30 30),Z2734,Z2734⟩,Z3799⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5207 u84 84),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1939,(R Z6767 u16 16),Z1939,Z1939⟩,(R u104 Z2886 104),(R Z4157 u78 78)⟩,⟨⟨Z999,(R (R Z5348 u84 84) u90 90),Z999,Z999⟩,⟨(R Z2204 u108 108),(R Z6962 u30 30),(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R Z3232 u64 64),(R Z4559 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4855,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5630 u90 90),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u113 Z2551 113),(R Z7330 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩,⟨⟨Z365,(R (R Z5121 u78 78) u90 90),Z365,Z365⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5858,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2775,(R Z7602 u30 30),Z2775,Z2775⟩,Z3866⟩,⟨⟨(R Z665 u78 78),(R Z5243 u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1986,Z6802,Z1986,Z1986⟩,Z2978,(R Z4216 u96 96)⟩,⟨⟨Z1096,(R Z5384 u84 84),Z1096,Z1096⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z7059 u16 16) u30 30),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u124 (R u112 Z3302 112) 124),Z4636⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4882,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u92 (R u91 Z1388 91) 92),(R Z5715 u96 96),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,⟨(R u113 Z2613 113),(R Z7373 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3654⟩,⟨⟨(R u104 Z395 104),(R (R Z5153 u78 78) u96 96),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1778,(R Z6446 u64 64),Z1778,Z1778⟩,⟨Z2801,(R (R Z7704 u30 30) u64 64),Z2801,Z2801⟩,(R Z3978 u78 78)⟩,⟨⟨(R Z776 u111 111),(R Z5276 u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u112 (R u104 Z2077 104) 112),(R (R Z6855 u30 30) u64 64),(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,(R u45 Z3115 45),Z4249⟩,⟨⟨Z1129,(R Z5442 u90 90),Z1129,Z1129⟩,⟨Z2329,(R Z7169 u64 64),Z2329,Z2329⟩,Z3373,(R Z4753 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23259 ok23259)
