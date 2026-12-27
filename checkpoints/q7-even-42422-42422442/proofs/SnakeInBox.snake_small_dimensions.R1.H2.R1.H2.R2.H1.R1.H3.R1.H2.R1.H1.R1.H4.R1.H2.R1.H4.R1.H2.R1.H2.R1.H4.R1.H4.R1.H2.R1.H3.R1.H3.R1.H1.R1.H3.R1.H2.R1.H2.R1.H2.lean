import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 6936741474914936373286) (lf 57349)) (node (lf 61026049777679) (lf 139646432821264) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 927847081589604410) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 9445498652451324379144) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268778629) (lf 3375457) (lf 8781505956480817807402) (lf 10268778629)) (node (lf 65424767508519) (lf 8855355973274968883224) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206549) (lf 1044957718224109576) (lf 134705007206549) (lf 134705007206549)) (node (lf 8255348851) (lf 7674593209172499939340) (lf 8255348851) (lf 8255348851))) (node (node (lf 46732801122323) (lf 138551552344080) (lf 7231979464182001549372) (lf 46732801122323)) (node (lf 34638576148527) (lf 112163071557696) (lf 34638576148527) (lf 34638576148527)) (node (lf 1663131) (lf 1004396186532397094) (lf 1663131) (lf 1663131)) (node (lf 141303956283625) (lf 9445804899425009385484) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4362280977) (lf 136350381572154) (lf 4362280977) (lf 4362280977)) (node (lf 44535120437257) (lf 918833285130780718) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1062972120357503038) (lf 7047274535) (lf 7047274535)) (node (lf 2105473) (lf 8707709960891962720276) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335435) (lf 3506485) (lf 7231970444888118886438) (lf 1335435)) (node (lf 133602945163411) (lf 1135020364117164048) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125297862) (lf 9298059838636526469184) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 7674701293364533772296) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476885643) (lf 3195245) (lf 846774590507515954) (lf 11476885643)) (node (lf 66524279136281) (lf 112160789856286) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023641) (lf 1004407179904008204) (lf 2023641) (lf 2023641)) (node (lf 139104933028083) (lf 801717703244398604) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7822230218758660702340) (lf 12886237248) (lf 9445669817824467091516) (lf 7822230218758660702340)) (node (lf 105565935550622) (lf 136353133035596) (lf 105565935550622) (lf 105565935550622)) (node (lf 1056861) (lf 950363986388828202) (lf 1056861) (lf 1056861)) (node (lf 17114816747) (lf 801718802756026382) (lf 17114816747) (lf 17114816747))) (node (node (lf 15369412773) (lf 1135023667417153620) (lf 15369412773) (lf 15369412773)) (node (lf 128106595131529) (lf 1144019866924613678) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196226605860044900) (lf 1099008066416705644) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 8658034801) (lf 7674611236765148987428) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9003074048749571244070) (lf 9463472261)) (node (lf 64324987412501) (lf 116558433779736) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 9298276015816687157320) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946281) (lf 6124958620587021942796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863667727) (lf 3408249) (lf 9445588747533616136242) (lf 43433863667727)) (node (lf 94905178124558541550665754) (lf 16643981358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 1004407180038225934) (lf 5973385241) (lf 5973385241)) (node (lf 9298276040563618513108) (lf 1152998479011184652) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1677893641) (lf 810737553727979550) (lf 8707908142365311565886) (lf 1677893641)) (node (lf 17248559293) (lf 819741997224280094) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 1004407182454145074) (lf 1892547) (lf 1892547)) (node (lf 141304224719085) (lf 9445669792535699652622) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15637733513) (lf 1134990677302771728) (lf 15637733513) (lf 15637733513)) (node (lf 15772246155) (lf 9150404814656219037748) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 8707493781512778776584) (lf 15638241481) (lf 15638241481)) (node (lf 1157564759124345024) (lf 936838887815708708) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 1062942977796014122) (lf 13355786375)) (node (lf 134702322573477) (lf 7379508360984463310872) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080978823360118984) (lf 1004393985495842824) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107241) (lf 6567779557548658819084) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140957193) (lf 3441023) (lf 1153024867290284088) (lf 1140957193)) (node (lf 12886450356) (lf 112162400469046) (lf 12886450356) (lf 12886450356)) (node (lf 1007691) (lf 950352990869733412) (lf 1007691) (lf 1007691)) (node (lf 17114783975) (lf 7674728317161321299980) (lf 17114783975) (lf 17114783975))) (node (node (lf 86871821664394) (lf 819754099167117364) (lf 9445831971600308535400) (lf 86871821664394)) (node (lf 8412670172896167502018) (lf 927828389891883038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 134154579509304) (lf 7315693605) (lf 7315693605)) (node (lf 14093889002893577470062) (lf 801722101290909716) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 4093992973) (lf 86864505847824) (lf 4093992973) (lf 4093992973)) (node (lf 130305886871749) (lf 9371900851529957670964) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 7674584199774221926408) (lf 16846250155) (lf 16846250155)) (node (lf 3293449) (lf 9002866882067200196644) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3227943) (lf 8560054953404329705510) (lf 155655)) (node (lf 11142328850567594852366) (lf 918839882200645648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028331806735) (lf 1144019866924613690) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399416012) (lf 846751500763332616) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 900803497552822404) (lf 3490145) (lf 9445615764733333897258) (lf 900803497552822404)) (node (lf 105015642742935) (lf 9150666008041444212760) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 1004380791624548364) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 9002758782482003574796) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645083369476) (lf 1134996726496591896) (lf 8781505966376422457404) (lf 10182981059645083369476)) (node (lf 69823216705583) (lf 136352327729216) (lf 69823216705583) (lf 69823216705583)) (node (lf 761941) (lf 1004406082137194534) (lf 761941) (lf 761941)) (node (lf 1153058410315284696) (lf 8707601871202370748430) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1297071879068254224) (lf 1080971125838446656) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 99135754527527676485877828) (lf 100059450884142) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 1153037516237963332) (lf 16040927463) (lf 16040927463)) (node (lf 70927023841345) (lf 9003074038853966594068) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 8781496947082539794470) (lf 7158066364012550996100)) (node (lf 1089970077883973778) (lf 1135043453861691408) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8781650092016033906830) (lf 9150539929242110165056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735783) (lf 9445615746041636225032) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5167521805) (lf 3285391) (lf 1062947375842525234) (lf 5167521805)) (node (lf 66524816023577) (lf 136350046027806) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728663) (lf 1062965519932293132) (lf 1728663) (lf 1728663)) (node (lf 139104664576181) (lf 8560090967907697573900) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691241495) (lf 13691805772) (lf 9445777904215524180028) (lf 3691241495)) (node (lf 139650796011678) (lf 138552290541646) (lf 139650796011678) (lf 139650796011678)) (node (lf 876645) (lf 1004417077522071594) (lf 876645) (lf 876645)) (node (lf 70926889492541) (lf 936826793187803150) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10846928735012479320070) (lf 1135043458626453624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7969930299079227113608) (lf 1117005965339246638) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196226605860028488) (lf 1153055659186454644) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 141304359002361) (lf 9002776810074652622884) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 6936777505910978658346) (lf 10000375941)) (node (lf 31339638464533) (lf 139648178307096) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 9298276019115222040654) (lf 5436448785) (lf 5436448785)) (node (lf 62129856913489) (lf 7010402336126691033100) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113810124955783) (lf 3187075) (lf 9445777898717966041138) (lf 113810124955783)) (node (lf 35738222026805) (lf 12080070708) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901705) (lf 1071979316391034894) (lf 8120901705) (lf 8120901705)) (node (lf 9298262528114529304756) (lf 8560136003903971360780) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84122774184073) (lf 98966985670702) (lf 9445669822222513602628) (lf 84122774184073)) (node (lf 1630403) (lf 927828389891784734) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1062965522482430002) (lf 1925283) (lf 1925283)) (node (lf 139104664527069) (lf 6936714443421567451156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 127554490237064) (lf 12080021520) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535388872717) (lf 1080962874132086836) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016073) (lf 6272532570977943535624) (lf 16712016073) (lf 16712016073)) (node (lf 3187075) (lf 1098968476816965668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 7010609518202224869418) (lf 11208417415)) (node (lf 134702859460757) (lf 7527091320773662916632) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728595) (lf 116007603994632) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 7231862344203410636812) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035389073414974177288) (lf 3277185) (lf 1153025966801928248) (lf 10035389073414974177288)) (node (lf 138551351550132) (lf 138550679928886) (lf 138551351550132) (lf 138551351550132)) (node (lf 1827037) (lf 122606552809508) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 9002893890470824935436) (lf 2039929) (lf 2039929))) (node (node (lf 87421577519247) (lf 954870335466537012) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412670172895966150788) (lf 7600923336363444011038) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1004407183125233724) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902529086) (lf 8707664924895688933396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7315365925) (lf 918821190502694928) (lf 7315365925) (lf 7315365925)) (node (lf 130306155323589) (lf 9298276004821570879540) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194661) (lf 6936723444023752441864) (lf 7584194661) (lf 7584194661)) (node (lf 3162383) (lf 9445669804630327558180) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 9445498668943998795814) (lf 1204357)) (node (lf 32439284441139) (lf 918844280247222288) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322920481182758551566) (lf 1080977167783411770) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856929871) (lf 7010609499510527197192) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2885804043) (lf 3195235) (lf 8707908131370195288106) (lf 2885804043)) (node (lf 1107986125593821334) (lf 9372062965723380514840) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974937) (lf 950350790235832332) (lf 974937) (lf 974937)) (node (lf 68727597867093) (lf 6936741460621285212172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136283283) (lf 1335342) (lf 8560172059089269456956) (lf 117110136283283)) (node (lf 69823216672799) (lf 113263120072776) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369941) (lf 1062972118746890278) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 7674593210272011567118) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 1144019869408149568) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 105557411708974) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 1153044114113036368) (lf 16040911047) (lf 16040911047)) (node (lf 8658083953) (lf 747687701855387684) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 2483101701) (lf 3326265) (lf 9445588740936546369574) (lf 2483101701)) (node (lf 31339638579237) (lf 10200924184) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434573) (lf 9298276011418640646208) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452495) (lf 9002947931467330224136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112159649513604) (lf 3482023) (lf 7010609522600271380530) (lf 112159649513604)) (node (lf 11511308769138242404376) (lf 12214255662) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 2023623) (lf 1153044109549633548) (lf 2023623) (lf 2023623)) (node (lf 139104933028021) (lf 846753699786588172) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282175639) (lf 16107462768) (lf 9003083068043453907004) (lf 12282175639)) (node (lf 4362575929) (lf 138552693194836) (lf 4362575929) (lf 4362575929)) (node (lf 106994141370981130044981282) (lf 1062972119015325738) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672658288700) (lf 7674692289463813898254) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282290311) (lf 83565970915344) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443753096) (lf 1117024657037197358) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 6124949611188743929864) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304358969537) (lf 7010564478907416199204) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 8707664936990316838954) (lf 13221666949)) (node (lf 64325524299813) (lf 9150296712871999160344) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843385361) (lf 9298276037806919712880) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084186193) (lf 6051198665889813790732) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 113260302033034) (lf 3416479) (lf 9445831941913494585394) (lf 113260302033034)) (node (lf 68723570860085) (lf 116560312827956) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564368537) (lf 950352989795991572) (lf 14564368537) (lf 14564368537)) (node (lf 8121147447) (lf 9445579719443640451084) (lf 8121147447) (lf 8121147447))) (node (node (lf 118757524684948) (lf 105557613084718) (lf 8707908152260916215888) (lf 118757524684948)) (node (lf 97926681079912863791333380) (lf 1144001175226794014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 116011093688376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131228) (lf 9002749779680795328532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11476942986) (lf 13422362640) (lf 11476942986) (lf 11476942986)) (node (lf 59928551661581) (lf 8855337974269622157364) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 6051198663690790535176) (lf 7449960491) (lf 7449960491)) (node (lf 3285391) (lf 7674692301558441803812) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 8707709972986590625834) (lf 9739988966106397196292)) (node (lf 1098981675319574676) (lf 918817891968040984) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990867) (lf 950363984107126792) (lf 1990867) (lf 1990867)) (node (lf 141303419347153) (lf 8781388846397831544844) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3422773267) (lf 10939121680) (lf 1062963868517138488) (lf 3422773267)) (node (lf 35738356244511) (lf 13690830906) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 1004417077119418404) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 8781587004781436207116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 999903581552459926) (lf 878307492667850806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503794375) (lf 9150539910550412492830) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 1062965523153518652) (lf 16443613413) (lf 16443613413)) (node (lf 141304358887615) (lf 855765297222058004) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 34637770743847) (lf 100059182383120) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323533) (lf 7600923349557583544374) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 765686707202113544) (lf 8389501005) (lf 8389501005)) (node (lf 3195157) (lf 9445777891021384646692) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 846767993437749286) (lf 1204359)) (node (lf 92487031319406406334308386) (lf 1144024264971190288) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967695) (lf 1144050653250650170) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 8707709954294892953608) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13624254603) (lf 3228009) (lf 9003074050948594499626) (lf 13624254603)) (node (lf 31339772813337) (lf 100066161770526) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104419557378146326) (lf 122604942196748) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 112434676557187077582389300) (lf 8560054939110678544396) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 117110136283269) (lf 12215148598) (lf 9445615774628938547260) (lf 117110136283269)) (node (lf 106115691372703) (lf 138551887888456) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353229) (lf 116009885696042) (lf 16980353229) (lf 16980353229)) (node (lf 17114833147) (lf 8560054940210190172174) (lf 17114833147) (lf 17114833147))) (node (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 139646432919598) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 1099005866588143720) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067577) (lf 765702100364902436) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 8707800042780114944038) (lf 4630618117)) (node (lf 33538661834773) (lf 105563317338136) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523123217) (lf 8855355999663247949896) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144046262788374734) (lf 9003074032256896827400) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1171471) (lf 3277173) (lf 9002857882564526833714) (lf 1171471)) (node (lf 33539064487979) (lf 13690830894) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 1004396184921784334) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 1044912086343680012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282224791) (lf 16912769148) (lf 8707746012778725933118) (lf 12282224791)) (node (lf 11806492703664705601592) (lf 139654083887216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876163) (lf 1153037514493132842) (lf 1876163) (lf 1876163)) (node (lf 141304224768237) (lf 9445579720543152078862) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1368229) (lf 900803493189845008) (lf 1368229) (lf 1368229)) (node (lf 15772262603) (lf 1144050653250650158) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 7010393326728413020168) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304224686273) (lf 9002812838871671652388) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 855777391849963562) (lf 1006706695)) (node (lf 103915996995749) (lf 83566776401944) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178595529) (lf 950336496316022792) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 8707529812508821061644) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361898509) (lf 3539325) (lf 1044938474622779448) (lf 44531361898509)) (node (lf 8389140541) (lf 139650057355316) (lf 8389140541) (lf 8389140541)) (node (lf 1117012018828214424) (lf 1044951121959649300) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 16712130791) (lf 8707718963693170966540) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 138549404860462) (lf 9445804936808404729936) (lf 1269787)) (node (lf 125908377215173) (lf 7527091324072197799966) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 116012436029496) (lf 7047258181) (lf 7047258181)) (node (lf 9335178535360133824700) (lf 765693304271880212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 128654337392778) (lf 16107044880) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827939109294114947084) (lf 8855355988668131672116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 8707529810309797806088) (lf 15906726059) (lf 15906726059)) (node (lf 3383707) (lf 9002857874867945439268) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143287027277828) (lf 3490135) (lf 7231979454286396899370) (lf 9740205143287027277828)) (node (lf 34638441930803) (lf 9150449835259330035736) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327135043605) (lf 936823494854443016) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 747674507715854348) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013723795) (lf 112163272884240) (lf 1071986461069115448) (lf 12013723795)) (node (lf 69823350956087) (lf 16643981370) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 1099000915631702052) (lf 1728715) (lf 1728715)) (node (lf 113643749955258445950812216) (lf 9445777877827245113356) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2080579601) (lf 112163272884282) (lf 2080579601) (lf 2080579601)) (node (lf 8486430125394151096454) (lf 9298275992726942973982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 1099000917242314812) (lf 16443547813) (lf 16443547813)) (node (lf 9445881521099733975230) (lf 1098959680723943444) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 61027123585067) (lf 116553870065680) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629901) (lf 9371864823832450269238) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 7674611221371986198536) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277089) (lf 9445804912619148918820) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 7010528451209908797478) (lf 90117)) (node (lf 61027123585039) (lf 1080962874132037648) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707854107422429315212) (lf 954868679756480570) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 6936777487219280986120) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 110511187370117) (lf 3408225) (lf 9002866885365735079978) (lf 110511187370117)) (node (lf 34638307680295) (lf 9298077831044803428376) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 1062965519663857672) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852679219) (lf 8560036924712169029644) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801155093) (lf 13087473688) (lf 7674701321951836094524) (lf 46732801155093)) (node (lf 34638576148511) (lf 113262583201856) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 116009617260582) (lf 2056347) (lf 2056347)) (node (lf 136905641238745) (lf 9445831921022773657612) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 204817) (lf 136352529055802) (lf 204817) (lf 204817)) (node (lf 57730333745221) (lf 954862082686615598) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 1071979319612260414) (lf 7449927719) (lf 7449927719)) (node (lf 70927023841401) (lf 8781496937186935144468) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597579) (lf 3359031) (lf 7674692302657953431590) (lf 1597579)) (node (lf 819754100241744018) (lf 1117024657037197328) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8191291231262545068174) (lf 9371846814931498893376) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110621361574202983892762670) (lf 8707718961494147710984) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 13624500363) (lf 3244397) (lf 855781789896474674) (lf 13624500363)) (node (lf 35737953542169) (lf 113260301500446) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777815) (lf 950367282910494732) (lf 1777815) (lf 1777815)) (node (lf 136905641320661) (lf 6936777489418304241676) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954862087049461892) (lf 13087801408) (lf 8707908141265799938108) (lf 954862087049461892)) (node (lf 139650863194294) (lf 139651667968076) (lf 139650863194294) (lf 139650863194294)) (node (lf 1056849) (lf 1004407181917274154) (lf 1056849) (lf 1056849)) (node (lf 2072701) (lf 6936777490517815869454) (lf 2072701) (lf 2072701))) (node (node (lf 15369281669) (lf 1117024662070427760) (lf 15369281669) (lf 15369281669)) (node (lf 119311039013001) (lf 927851479636181038) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040712) (lf 1153051261139943532) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 8658034753) (lf 8560054952304818077732) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 9445795906519405789222) (lf 10000343173)) (node (lf 33538930286629) (lf 131951596797976) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843418185) (lf 9372081006510169096264) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084202605) (lf 6272532573176966791180) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 81604190059559036492267526) (lf 3424633) (lf 8707800049377184710706) (lf 81604190059559036492267526)) (node (lf 94905178124558541550600218) (lf 16912449582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729161) (lf 1004417075643023374) (lf 729161) (lf 729161)) (node (lf 9298276040563618513076) (lf 7010609501709550452748) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3825410069) (lf 819744752982736926) (lf 9003074061943710777406) (lf 3825410069)) (node (lf 140750441922748) (lf 86865311285278) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 950367285460631602) (lf 1892515) (lf 1892515)) (node (lf 141304224719069) (lf 6272631656766815633428) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1351817) (lf 1143997876691730448) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 900818886352912436) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 8781280757807751200776) (lf 136905372803273) (lf 136905372803273)) (node (lf 1157564758855909568) (lf 1044925280483213348) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 1071950177184972842) (lf 10134610055)) (node (lf 134702322573461) (lf 9150395792063801491480) (lf 134702322573461) (lf 134702322573461)) (node (lf 131955422773452) (lf 950352988990685192) (lf 131955422773452) (lf 131955422773452)) (node (lf 141303419363565) (lf 738667308461096972) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 44531361882121) (lf 3473791) (lf 936853181466918968) (lf 44531361882121)) (node (lf 138551351550132) (lf 116560447045686) (lf 138551351550132) (lf 138551351550132)) (node (lf 614427) (lf 1004396186398179364) (lf 614427) (lf 614427)) (node (lf 17114783927) (lf 8560172032700990390284) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 878301994975412276) (lf 9445831973799331790956) (lf 1302559)) (node (lf 7822338331541218279556) (lf 1080950779504181278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 134155384815672) (lf 7852564549) (lf 7852564549)) (node (lf 14093889002893577470014) (lf 6936777493816350752788) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 7315365931) (lf 810734797835190288) (lf 7315365931) (lf 7315365931)) (node (lf 112713566560397) (lf 9150666023434607001652) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 8707601867903835865096) (lf 15772246187) (lf 15772246187)) (node (lf 3326217) (lf 9445588739837034741796) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 8707628905994274553894) (lf 77978150488493595035746308)) (node (lf 1974465) (lf 1080969471201902608) (lf 1974465) (lf 1974465)) (node (lf 43435743043599) (lf 927851479636181050) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930598604) (lf 936823494652919816) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1138699) (lf 3514795) (lf 8707800044979138199594) (lf 1138699)) (node (lf 855784546461073558) (lf 9298239960631389061144) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9002984002601856041108) (lf 950340894631034892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315699) (lf 9445480640251838119948) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981059645284720644) (lf 1135014318682636312) (lf 9002866895261339729980) (lf 10182981059645284720644)) (node (lf 69823216705567) (lf 138551351017536) (lf 69823216705567) (lf 69823216705567)) (node (lf 761933) (lf 1044951123167608870) (lf 761933) (lf 761933)) (node (lf 1121531563521933528) (lf 8781388847497343172622) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 303139) (lf 1116999922857476160) (lf 303139) (lf 303139)) (node (lf 99135164195684672269221896) (lf 864791188308672558) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1044957723055947856) (lf 16577798375) (lf 16577798375)) (node (lf 70927023808625) (lf 9445795896623801139220) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1089541) (lf 3211577) (lf 9445579733737291612198) (lf 1089541)) (node (lf 1089971177395601554) (lf 1144050653250650128) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1712209) (lf 9150666030031676768320) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 8560226073697495678984) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887797105876965343236) (lf 3342703) (lf 1071954575231483954) (lf 9887797105876965343236)) (node (lf 11511056563710617616408) (lf 138549069316126) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827015) (lf 1062972117002059788) (lf 1827015) (lf 1827015)) (node (lf 134706483601589) (lf 8707664920497642422284) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10268893331) (lf 13826023502) (lf 8781713131959281877052) (lf 10268893331)) (node (lf 1581121) (lf 139651802185806) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1044951123436044330) (lf 942183) (lf 942183)) (node (lf 68727329366077) (lf 1062927584633225230) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10847144912193109418018) (lf 1144050657881211000) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8560226109437932765320) (lf 1135020364117164078) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 1153055659991761012) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304359002353) (lf 9445498667844487168036) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 7010564482205951082538) (lf 11074117765)) (node (lf 64325255864357) (lf 711652307095502872) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418129) (lf 9372081009808703979598) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084202577) (lf 8707502790911056789516) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 86871016292486) (lf 3219847) (lf 9003074055346641010738) (lf 86871016292486)) (node (lf 4362575931) (lf 105565196386356) (lf 4362575931) (lf 4362575931)) (node (lf 8120901657) (lf 1153044109683851278) (lf 8120901657) (lf 8120901657)) (node (lf 9298276040562678857908) (lf 8707709956493916209164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 119307280490633) (lf 107214463729710) (lf 9003074065242245660740) (lf 119307280490633)) (node (lf 1663171) (lf 1080950779504082974) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1098994319501459506) (lf 1990851) (lf 1990851)) (node (lf 139104664527037) (lf 7010501419716539875348) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1400875) (lf 12214255632) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1116991671687921716) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063176) (lf 6936615357632695353352) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195139) (lf 1153011673150717988) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 7231970447087142141994) (lf 13356032135)) (node (lf 134702322458773) (lf 8855256894083166552088) (lf 134702322458773) (lf 134702322458773)) (node (lf 696403) (lf 122604673761288) (lf 696403) (lf 696403)) (node (lf 17248952559) (lf 7674584201973245181964) (lf 17248952559) (lf 17248952559))) (node (node (lf 1204243) (lf 1335312) (lf 936856480001851448) (lf 1204243)) (node (lf 1564735) (lf 139650191573046) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 950362886474530852) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 9445615748240659480588) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 105014032031887) (lf 1116999922052169780) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 9371810767442782191646) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 950367286131720252) (lf 16443580645) (lf 16443580645)) (node (lf 141304358985975) (lf 9002812830075578630164) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 7315169293) (lf 927828389891653648) (lf 7315169293) (lf 7315169293)) (node (lf 114912724033677) (lf 918834384642457654) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 7674593206973476683784) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293455) (lf 8707908128071660404772) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 801731996895559718) (lf 1335429)) (node (lf 63225878470707) (lf 927851479636181008) (lf 63225878470707) (lf 63225878470707)) (node (lf 12322920481182758518798) (lf 1117024657037197370) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856929839) (lf 7231970428395444469768) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9597722763) (lf 3342691) (lf 9003056036550084984874) (lf 9597722763)) (node (lf 1107989974220062870) (lf 9372080980121890029592) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729111) (lf 950352989259120652) (lf 729111) (lf 729111)) (node (lf 68727597867061) (lf 7010528436916257636364) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516071190661) (lf 1597486) (lf 8707746011679214305340) (lf 99516071190661)) (node (lf 69823216607263) (lf 116561655005256) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369933) (lf 1071979318001647654) (lf 8389369933) (lf 8389369933)) (node (lf 8523849851) (lf 8707610878401625505806) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 1144021520621748288) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 109955995090990) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1062977069569114216) (lf 16040911015) (lf 16040911015)) (node (lf 70927023743041) (lf 6936723459416915230756) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 7674728331454972461094) (lf 4630585349)) (node (lf 31339638579221) (lf 98966247473176) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 9372062987713613070400) (lf 44535523155985) (lf 44535523155985)) (node (lf 9372026984762366017742) (lf 9445669789237164769288) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13691363466) (lf 3506545) (lf 7674692309255023198258) (lf 13691363466)) (node (lf 11511308769138242387992) (lf 475182) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1630359) (lf 1004392886386851854) (lf 1630359) (lf 1630359)) (node (lf 136905641205973) (lf 855760899175546892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671546515) (lf 16107724912) (lf 9445804925813288452156) (lf 10671546515)) (node (lf 70922862567481) (lf 139652204838996) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892581) (lf 1071972721200316458) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672121417788) (lf 8560136005003482988558) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15503646887) (lf 819738698689216528) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1135039055815114798) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 6272523563778688778248) (lf 16712016103) (lf 16712016103)) (node (lf 141304358904001) (lf 7674647265562168016932) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 9002812842170206535722) (lf 13221798021)) (node (lf 64325524299797) (lf 9371657641756916432920) (lf 64325524299797) (lf 64325524299797)) (node (lf 7583965201) (lf 9372063014101892137072) (lf 7583965201) (lf 7583965201)) (node (lf 70926084153425) (lf 666609714423037964) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 113260302033030) (lf 3441021) (lf 855787287454646328) (lf 113260302033030)) (node (lf 8389107771) (lf 131953475846196) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 116008409301012) (lf 16711885001) (lf 16711885001)) (node (lf 8523800631) (lf 7231979437793722482700) (lf 8523800631) (lf 8523800631))) (node (node (lf 972861642219094152) (lf 131952334995502) (lf 9003056057440805912656) (lf 972861642219094152)) (node (lf 97926681115941660810297348) (lf 819741997492781086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 122608163455032) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131196) (lf 9445471637450629873684) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15704875170) (lf 13690830864) (lf 15704875170) (lf 15704875170)) (node (lf 100344827939109294114947140) (lf 9150485879449511854132) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 6272559592575707807752) (lf 16040960235) (lf 16040960235)) (node (lf 3318163) (lf 8560136017098110894116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 3490133) (lf 8781496949281563050026) (lf 9740205138888510980100)) (node (lf 1098977826827436180) (lf 1080947480969297944) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728659) (lf 1004407179635572744) (lf 1728659) (lf 1728659)) (node (lf 17248952557) (lf 9002749775282748817420) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403094675) (lf 98966985670672) (lf 1098992666072973368) (lf 10403094675)) (node (lf 69823350956091) (lf 13825065018) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 1062965521542905892) (lf 1827019) (lf 1827019)) (node (lf 66528305946681) (lf 9445669791436188024844) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 999903581552459918) (lf 1116992774085738550) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13490512007) (lf 9298113863140357341214) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 1062972120223285308) (lf 15906676933) (lf 15906676933)) (node (lf 140204578824383) (lf 882786895388934164) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 25841409253391) (lf 3892690960) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 7527172402059630149686) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 6936741458422261956616) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3277077) (lf 8781713118765142343716) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 1062940778772758566) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 927853678659469328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 7600959383852160712768) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 8781496930589865377800) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10403045515) (lf 3260777) (lf 9445795908718429044778) (lf 10403045515)) (node (lf 66524279136309) (lf 10603675678) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777875) (lf 950362884863918092) (lf 1777875) (lf 1777875)) (node (lf 112434528969722038816768052) (lf 8707628891700623392780) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 810731505810817156) (lf 13087719478) (lf 8560226102284798001212) (lf 810731505810817156)) (node (lf 140200686117047) (lf 139651399532616) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827023) (lf 122606955462698) (lf 1827023) (lf 1827023)) (node (lf 16980599027) (lf 8707628892800135020558) (lf 16980599027) (lf 16980599027))) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 927847081589604398) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1153049062116687976) (lf 1908841) (lf 1908841)) (node (lf 70926889590849) (lf 6936741473815424745508) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 9002947947960004640806) (lf 2483200005)) (node (lf 64325524299827) (lf 109961363914776) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965263) (lf 8855365006862502707272) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788341966) (lf 9445795890026731372552) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 25840603766799) (lf 3309941) (lf 9445579740334361378866) (lf 25840603766799)) (node (lf 34638576115755) (lf 13825065006) (lf 34638576115755) (lf 34638576115755)) (node (lf 729173) (lf 122605076414478) (lf 729173) (lf 729173)) (node (lf 139104664461493) (lf 1062926485121597452) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159239) (lf 16913031292) (lf 9002893917958615629886) (lf 12282159239)) (node (lf 12953575613) (lf 138555109113976) (lf 12953575613) (lf 12953575613)) (node (lf 1876131) (lf 1153044111562899498) (lf 1876131) (lf 1876131)) (node (lf 139105067245805) (lf 7674728318260832927758) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15637733541) (lf 927825091356721168) (lf 15637733541) (lf 15637733541)) (node (lf 13758980235) (lf 1144052852273938478) (lf 13758980235) (lf 13758980235)) (node (lf 16175145189) (lf 7231754255613330292744) (lf 16175145189) (lf 16175145189)) (node (lf 141303956250817) (lf 9445534696641506197540) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 882798990016839722) (lf 2617319431)) (node (lf 103915996995733) (lf 864774695634190360) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178579145) (lf 1004379691844468744) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577380161132323242064) (lf 9002677717688710758412) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1140973577) (lf 3359103) (lf 1062952873400696888) (lf 1140973577)) (node (lf 8389107765) (lf 12214288438) (lf 8389107765) (lf 8389107765)) (node (lf 761931) (lf 1062965520469164052) (lf 761931) (lf 761931)) (node (lf 16712130743) (lf 8781505939988143390732) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959676955) (lf 138551552344110) (lf 9445831958406169002064) (lf 3959676955)) (node (lf 125907571875973) (lf 7600878300367170224158) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 122609505796152) (lf 7047258149) (lf 7047258149)) (node (lf 9445872510601273245884) (lf 6936741465019331723284) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4093992997) (lf 16643981328) (lf 4093992997) (lf 4093992997)) (node (lf 100344827939109294114897932) (lf 9150503893848021368884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 9445399573259522048008) (lf 16846282987) (lf 16846282987)) (node (lf 3178761) (lf 9445579732637779984420) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10268778631) (lf 3391835) (lf 7674701312056231444522) (lf 10268778631)) (node (lf 31339772796967) (lf 7527172385566955733016) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 950373879711924232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952529) (lf 6936723446222775697420) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013756563) (lf 131952334995472) (lf 1099008059235991608) (lf 12013756563)) (node (lf 35738356146207) (lf 16912449594) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056403) (lf 1153037514090479652) (lf 2056403) (lf 2056403)) (node (lf 113643749955258445145505848) (lf 8781713105571002810380) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 253977) (lf 116561319460922) (lf 253977) (lf 253977)) (node (lf 1646665) (lf 9372062969021915398174) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1153037515701092412) (lf 15369543845) (lf 15369543845)) (node (lf 9445881521099197104318) (lf 1153002877057695764) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 61026049810447) (lf 131948911902736) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 9150512902146787754038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 8560054936911655288840) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178789) (lf 9445831934216913190948) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 7231889380094826070054) (lf 155653)) (node (lf 11142328850567594852390) (lf 136347495383056) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898083468) (lf 1116998268757737530) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399416036) (lf 7674647250169005228040) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13490004101) (lf 3440993) (lf 9445588743135569625130) (lf 13490004101)) (node (lf 93696104730989123407855638) (lf 8855364980474223640600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 1098994316682887176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846332147) (lf 8707610877302113878028) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836929063844724740) (lf 1080953530968047640) (lf 8560145037491505184828) (lf 10182836929063844724740)) (node (lf 69823216705591) (lf 116561118134336) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 122606687027238) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445854497302812360920) (lf 6272631653468280750094) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 532505) (lf 139648916504634) (lf 532505) (lf 532505)) (node (lf 57729259970569) (lf 1080962874132037678) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 1153044112905076798) (lf 7986798631) (lf 7986798631)) (node (lf 70927023841393) (lf 9002857866071852417044) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1335443) (lf 3408183) (lf 8560136018197622521894) (lf 1335443)) (node (lf 1089971177462849698) (lf 1135039055815114768) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 8781650092566125297806) (lf 9150512907644345892928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735787) (lf 7674728314962298044424) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 936846584397103154) (lf 7453250302387237781643)) (node (lf 66524816023605) (lf 116558836432926) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728711) (lf 1004417075508805644) (lf 1728711) (lf 1728711)) (node (lf 136905641320629) (lf 7010564465713276665868) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 954862087250813060) (lf 13423108168) (lf 8781695117560772362300) (lf 954862087250813060)) (node (lf 139650863194270) (lf 116562057658446) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585337443753328720) (lf 950367284923760682) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 70926889558125) (lf 7674647253467540111374) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1026919682161262724) (lf 1135039060579942512) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035209) (lf 1080976068271767598) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757368004680) (lf 1153051261945249900) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 8657969217) (lf 8707628904894762926116) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 9003083055948826001446) (lf 11074084997)) (node (lf 33538930286613) (lf 136349643374616) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535388905489) (lf 8855365009061525962828) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 639588116658765836) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 9445669812326908952626) (lf 81605370723237347941498886)) (node (lf 94905178115550791936065562) (lf 17046683694) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 991321) (lf 1044957718626762766) (lf 991321) (lf 991321)) (node (lf 9298276040563618382004) (lf 7231970430594467725324) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 31337759285257) (lf 878301993499017246) (lf 9003083069142965534782) (lf 31337759285257)) (node (lf 565315) (lf 864777994169073694) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 950373882530496562) (lf 1990891) (lf 1990891)) (node (lf 141304224719037) (lf 6567779561946705330196) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1908901) (lf 10603446288) (lf 1908901) (lf 1908901)) (node (lf 42336231399437) (lf 918833285130829876) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081641) (lf 9002641686692668473352) (lf 16712081641) (lf 16712081641)) (node (lf 1157563659344281792) (lf 1062939679261130788) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 1098971775351849002) (lf 11208351879)) (node (lf 103915996881045) (lf 819738698957897752) (lf 103915996881045) (lf 103915996881045)) (node (lf 131955422773448) (lf 1004396184519131144) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107217) (lf 6936714439023520940044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435957261) (lf 3506559) (lf 1062953972912341048) (lf 5435957261)) (node (lf 16913006781) (lf 131953610063926) (lf 16913006781) (lf 16913006781)) (node (lf 1007643) (lf 950357388916310052) (lf 1007643) (lf 1007643)) (node (lf 16577781943) (lf 8707745985290935238668) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112399) (lf 98966985719860) (lf 4228112399) (lf 4228112399)) (node (lf 8412634141899923931268) (lf 1116979577060016158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 140751649374264) (lf 7852564517) (lf 7852564517)) (node (lf 14093889002893577404478) (lf 7010564470111323176980) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 7315218445) (lf 819741997224149008) (lf 7315218445) (lf 7315218445)) (node (lf 130305886871693) (lf 9298239976024551850036) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 9445471630853560107016) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195149) (lf 8707800041680603316260) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 8781415882289246978086) (lf 1106053)) (node (lf 1966272) (lf 1116998268757737488) (lf 1966272) (lf 1966272)) (node (lf 12322920481182758551622) (lf 1080973869248479290) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1135039063399366860) (lf 1062924286098341896) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1006739467) (lf 3539297) (lf 8781587021274110623786) (lf 1006739467)) (node (lf 1107989974220161190) (lf 9372026936926361485336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002017000365523092) (lf 950349690724188172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 6567806579146423091212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190675) (lf 10940039198) (lf 9445588753031174275132) (lf 99516071190675)) (node (lf 34638307647519) (lf 139650862661696) (lf 34638307647519) (lf 34638307647519)) (node (lf 1024093) (lf 1044957720237375526) (lf 1024093) (lf 1024093)) (node (lf 1153058410315186392) (lf 6272640660667535507470) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 319523) (lf 1135012670153392192) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 1116992771199516718) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 1062972121565462608) (lf 15638257863) (lf 15638257863)) (node (lf 8658083961) (lf 9445831925420820168724) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 872488965) (lf 3277113) (lf 7674701309857208188966) (lf 872488965)) (node (lf 1482805) (lf 1144052852273938448) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 9298239982621621616704) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735759) (lf 8707800026287440527368) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9463480452) (lf 3375473) (lf 1098976173398360114) (lf 9463480452)) (node (lf 11511308769138242404404) (lf 139648580960286) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 2023647) (lf 1098994316951322636) (lf 2023647) (lf 2023647)) (node (lf 139104933028069) (lf 9002812825677532119052) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671562903) (lf 14228414548) (lf 9003074060844199149628) (lf 10671562903)) (node (lf 35738356260921) (lf 131955623329876) (lf 35738356260921) (lf 35738356260921)) (node (lf 942187) (lf 1044957720505810986) (lf 942187) (lf 942187)) (node (lf 114852675792889672658419804) (lf 7010609502809062080526) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10847144907794593103878) (lf 1144052856904466556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8560262138234951729288) (lf 1144027563506122798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 5239505895649074839560) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304359002305) (lf 801730897383931940) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 7674647268860702900266) (lf 13221601413)) (node (lf 64325255864341) (lf 711652307900809240) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965257) (lf 9150666041026793046100) (lf 7583965257) (lf 7583965257)) (node (lf 70926084186217) (lf 8781289767206029213708) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 927828394254614662) (lf 3375485) (lf 9445795913116475555890) (lf 927828394254614662)) (node (lf 68723839311931) (lf 109963242962996) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368585) (lf 1004392886789505044) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 8781496932788888633356) (lf 2023543) (lf 2023543))) (node (node (lf 84122707067016) (lf 10939220014) (lf 9445795923012080205892) (lf 84122707067016)) (node (lf 1613893) (lf 1116979577059917854) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1099000916571226162) (lf 1990819) (lf 1990819)) (node (lf 139104664395965) (lf 7674584206371291693076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959808043) (lf 475152) (lf 3959808043) (lf 3959808043)) (node (lf 59929625468997) (lf 7527172400960118521908) (lf 59929625468997) (lf 59929625468997)) (node (lf 1925227) (lf 7674485120582419595272) (lf 1925227) (lf 1925227)) (node (lf 3219847) (lf 7010609514903689986084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7674692304856976687146) (lf 7305658333200028598407)) (node (lf 846776247694688404) (lf 9150404799263056248856) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1745107) (lf 950362884595482632) (lf 1745107) (lf 1745107)) (node (lf 16175194321) (lf 8560027917512914272268) (lf 16175194321) (lf 16175194321))) (node (node (lf 3422724115) (lf 548880) (lf 1062957271447273528) (lf 3422724115)) (node (lf 35738356244535) (lf 12885426234) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 1004406082002976804) (lf 1810635) (lf 1810635)) (node (lf 70926621122665) (lf 8560226075896518934540) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 105014031999119) (lf 1135014320561684532) (lf 105014031999119) (lf 105014031999119)) (node (lf 5302198343) (lf 8855355976573503766558) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 1004417078730031164) (lf 15638241477) (lf 15638241477)) (node (lf 141304358985967) (lf 9445534687845413175316) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 7315365901) (lf 1116979577059786768) (lf 7315365901) (lf 7315365901)) (node (lf 130306960662733) (lf 1116992771199549494) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389533805) (lf 8707610875103090622472) (lf 8389533805) (lf 8389533805)) (node (lf 3522833) (lf 8781695104366632828964) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 6936777503711955402790) (lf 1597573)) (node (lf 63225878437907) (lf 1080973869248479248) (lf 63225878437907) (lf 63225878437907)) (node (lf 114912858300559) (lf 1144046255204073530) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 7674692286165279014920) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403029131) (lf 3178857) (lf 9445777894319919530026) (lf 10403029131)) (node (lf 9076653868811560468630) (lf 10603577374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974919) (lf 950357387305697292) (lf 974919) (lf 974919)) (node (lf 66528305913909) (lf 7231889365801174908940) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117108257235077) (lf 12080930868) (lf 8781532987974186729532) (lf 117108257235077)) (node (lf 96111964126363120197550110) (lf 131954818023496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 1153044111294464038) (lf 14832804045) (lf 14832804045)) (node (lf 8389615675) (lf 765690005736996878) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368227) (lf 1117002671837872200) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 113254932627502) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1062977070374420584) (lf 16577781927) (lf 16577781927)) (node (lf 8658083905) (lf 9445480653445977653284) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 8707745999584586399782) (lf 1409392645)) (node (lf 64325255864371) (lf 100065759117336) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465225) (lf 9372081002112122585152) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374758) (lf 8707908112678497615880) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112159649513604) (lf 3178869) (lf 8707709977384637136946) (lf 112159649513604)) (node (lf 34638710399027) (lf 12885426222) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 1004393985898496014) (lf 2023575) (lf 2023575)) (node (lf 136905641205941) (lf 882782497342423052) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282159251) (lf 16644333688) (lf 9445831947411052724284) (lf 12282159251)) (node (lf 8657575997) (lf 136355548954736) (lf 8657575997) (lf 8657575997)) (node (lf 1925349) (lf 1071979318270083114) (lf 1925349) (lf 1925349)) (node (lf 114852675792886373586534460) (lf 8707709957593427836942) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 127005875298439) (lf 83566776221712) (lf 127005875298439) (lf 127005875298439)) (node (lf 5302231115) (lf 1144046255204073518) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 630578718380752904) (lf 15638257865) (lf 15638257865)) (node (lf 141304224751857) (lf 8707664933691781955620) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 9445534699940041080874) (lf 7231862348606289805445)) (node (lf 64324987297813) (lf 810731499300438040) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 9372081028500401651824) (lf 114912858317001) (lf 114912858317001)) (node (lf 111225898279995991999184976) (lf 6936642381429482881036) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9346855575561) (lf 3473789) (lf 882808885621522488) (lf 9346855575561)) (node (lf 4362575925) (lf 136351522422836) (lf 4362575925) (lf 4362575925)) (node (lf 14564270233) (lf 950362885400789012) (lf 14564270233) (lf 14564270233)) (node (lf 16712130803) (lf 7674701295563557027852) (lf 16712130803) (lf 16712130803))) (node (node (lf 118757524684936) (lf 136350381572142) (lf 9445777915210640457808) (lf 118757524684936)) (node (lf 97926681115943859833552900) (lf 7084369466302363254814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 116011227922488) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345000124) (lf 6936723450620822208532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128654337392778) (lf 13825064976) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344237589254090412032012) (lf 9371846808334429126708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 6936642379230459625480) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 8707709969688055742500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3359063) (lf 9002857878166480322602) (lf 9740205143286557491204)) (node (lf 1098981675319459988) (lf 1116976278525132824) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1744981) (lf 950367282642059272) (lf 1744981) (lf 1744981)) (node (lf 16175177937) (lf 9445471633052583362572) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013707411) (lf 107214597963792) (lf 1153035862406725688) (lf 12013707411)) (node (lf 35738356211759) (lf 14227767354) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056415) (lf 1062972118612672548) (lf 2056415) (lf 2056415)) (node (lf 70926621024313) (lf 8707908114877520871436) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 999903581552427150) (lf 1116999922186387510) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15503843527) (lf 9150666011339979096094) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 1071979319478042684) (lf 15906676901) (lf 15906676901)) (node (lf 140204310388927) (lf 936830091722686484) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 61026049810471) (lf 109955994992656) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 9298059833138968330294) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 7010528434717234380808) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293461) (lf 9003074047650059616292) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 1153012772662345766) (lf 1597575)) (node (lf 100617462112403) (lf 1080976068271767568) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717199) (lf 8855337980866691924032) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332567834702) (lf 9002857859474782650376) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11476787339) (lf 3309929) (lf 9445804915917683802154) (lf 11476787339)) (node (lf 35737953558553) (lf 105563719991326) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 1004406080392364044) (lf 1827033) (lf 1827033)) (node (lf 112434676543674628493180980) (lf 8781415867995595816972) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954846693886673028) (lf 1335354) (lf 8707800054874742849596) (lf 954846693886673028)) (node (lf 140200686117023) (lf 116561923440716) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 950362886877184042) (lf 2089183) (lf 2089183)) (node (lf 16980599019) (lf 8781415869095107444750) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348927598900822020) (lf 1135019269370642508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107668906181) (lf 1116998268757737518) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 1071986468652433516) (lf 66528037642313) (lf 66528037642313)) (node (lf 8658067569) (lf 7010528450110397169700) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630683653) (lf 3195197) (lf 9445669805729839185958) (lf 4630683653)) (node (lf 29140480991253) (lf 112160387203096) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 9150666034429723279432) (lf 5436465169) (lf 5436465169)) (node (lf 1144045712696983758) (lf 9445831918823750402056) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43432789811215) (lf 3252619) (lf 7674701316454277955634) (lf 43432789811215)) (node (lf 94902964506261946789871642) (lf 14227767342) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385289) (lf 950362884998135822) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 1071933684510556172) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6715326495144419672198) (lf 17046986878) (lf 8707800055974254477374) (lf 6715326495144419672198)) (node (lf 141300197744829) (lf 139654620758136) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925351) (lf 122607492333618) (lf 1925351) (lf 1925351)) (node (lf 139105067245757) (lf 8560226076996030562318) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1368201) (lf 1080947480969019408) (lf 1368201) (lf 1368201)) (node (lf 15772278987) (lf 819754092120686644) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899593) (lf 7674476113383164837896) (lf 136904835899593) (lf 136904835899593)) (node (lf 1157564759124410608) (lf 846766893926121508) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 2617368583) (lf 3375437) (lf 936842186350592042) (lf 2617368583)) (node (lf 134702859460787) (lf 1116976278525034520) (lf 134702859460787) (lf 134702859460787)) (node (lf 1080978823360118984) (lf 950340894362599432) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13577380161132323209296) (lf 9445399575458545303564) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44531361898505) (lf 3383707) (lf 1071960072789655608) (lf 44531361898505)) (node (lf 11658900736126696767540) (lf 105565330604086) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1007709) (lf 1098994317488193556) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 9002866868873060663308) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579283) (lf 139648916504622) (lf 9003074085033454960744) (lf 10671579283)) (node (lf 125908377247941) (lf 9371765731446508404766) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 127557509644344) (lf 7852630117) (lf 7852630117)) (node (lf 2089087) (lf 7231889370199221420052) (lf 2089087) (lf 2089087))) (node (node (lf 2885984269) (lf 16912449552) (lf 2885984269) (lf 2885984269)) (node (lf 130306155323595) (lf 9371864822732938641460) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 6272631650169745866760) (lf 16040943819) (lf 16040943819)) (node (lf 3211529) (lf 8707718976887310499876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370119) (lf 3440987) (lf 8560145027595900534826) (lf 110511187370119)) (node (lf 34638441930791) (lf 7600959361861928157208) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 1004417075240370184) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014928) (lf 7010510422517748121612) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7748434236364146507923) (lf 131954482479120) (lf 1153051255569743928) (lf 7748434236364146507923)) (node (lf 69823350956079) (lf 17046683706) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728667) (lf 1153044111160246308) (lf 1728667) (lf 1728667)) (node (lf 113643749955257345633878072) (lf 9003074034455920082956) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 253969) (lf 131952334995514) (lf 253969) (lf 253969)) (node (lf 57729259987013) (lf 819754091852234798) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1153044112770859068) (lf 1892455) (lf 1892455)) (node (lf 9445881518900173848766) (lf 7010609506107596963860) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 34637770711055) (lf 136347495284752) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 9298276005921082507318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 8707628889501600137224) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195173) (lf 6567806593440074252326) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 7674611237864660615206) (lf 90119)) (node (lf 11142328842320922066958) (lf 900825483422728208) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1695823) (lf 1135012667535654970) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152652) (lf 8707664918298619166728) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13490135177) (lf 3473761) (lf 9002893906963499352106) (lf 13490135177)) (node (lf 105015642841255) (lf 9150539907251877609496) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 1153044109281198088) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 8781397853597086302220) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 1080971123154092056) (lf 8707718990081450033212) (lf 83418980840614172431630340)) (node (lf 34638576082975) (lf 131954281152576) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810525) (lf 950362886608748582) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 6936714440123032567822) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 532497) (lf 927847081589628992) (lf 532497) (lf 532497)) (node (lf 57729796874249) (lf 1116991671687872558) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1062965523690389572) (lf 6912794663) (lf 6912794663)) (node (lf 8658083965) (lf 9445579723841686962196) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1597587) (lf 3522871) (lf 8707709970787567370278) (lf 1597587)) (node (lf 8929043885775664726162) (lf 1144046255204073488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8781650092566125265038) (lf 9371873836529263165504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090831) (lf 8781532959386884407304) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1155085) (lf 3244399) (lf 1044932977064607794) (lf 1155085)) (node (lf 66524279119897) (lf 131951999451166) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023635) (lf 1044951121422778380) (lf 2023635) (lf 2023635)) (node (lf 139104664576213) (lf 7674647252368028483596) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691192343) (lf 13423370312) (lf 9003056046445689634876) (lf 3691192343)) (node (lf 1144019871287656606) (lf 131955220676686) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 843877) (lf 950373881993625642) (lf 843877) (lf 843877)) (node (lf 70926889558077) (lf 846754799298215950) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1080977167783411758) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196226605860044872) (lf 1153052361456877678) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 116061638510497148659695680) (lf 8781415881189735350308) (lf 116061638510497148659695680) (lf 116061638510497148659695680)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 801734195918815274) (lf 13221568645)) (node (lf 64325524332597) (lf 138548666662936) (lf 64325524332597) (lf 64325524332597)) (node (lf 7583965261) (lf 9150666037728258162766) (lf 7583965261) (lf 7583965261)) (node (lf 70926084202601) (lf 6936615359831718608908) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 113810124955787) (lf 3506553) (lf 9003056040948131495986) (lf 113810124955787)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 729113) (lf 1062972117136277518) (lf 729113) (lf 729113)) (node (lf 9150688575524852891828) (lf 7674692288364302270476) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3825410057) (lf 878307491057238046) (lf 8707800059272789360708) (lf 3825410057)) (node (lf 1614019) (lf 900806791724908574) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1044951123972915250) (lf 1925315) (lf 1925315)) (node (lf 141304224653533) (lf 738671706507608084) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1908873) (lf 376848) (lf 1908873) (lf 1908873)) (node (lf 59928820162629) (lf 954862082686664756) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145161) (lf 9445363544462503018504) (lf 16175145161) (lf 16175145161)) (node (lf 3162371) (lf 1071946878650089508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 1153014971685601322) (lf 13355835527)) (node (lf 134702859460773) (lf 7379517368183718068248) (lf 134702859460773) (lf 134702859460773)) (node (lf 131955422757064) (lf 950357387037261832) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175194349) (lf 7010501415318493364236) (lf 16175194349) (lf 16175194349))) (node (node (lf 5435957257) (lf 3539327) (lf 1098982770468175928) (lf 5435957257)) (node (lf 16912982196) (lf 136351656640566) (lf 16912982196) (lf 16912982196)) (node (lf 12765696388744587329562) (lf 1004400584444756004) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 9372063017957968363702) (lf 8781532961585907662860) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551816850382935736334) (lf 107214463778868) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670170696942895236) (lf 1144001175226892318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 140752454680632) (lf 6778560549) (lf 6778560549)) (node (lf 14093889002893308969022) (lf 7674647256766074994708) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 4093943821) (lf 86865311154192) (lf 4093943821) (lf 4093943821)) (node (lf 121510062301381) (lf 9372026952319524274228) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 6272640657369000624136) (lf 1941613) (lf 1941613)) (node (lf 3244301) (lf 8781587017975575740452) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 9002776811174164250662) (lf 1138821)) (node (lf 1466419) (lf 1135012667535654928) (lf 1466419) (lf 1466419)) (node (lf 12322785372643846045710) (lf 1117002666804314170) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1957999) (lf 1152996279987929096) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3162467) (lf 9445669807928862441514) (lf 2885787659)) (node (lf 1107989974220161174) (lf 9298275989428408090648) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729159) (lf 1004392886252634124) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 765688906225369100) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235091) (lf 13087522846) (lf 7674728343549600366652) (lf 117108257235091)) (node (lf 69823216672815) (lf 112163608428616) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 1062965521677123622) (lf 6241820749) (lf 6241820749)) (node (lf 1153058410180968664) (lf 6936723447322287325198) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 352291) (lf 1135014321366990912) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 1144014369366392878) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 1071979320820219984) (lf 16577847527) (lf 16577847527)) (node (lf 70927023808577) (lf 6272640672762163413028) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409359877) (lf 3309881) (lf 8707718977986822127654) (lf 1409359877)) (node (lf 33538930286643) (lf 86871619387416) (lf 33538930286643) (lf 33538930286643)) (node (lf 5436465229) (lf 9372026958916594040896) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485263) (lf 8781587002582412951560) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112159649513604) (lf 3457393) (lf 1153019369732112434) (lf 112159649513604)) (node (lf 11511308765289750364184) (lf 12080021550) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1826967) (lf 1153037512479866892) (lf 1826967) (lf 1826967)) (node (lf 139104933028053) (lf 9445534683447366664204) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10268893319) (lf 14228676692) (lf 9445795918614033694780) (lf 10268893319)) (node (lf 4362592313) (lf 136353669906516) (lf 4362592313) (lf 4362592313)) (node (lf 942147) (lf 1062965521945559082) (lf 942147) (lf 942147)) (node (lf 114852675792889672658419772) (lf 7231970431693979353102) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10847144912192639614982) (lf 10200743952) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8560262142083443769480) (lf 1080980466318344238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145191) (lf 5460866824533992112136) (lf 16175145191) (lf 16175145191)) (node (lf 141304358969585) (lf 6936777502612443775012) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 8560090984400371990570) (lf 11074183301)) (node (lf 33538661720085) (lf 8855148807692109463576) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436416017) (lf 9298239993616737894484) (lf 5436416017) (lf 5436416017)) (node (lf 62129722695761) (lf 9445372553860781031436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113259295359110) (lf 3391869) (lf 9445804920315730313266) (lf 113259295359110)) (node (lf 4094124085) (lf 112162266251316) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 950350790772703252) (lf 16711885013) (lf 16711885013)) (node (lf 8523817079) (lf 9002857861673805905932) (lf 8523817079) (lf 8523817079))) (node (node (lf 972861642219094152) (lf 105564055535662) (lf 9445831951809099235396) (lf 972861642219094152)) (node (lf 46734412161093) (lf 1134993975837835294) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 1153044112099770418) (lf 1597603) (lf 1597603)) (node (lf 139104127525053) (lf 8707601874500905631764) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 90068884532267569981440010) (lf 12885426192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 7822320306140008218676) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449976939) (lf 8707502788712033533960) (lf 7449976939) (lf 7449976939)) (node (lf 3252619) (lf 7231970443788607258660) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3424597) (lf 8560136020396645777450) (lf 1122313)) (node (lf 1098981675319574692) (lf 900803493190123544) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728707) (lf 1004406080123928584) (lf 1728707) (lf 1728707)) (node (lf 16175177961) (lf 8707601870102859120652) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422740499) (lf 1597456) (lf 1153029265336860728) (lf 3422740499)) (node (lf 35738356244527) (lf 13422362682) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056413) (lf 950373881590972452) (lf 2056413) (lf 2056413)) (node (lf 70926621122617) (lf 8707800028486463782924) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 999886538786652302) (lf 100066497347638) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13893181639) (lf 9298086841542593069086) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 1044951124644003900) (lf 15638241445) (lf 15638241445)) (node (lf 141304358985919) (lf 846758097833099284) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1351139265865924620) (lf 1134993975837704208) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 121510062301325) (lf 1144014369366425654) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194637) (lf 6567806576947399835656) (lf 7584194637) (lf 7584194637)) (node (lf 3178773) (lf 9003056033251550101540) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 8707664934791293583398) (lf 1138823)) (node (lf 92484965266054652776169490) (lf 1117002666804314128) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858267791) (lf 1135043453861691450) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574767) (lf 8560136001704948105224) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11476770955) (lf 3211625) (lf 8781713122063677227050) (lf 11476770955)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 974871) (lf 116007872430092) (lf 974871) (lf 974871)) (node (lf 68727329169461) (lf 7674611223571009454092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136316053) (lf 13087703092) (lf 9002893916859104002108) (lf 117110136316053)) (node (lf 96114251527134608856891438) (lf 136352864600136) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 16980353237) (lf 950357389318963242) (lf 16980353237) (lf 16980353237)) (node (lf 8523833403) (lf 6936741461720796839950) (lf 8523833403) (lf 8523833403))) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 136347495383086) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1071984269629177960) (lf 15503777959) (lf 15503777959)) (node (lf 70926889590897) (lf 6567806592340562624548) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 9002893904764476096550) (lf 2483134469)) (node (lf 33538661834789) (lf 10201022488) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434569) (lf 7600977402648716738632) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 8781713103371979554824) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13691363460) (lf 3195253) (lf 8781496953679609561138) (lf 13691363460)) (node (lf 34638710399019) (lf 13422362670) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002143725928598) (lf 950352989393338382) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641074869) (lf 936825693676175372) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671546503) (lf 16644595832) (lf 7674728344649111994430) (lf 10671546503)) (node (lf 8657575993) (lf 138554572243056) (lf 8657575993) (lf 8657575993)) (node (lf 1990885) (lf 1098994318964588586) (lf 1990885) (lf 1990885)) (node (lf 141304224768245) (lf 8781496933888400261134) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1035927981061849222) (lf 864774695634010128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 1135043453861691438) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803301) (lf 6936606350433440595976) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304224751809) (lf 8781451909986754379812) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1105927) (lf 3293509) (lf 846770192461004842) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 819738698689396760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595533) (lf 9372081032898448162936) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577380161132323242088) (lf 8559955859918876213260) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973581) (lf 3506557) (lf 936852081955274808) (lf 1140973581)) (node (lf 68723839311925) (lf 138550545711156) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711884953) (lf 950367283447365652) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 8560145011103226118156) (lf 17114800375) (lf 17114800375))) (node (node (lf 118757524668552) (lf 136352529055790) (lf 9445795929609149972560) (lf 118757524668552)) (node (lf 117111747322053) (lf 7379517371482252951582) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 116011630624824) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513899808129212) (lf 6567806583544469602324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128654337392778) (lf 14227767312) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827885064449117683724) (lf 7822338320538517733428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 7674512142180183867400) (lf 15906726091) (lf 15906726091)) (node (lf 3449251) (lf 8781496945983028166692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205143287027277830) (lf 3424599) (lf 9445579735936314867754) (lf 9740205143287027277830)) (node (lf 1499191) (lf 8855301930079440338968) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 1004410478170505224) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248952553) (lf 6272640659568023879692) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403111059) (lf 107215269134352) (lf 1062977062656868408) (lf 10403111059)) (node (lf 35738356211743) (lf 16107044922) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 1071979317867429924) (lf 1826971) (lf 1826971)) (node (lf 113643749955258445950943320) (lf 9003056020057410568204) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8191210140077751713934) (lf 109964249595962) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 9372026940224896368670) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 1098994320172548156) (lf 16443547845) (lf 16443547845)) (node (lf 9445881521099734106334) (lf 1062930883168108564) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 34637770743823) (lf 112155286683664) (lf 34637770743823) (lf 34637770743823)) (node (lf 130305886822541) (lf 9298077847537477845046) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 7231889363602151653384) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490079) (lf 9445795905419894161444) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3195187) (lf 7010609516003201613862) (lf 1204363)) (node (lf 133602945179827) (lf 1080977167783411728) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532684431) (lf 9150485886046581620800) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361578709332567834670) (lf 9445579717244617195528) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13624270987) (lf 3342697) (lf 9445831937515448074282) (lf 13624270987)) (node (lf 66524816023607) (lf 109961766567966) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 950363984375562252) (lf 1777863) (lf 1777863)) (node (lf 112434676557187076642734132) (lf 9445498654650347634700) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 954862087250813074) (lf 1597498) (lf 8781587031169715273788) (lf 954862087250813074)) (node (lf 140200551833759) (lf 131955086458956) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 1004406082405629994) (lf 1826975) (lf 1826975)) (node (lf 17114816755) (lf 9445498655749859262478) (lf 17114816755) (lf 17114816755))) (node (node (lf 12148056197) (lf 1117009268907638868) (lf 12148056197) (lf 12148056197)) (node (lf 119310502109321) (lf 1135012667535654958) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 1099008065611399276) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 8658067521) (lf 7231889378995314442276) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630814725) (lf 3277119) (lf 8707908129171172032550) (lf 4630814725)) (node (lf 64324987412517) (lf 113259898847256) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434513) (lf 9298239987019668127816) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 6051171644292049518604) (lf 1974385) (lf 1974385))) (node (node (lf 43433863553039) (lf 3375481) (lf 8707718984583891894322) (lf 43433863553039)) (node (lf 94905178124558541550665770) (lf 16107044910) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901717) (lf 1004406080526581774) (lf 8120901717) (lf 8120901717)) (node (lf 134705544077493) (lf 1098955282677432332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1253401) (lf 17047249022) (lf 9002947961154144174142) (lf 1253401)) (node (lf 17248559295) (lf 139654889193596) (lf 17248559295) (lf 17248559295)) (node (lf 1990887) (lf 950362887414054962) (lf 1990887) (lf 1990887)) (node (lf 139105067180221) (lf 8781587005880947834894) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1908903) (lf 1116976278524854288) (lf 1908903) (lf 1908903)) (node (lf 13893197963) (lf 7527091336166825705524) (lf 13893197963) (lf 13893197963)) (node (lf 16712016101) (lf 8559919828922833928200) (lf 16712016101) (lf 16712016101)) (node (lf 1157564759124410560) (lf 855774093315080228) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 1044928579018096682) (lf 9597689991)) (node (lf 99517816152213) (lf 810731499703140376) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912791199944) (lf 950350789967396872) (lf 114912791199944) (lf 114912791199944)) (node (lf 13577380161132188991568) (lf 6272631652368769122316) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5435957263) (lf 3408255) (lf 1098981670956531768) (lf 5435957263)) (node (lf 139101174472885) (lf 109963377180726) (lf 139101174472885) (lf 139101174472885)) (node (lf 761883) (lf 1153037513016737812) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 9445588726642895208460) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579275) (lf 139651063988270) (lf 9445795942803289505896) (lf 10671579275)) (node (lf 117111747289221) (lf 864777994169171998) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 129756532932664) (lf 7315693637) (lf 7315693637)) (node (lf 70927023726655) (lf 9002776801278559600660) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 7315218469) (lf 17046683664) (lf 7315218469) (lf 7315218469)) (node (lf 114912724082829) (lf 8855392017465150701620) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 6936714436824497684488) (lf 16040943787) (lf 16040943787)) (node (lf 3260681) (lf 8781505953182282924068) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13490004103) (lf 3318163) (lf 8707718980185845383210) (lf 13490004103)) (node (lf 31339772698647) (lf 8855337958876459368472) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1044951121154342920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 7231871351402665394188) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 136352529055760) (lf 1153055653616320568) (lf 1220629)) (node (lf 69823350956063) (lf 109964048269376) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 950352991003951142) (lf 2056395) (lf 2056395)) (node (lf 141303956300021) (lf 9445795892225754628108) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 532511) (lf 131954482479162) (lf 532511) (lf 532511)) (node (lf 57729796874309) (lf 900818886352863278) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1044951124778221630) (lf 7449944167) (lf 7449944167)) (node (lf 9408965512754617893054) (lf 7231970434992514236436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 61027123585063) (lf 138546786975760) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707800064226900869260) (lf 9372062982216054931510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 9002776794681489833992) (lf 139104396091597) (lf 139104396091597)) (node (lf 3260709) (lf 765703199876530214) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p34575 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c40f800b0a5e086a1e6ce2d009607b46de437d9c5a15e40c98267034a003c0258dbd03ca0cb60e88df885d30424718832d1c2a099c3a5833b05d10cb60c9837d04b237e4196832b04190cb670581c51c560cb437a8e33067e08321bec2c71bd6382c0c9866f0ce6199c7158e33234638bc37a832d1bf217640ea809d1b9a082c1008ab4865b042471885791bd606342ae8dd71c16064c0f08dbd009606941308e0501da09ec15c821705030ab413fc81d119220a212cc5d903a504266f5810904b207147154259a342381413b8e0b04fa388412c8e1504fe1cac3938e2d1c660cfc196427f9c16160437885570aba375c29685a506f622dc34f88b50f92201413f425983260964306427f9c161bc42ab855d1bae160429685a506f622dc34f88bb0fa61fd445c87d110aa1684140827f04fa1a3c5ed838306fa38921c1c34700a615ec1b2437d8aba375c1bd88b70aae31e41a2834d007a0e0c1be8355093221d443b87d90fae220443488e10c4638b41e6864d0a49188e452888f0c7e16042ab818d0aea181c2e685d30bb214c47178df91bee1a0432380d30ec6188c5fdc3b5081d2f6e2ae8dd707862f6c7128345007a0d525edce0b04fa38842ae8dd718f60d1c029857b06ce145424484cf17b638b41fb8dbd006a45ac0854bdb8c7e19343208e331c5e0cfc3b887c2916f11d423c8e2511430d1c029857b06cd14b670586f10aae4684702855d1bae064c44b87cd114222dc34f869908ea11e4296867f1c4a0d1c029857b06d206941e182591c2a2f6c71685f303da078c3208dbd1bf238bc04b863a97b7385413b83f71b7a07841158df9003e0762196c673041904266f5855d1bae382c0e28e2b0aae1bc42c0810908ea11e4712834700a615ec1b3837b0b4a226c3e8882d17b504266f581c51c56160470586f10aae4684702868f031a15746eb819318f646d4712834700a615ec0d28259021216842d2837b06ce0d9428a8489093e1284267832d055a20a441587c90f9a20143f883b1000200248d9432d8c7e38541a38deb1c56160470586f10aae1a3c0c68c7d0656468c19687c50f863884391876f0ee21a7c3ac8e2f0b3222d41f091750f92108410f880517f618640d54109831a225444b87c90f9a20143f883b1000204228dac1c51c56160470586f10aae06342ae8dd7007a46d431f85a1112a225c3e487cd100a1fc41d88109801204228dac55d1bae00f41a68345038a38ac2c08e0b0de2155c0c691b50f9220140d58bdb105620b43e687d110a222dc44d83530d3e46dc2d04bdb97b6382a8dbc723236e17b471651b78aea18142e985d91bed46d61a28557109e225445a83550b421a7c1e185eb0e46182471651b3a2d6041a408c8c9102146c62ec8606a34b07b471651a19c1609ec0c686830aba375c076821b103a1f2441481c51c561bc45edd16b055d15767058193009e15747168575034a06e40e2822d04ca097c1358deb1c5638547028e31031a160413d85570d062f6c39187271c6619cc30285d30bb238bc6fc81f5057206ac10c856f900e232c40f455d8ade08b4132825f04d638547028e310e5615745edc683032246cc705456f97b636f40278e0b0326069429b85530ade15e40dc8e2b1c6237ac8d08df9234a08d470280f522ca048c08d813109a205528d2ce310de202b42c0801f0126373406988050f92225445a85a1024617b423a869ea343064c8b38bdb1b7a025c0ea4bdb8bce013c0c980a7236a06948d285370ade15ec2bc81b91c4a0ffc1e891a11c62382c71586f117b637ac702827b23622efa8dac26503da38528d9c1b9038a37ac715827b0de21a6445a87c9100a20741d88009043546c636d829109461c2a8d7c01703a91016251829287ff101427683fe90a71f9c45e885283af012c05640a38bc6028c0eb51ad8d0e08a28d2d1a51bae382c8d5c233049a381471891a98af2469e3438229002206928d2c04f034a14dc2bc8e0b1c6208d470291a181ea08a261bcdcd1c5e027431d460d8446089400885370349182630485350c19284e39f860481a7063c02e81f303590346068801701a511165ba8a23017a311a218c431088a4684221842d143d10c661b91a1142a10c45094c37986e30e42198c3a986f112c21f8c36a347385471983331c1511162288445087231128d0ca1b143a10dc508519d8dda46728cfc05b0b0206b28cec64d0e4a31428cdc49d0936026c04f85049c4f02740ecc5d903b137de6fb81f51c5e0dfc7134df79bf20dfc6fb51878a36461a7c7c18d0316063c7c7439d812e02b21c9c39d072612da64fcc9f194212da8ccc5e103a9465e8bd8177232b057c01443b18b0206ba1d5c3b1093e0eaa8c9c347090615dc1b451918bba176c282518f89aa054a8c6c4d502a921b644185a991a221b22d3c5a90a4e169a052c15f0149462e468888287ab0ed41ea51898a360dbc1db84550845461e1b78426a30b0edc1fd51838d1608a231dc5df03b118e631d853d0c7146063718324a2ff135c0aa41578fee222c472414d82ae128c0a6517d8afe1744310517b826605740bb51798c5e033a8bbc56b0b9545d62fc91738c0215428b8c211050945be25884a1010e0eb28b6c4cb05421be2322c6490c8a448a8b5cdd70286382a8b4c095013214128b3c5490a6a013c0d2516581ea089a057c049015d) (ReplayFast.packedGroup 6 0x4a1e36886faa46f134491b51b98a3e0c7c8dc447d88d611f2242c485241e0d64303438d86da0e32910c4cf24414a16386858d096d4a0e3d492818dae1c2291bc6bd246d12262368517091148661b79218a4ff12cc0a74873911621ca3f6c84d0fd9219646e8864a4fb1ac43aa527b808202b293cc6cf24f107660cb81d8a4f3185c32e876724ef47b4456522188da4882907c46d241d46fe23691be915f22c44575275894612d438452738a3217fc3a852718db216ac382526f86b21212936c51d0f521b5c3bc52218d5e488291bc46d0a2e48da935c7b523d549a628c8756a4cf238c40cc8b1103149962ff85190eb1498e2369236919f1be4146c28d119d494692886f8822304640888028a4c3145c3ac525f876e1412146c8d111810a2e14584b50519497638a869324b70b4439852598dc648f292bc13124ab13440a8523d8a3a1eb491e5253883203428fac4f109d247d2928c5a91181493e15286950df149360aa815100864892925c6cf2395492626a8150850b0a14412c2c1104a491e4688834a48b11ac1a7847aa3cf1c4c8f3482391ba208a921d1ed117d490636e86e10aa11226268848890972134425523f91c621ae458886aa47b1c643bc523b8d7a145c3aa52398d261be28b8c6d1053645c291bc117091148d626492338b3a1bea918c31323f548be261844d0a4948b68b48028a4571c6c3aa52298db61c22913c5b70aa217d438e8750a44b147c18c922300be05d2911c51f063247dc8e0815d0051488628b8488a43f140c3aa521d84a23eea90dc6d90daa1542421c84311b548663168420a42f147418e87790a0605c290ac7210e3e1542909c46d0a2a1222908c46d0911483e1ab8484a41b15a4302520b88da1212444c88b111148262e98661235d481e07a8222a3ab16dc8ea52058d4a1ad42a852038e2a0b343985201842242c28ffc6250c5215428fec4d702a147ee30b8764a3f30a6414251f78a3e0c648fac13902e147ce26b91d2904f213441351f189a6170c38651ef910247b646e88daa3d714642ff8756a3d31b4c17c8762a3cf1b4c1888762a3cb0c0486051e38da60be48e551e186de0eba8efc8d1119d21be4378731118a234a12bc21104ad475e26b91d6a3bb231443751cb8e261e248e5876323b7233c8ecc8d111bd475e0968150a317462c46751d58dae14742d585510e4218943bb51d3826205428e8c46d0d6646442a851cf8d421ab42a847f791161fda463c8891116231a421c8dd1085473609886e3051d472e3c491c98e261cc21e0c3c10a09471e36b91c58d6e470e2678708a383057c0b851bf8a2a0d5c243480580e6201446487daa37b165c2ca84b6a377177c31a51b98dc61de28dbc5570dda1682114c5450a9203ec11451b5809246ce8b480aca35f15a430351ab81ae02aa8d4c74b05c9469e26987089bef09f42c18df6a34b1bd432385a0a347164c31a51a1814214128c9c337056522d60cc88b4816f15c43aa40b38166003c05b516b89ae054a719c5930bbe46bc0db4e318dae1c2a131c19904c538be2bb86c28d331bbc34c422b833208aa715c687113138960658063096d38862c4863484c703d413191ac9c0b1b6c6fcc4d30b921c2a6fbc18b03fe06aa6f5c09d03a9215e43f88569baf188c3fd4c7d816a31ee1f283f90a0931e61b883ae986f2a5c5edc17b146522f6024811a9177025c0ec48b986e600a245bc1990a7a15140db8019045522d600b801f036e14fc115489981ea224e0cc822890eb18fc3014869899a12da40fc0510906048a387c05123251c1e38384a10e1d207645e88989027174c30247e591961f92404c5190ea91f1e2a2863480171f1c00547f9831a09ec10c47cb8f96002a3fac16d01951f662f0850486d30d1c1fb83688ac70d142b1847906a91f5e0c9804f04ca06923eac3f307c214123e9c8c910391f463b883228eb713fc20047538ea613bc3ad47cf868e0da23e6c06b096d1f263b886348d3f22a445c4681832646a2306c1930c19188e46488048adf1f3c404455d8a621f54449452f91521fe2033c34900ce107c2c883788a5b17542eb8504879b174c31a41b58aa200a40da855100521b941bec13b05250cb60c985790d0e069400882268213064c705855d1bae042411691aa85d3232c4094109837215746eb8e0b032637ac0c681091c6215e41748e2104fa0df470a8267034a071400780111c56160419683cd0356201c3e6881f0a5a46b4702452d81da085a1e6c1f10a5e37e2196d1ad1c0a0aec196437d85d238840848e310af2064c1be82b51c0a09848d3437d879a37e42968dbd06fa15ba1d8c6730c090df66f58e0b05d2388413e81091c6215e40c6855d1bae064c007809d034a37340e2826100ba38ac70283b101da0df22b7c19303aa17648d2452f83fe07f461b452d9bd6382c1748e2104fa04247188579031a15746eb81930096025c0d281c504c238ac702858101da085c40f87cd100e06ac0ff81d50bbe38ba1e6ce0b05d238846f5827d021238c42bc818d0aba375c0c981f1056e07846de804b034a07141308e2b1c0a160407681ab06fb15bc10b42e9821238c41748e2d06fa38541e681e31bf10f360848e3105d20df470a85791bd606342ae8dd71c16064c1e681a5038a09847158e0501da09ec0e8808b013a025c6e68dbd00ba00d41d888070f9a)) (q (ReplayFast.packedGroup 6 0xd2c282538d869a0ff29c5c7bb23e14e263168420a70f16fc38353858d2e496a9c1c6db0f624a0418d870d0ef21df435a93818b1248528fdc30923f54dfe90a8776a6fb012c0d245c18d9e1be22dac5b50b821542940c7b12501496e38a925aa6f717243865379863648543bc53778c6218bc2a85375a422482c3a8811526e715cc1b2537182be031c0b7536f817205ba1bcc379096d218e28783d510c611ea8f3c12923ce1b4c24c88e0a6db15dc1b048d9858220ee41d88d8a6d70eec2015369812602b29b3c29b0df14d9625883aea2ef16348bb536386de10829b0c13102a94d7e8ba92990ea14d7627083d8a6b7021c0a652b58bf64ad29acc50108014d5e2e29288a6ab01349a9c57706cd4d461b69230a69f135c9a6c5c50e194b9e28484bb08820d3c973534b8b8a1c1a9a4c3670ae61002913c7b5244d4d1e03281b6a30b115c8c247f1820a1fc441553458f5e1b5c38653438f521c649a0c6d70eed4cfe07f806f029949fe24f927ea5c31b4c970533d8b7e154299dc3b708514ce62bd87cea66f12d40aa533590d6221a999c12d02a94cc61b78462a65f174c303532d869a1a3c905532b863e05c2928d25108fd4ca60268364a64f4aa439652ffa5fe238a992c40d247e1d82991c09301614c8628881030d2e11fa98fc1390dc60c7c147531d89fe100a98dc6e3063e1dfa98cc05f01114c3e367930ea62f4a64282531587e202c224bc4970df14c4e98683aca6231724383530f8c2a1d82986c4b10e194c2e02480aca6131b7c10f868ca60f13843b05305a2d202c2981c55126030ef43138420a5ff21ac20852fd8e261b3c3b052fb8086022297cc01f02354bde00b8088a5eb1c5c367878d0ec54a1e1509286a5e702fc79f5271a4e24a643aa52f186da103a977c04706c521762b88604827704ec42e52ed8e261cb2436c86d08f521c639f850490c7218c43852eb82823832411c82322e14b66284869525b14ba6209923f0ec94b9e23e85a911061492972c13300514b8e36792e18e261d8a96fc59b0e154b762bb83648d970edc21046c58d9614dc36252db8a121e6434892d98a4a21b423f40fd826603f296bc593036d4b5605c840ea4671e8491952d38e2e1d8a968c6e30ef14b3e2b6836486fb06c41be52cd8bd6195295bc59d071d45b63cc869122d94abe029857b03494a9e31692a18e321dda93cd2b70eed48c61da840ca44b1c2c1a6859b0711488e0288364a433185c1878766a3ab0f7428251d18b920eaa8cbc713246138ce36d870a94270dbc1d348e98086011c24348dd80c212da468c35d2415217609a802887a70f4c206886510b9232e35191d0890b11b424248c989ae4a9a462c50d2541230e3c59278916304e491148ab82724892454c51f232d22963d791d4913f094c957488b88b2486212cc19504b121360cb82588437065c71942198baa284a0e9c19503a506a60c681a88323064410d4217832208620e7c191042d06b60c681ac835706340d5418f831e073a1a8c34506a10d4e1a2835286ab0d141aa447f88d611fa23dc46b08f506760c5819c9077213441d4879911621e243dc8cb10f51f2e46587ca90a3232c428483d919620f23f8c8cb0fe11ff646587fc90c722c443148159162205224cc8c50931224646288c290ef234443b485f91a2217a419c8dd1065205e46e881690832104455487f9082227a42cc84110b11fae43f87ea8fc321fc3f0488f915223a241fc8a9107d20b6454882c8fe722a43f94531919214c2005c8c9001521f646488a48fd323243f44531911e14c243dc8910a61139e43e84e690ef21ec273449990ee126243cc87909314b2e2c081af831a06ba964d2c50a8a074400f8892a41f133428a920ea58f04b40b8516d8da245b2937c51724dd4a2e26b928aa383147c8e052078332481a2b1c03d0ac537ae0cb8dea9c4f065c71351ad833246b2340c2610d010cb6130832ca333065c8cc51838332460a31dc1970c7506960c981a486c30d1c1b04367868e0d9a346c4710d1903f623980fc836f06540db41d1832e0742246c46d0919121e2368486891711b42454363868e0d8a1b2c34706c9108e28d842286f30d241bc52c5832e074a0eac19703a9109628d84248843146c21044278a36109a214c51b08511dfe28e877e8eef14743bb477b8a3a1dea6f0c1091bc1089e0cc8226844706641114225833208928b2c19922c94b0e098917e82eb147c0ba416f8a3e05ba0b8c51f02e11de628e87788efb14743be526d8e3249b292cc31b24b122ee0cb88ba8147065c051517b8a3e45ea913c7090e0e49c436a9226a583134c2e1870aa57f1c8438f862923aa481438341778a3e05da1c5c34f07154af600c812082e7147c0b952bba4861be295cc31f23e949be23686b924dd4ade35c86a723fd4ad62fa9240a56712d40a852b18a360dbc25b52af849a09547de52ad825a4632955c59b0e194aa643988d6a54f1b5c384870d0d4a4752952c09b02c14a8e25983aea54313143cc88cf0e61230646086f6a53f045c92b438d886a0e3294ec44d0cb94a6e42583389087210c19c52998e3a1c6c2a8529789e2140c3ac485b918a216a94ac5fb0bea1542949c6a90d7647fa948c6fb117e236e46e88db0ec54a3e2ff8752a51b1ac438451d98e2e0c143698762906b476441a528b8db61c32944c6b10e0d) (q (ReplayFast.packedGroup 6 0x295e0f58f9a94ab004c056497384220a6453a49659f22406c9fa8e788bbb259416f9259158e25cc4b285dd247a128425a87ad0e321dec92c8a55038605544e58183146929564ab89e314aa0aec56d4a55a1d208c47f149e3a0ce08c47d54973a4b225cc4b2820b0f422b924b2c9730bba48f425082df096a1eb438c877b24b2295c105895714aa29b44b2828304f23ffc9a381bd02ea3c546f8816501b6278a4b2c95712ca4162536c7a1170925964ab827b0dea29b40de81bf02aa259483e4a5592ae2954874908504f625944ba903094ab09e483382bb14a92e1e9d886fa96fb0a0c13c901c94db255c80187a10a462e14336902c94bb27340be8a9a94af25cc14d85dd042248f425084b50f5a1c643bd820b14ab273457b818302fa114c3d08a37153643d40aa81750832021c2324981810201ec0144975837a05524b9d25924da0b7c2ee896195aa2be41088ae68bbb1eb438c877b0bba255e2ef92c4929725d44a581df03ba3aaa4a5cfb503ca39822eeca55129648f4250925905be1eb4a0084b50e321dec936820b12c2295c0aa8151010e02040e1895714ba048c2ee898112e64f244aa4a5d803e02b457c896712eb41447cb81eb1d19177636e84a709421c6428e851716ca1d4435c848324824ddc2ee8465080610c4861904d03be3eca4abc98312ea4f244ab4a5794ae2df452e8a6d279229d25bec29915cd295e851904714ae29740c189fc94d7007c0914a55a47a128492c82df0f5a500425a87190ef629545354b65a2d24fe40564a6b8416428c857904714ae297e3d08abe94af07c40fb9013268e3c8252ac20b14aa412c82a86f5209e071c0df81551bde3ff40a3827d0f4229aa52aca5515620a6c5574a5594aa0a6c0e68ada94ab0734564496592ca295415382a1039a2ef252aca55053607345324a55839a297a4b2c96505420a6c52a496594ae0a9c5be494ba4b20b7c3d6940124da1d2c4a5905520a62594377904692cb5004829904712c2092c1268f971eae258e2ba87d692c32f045e593c9170d252e3d687190ef6199c3a7874b247a128492c82df280212d4936894b02aa05440e38087010225944b1896126ea048c9f48967140a05f45b24967839a2b024b0c5d30dc21b74250860122e625841a3920b0245258e4c081cd12a9252e37087190ef6174c31b9401096a49b44b1811f12ce50544a581a51d433a847538fb9049a3d12753c24b04923daa750d0ad1ec209547d649678ad215d430080b312ca27b40ba841912ce07747508eaf1d5a3aa4753824b0ca62e124b3cfbb0a463eca4b2c965215e434437890c892cb259486386ef214d259637a86ed2159258e2509243241615cc4b0c025004e49024a5c94b248225844b293c91291252e4b189672792252aa0bc04902455056009801524814d1e2c99346a74f171c9d3541383062722969c6cf25a550462858524a81f142c2238524a81b142c2208524a81703240638028a81301349915407809e014c24352798eae49e43aa540589c21032a01c5710d85490e905924324215006112868b0d121de29ffd211241603d4921c05102351be63c187130df2490c3b053fda37a06da8dfc4cd237d4fee26683aea7f301240268486a4f31c6495a9278a32b4fa40ba8173026e46529fbd2410ef94fd602593baa7e71c54398535d8126033a431c72d01524d72430c34f06da142443183d510c2217c42d888307121bb429253f18e2e04929f7c4a309660eb2526ca4d02fa26d29f6c17d135d4fae2a286c6a77f012c9df53e982ba04cc0b840fd82ba03f2412c15b05a21c5441251738ba645ca9f3c5a300e64f963f0889ca7c71e6489a53e18832118a9efc42f27bb0ed420852e58f1a294a8b8c13725c920961088303104a45c29d4c6d127514f6e36886cf15d54f6625084a3242d4f5e18e8778a7ab1c542f58732a2e304a48b853d38a8a181a9e8c21106060b448585171860645c29e7c7990a1a4eaa9e6c301039a42129e5c211279120862f8873284af208412b53c98602073482553ab8d264eaa95ec53f0d8d2ffe00692bc97db013c5a9c57903492d065f68b4106260c245a94b4196820c2c5c44bed97920c141888b42918716744614b8da7922fb45ff830917194f265e48b9706062d325e4c30d06020c3c5b34b85970a07345e453a98f164ea29e3c6d3278b1d9c8f7d1ef0a494f0e2c6858b096d4f06284847e950f131c54353bfa7761d5c3a9871b0af21b1a5bbca8d02f62dda9d7c7a116ed48769d793bf243a42ea9dfc23b047e3f6a9d7cffb275e44d29dec6d3024b049429253bb8aea06925f3c7a10f1a2f9a928c51f0a3a0ca2528c50924a127b652889eca77336943958daaa76f0d3c23e52a9a552472295dc71325761d8a9dac8890a494ece37c93b1918e1492528c18302fa29424f6c9bf02f627b2547c78d145905e65478b7902f228a29d7c23721a1209e41388e6904321cc410425785a2095a9d6c4a302e14eae467925ca7534aec8ec53a786de11641d75391810e04c48c6538b8b864e2c38384b10d6a0ebc9c883a6a74b1aec3a948db8bfe4612092c8db1101047e0928011023d4e8e34886f8a57f1b5c3bc92bf0ef94e8630b865ca73f0274014539d8b36197a9cdc41908c94e6638b83090ec54e4e9c98752a72f025c0ea539588ae10929c9c66f0e0d4e4602387cea71f) (ReplayFast.packedGroup 6 0x1e745da44f3864e328427a84f3095a12745d487090e1a16ac2b586b10d4a19bc2f28bad0f0e25644ad855099572e843c68b9c97532eb43c6851b0a3e2ea45a680bd13f9328628d84f5095a1474274849d0c7250c433586690eae369438693b928a5327619384ad095e147c24e8d831a6a35d4a1a833f03b6369c67b820b038607145d68b9902aa1c343c589ec993307ec6c14327909a326464e832706853266a35849d095e32ac0a88d15064e326428f8a6d171e0c1c6a94c99994232646b44d538a3a147c5c78bc916822d7268ac32716ce06e45b54caba8d6327427a84ad0a3a13a424e820b16d60714135870b283d32960bd93ec993b51ac19382ff258a32846b485d9193307b46c04c8f813a07425bbc51b0a3e2dbe05d80bf16dd2daea368c9d191e07a465547258a3a147c19f8324864f49441938b6b093a12b419f84af038605540dc84f509d20a4442682610eae1c92193c51d0a3e356c193946b1ab6146c28e820b0c72147c06884e9067e13d4257849d109a1d5c5bb81c702aa3264a368c9d19561ca4a2b4c999996369c68a820128b12dde27484f50eae3264256849d03921c346c580871aa62ddca368cb096ef2ddc6524d538a3613cc274839b0806118a5bbd47b16ed326664c8d5296ef146c28e86391b2e192c5bb547b8a3a194c37a944798a236463c38c529b17146c27984e908ca10042188ca5a8da32926adc1bd037e511c105833f28d6356c14392509ab712bc24e815509ea09b41378d5b0ae217640ea8605001e007c91d811c9ab713a424e84ad0e1a12bc0aa84f50eae356c028857709060474360801f0a8a07526adc49d095a1c3425781550a3613cc255851f09d2100c1d68463086236446c58d5b28bf1bd44f65447895e12740de8155288a517ca235479a8f2347c0ef8d72a8f3076c0f48d30a33f06348cf47258e4a515a63bc38706fe31daa3bc19703aa151c0145475828e036c4dd4da59afa34ec0f18da4a8d7025c0e84c9f895612b4257849d28d6327a64ccc9903ce33a25b5c51d0a3e06e4193cb6b064d21862648860a8db51b40f581e71ae551ce43e8894a8e320043f08070a8df14f4303546d99da07b467a546b83d63602a34c79518a9519e2048a1ea8cb2b8c57a83051665518e257849d02a15186584878d1619517e0bd8a38a8bb05ec521545b8f222ecaa2cc51f1af1515e28f9455948e51060bd8aaa951f14745478a2896d712b4257943505252d7e30a8baa85ff147428f82ff16be2daca2054538a3a2eec3c68bb6a8a32ee4680c7a117692dde28e851f16ee340430d878d1761340628d878d188d32d665a820103ea32e265accb503f634025b3c4ad095e0a4a5afcb5f05ff2d9c17f4b5f8a3a147ca208b5f06263022a19c78717692d465a88ba78c2a2d225ccc51b0a3e27ec5a580bd174d0bfe28e851f28662e6417f8b42a867147428f82f105e62d425c7c51d0a3e2d045a89433171d513e204917c9af335e451853b98a3a1e1c3cc8bb89b431e1c5d04d7982f62a52392cda11af235f43928d729b434ee439487271b41513606a805900e1512ea258cb9040634d2a25c1f903ee33226ebcdd7287151260be89cea88f147c54e544582fe147ca21c1871389510628e851f17222d141858ba0a87f016ca144b6b860e0c245b54c89a86e32225b3c51d0a3e0bf417d82ef16cd50f602d81aea87715fc2d1543980ba0804a1454378a36147c06854358a3a147c192543386062e62a18c51b0a3a199c31c542f8f0e30b2a16c5890a3614742e986610c6550ae0a38070a853160c0d64bad8a36147428f8b51175a02f45005427837a0a4a5a0c51d0a3e2d025cac51b0a3e2d0c5ca80bd13e5509604e863aa09b1adc82654238b46508643f880ea83f1d643de541d89ae1c32a0dc24504923f62a0cc26f090609b2429c03906a2214c055528d80d60194211501d8aea40743dc860a8ccb174c2c98665083218da852c8590fc53d868528f61049e3eb2852c239046e3d1a7e0c7b725193ece30d8764881f0db421a840e9eeb1b3c3c58760851312d43bb87790b260a240db4f678d0e089a7a6cf4d1eea3f0411e90a49e9b3d347b382491f653d3611882331e993ed6a0c824904663ed2a0ccfc5047a42a2a0ac5d30c054ece26785170d5e482a315c62b06ea1082052c0c701494b8e3c192e2a62f146498b43a1874215b40238366a09b135c08b9213209a122a9d8c4c3086a149291ec0f3013600a28fdc4c322e7143429250c98e2e47ea863c139063205d2853c8e311ca21ac444840d091e1492829c4c3089a0492827c6830ff1413636d813120631c2c0a9902d808e15b41d08364a03b17642ba8606816b012c05a5013926616744935003915e221a7cbc5170a321f3a746c5730aee1d4a430c44110c1177e2ef93969cc339847cb904903ce3a327cbc1db03ba3a8a730cf971f5e07847304ffd9ffa3f440ee8ec69ffb07840ed8e6a9f2341b474b81e71f413c8613a8ead81ea08aa52bcead14ae3a440ef8e6494af079452b4ead9d963f540ee90709cdf39bc0f081e71f4939be74d81db1cdd3aa60f2911c978313142238bc09d4f008c00a80b497972f2c753907f03c23b62753c1e303da3a4a5e5d10720d207947614bc18f424eca5deceb10dea3b425c2ced114eb077483b4a6d949a279e0c1817b13cd17763d685dd0685)))) (q (q (ReplayFast.packedGroup 6 0x51463439450a5d74bac7bb5483876a10bc30d90a70ecd52061b983aea74f13349d3547f885e5042a3ec097016151ee16d872ea8eb1c643ab546d8a360dbc434545b82863452a2cc3090249208638a8820880b128420252d386164b4a410c2d31041515e890908f03c6455a998c3ad26620eaaa29c71302494d9e368936690db11041a7886d0a4951462bc86c2a8971094214836f08cd510e348869317bd218e8ef885f0a2617c443153eb8a6a4faaa1ac19304d950c62208a14a83f0b3ca0dc1cd058512162668484829f23a40a7540585ae1a4c39853f1801a003c06553ed8b5e16ec90a4f1b9e6a3c240ed8f1aa0a3414483f90bf0572441a828d3ed20e20ad482853ed85760adc85a5099a0c21bc484c53dd869211bc25b53d58bde196a9dcc18711dd4ede285922ea6af147423685170e3245a299ec17f121d4cae0bf890ca64f05fca215325893612a40a75321893612a40a852b389424aca96dc199032a0a4296cc4a708e2224c1484d35826234d40aa50efa1fe3dec23c90eea18b423c86282b922414a1e46f9247058149de496892f005101e648d8919005101de03b800100f149be45f91ed1aa548fe3b3923f27b933d625f8cf4928b09d413686870455250e4a189450051494693b865aa4671b3c38b86152649486617982ed15d547a628793b692e70a6c4b946f98d9e1be28cbc51327a942ae2619232a09f131496c48c98f5e232280ec235209d3ff636992189f8f176480e4133826605ba7dbc24d28352a1e2628a869f231e148cb4d8b89964a1a6b4c7b526ad354e3c78d8a92b714746b4448385be354a1dfc50912b50afe2bb848285131c4c15f406980d20a22052c3bf014902d604b80b49dc704e49954da789824c82445c51d1115369634485450a7e18dc345877e97db09ac5f64d97899a49ba6c5c71705e61d8a6c2c615280a1d923b1c6cf0ec5360e917844d1b03221c457865e9aeb1b8436e921523fe1dea434c46d10d1103621a836d0819233e36788cf23910f4e1da83d2931f09d413686870d81262e4c7879f0f32262a4c7c98f0f4626a26b4c46f0692135c6adc6d7096d354e3db8d3b8d621d4a4b6c96d1a76091c1288fc49a77436c896824b1fa934d625082909a6326644ce85ef134925b687d8ff5048644b24b4cd3112d21a444b64d318d2a1a4c4d04d23895a1412437c69710dd347e9da88d69a2b12ec28886910f3221be437847e933317c42f689989a27237c8ef872c9a230d3c2f88ee499ef1b5c3d8941c99eb1a443c44ce389ae4a020a4c149096d332e0438cba99931b3c9f84cc59d423de41188f50998318d42144cbf8a061d5a4afc6190c2a257a5e0c50b178132ee1a38349197313541d64cb5a7de4632659cffd1f2132860be88ee993b005401180ac9933066c52b81e91cdd322628e846f06922ea63718ba89327264c3d187951355264e4c5878d1325321e1a3834b0a3217fc2014bef9dd21bb47714ba786960d249c442718aa21e843ce87a50f222e9c49d89230aa209c449f4bc9838a09ba138c271126d2e9e3d285510f422e9c4914bb5899e121a5d6c4d708de0d2436d8ba9826212da5d3c79d12761e0400a834b08de009c0118ba70a3a177438c831d02c2141428b8123121e24dc36b817b120605340e3941c974f1e4449f4b9582720a4a5c7c4d326f509c616f86b1068e4ecc00a802724b22d9c115811d04e12d9e35884d725052d060e28706951f2a3c5a08fc7046e43725a0c231045e3f5a547cfb72156090c85b49b78f5e4d024adc4bb0a491e26288932708fd139622c8a128907120c1b342bf8f1247a215ec2bf09ca0af239ac5b32679176e2c485db0aa11cbe39784dd0e691ca62f6865a8e4b131496d46a5802e02b21b4c00d002e02c2193c04d0ae60da217fc17d136d05e628d851d064e05e417582ff09e62d9ca1b820b037218e4a2586a50e4a32fc0ed8cb28e4b146c28e86390a3e2e645ca8bad056e0c2c5d38d748d4b146c28e86392896147c65c8d3517322e545d6861506162d22279c51d0a3e2d045c78d5317920c1c5f74179864e146c28f84f302f2034465c417989e60c9c4ad8725151e50dc6658179175250dc65f86a50cea078c66346a5a86e146c23181c307e251e46594179a86e332c28d84f5095612bc274849d02aa148c6618bb5199205e4232846307e20fac3ab83ad0d4a06fc65a4179999632ec65f84f5095a147c274849d0cea19e43ab8cc7198a1c3439486f502f12ed628d851d0cda18e25d4c52319852a3e28d851f191207840688cbe92b750dc66044f381720c9c256849d09e6256c5478ba903f632d468d8d3b0372338c5da81bf0e192ed6a22822d0a3e06fc696857f0c8e1bd42ad85a1113620b45bbc2b3027e27b2547c4f312b60c9c28d84f5095a1474274849d0c7250c433494790eae36943868bb51a3e34c43948b77151d2ed60f98bb503c634240dc8cec976b50c468881b919e92ea669a8d7503e6076c68981b919ed256e19387251a46326428d851d0cd618e2279c32719423274279895b08122eb430a8b990ce619ec6c68d2903c635b24adc51b157513ce1938ca1193a146c257849d09e636146be8d671a7650d40ed8cfd0416070c5d68b99190e055430a947489e713d428e84e909e61a943aa86b112b351443c6879117611a96352851d28b62eea352c51d0f0e) (ReplayFast.packedGroup 6 0x54449812325660a3a0a7c12d063205d48fb815d267201940ca84f1022a245c458411589a204540a746878d0e08920b3c15b02520c0c0b355638e321eac8dc556180b200b406a8072aabf15542c083870c9e168aaaec559233e556e1a8955990a2201a931c4d124c54a3e35e82df251d25064a08fb92172090c856494192823f6411890de928308bc11b8fc891e725040be88f2aaaf0b3c0e69048987710f461d5555839a0b3c1089048aa8721948f69542aaa70c641a145b78db21b542a891cf0b6d55463168719136d553e210842506ee032aaa6c4d70e1146f67a382411f910de68de83788bc317849624a1388aa284aaa5c6d30f2a04927c6cf8d21fe09247fd554981e6046aaa3c46d08e21b22aa2c6e30efd550e2098411092a4c1aaa0c12d02e954fe016855507a254f61c28350aa5b3dbc7bc82511e8d544e0e3928aa9b71b5c3d7934ea79f13149e748ab8262463404188aa9847143426286cf0f2e4b8c0928d1311c2193ca6d45bd82621b6c96d45b18b7a16c490a4c2198421e1c3cf8c22986354b43cf8c30a783006c01080ca91a314343ce94d68d671acc26788d0a3d312ec9e048b78976544a45ac4bd23d104ce0ae8132850f0a1c45a88b703a92d962368b64a717134c9c553758a2e4dd2829c79120a5294625f8a50a57f1ebc95f53798dc64de261dc453089e30ea608cc1107f919663078658a61b0ee42f24c57893e4c32621ca0d0f4a288a2dcc62d0b712a4e1d0804706ce15dc3854a9195222a4a610cc210f2a310a618cc310f2a315aa9dc4cd07594ade16d92b6aa731b6438655378d2e5322437c50d097621baa9ac04f034954ce1a58347080554c63898732aa5f11cc23882269b0b1d9c24a8d84985730c43ce8c2aa85f50bc61a879d185d50be3c8942eaa5b30cc3c38c30aa57288c3ce8a28aa530dd42114a918f221e1c5454a8995221e445444d91aa521e746c8552998a21e4462b52b78bda1cca909c4cf242526ee00e80230692032c21145b78b6e1c1a2dcc51b076e115c4dd86ca8b5b16e42d6525d869e4ada5d7c50d24b916b62d6855093f327e42298baea71f11bc9c755278a1a1ccaa90c62d2729306e21e8c1a983b548450384531839549620183ff076e1192a91cfab1fee079473a5521889e1134505551f8a1a4722a8ec5ff08b60feaa8dc4710d8d546631687c4a86b0664a1a5517876e10929b3c69526cd54568c58732aa27142423d551188e611c4115550f876e26ec21454d78e2a17b4a6b5239854a48e2a86c3b708ae10029cac3b72729497e28d925e86bf0d7c243550ba1c243f40f19066944303045105509a37e098c907550787e20f942105505a312172aa81c5a306a254064288896a9ff0edc22a9362a9fb1b8c18d877ca7130edc22b9388a9f716746c154f1a9e2237a916c4a9025e48b2a7cc375096d055e0ab8166a907142ca4154f78e321eac8f552938e321eac93992930eed53d60098025023553ce908848d099a0e0a6bacd750ef153c692382c2a9df15cc3e754ed806215840ce42fb81ea013c09142bf80a20afa154c29f055228d217bc2f705f553ae1a78ae0a66f128499b54e99082203a94ec59d25394a463679290a6134c248ba8758a9cf1ff40ce54e58332065414a54e3a0061972930c6bd24c149ce3d5871924e50bfe0bd817f05fd53862b985712415537e3499366a9bb012408e4c118ae61812606c53d0c09302e605844d086a3042605cc0b08763032a6dc8910ded4e3644488730a4a11ec215938ca9b3152430254c985b65322a6bc2d30e6552e628894b8a9ab235c444922e8d571aac98454d38cee1f12a68c05f00514e8e25f93a2a99f00c40ce5349a6920ff2a66c081022605325d5cbab017a27fa901c69124050bee17d8b88a99712cc0aa54c98bda1cba9a8c0650195472e2169350950b0cc48e54a7d97fe4bea21bc4370cb926ee2528504937326e421f845114f926e64dc8437137529fe53f8a85087226f2717c4871c5e4842a63c8af11a9531633587c4892f124c24b46fd8b3a132444886fd092a48d25fdc42f17f5206e439881a86c315cc1b054c38a26480aa60c6bb0d521542933d26704110e26264850f069e11ec3788388a97f15bc3f354bd839a422a1eac43307a9125e4488496a88716746c54c4f8a6618da5f2cc4f28862f9245cc349117152ee2b98569074d4cb63f287dc8dfb224442d86fd265a0e221ecc44b015217bc1ec54b9820621baa5bc5690b9520862898820a96b467c02d8804931f09d42b8898ea9671a44398549ba9361f6aa58c53b0a9a1b0aa57d0df049e3f227b0cf611f7a428411e8f6ea95b236492d54ab809a1232627d4430d2a313aa54c1b706ea164c21446e78a82152c37393dca7874f0c2e54cc18a820d242a3834b1981529e00680b0a94b024ca51c05f01954ce6149828b0dbe224a273c0532671126624c84e6a9433a341b0549f809e4eea790cf2104dd4f4e04980caa5d714ec2a4860690d30dcc43443db8a6e4f4a1ebc3d709b60f6a6eccdd925d552763d69474a59f0e64967549b8c4606a2a4cc4150a09525e2ea877ea92b1cac8af54938942128c14754918a6a15143614d138e26344a968c31b25a1523e29a85450d8137660a181471bb152362bb804d0f9d522e7da8f771e9e52261188f68a90f1b8c3be4d139a264b8aa42c49d0a09)) (q (ReplayFast.packedGroup 6 0x4da2a11c623113a1f8ca1e85a5054201d25e8c581070a00cc2af955d233e17bca1140ed81da2f42ae8c05b2595573e42c87e300e9573603a87dd0fc6214443f83510bde168aae5c51d0f8546be33791aeab93160479d55c7808e4dca503ca070f2a2862ae2c3c901c62842ae1c5450d9157062d293e500e92c864ed80a9164156fea8085a684cf099c5a955bd935e02a451e55bba99a00a2a0dc2cb28354c4e2699312a6f7134c36d937aab7306fc38355b79dc6140c98d53bda2e212da97fc6e305254ba630d92e8a53712ec28493bc8ecf10f430d92ff0ece13748534763a5362232207c78d098a10d49d8840f10ca21ac44088e30a4a13743b153b1898a1b3c27084db02494aee34886cf25754c1e9d8861b110221948f69307081956d626786b72501484e35b9212ab671724ad355b18a2e1412ad7c79505fa520aad6c4d30e1956ae26992b0ab530cfc83b55a789a60ebaad2c4190c71568e0cc8195051554f62ac953ca85714ac0d753ab81c250aa79ed06f204a07cc7994f3b835a50842d04dcd9e7a37341c28f3aa73b44cc83b81f5205509fe11a827ea4971444348924aa2cb1e1c4ef4c2daa5e459434585049857021c8c64b79825604348fe4b7398561e643d08c2c92d7084414c8225214120de3db84830e0e179c9ce482380360084067449788e2224a249c1c702990b06096816e850b1c5434982d7054a0844368828509be50149d588cd0926208a142c6d105820a1424b883692d325a44b54b7196e62de434b8b7096e71a4c34a8b72975314745d448dd825e237217bc2f105ed56862998c0ca91f523c42e4c4d8aca533a4b5c99f12d61a5c4d44be597ca31445f1869718992e2615d81f105062e22acfc131025a0c82916c12b2459567633d820ca93305aca4c559b8bc2255c3bb5599ab32191488d86412239566688f91250c9e44aa2c5c4cf0a2e162aabcc6692af14ab604392aca92b057c0b75161a92a4582acbc319045554b6a9686f50dde449aa96d1350de244a2a57c5890ba609c244fd52d113e52ba7d6c2511f5908ee11d8940a74b4e9411a824b1f5d4e967de823f2141460e18d86e3239a460c3bc45fb8bf64e92acac62726c5564ea0e856b19c5564620f80d0ab1f135c9bd427f855e09fcab74353805e155c1c2847906a654042d252ff8c3602fc97f8760ab1b21948f69231092a1d82ac5c7910d9e231aac4c6db051d561e3db9288906b0c24abe88352731538e2ce94e2979b0c7409692c7179a05d2ac2c4c308822084ac1d18b2821560646f91df11a12f165e28174a50f084494391d8aaff4ad433392a0aafb1c54169941aa1d30cec1a090e8aaf746e4aa0c5031dc5053e0a79540aaf3229438f89b6a79f1b449e748d98e2a236439854ad8e2a084416894acaaef0b5cabac2970671162e3aa87070e12162c94c407d825e01f48c65573a25e3f6ca24c1df20ed17f62fe8550a5cb15a438347858e261e143b051b78c9a46da85cc6d70ef93f662b683669f730f1c1c08350973b3ee43cf879917393ee65db87a3173d375e6eb819c88c310a42304f6b815a02540b742398472093e0bf944884734c9c54e42378472093c85c8251046e3daa129c9c902fa2a5a11cd2e504723f641208fae847308e41298fb8a5cb3d147a4823b1ea142e61278f63047e3e12127c255049e08f485c4e6f9cde1e343cc8a2c9cdf05f40c192e494af295c73781ed03c6397a7bfd573007600fc7bf55739e9200f47e7557180820e72ab7c683032155b62ad819c97a309ec5e8556b863a1772ab4d1ed219136168f688650c2a550c0b28d84aacf017c9ae4f6d9eda092411e90ae9edb3dec1188f6c820b03b4082556597c24cc423352179c3e0e1488c4d9b86e20eb25f3c021002602c25f0c4d308cd2f7e1de842897bb006400f80ce97b30e1c50a4bd781e605825c3c4c5170d2f563cc87a1166d2f4631187d3287a14ac0c84b838ab20e1403b90a506a1053e5e1817080cf019c250812d063a05c448a89171785019e5e78ad51706053c096831d02e2177490b87b300ce2b4c48a891715ae2b1c568850d0da21a444638acd09aa2f0a463c4c50b3a48bc46386f69173235c44483be80cf04b418e81710a061dfc27e84f123824fa428f84d1022a12dc033891511712f3e09687b10dae485a5e6d217178f12845e14bc589ae2f0e0aa815100be010c91e4b8397061e343cc8ad70bba2b625c1c31d04162f9a4b2d0191ffe078c0ed81e112c92e0692382bc96ff11cc438c46d024519c66cd8d5d0dde3662114c74f10e1053e09691f7063213c4280850302be05740ba9339032a01940a79565115600a4ab3804302aa4cdc24f828f112646b4114853f0ce20d0c8dc820b019e0b9c5f386350ea22dfc21046718f0247dc096831902be05740ba933900ca06540a795650052559c021933702aa12e4028804901fe22ac281850109e219c43d687b917062e041fe840316ff10ac2f38ad315a20efc44388af0a1253ec32d8bd50c2e2dfa5c0cbd7179a2f145ee8bd90a121b3c38b905306122e025c1c50b17862f1c5e78be117be1b3c38b905306122e0a5e1c50b25ce2f0c5ea8bd10d9e1c5c223812506122dfa338c671159e2b343c092e715a119c61fe84030cca19c43bf87bcaacf47dc0af815d025a0c640ba933900ca06540a79565005202040a655658a96) (q (ReplayFast.packedGroup 6 0x122c49746f98d221be2373c0a91ddd1256217850b0922125429293352461121e28583b5214e56343b0888109221492066c0cd123d10461a38015004e133c28a920b2c3a14545da440f92761e1c49f40cd881e033449b440f92560334274840f175224cc208893b0876131428685251106477ca6b44118876131469488810a4a0efc28384dd09b6328449786cd121e24fc28f8615261e48cc471836d10d6249c2088487099a02e4096817506321b9a694d1ed1a5224fc698d56b11ed1b3628e86cc9a531c5c9874ba98a8e152c2a785410a72250e13889328d9b55ac4a14487899a145c1a38015004e121c5d4920a881f103c3664cc58d9e27e626287170f1a5162207c8f711de13a4662962d09d204b428f80cd12560bac4fc8319017e1b9c26a8927081e24fa643cc9d190d3316011801d0f663312663c31d258d331618e80cf2be11d9e3c686cf024a4ec4284876713ad32ee65d920299871a444604cbb851a4e8a64cc5470a96153c2a0853904e21e8c4d14ba98d7a046a5ccc12d0dcd295e7fb8eff03ba426a4b8c2f32495242e0c2890a92bf0bbca0d494788de0d242688ba892871c649c748c18e62477c460486d897621b2066c0cd0d9b240c0c188ee891f1ec400a8027091e471c08d448f8dae1ec428e8347099e121c277877927ae0c6cafc4413998a3a8411a823f2379033647784e9041613a447b80cd12562f3c49f8933060a1c5c21e84d70a3e04b49ee86cd2c42151c2a5854f0a8214e413886152c460494471848f10d6104c05f891291ef328448748f59932295a31ec9410c7a3eb49d2463d9282091c9d244e9a772248a066c4d72772033447b89712c2605f44a340cd89ae24ac2a3846f0692008c2a0801d09d223d45d48bad0db6584cb1780cd03aa18f44af8465128610d421e843b1429257e04385c91975250e6c78cc31a52257c0fd8b9891eb24ac00a8547004e008c2a0801d11ea10f41058ae502fa250c5e7812d129218cc61580cf12be4bca274c91b09ae24ac1a380150696151c2a5846f004e0d2401185410a7200740988ba9175a1b6cb09828f09d203344498fc10c7a02b4b1786050806118c6988d9d198e10246c6562f8f764d3ab16c023003a04b40678174ac571ec485c56218a1a5882b14c15b121d589e0c389d6ac431424b105625825a256a979c46525e5588e38b86150ec958861a38015004e008c00e9277276624eab0fc31f24d9587635b811aac371adc245c4d1091533167508cc5046608f47e456138db6147c09c93dc89eb13ec27a84b6871b130c1c6560f9d321bd474755819cc63a3c0ef8ebaa83305dc9c2c15f03a132fe2788cbe986b30c43d18c34a547145c9054ebf9d7e1bd477b4c358f3230d294dd061057642a2948c6db0dc61f0a910c52d241931361258c4ca43b039c1c380769a03463426a92a29173143445c938492930c74562820b157e25243c38319156634044f88eadab024762680c94905d60c6455987150a1a2ac4369818320a628c49568ab693f325241058319063a0bac3cc961b15662b1438a850d098a1ba439186cf20a6308cb079613024a1a44229844713f226c44fa89f7022e46fa4a4c20b157e4a6c4a48ac304160c6418e82eb2c2a04b491b8ab31a0213145628ab1155e1c5c14d92910b3a30ac55b4949a536586c5618ac10a2e0c6418e87b70d5e48849d983472c3a1d54746871b1d5a162c0c9895d0f224874a0c8948ac3b4ecc1a386af0f6e145c16f91c30e0e53d499b86d50db215b4816891126bd586e1058abea537082c55f831d25362b1241bc6b1106d4a6e4e38ab30e2e0c643c882eb08a62af494d8ab0ac33060c4eb56178152271aa53c093294e4d7292ac11724a9583eb078ab123b2237c8ef8ac115862ebc55756159462584e0c189c6a4e349c41a393b2a4e3133c9384d018f1a3402b08c7911589583eb07878d0f322eeab07cbb90f0e2eda95dc783257515760c685830ab958367da8f769edf58347b781471ba958360a181411c1136966d28226ac17146492f5609889a0efa093c3050da6049c8ec56078b3a4a42b02c63129814d3628283df260947e636d934c904f003c0d24127904e049c10891f88917045c2454a518d2a1b4414d8a50a427045c9095603825a521e043917ea80f0c7ca434c4f8ba6313c99747cda80e2d4a1bcc7cd06f157b619d90be91b7146446d412f825e05522d5c6d90b561c328b7c4b522de021c387918ea9eb145c23693b30d5e488438391c3068e15b402894f5095a1b6436a95490aa24a64af648098e3620241ed560185be554a913c517099e1abc91355ff86761772afec17d13ad54f6019953cabf718942f255f9803a009c09e93dc84af1a5c0818da70532095aafbc31b052557d69ec870cabe71b5c26985b10e194e0636b90b927021de2938d3b30d5e145c7469270abe305d40b984b50a064f5a9c7c023004e05849c755ef88b24d8a900c2ed240149e628b871924f157b62968750abd715a43308604abd301641c280732bcf4f942d3556f846a55ba061c1f300ba034c06187eb101957962e9866710b9578e2e986670c0d57860b5809b2a9f553c06852cf87d64b3aaefc3eb01653cee2c0805d03e63ceaaeec145005e01d2aedc57f0b46225431181f5233d50862c085a32842034aaecc4d12415575e959941cabab19ec3e255d38082) (ReplayFast.packedGroup 6 0x188c00080f11a3a015c0e38c63287a160c699833b0cd2083202bc4fd09f6129c25484eb1a561604965943d00ae01746318cb70126534406792db06760c8c5f385b9041903c60778c9303221ffc416846d08e60cc407882ab19a204fca6e40ef83220d8c692803f10021ffc34f87f30ff61f4c31180010a4e079c07740f1866234a2077c8571a3a03bc69b852b1a2e03c46688143020903c6021826916fd03be68e82eb034e11a425384a90216334438082911a2e09ecab78683203a03bc00480f1035e160c2c383c50b0a34cc23b887910720b0c38a86991a720cf43e843c586aa0f141e7869d0d361c5437586f309311c06238847304b6224a085c14308f2042a295c47108e60974449452783220d8c692803f10021f843808c6286c7149c649836303ce34721b1c8010fc2149c649852b100621fc000846d06c61d1463183a107364bbc695935306ce0fa42c08d370a6614d469786f1236e168469c863f0c821f246994745806e1c0602d93aa8a57011c0288c6319a2016c070947086c7149c64980371a4e0d8c023805118c6334402d80e328e10d8e6938c93100621fc40087e109f211b4275852b1a561604380837b26920d8a380c5a30b4a18fc329864f0c921bc469c8d2f1a6634dc3a28571102514ae23683a11fb2318c1bd805b2c41149e401887f10021f84236804d0a56349c2938d2b07423f64631837b0062016c0a380748a57013423692cf07d634aca4683630b0234dc1bd86f10b49149e23683271a5e01342c0864f0b4616841bd86f126a634da0c8c00109fa11b42548191033a00ac01f80371a4a324c19396431a3a4da419d816f047106460d3846d094e12a42a985670ac215942ad8d251a5e34dc69583271926079c68e866f0e961824aa3951d291e0fa412e8d330e02349c1488d171a7209ec3258ae48003069c23684a709520a4c690827d0002159c2b085650ab634946978d371a560c9c64981e71a3a19bc3a58ae50c125474a4783e91a661c04693864b1a710006000880b105a201c3fe84a70952069c14981cf1a4209f42368473033a00ac01d8cd1065e0aac09f811c8003129c25481a70526073c690827d08da06443e987fb00024b2c0d78d2b0a4e067401f80311a4a0e84631400188da000402d819d2ada318c2b38d2b0742349210bc05d03fa06a20e7c22d046254bc68b41919a4237dc699827d094e12a40d3829309fa13ec27c84eb032206aca1e81fd18c632dc97994a524a6324c69380e513ca0c1c4e64191839e3474690827d094e12a40d3829309fa13ec27c84eb0a56085c68b81910ff200240d4830905de0c1c5aa83410ef24bcc5ae4b5589fa12a40b88b54842f129c25481a7052654420e7cd2104fa129c25481a7052611c423982430456345c15a81cf042e0024a1554d1808211bc239809329a15916b218cf303c63382b21c1e903b634bab20ccd5028a31b2a42c49b290951c60188249028a51c40ce563f8b0650e4b1ed4e90c4158ee07687da8fd71024a1c880d0fd60312b1cc3b7269158de33d8466a2af1084af09156ac6b15c4aa352458a6614d431a4c39889e114c61c4c358dd230d28a9c01d0046032a61ac78d186912f625e9244a1e743cc8ad86f522a531063cf8c40a3c3135404391e0ab8b12c43ba84209f6f3edc7759149079645329d2c3812b89455e28d84a5083614127dbcfb722ae0f2477f4fb7878e0f447794f51813a032a44fc89f1ea23edc7a4824b1f09250659d8697165d08ee11d93a5128118f600c801f019508ee11d863c9ea3227c7db8243048e3d42b19c1f5287d58c61248f5aa3034604190562da3221dcc31a5623805a58860718072ac3b3b347eb81eb225557ee3e187c10e021d62af8c0f5023957ae0c28187135d2eae286951494432eac05d8a20a5fb4ddc9a151ef8a1a13148f792fc9c5b0e14716557f8126106403280cea7c319b49f0555d8f5655fa142c79b05094e4e019955c970700cc5c14c238e26308a463c7a1118d49763da93928887110c92e5293990e4a4aa26c02d289949c63da9270ab371c84afd52ff82624bfaacac6e32b353ee62af8fb8975f1e645d755938dae564a9e7c29b279d4a3e3dc928e90db142c43652d988e64b62a8fc5672be154762e995eaaa1f0ef4aca52fd8f064bf2953c7ab254d0abe1a582ae9983330406646b38a2a1aca5d3cba701994c2628c9308a71b12ec9c641b5ab4606d292ec4bf24b94e2e3dd938aa6eb13449ba54fb8a36543a91cc7a129f529fe3cd9238937326e453f4d138f06344a96cc4a925b150163cd9404a6cf12fc9b349bb8a325472157c9bb019909fe3c3951e800b1bc42ab827f055e0014a73882a84cb0994027811aabe300fc1aa55c38cba400c1df558d8a7a06daa2cc2df15b1506e0a28074a7f70c8c4a48328a7bb013419383f727f64dca7e4c25d01f646b27e1cfcb1f861bb47e453b983ea07fc82c53b1830627729d1ca43030627629c7d41314650d7e28a835ea61f42a414190e4a5e7147c28284a902e148ce28c82e6a37b14d4ae15155885e287a750cc8f1d4143d636990529f5b323c7d650a78db61ef27d6c33b1d434e140b94d9d9de6455c0f58fe89b1f456c8aa86f121e9363609c93389a53050c15542ff85fe2a740c28a2e976b1c643d5877a9257135c999486b8f321e344d6448b868e1a3c3498691122e))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc86f469d89a238ba34dc2f705d6473217bc2eb05ee0bbc38c832b05c6161416b871f044a480455842f785ee0bac2818171025a57aa17bc2f715351a6638f84d70d0704c48e6889902a119c60f981fb205116e660886088b0b1c642dc832b05c61c7c57d8671044a2ba414b85848ce3550438c817f1555184e38f87210e6a4a2a308c18713b916e61648afa892f11cc24b437986f20a4a2c3c297059a161610890a08acb005cac6453188e211b43a086c08a57263c3a08274893312646c9452799b6367c23c8d868933367c3788d5e88ef1cac6cc4469855a0f3e416880a878b1e0437a86708743174c2b887410c090d4e6b084791aad0cc6a8085a2842712a424d8154839f11b4252849b075a0ebc1f584e6824305540904001839e318c0008ce104262fb4668802f0372071467f8d191a56016c2c083311a4a0e14a0d87db0c4606bc13b827b065a345a198c05b000233845f68cd1005e11b445092af06f608b4130941b2c76345a109c1cf0002338423684a5094e126c69b82130372071467f8d191a561c2c2ab86f10662139c450857b075e1f5c1f483eb1a3a34bc0f68c92866334ac2c08c6300b6000467084a5093634941d68033070a169444a889d0c461f840d78075053209ec5e9825f1a2d084e68c81cf18c63344017800119c211b40a281b9038a33fc695805b0b02155c37883531a4a22841bd95c0839f00040e18ce08323156c0a9c5810b4500060008d1880af30d46184005870a4e4a000c191000233fc0ca847108de015c6998593037a318c01880050656054c2e985510aa615a42b8819d1a5634dc3ff86f1105a051c1594005800a3474198800119fe015c69981bd18c6164c0ca847108de1294253849b02a6174c2a885690ae215cc6958d370e1634941d686f1070a307a0a9c0052c863472078c6670ba618da02bc0f100ae000467f81bd037e34ac2bf81cf0c92567469340f180ae03c40b1800119fe12a424d833f1a42059465b81bd18c605549a8814701260f3a02bc00119fe06fc69c80051a3a0ccc0788163032234ac2ad857f0dea191c2d0889b105a015a078c60f000a34740008cff09f6129c24d80f1037e34ac0a98d390eee1c3419986f50c8e314c1058c3282a7129427c860f02a6108407884fb094e084c3bf833f2b39084e0008cff094a13e421081bd2b3a318c27e84fb09f212a4275849b067e0554979814714a5054e0c8800119fe06f40df8c631a5600c42ad857f2ada200c43f8153234a34e20a9c00119fe06fc6958191037a318c018956d100621fc3fd857f0ab603c430780051a3a062c27e84fb09f2129c25484eb0936073c0aa8331028e054c19f877f25e6294a0a9c57f0c1e13ec2388473094e054c3bf83a1173625445a286110a620c7c5c5822b04262e421d0c60f094e13ec3bf847108e6184c30c898716d214c418f8bf104563004109c2131a2d054e2bf8ba1184e186461785a30cf60e1c69340f181e2183c0028d1d000233fc27c84a50952126c0a98d390742108433d8331037a318c0aa814714b6185c53b43a181e2000467f83a11a5615fc1e284690c2a06f40e7c55b000a34740c8846d039d11a60028d1d06622e6a1e2c3a11a5615fc2ad80051a3a06440008cff08da185c0de81cf98c600c4ab6880310fe16842d186f106f60e1c1c28d371a4e34949b683e92c85054e0028d1d06661e040c8800119fe129c24d81bf1a561c342ad86f50afe191c2d08a0d1136060c41682b281e306440008cff01e2348419f8d39037e34ac2ad86f50afe191c2d08897037a1ff4a678c6281e3183c0028d1d09fa12a4175875f1a7205c4078830902a62d2430a8b4b0ce6590a0a9c0051a3a000467f84f9094a10a49a8809303ce324a078c60f09f212945a1861b0c2e2d845b1867b084100160e7846d08e6054c024811d26d203c41348d3704b613f427d84a7095200141a0833b02de34e4aa68d210ef20a3c3778b8c800b054c0e7804908da11cc08e80ad002e04fc07882691a6e159412d8d170322000467f820d037a06fc31f8c631a5631343788005100609dc43f81b70afa16820e7c00119fe03c49908cd1028606f463181cf00760644253849b037e34acab688010fc24874693959d1a721c3419b86f514f1073e27e84fb094e12a424d82df06820cec69c877902e239bc0df870d13d9054e07884a90936324c0e78c6307420f146688153028a0f3e64980e1135d0f166958c63094e12a424d82691a6e1c2c378815501c2051c4df43a1800206fc67f4363828e51320e7c001037a33fa078c00119fe03c40de8c6281e3073c6688191000233fc254849b00de05140a980f1037e34dc253849b1a561c2c3788a6281e3064424d81cf095201bc0a98cd1028a00ec0008cff01e234bca7688010fc20d8c64983a1196e016406d8070874301bc0ca846f08e6129424d8065012600a40268d25037e34ac1d6838514c10d8e07881eb1a5d073e236811f0952126c2398123008605520c8c471045a09241188cd11132345a085c04916fd03c63a596348003069c000822d25b2073a000c46d032220043f080010ace15842b2855b1a4a34bc69b8d2b064e0e846498c63006e016c070807300e20dec0a282bf19a100062388473000209dc13d822b1a2d03be1f8846680af34e4253849b1a561c3437a8b76800303bc64981910ff6) (ReplayFast.packedGroup 6 0x279628e851b0c71278e28c84008feb00b4a5a413d899e0d9a07bc0f702791dce26784b686c316242e986350eea1dcca16856d06c205b403193f1013614143ea8f9728290d862b68393096e172c267836706c24fc40b587d480c7018c3fa4987830e2ad24b5c9fb08922e924b0c51907f925468bf918d0b9525068458eef03ba3f9235fc6bf2421244625d8a868bb71e742ed490d9c2237cc15d8e0291d320cc16248d98576278a465d0e91fc608c486048a590ba18142ba823a90f31bc43208be28f93227c44c823a8edf227c9c746f384764e3a34dd10d0d3642ea361c71f0e4247fc9fb469da6d200349ae469b857641da309cfcb04663eea2edc4472b06465a247c1b305250b5e00792f884af0d2406691530c5a10a209bc2d704ae04dc51b8503198e297216bc2570f92140c24782d70c26331c2ed88f70d361b5c34e962f12611a7667b871f0e421cd22edc50304ae184c66382d7091e1f242ed869b19c61ec4b15868f05d60b44286879d27e6235c444922f0d3a52b448c891b2be62b7a34ec15b2c522434af98a9e8d371a6c9e78683955205f44ed45db8a06095c3098cc70e3e0b5c11287c9091e1dcc3b685db0f3a1a0c34dca990d3305f44e54683a79e23a456045db8eda1dcc28182570c26331c38f82d7044a123c3e4879d0de623dc2ed461384ae04dc24787c905ae28d49e78a450d0658ac18e86128d070b5c09b8a35091e1f24518830104221c7c11282d10e321dcc17390b085af04dc2818ee305ae184e6528a2e85af095c18d848f0f9213fc2c382d70d321e043b6849f0972135426886130a1a1a0c45c8525165e220c8ef8bae8d0710ac226843b08422c42309c25706361b8c098828f041e0b5c26884d5093e161c3d9876d0f021a642818ee30f92123c168871909fe2a9c5968be5162a056c28688b911b210ac21a830708422aea2d8d5150a49123e12b8503026e28cc663825285af1c7c18d868284af04dc3e482d70a062bb45658a39091e2c242d8876f0c262b7441282568c270b5c2d886130ede04dc8e68a388c271c7c28182251dc608e22d8c2d715961f242478b090d262bb4168813714721c64171871f09de16c444c869d0d8a4f8a2d8c2d7026e28e45658aed0e321f2424785b104222b748e6831f047116c65658b0915da0b4417187992175123e16b81371472248c490871f09ae123c30985b1160e22949a246138e3e184c11245b1891e0b5c09b8a3915961f2457682d11246248438c82e30c262b74108879d2175123e16b813714722b2c3e48aed0e320b8c281876f091e1c7c34c8224891f473456e93d104af4b1c54e4137a8261f2416b813715da0b4438c82e3027e1c7c28182ff1dc625ac56e41378efa04dc281818302f6232a09bc5b128261f2409b871f044a095c18e848f053208440c189c70602428a247c1831395095e247825702f62a62247c6c30f621b5c09f871f0d36123c267817b154e229438646f3922223a448c45b1826e1ec4a0987c90a061e740bd85b1003606640108013004a24444868ee300f20c7447445b1826e504c3d887c90f3a1c4416884c7297205ec4a084cf027e123c28688790d1e1cc446b8889245e1494a07843b0de62a7c5518aa10b620d5c50946f38f621b5c28e831d0de642e24a0c71f0a062af45528ee3063a089457188e98422479243cc7b10dae470a3bec18313991bf60bd8aa68d8705ec486469b82f62a9209bc13f0f920b5c281813716122bb456593cf15ba3b8c17f4137a8261a6c09f87c90e3e1c6428184ff09de2314153818302f625044a8831d10f205c49f481730d8615dc2b58571094612d409b8e2f0236003c9fc88e908064fbc37e87b30efa18b406746fd8d261bf456d8af715e21b445e046fd8f324f3c5d78ae515c22b7c46984470df9254654c93cf1535250628188cb9dc62712462c18313b521e628184ef02e24fa425192428d3704fc3e4871f0e32047c362869b044a21e44628ae712c2250414c90ac918b1a4c15387f9215a2b8c1088af490f31c7c11287190d8a1f243888ac915aa2b4456386d105421e6434888c521fe42b43b782b521cd1a6e281869b02f63b8c54b4839a3161cb234dc7c91072140c43c817b0d3521e63cc84c70a061c4416894b902f63b8c55248398a0605ec7718aa88ff30a9c08186951ef11f4e1808ac28f931c643e487d1a762291a3e4c7190a060b5c5858cc70e8b2aac0be89dc8bb71c7c85c8cf72b26176a379c50309de133c8e1870d0b12232a375c2491f61161e97f9183239a03d42c2c1bd02990b5e16b82f7830e2722178c57924290b5e178858505ae1c6419582e305ee1e6c15286f321a50bde38c832b05c6161417b86eb0e3e140c771822515f2161c57346f38ede4382375c2f70b0a0b5c38c832b05c61bac3b7879f02fe2aa415290e08dd70bdc17885850e320cac17182d702fe2aa415290d285ef161416b871906560b8c38f82f70dd60bfc3798699044a48040bf8a988de74cf4995832b05fe1dbc30983208dd705fc54d42f785ee1a7e0c389cc85ef1c7c2818ee3044a161416b871906560b8c3cf8185030e0bdc90092c714690bde2818ee30ede42ec10889ca85e3140c17b8ee305e20cac17f42f182fe0bdc17885030d373b8c54d42f18a060bdc771858505ae1c6419582e30e3e13bc178869b113247cc34e86c516e2)) (q (ReplayFast.packedGroup 6 0x2a9457a86fb163a2cb43cb8b312ad62ccc28584470d9e27e23cbcb2d267257f45528af50df62c7428987150f2e4cfc57186d1219e13142238b3328ca049299fcb2d0df62c742f58513267257f4552892d125e22ac91c8b12a67b11649c552ff8dbe0a3a8e6cbad1789161e8ed92d28b0b04c4371831b2bee47342c3858506854bbea258462a5a30c6490552b98852478627684ff0ea93de609b92d09aeb25245e24ad18e0e1b5436448c388ae236c7468f78909351ac76846c38d8635d2423c957108b17849a0483788a2230a2d8c50d0e2a0b442d84767a5861edca8946fb95ea1d9c99e4339898a1e942868715059a0ce442288471092477c44888890e661bec32785248ecf4ce441b8ae30ece4cfc59691e10f021e843ce8b2f16622d9c9a18abd15a21a244ab82112bfe555a8f0d33f165a1d9c99c92ff219f24b4497812d2ad60c749638bcf02ea2cc42818b2f1786128426a877f1626183c22694e323f520de4eb8837030e2c1241bc9d725de04e43b3831b0dc624b449789d70306290496395b725724fa40ba91c10a020df44c09277019e4be4a0b805108320ff23b3d33d267e2cb4599879127062b8c8ec88e3115e5194b0c8a410e2e275c2298abd274220dc597876723c22c9241bd33f165a2ccc3c8938315c6476447188af08a64bfcb0c8a41157a4e842cd861711ca2224096851f125a24bc8eb892b00864e1459885190f6e20dca0e870715a21a2409186ad042205745ae90cea70b47ec6158b12a7074cf497f961914822ccc99f8b2d125a24bc18c88ab178a2c4c597844d157a0c24461533f84164cf6b138b0493f327e455e52738f7649ca92dcad124b61a3c9a55339ac322902977c17d15494a4e3698e2e8b0b096c2c24c8989ae16f464492eea4fb4a648f552738b8a4a2a41dd4d7107655f28ffc5190e320b7c93e46bba4e61aa435d87190a3a321c2ff8519252635d48ff84a7248246041dc930d270a14128f0c59b0b3a4784589532b82fe2a9297fd5fd154916ee2dd93ed23fe551297cc12d238256ea5e6c7b317994bbe18d84d70f624e0c60f52d98f223ff22fec5f70bf94b3622d80872b654ade21480cca3c311548f0520b8f6e1ac493a920aa4531b5c3bf520b8f6e1b6c3588707037e0a4a3b3c4c50ecd480609c83190db60a4cac491f702ba1edcb0091ad2b7147963d792bf183d312e62591e51fa607b473651e583d207ac7644c4b9dea3fac0f3912296bf2d7c625861917752d7e30b8b5ea36f004c00d84d709a602228d2c91d12720b3449042378332064c11b4e559caa3e040f28f5aa3173b44897918383ca41da868c7950f3e2cfa85cd1cf0ea542be82b81f31e4d428e0f28e0c9ee33dc47df823d21452ee63d1879517712dc65b890612b0207747e24fcb88da4fe49824b8d971a42bc7dd824b21a12e365c68fcb047e43fa5a9d3bb16a61d4a856c05b0b024f9a832c49f094216627f1c0332bd13f661a4834b084203327bdcf7b0aa112f628784bc9f1b21342f087569efb159c6eb4f7b8a2e1c6c35387549ef313fc31592988d1b11b4ad842218a9a1b7c01482210d1916de7b58aac8b57004c01281228297135c2d591cf0b6e55320a4c14b16fe05226fbcdf705be094a7b6c79115a5006600c800d02453dae0bd8a489ea713446cc4f4ba6720a4c07a92b29dc729ac5eb4df785be37dc9c74eaf9d5e05040a18df09d5f374c0a38f589cdf0104ae98f6a9bef0b7c6fb833b23ae24ac02187b727d2048c35781c70e0d37de16f8df71cde1e443c6820b17c539beab594589bef0cec6fb4e6783a2323c050816e9c5f1c5c0e6830929e24e62710c4c50a4937de16f8aaf025a0b7c6fb956b238207440e68341210a0c2456c4df785be2b226ccc517255e1f349514d398a2e123269bc7d70a6e2262413d2c503a214d44134d339a6606ec14586811a5d34ce36d87070e1a1a0425195889a5f1b6c93a82929a5703ec0b04d29819e4d741dd89608cc3174c3308e209a4f17fc0594c7d802203ec63e4d25a9125832309cf6d0c263d4a189c3131565348600f8011015929ae0078a6a8237010c08d4cd1892e334212acf8d04aa092c1268f5284ab3dec12a8fca9a3b53d408f4d198af24df268bc30906162a52375cd170dd63d9268bc23104663d2a67fc68919c3135c9144cd19f92141265bc6d1118d324e18d92fe98c71b5cad6412b82a204ac4a24c3580922e2a619c7e128992a463ce8a908f8f14fc3e34c3188a6347a617d0d31f9a30bc12582492216098c7be4c2fa1a63f3411890b0984f047c2094c1f8dae04dc3bc4c118a2a133c9054bf18a3254925e2c12d178a4b1a411c12d063a05d466385030f664f643bd862d019a208c5e141578842108c30780b902ae1da2344c2250d0e1a24aa64bd3888e4b325e0c50d0f3a4ada4c0c98102992ebe17c954a974b1a3c13f4ba192924b1a221d33f08852e6e7578fbb03ba41525c6c231046a3fea5c5c11f2be209ba5bbcb7717163e740f28e66971707ac0ef8e9296ef3b647ee81dd20fd2dc6ac081e503d63e625b4d169015d2d8683290670dda417a5aec4a72322486a5aac7350e0d2d2602f8419168900e62af803906a12d1604e80ce96871dfc335877894ef070c1f48a76950f08b40914a77914207141d74a639602061451e4a6183ba07846754a5b8a6651ba529c1f50fe9) (q (ReplayFast.packedGroup 6 0x41dc2b88e27226a3ce4ab087dd0ffa313487053a5807219d42334f7b87064e9488c43cb8aea064c7bd860a807302cc8978ed1007244841e5955c807300e49f0955183863f6a9f0c0b314233b440f5912e807356c40598ed11c3e44bc508837b00723ce406a89d307a244641cc91290aaa035401681b9205617bc8564039a7c244ccaa891290afe44bc2aa8a1106f656c470f80b31da250ec44a8897113a188c42887e1007244642bd8053034a06e481590e100b650f4aee827b1f0e097c85d4a1181663b448978a1108cd554670f80b31da244bc33c95af07325542ad8c0b31da256c489755fda006503aa18c679074a119a61cd431089230e28aad155143950ee320943aabef3b442b9837b2be73f6c70f81dd2bc641dc89985d91c4e46c48d78f390c7e44a42ad857f2be355849f285a2abd30364add55e1869a57060e283aa8793038c1e48852ab5b0dfc1a85431ab5a111ca1855bb86fe0f242ac8852942318fc70f8a11224219e433691332252387cadd857f0aaa0e14198953e9423038c1e58a11070256ee88c83832b6307ac7ed5515811e0234a8a9076ab5f119c89080e3079656b650e844d14214ca62b99328ab270f2c1e4912f2b8e4462ac6c66f2251560e0548b1eab0327441a789d6aadf035c79c555d81ca274aa89d5131da1554688c83d101c2274aaa5c27d259550160e181c529e10a361469404aa83492c4eb55159c4e3ce2a89c0e11c3d54460e68a30aa1f2ad40e68aeca8e71ad43e7459fa8e6167a90cd50f24322bf417c8adaaa1f2bb4586830515b9543605f8b0285eb543417a8ab305da2ac2a86caed156a0c0456e54cfa99e53e6a7c82ef05fa2bf2a7ccab305e62b12a78d21722510bd617782f515b553a655a8a310302271aa6bd4d70c2a185c55d40c181b6051c4d740bd8176275406089c6817702ec05e8abaa9c72a9c554859d153d535e59c8ac50c322caa5c2cb851fb553460ee8ed0a99f2ad45768309161952e65848691160952d64ef8617138d330e51886171491301e29b85450c09301636787131985300e6018c050d22301aa57ceb11f7a077482b54ad9f7a07ac86d52f780824bdc05654998e261302a46c2d7261552266fb82e6a90713444ba4a8b837223d23e6c4d1255e1f34aec4a83861e4b82540ca83151617c45404a838bda17bc54153ff9faa08c485a524d81ea505a6cccfd71d9a07748394cff8f6e135c3578d9919fe2e322c5c6b30b15490e096924c826b4ffc92181352b11110e22188b4a8df0cfc87054698c92362a981c7bb23f148fe22c930328d910ce30d8433017e48faa32d3e92359473618c95a30a3e4732247c6e5091d5166837910503e240929aac5190bfe236ca7f950d26aa1d62a28c0ff24fd210e15288431aa503f6086821d01f9513e2e8805b0b0607d40d6c1ad29d2187a52ac02114a950be3788ed696cb02cc28a8b649867145493149479866200235fc72109de251c26881170d7d50b6533834f14d150ae0e39332a83717f41fd4487885e121a3cdc5110f354a1e38b9286a3ff1edc8ff4d3784be34da8f7c79923dd505637195f6a407144490140ed846603b29d5c64927554aee25f92ba965f2cbca17403987a200e2298c5710a610e8633183a0a8270984a284fb980663ee2582c12516094b3e02692cea7df1164a8753e78c52189431680cd0aa14e369a186250c52554406691ce8b171abc2c54cbb8a124e323cdc79b197548b6257922ca7c7146ca4c53d18ad252ba943c305250d480e3cd920281870244061480990121d4a9d5c1fb289d42de28095e089831304a5c4f23a02a3c8c10090b6850b0bb414251bfa37e09a4907530389621b7c98148a98052031c45453a188120804b1f5399825a495235fc6bf0aa14e4e28d86e529f116ee3718139063e53942dd52b7aaba19d45d352798f5649e2909c34906964ada8bdd0dd20ae07ec793502d89ae1adc08b92132c360534959902c886f186421b4bdd97ba45ea9c5cf2704024372818c62d136d381626786b7022e3814b0d502da05a1c2a702d21320610de636d84cf08da38141bc53858c361254ad7538382ba490a9afc42301994c3e987901a8c4f17ac313533f899e1abc94151c58db6471299ec52d0c094ce6251816ea5bf12c42e292cd22dd1e5e096851f26e217943cb802882ef13f40bb52a992ba244c01440778b4e4f9403b525b8b8613921efc3df0165433e17e87931ffa0a5c4214bb5802e06da5cac51926bd23762e4916f2b1d070614881c10e151e5e3cb88dc8cbf4b7c32f447fa55211fa597c7a50f3e51a2552caa517692bd6371831f1729095e1a58256954b18b406649f98332004c012819304e70474139492fa42a4d02496d37701a10a0e85090190506434a3cbc4fd02dd1da6812864d204d1bee102827b0579189e223865a8bcb4dc40648028824b4ce4497892d2bfa2a94096879723ae24ac0218769165a1eec0928b3102961c742fa848314d6048c079816f17ba189c1de81d10bc9049637d8b1d0f2e57f4552933915ea24bc4968bc50632275c5e78b3315c61b4c38b8769165a112428587bb12920bac3c391d92906049446f8b250986477c589933d24b51da63cb95fd154a4ce457a892f125a2f1418c8bcf16662b8c369871712920bac09686fb163a185c3b488e511121e449db948716251e5e1058b2f2bfa) (ReplayFast.packedGroup 6 0x44240fa901eac0307fc0fc9000abef3f5c1008f06abe739ec0f58f92abd33b341008e46abc34474ae3cfd103d63b1aaddd0231bd2037478746718ce240a480081fb1e1d19c6add867103ea3cdaaddd07304023c5aad8cfcf03be41aaad7d06d03be3f42ad6d11f04023cc2ac9cf9303be4002ac6c5810b4155c657287a115cd55be3ca8ab4aabb2ce43c68b34a8c351843d187951679556e56087a315695566a2389d8aa031e7458551c3966e1e7c58346a38d46470aa23c7a113b532aea2387a32a012ee65dc8caaaaa316242c7870c96e711542e54b638f4a2dca188c30506222d8a9dec1930e0e4ef438649c193861e1c4e053bd8af22d7253ac51f2779214e53a88528437565410d55158d1608aa628cb730f461e7c628413b82760a42a89ca950176271aa80c79f16753dee0468f7a835b160c0d654338a3252728b2d16513b92896513878714494fde25384fb0eed0c86390921527ee06cc1904bb3a8662ecaa5fc02d00e5512624f84a1242f16649bf50d1a1a2485aa23cb090f322c2aa14cb350f322cdaa11cb390f0e2cdaa02c09d00c51e0e5858b090f062c329ead1cf24361c3424f859897632ec43cc8bb2a65b1e3459c521796161e1c58651838b9e4e826d0ca230f1a289a62ad4470f321e3462a4cd5944a1e645114b9f9aee35ac23c8cd494eb1e7c3d18a2890a7283c3cc8a0c8fcf36845cf456f8dea43721e4c57f0b0640920c8c5832c7a50fa082c145020900e61e48191038a44a40e18e1f00720f0c2b78ed12a2a00b40dc902b00b61f9c1f4912101c60e1c055932d00e51f9e01c83c3079206440e18e1f038a44a42b78ed12a2a446490b855901c2214a2b7c1c31c3e0f0c1fb81c5223244a40dc94050ab200cca9e902b21c2213c42b885900b61604a1141919fb60f2401c81911c3e1f9c83b94d1037a40ac7ed95d31e72071c89485812a02556406941919fb60f2401c806f0ade40ac53a9121032241dca68805b00620f0c1fb91190ace0e041a888590fc6039c03941918792064401c8d7b1afa065c71388bb03b2028c79c8ed100460284a1485690b124c5ca8e4a759fb60f2401c83f11da229d43f3c84d079115be7ed8031079200e40df912921c2096483b81dd1da2540442b88012ada31341248231226a3e1c13190ba87932124a5f93d52252512481585810072064489783c91da200b41e191831e72023406a80ab0fce15bc069895720ed460e0c88039225e4f5489483c91da250948c15449837221221e4c3c91fb65124a5fc1c31c3d51261e48fdb00960f0c0dc902b297e4484a2490e0a97f177c83b83c307d6446400281f326d23ce2a24c05b0b02557c1c38895112e227431188510fc250f4a9e95dd04f644647c390bb04be4aba9ead3d5038a3f6a9eac191142244bc0e28fdb0793177ca24419180720f0c89983c90322070c70f93d5225252fc81595131da254540168f7b1e72389c9ce8005287e446440383e90fca448407180aa9ef700b406a8f7aaa2715fc70f83c307e20fdc8909119242e19242ac8331866254f2a5fc1b903214f560e28190a357003c0ec4191879244cc01c8fdb27aa44a4a5f902b23563ce4713907703ba3b441f883f72a02448488c88570c920dfc44e8190a3573f6c9ea9129297e40ac1e4913300720f0ca1c88070fca2144a808ed12a2a00dc8d555018ab60f0c1f883f72242446401f95aca97f44cc9ea91290afe3f6c2ad83c900720f0ca5f907703ba3b441f883f722424464324803f06fe540aa5fd3d50792389c79c88bb1da206f4a14d12900720f0c70f80d51b2e0e1c90b83e922414f567ed83c9226600e41e181bf20564f5483b939d03ba3b441f883f722424464a1481c71c3d50a62b3803f00b60e04aad9428a7ab00e41e48fdb037e40ac89983c31c4e3ce49ea8ed12a2a00dc06b8f7aa7ab22ec1e4d12f07924f5483b81df2aa14f560e1912f1fb607acab88ed0879344cc89780390786387c42493d520ee079476881c52252155432083c9038a44a41f581b9224240ac9f0c3872bb54f5670f912f0b9e00e41e181b92056071489485550c820f249ea8ed1005a323c79c80d5011a3dea9eac3eb266244849d08f38a66301349b44849a25e3f6c0ef907703d621221e4ce1f079244627bdd439297e02aa6cbc02d011a55841e5d32d01550f2690b953d2a0250ea01cc3c9038600e40598ed12a2a3f6c1e591211b2e3dec89481dd20ee389c79c80d92bd244642b995e32266461c95cc40913a93dee7ed803901663b443378569236229d26cbc039079202cc76895c72b264464587844d06fe563458f43cb9fb600e41e480b31da210ac33a846708c60e5c30483cb13b2274c0ee90771c4e46c42b88d9713ae0efc44388af27aa183c95c43cb80723f6c0598ed103ba41dc713956e879300e470f83c90aea578c89980b31da24cc48908fd901c63dec1bd95e12232139c26681c503720ebc894902b06e2294c1e585d920ed4cc601c83c90aea19d430486070baa4cc49d2c4e724764aba998c0390cea0f242ba95e3274a18240e291332662128495093e1296a27629f0c0b32a250f2670f80391fb64f8489080b31da25454ad791292aba0decafb91190ace0f22ad7ce1f27c244840598ed101c600e4a8a83872b7644642b995f2aabb19bc61c53e19c3e3f6c01c80b31da24e941bd81dd2be6)))) (q (q (ReplayFast.packedGroup 6 0x4b43868a788ca3385c6f98dcb2cce38222f4c5232b5d0e06059820b018a19c41c081d7012a158a2d7d0d917a243522b1c23902de04b4a7443818ce218fcb2c96192cba155402e94f706c757243748bb8818b03140e2962f28d658a20d6c7e106c503160e280c511ea06b476581c71c3235c46b98c8f070115763c88a008703071447a81972c7a03541c0820b01465a2448989fb2c2e59ec4fb879d0b6616fc4ff8cbf262d0e0610681c50cd21714afb955a85d3039c88e40c5838e06b470c81c51faa00c486d80c526d202cc02680490786444c7c08567049206743fd88010c46215c1a88381223a323cad690712c6644aa10ac523223903160d68f35038e386402d81c51faa00c486d80b31a420f0c2b1863f0bd241c42d781f3065608542c48523223a4b3cad88567018a1fa210ad07103e602447ea818d2ce244ac96794390ba256c4403880f068a159c17487cb0aba375c0c78215045a25b48d690b48bd3177c04b839d22564c2c02694391f02444c40382490ace539a2d7c5630b1b18fc1064563835a3cd40e38e190ac6082ca35907103e6384a2b1c1ad1e6a436c0e38e190ac619e433485ae8ad715ac76380d51e6115ae07180dd1c8d158e06d833714150f7e79881f320d906b60e283df11ea06b432189572c3906b60e288f527da255c0d645619f7a07ac75841ad838a071c746805b11ea58740d6963b0ac237ac29a853d280a25449d14561838a071cafb964b13f50f7e0e285610ca2190c1ef8c8f2ca256b483943df838a071c2b086431f7217a42f793ed19da065c2ef80972ce2484c7eb90dd259e0f7c01880b3261644541f78f83028a0924a76880110ae0d442b1837b226211942b584290b1a45dc93f9199125e1d5c5484ced838a071c2b086431f7217a42f7865127da59f4b2892cf2b6241cc2c4820d0656031479687e9ac9a1e84a0d40c58066348452a8ced2c36016c0a380db00e21f6c3ee87e910a20d441bd8465080e0314007801500923d244c094711f2626c2062c0b307de02b40458095018a32f4b16934c9f7359542ef8e1a8ac34fb452a8d210ac24da404980491f7156b620c869c9f7300544c093a28ac33ee496793ed038e07142b095ad0bbe586c06d89d8ab5b07140e38fb9259e1584a3593ed038a586c3388e1381b627ea2b0cddf1c1259547098dcb0ac2177c04b803f1c364c2c6eb82491ba93ee60e381c52b5a016cb2f9369009a0124647967d2ca256c47a483811f724294aee565f838a5a4c2ef965ead2707140e393ed2b5a51acb28961b0ce2571e06e89faab5b3854b2a85df1c36173c9d08c8f1b954fb60e2820b0cf219a42d785232b8d3a366ef8c1b83d636da2d7cfd90b8e17142d78a5501663a345ce805727da1ddc25886cb18361a74ad656678aaa599a0d6c5cf0ebe07fc0d654bf80b652fab25d64b1c8e036c6db4bb1976e2ec250ec17d143954064ab95f6a7631e749d8548d81ce36da9acc4cf09a622823adc4ef0eb54c76277931c85ff05bc17f4d918f4a5402628c4f126b1117e22f867c97772ecc3ce8791177525763c8895c96c72d8c6284c559b223152a0dc05b04fa06a4405882d055a0ac4116813f028a52347a4527d97d22b4a198c0b30786574c9b49655009a0cc2746d27d23d6146429b8e8d09fe506ab48c5232cf15a3e390871f04e15a264ab9688ad1b16545dacbb503a15a2e6f98e1903ca36dab44cc8f2bed5a06b408768ad0f3dbc527c9bd02fa293a5f4c7a10f3a2fa26c8c7a11b2159067ad9686a8f359046a84ceda8f233b2b43d1230c864492b42c6ad198219c44a993d4ad07330433889530e695a0679e864d20e207cc79a567f82fa2dd27adc6470c9a44aa7a4cf5b1e92077c7c0567da0ae436c0ef8fbcaa571e84a954bb78f421e745db567b8f4227f2b3cd02320da07d488f4e2594ea3892b3bd41d26320722b3acf21044959ceb39911d0c9a446ab39c6510ca6448ab38d671223e190c88e56718c961944895566f80ca2d12b36c3b72519597e2919650acaf315cad94c41acbe595a60dc853089e310460d456facb256c4b2d83852a7a215c44e85a30b4e15fc2b7560d9be6583470d42f183260bc2b2ed61b2cb258a4338805d2cb65972198d6592c5256c4b2d8581070a0cc2620c7a3188141ce7eb81df20e559ae88a902104023cbab34ce151b6e03646e556678dea3ceab32c06526b956c6ad89112acc7448c83781e51d915986b2f91112caf0e1c7094f2dacae3cb2b2fc37f0702385a857d0af203159765ce86e92b91596e2aa855b1fa95966b109122997b000465e81f31a0d595eb2b8f0f03e23c5ab2bc1fd03ee4002b2acddf1c32077c6f956539ec63ebc80fc2331e913d8e11882491ec53cb6796901f03e641a27c9cf9b1f2607cc7835651ab5e4472b27d12520de07ec799564da0d23f340ef9106ac97035c0708dcaabd357a473d5649aa5a27b2b23cecd1cf607d47485643a2263b140f2906a85e31b5c9a0870718ae1664178563fa24a0804799563d9e6a391c0f58f06ac773f3488381eb1d8557deaf495f703d644ac1008f34ac6b17843bb477b8bc21deab17d5f3204d58a6ac99026ac433f4c0ef906e969f28845a7561b9e6a586678381df1e2d1f9e6f98e1b03f6372a3cfc7e70f3e1e545dd560d83ea37a23b9c46d0ee55806b069601205207c4839560da0d2) (ReplayFast.packedGroup 6 0x6e42b781bf03a651acb0e8c4b0afe596cb2085610b9e1bd42d0889510fa323cb1e85e90eba21143bd831d0c3a101c22245e980ee07cc0df81d328d606f4b2593a30ca236822b7c077037e59040e985ae8ad715acb3441d383e6255c31f8077037a06fc0dc81d31faa448c86d8e19225600c4b2d857f0dea168444b87fd2ada08b44b68231049242d47158f8083a707cc647807703e6074caca81bf041606f40dc856f2c7a15847469461251603022b7d46b03e50856b46963483a707cc03b8bb500ee07cc29e81d283e707cc545807683e717a403b80b3078615bc0de8e19037e06e4b3e91230dea07cc79a957f26d259cc02683c9222507ce2f480770ade085410681bf224606e42b18593036e59f437a832b04ee06f470c80b30786348402c81f32bbe444ca9e838510aa216441687e3055a0ac4aee822d027e22f47a441f3a24659cc88e838701ba07cc9bd8a148adf02cc1e185e920e201dc89581bf037206f489196412cfa38642bf965b0dea15bc2d095df009a225488e936910fa4eac79a421580ee06e42f4866900ee085431f80b3078619f4aef81bd0ade38622f4c077037201dc30f81bd0c1e19a42f4820b01663ee4b1083c30c9a59f437a83c92b62577c02687e926d258623f4d6210c9a56bc06e838703e6595c50a461f80ee06e403b86690bd2082c30f81bd2ca9187e05983c32c8215bcaef804d26d2187a2f4c5e904191da602b95a7184117a63b4866d00ee06e42f447698cd21da4b2085ae8ed319a4b2080770cfa06e40de80b32bbe59541e1856e8d4b27ec50f861b144d19a60df80768c3f41ccb0c95af2a2e0374a334563801a1a9203bc077007107ce66a94331b41040604b81d6818b1ddc986924080ef031408090270ed2409403b820b03e639ecaf981c31bd2406437a80e1203237a4511870717da3d540a289bd06cb45ac25a941c83e701dc10580c5020240943b4902703e602ccac983c30386012c0eb8de920324da401180950dea0d94add95df20420f261c295bf2a790d9678790251a1227ec5118fe30ce240849ac83f5277901de0809027018a40942aa87690ac657cc73d81c303ca37a480c90010dea051c03b8f0f284a40a41e485a1112e226c428882d2a7e4084957822d232501de016808d01aa3f8c81080530af6513403b87dd06f61f941b283c30155158ea3580c50202409cac981c30096075c6f49369012a158a19bd06d1d523b1a080c0c502020cdc4ab9640866f040464783370202187c79a89f7157d187e06283370202187c0f9832b0fd2070c33489570aaa16044a8805b157e4e2caf486f50b42225444b889b0c46214441692cb2a7e09dc13d966b1e464abc196822d04be1d4c38382b3233a05147c24669957e255cb1f41f3812e0e740eb80410391040619b80c5020207cc33496732c82494c20c84650c72318c106956b063a2edca2c8bcb0c9a07c48384669820223d40e18337018a598c3348ecb1c32436c37a93a301c21fea334d6630cd24e8c99b941d166907ce08088f503860314b3181f32d0219347658f351c3203544e341f3820223d40e1833713fe41c47658f351c3203540f989fa93ff0404062966311ea070c19b86692c964e8c3fdca230ca34cdca0e433183e63a42080c0c50202024c0eb869d066259cc20c96408b5f27640c6c187160d040619b80c50b5e448c8388f350b0207cc069880710a202cc1e1810103863864a9e91132bbe59ccae3911c820302cc1e18d2120e2448c2c08f3501a6201c42887fd03e60174048818d1faa1944b3995df22260d14002803f2a3e3864ab687cb08ea0104116810102463d22328d0711e6a07cc55f45af866e031430f832b016634841e187fb0386194402d89ff0c9a16042aa85af0dea57242d0889711362144416953d0a464e8c0a383df266e053415995df07de50745f6822d0f9a4efc5f291168b5f155479390af20ae16bca1095df070e435a4ffc0c5066e187c69087fb038619440598f331e7a2afcb3985ed07de036c2ae949d13fd1feeb2c96190c9a1554b3e805d0b020cac37a95c90b423cec7c988951136188c41692cb274609dc13d813f20920acc116824b1ece41d2328ce170c9a194230fc33704190d8e1bd8466866f03141b183370ff6448c6478ecb1e6a187c0e18e1901aa271c4fbc20112ae44aa30fc63f0c3e436a3fdc337191e0cdc4ab80c506c60cdc3fd81c3041618fc4a889f72c7e16042aa938b0dea168444a8623287a09dc13d8f23065a1d4c9a58caa93ef592c4e349519c2e372c7048e1b0aaa017437a82012b911fee31f87e99896158430fd63d00ba596c37a95012b910cde1b1820b0c7e031447a966303860cdc8388e191d96436c02d86f50c3e44ac336911d070e579cb11461f83ea55bca27433786c60314b3188f5038619a43f4861f066e19b4291906d03ca3b1a19bc63f0b0215542d0889b105a225c42888f5066e051c159822d255e590ca9f83851d9a576c748461f8c3e3ac23f4cdb703ca37ca334c6f5177a187e0f2905686c751ac31f80c506c60cc41c0c04b26d10d8e10580c50702448c8388f350b0201740f980d3101e21041b182158cda08521b1d1230b0218fc33e912b2bbe174430f91130eba15641b14381841618fc06283810cda17a40e181d7012a19442b1c56304723cf4857816f0dea0cdc0a384a3096a)) (q (ReplayFast.packedGroup 6 0x150431c841d2b4a1f1c922866105e22d545c7860514b61d2435786b112aa25841c09349008e07224aac67f03920104b3b4651abd6060c51c455d85e21fa403b80910ba6198431c8635248a1f1c66085430b22163c5aa8b8f283a181452d86af0d620edc962842307e215740e1964b05e21fa403b8091248a174c30286350a8633043e38b550d5e163c5c78661283a1ac4962855d17da070c9d18f6f0f22270a2aec5d30c6a296c31c8591076e108c1f88661039252bc53e855d0ca20cc64aa83308abb4e8c9c7855d06623e4c0ee963087034abc4b0932e85e31fa403b80910ba618e431a89590ade164452d82f12b4a25ac0e183810a46262676380e11c2925ae04887e900ee18e44ac856f0ba618d42c88a5b05e25694713896b2ba6074a4b5c09100ee19840e442f1876e108c1f882f112bb0cc442689559f26077406b8f16866339ec723884d0661253e88d8e15070a443a47dcdf303ba377a44dce7b1d9236dc0028ec490930f0c1fb83f1221e385450f95ba8fd301dc33380908ce326443c3898c8c7b0d241a5935e868b1fec30242f18386592a048c077109a0242044d41d171e0222048c09103860d1403b809105e2024442487e90c7a0d14338870717762fb4b0696471ede03840a689c08ce302440258bbb26d219c243dc791129d1fa631e834500ee02442ba8193109219fc944870718ae0694350800d001e005402987e9262617e42eb8467084210c4067911b223e15ac32386a490930714048463d841618f23e5c093262918f61a2809100ee0bc431e467fa5124fd2178c5750a3a4fdc9a1934109de140c99e866f0cea3f64178463d80ee18f459786752d221e7a31ec3450122071438380770aea064c3588b53002a4f542fa820c8b0709c464c8988882f54ac66a43458122160c3e581c5041a01dc0e188490cfe4fdc28e857503260d0c18e80d10c7a454ca24887b076e226c20b83ed068a4a94296489b884257141ba937e90f7070c2ba86090c0e1c6495085d7274a12c4ae283ad08cd19fe33f856f1d9a038470d48498122160c3e58077038615d40c992130ce210fc5d889590ad64a8405b85f924811f2e048804b26d201dc2c192130ce225644de8bb08b0701dc33a820b2d220a1a21fd67b13f50d169209216812301dc4248345012236643e5843f1762591ca1486470b0654aa3e5c87b01221f2c6cc834529fa212403b956b26864a848a993c10c7a12d436e86e1045645d4730889b11f6192c65984671856254e3d089ec91f72b940e98467185629b40e6900104f6415a44dc5231966119c6158a5f13d921ee048834527ee14744248077242619c443d8bb12682226c2778503244121ee909807726864a8436e86e10a4632cc05b917512aa1e844a947cb90920832048c345109201dc0489343087f4d043fd85d50c0902464248077041a0d14048809301660f941f8954f063a55acb008bb0812301dc21f83f107ee024221fc84900ee0d1430480b710aa02462918090868b212403b83451b3219fc3e5887b2c8e10fc3238617127a23ec2c1894f8f3a28b247dc7fb140217e43f4854104e110fe4249423068a01dc4248d99087e19fc3e5887b2c8e58043fd8a0b140217e428c81d307ba23ec070960d038e50dc383873b0a0a026c0b594a291f723f447d87e890f71fec4898bbb140217e43f4895d12a51fa65aa873527a91f2e42483451b3219fc3e581d308ce17245c7870722de4e8a3e5c6470c9632cc23385c90cf919fe4ac96472aba191c2b7858381c258340e3902503ea41ba21fcd9900ee19c44ac87fb087e2eec33889591b3201dc50085f90cfe1fa42c1467f8ce22564909968312ba1cd221fc9ff1966192c4b54345909201dc1a2843f0166253c1f88077041a10fc2d980b307f20f94049867f0ff618142ea85c9038e0d0c03190b722ae45fc068851f12924884b3c960d1aa2051c4dc467f9fb2187e5008950887f158430f4345909201dc33889590ff60d141f889fe868b2124338895900ee02cc1fb951701220d145d9855d144e10fc22885c917450d16338895900ee28042fc8345144e160eb428706868b19c44ac96830b9230ec2ae40919f1e408c7e8906d223e3cc488790d70b061744a1c805d01220d1401f8567100e375c43d87cb045a08c433f80eb112642ca513c6530c96449250fc0052235282e0008a61193502de97789ff09da13fc05b4a018d4220224ffc6070bae4bba4fbca0b0f46288a4ded2a10dba1b844a8ca5522ea02ca42ac32707ee01349ab80b0909301dc424867503a50a1e5dc8b9d050e4ada424c84910aa01dc33780b3129f072462b95072acd212642a80770cea082c42496791a4e214c07395d32c19215603b86751fb219bc10586711092215444dc6d703921fec38691b72891215633880771a4e1e7a424cbb9173a17fc5f392b6908b4ad495047fb8ae24b923f4c6470cfb3f4c76481dd20dd19a67e6906903ba3b0a328d611157d187eb4889588bd32a243d0878d151915be6d087910f4228aa2b0c3f101650a1e4a787a312a9074e2918cb280ef01dc0dc81d3109107ce61e8799187d06360c68a0a83a701dc0f981d3050e164c10d91ba888b2ef4764428780ee06fcb2081bd03e606e42b7946b2c3a312cb2d857f088a3f5486d8e1900621bd42d088970ffa55b411890b5050e0d0a222c07703e6) (q (ReplayFast.packedGroup 6 0x244077856f040a554c9e94205a95e19f46cc86f50c8e314c3af8669063259fa077d2590122389c0df937b0db61fec62b80ef08ce02cc3038cb30bae108421840f780c602dc03480771c4e06fc0329347036e165c2ca8a5b254203bc4ac856f01ee07dea83966481ef0f0c1d194af0cfa366437a864718a60f2430d8c470d960fa40708ec481df14640df80650e1a1c1c24d873b23364d4406786cb27c60d0a05bc1b900c5026eb30894e8123174c8d1406980c606f4034806300ee06fc04880ef013618fc33a820b050e214c2b5834511761f9c8bd86f50409026e077809100c606e40df806900ee2ec462a841716c653f430482150fce593c8bd809b0dea02da077c0912426018c0df819500ee1fec077820b01ee4d049a2850326720c8207bc0ef041601dc33a8063037e315c04880690f3e1da407b88bb27ba1f9cb2783850b1d03de077806900ee19d42b5916481df018c03b87fb0122484c034819501de30341cb40ef8dd2024403181b9037e01a403b8bbb0a86182412c87e72c9e026c05bc3f10bbe187a04dc3c30ad60fa405b409180c606fc03480770ba6164c33380f10c6a02445d8841716c61814304821b0ae60edc8c480f701de4a34a54831b068a026c8368f3103ee440a1a2cf331c2e037488d40f780ee01a43338855012301dc2e98667068a01a6034809100c6065403b92b704165182034c09100c6065403b8069037e083407b92130f4e0d8492c92a10b2a1b740db917506d10d8645d89590fce593c8bd86f50bbe081630f80b281ef08342e985930c6e18d492c8561016659b496b4069812203dc03181b9037e592c03440b7a2f61f9c6cc858f0dea191c1e4406980d20244031843f0ade55ac92c92a1042a45ecb27933728bd01a60488063034e01dc30785d30b26279431a956b24b2177438c8069258a4b5c1758775295e282c33e83a300d6592c37a84b7087e27b450284b909a246340a68521039a275c50b80ff040a0e1440d847c812301dc04885ff016601dc0318091041617140ca92710bea17fc33381b924ba19d495b9213109215ac9b6884d196659845034091841a02dc374806300ee1fec381870718ae1a8435783270122474431e83612686109c1c083c30cfe30ec329467fa21e385433f911a8ca7289cb308a14870310c470a8f312236447c2ef80db0d490d860ca85d30b2603c49bb8634816f018c03b81bf037202442b5965704b219f465983a30ca62f62048c09118c64c4c66083e906c202da048cc57032a119c23285f907ba10a42c98635012249b418d838090ab592c20b48498ff6486c8f847e990a62114a3047a787e202da381c1bf00c519fe2ef83c88c3f0f0c1fb83c90b1d177e5138647223d163e88a8f2f03f707ec83543df9e2e077478343a391f636da1cbc7fb125d0e0600e92d686c306542e98593248a1f1c2a84091a39e1c1a031c09100c6199c03b43319b22470a178c98901ca52320f9d3330471018e031820c81ef592c4fb87a11885026e3298c4103e5018e03180770136301c04885d30c0a14e4af2853b16aa15d4a8e85df05e207241a18bb10c0a15d4603831d06365294b3a8f211e7a42bc45286f517d22f8a04dc06300ee02442e986090c0a579460385330a7214ec2ba80f116aa0edc5d88417013603dc2118e2703a503de03180770122174c30282f10aea301c29c95e50a762d5425994152cea3c84452927c813710644ae406380ee0bc4426956b0e3214742f3858f013603dc03181c9294a02cc28c8331197a31ec8b4855c8663072421f81830cfe05f40438a4a80c703dc04d807705e2177404887752ad61c6428e85d3038e162490480f1296e14641f891890eaa0abc04993d327825304031807d10d22ffc4a9968681ef01dc178809b10aa163c2ee884d01221dd492c872306561d743748b8f14021fec9d9932f23fe0fc411280f7039233dc4aa8a7d1efe0cc48578f931e7a3d8cab687ff111e0f7c3d343318a463d3455740f785e255ac03b809b01221fec99783f1055e0e0204dc58f00ee0bc4426956b0122026c92981d2813701dc2c7884d03a60bc42ee858f00ee02444268a0b01360d840e494af0eea4964ab587190a3a187c28c83dd0a0a0cc41d1808700fe0e5c07b84b68663282c1b094af0bce19fc1988f3d0dea511c511467f887e05f42908b4d169648e45a3461f80ee578c2338571010e59221b0c589241203c4a5b83b708aa46241b7836112c1026e2c782f10bba01dc42694af01221dd492c956b0e322e3c50087fb265e14648ff8755044a1abc730809b038e33dc53e938f1ec6407a04dc519141652bc38c851d0392162438180f124be187c9f8959122a64f0404d8e248c3f162407882251cc2592c30f8f93046223cc9e88a028c3f244c47892fc8b1f01dc178884d2ad61c6404881930aea070c0e2932f0a321d545f6814d0b1e4fd41f8867f0d520abc9bb80d10c3e42bca2f8f3c8c3f10fc29188488b1f0bc438c809100ee15d499785190eaa070c0c9956b0ba61b342c7861f27e20344b0281a48c3f592caac458f812201dc2ba932f0a320bc42ee86cd03861c643aa8bed029a07140c9884d0eea55ac5c78a0125fa1194068856b2746271c79e83df8ca60f7c811455d9a42058207cc0f90445150e43d8a248703162430f951c85e302443f480770ba6157431a858f0a86) (ReplayFast.packedGroup 6 0x31541638b0d060a476446f88e523be22248cb82590a1a14941df84c518524e6453c4259834e31541638453183a283450491bf04b119660d38c5505ca196457288d1119a2bac33fd569156119660c189c713be276c18782a121d10e96440888323da477c8ec88d1167106c635a9386834f0e9499381b1074a0cac0d386590662196436b812d1c0a589426b818716f247f40aa811304d21c2c2cd88eb13b2275c3cb89c708f6275232cc6d70f5e475c134954c83630e940d885df830e276a1d2c1a70bbe0e9467b8ce304d2124a2efc659034e536c2ef46598472069c2ef9625025a1b5c7028b0509ae2de48fe8155022609a4aa6870b0f02166c55a8921160e1e5c23d8b028bbf06c458445bf8f3a0efc801872888f710ec30c95c28433216c2ef41a788f60b940d382190f620c6c37187070e1a0974a49421988f61b8c172831b034e1ec43bc87210e3e568c8e285b30b7e171439a82192d1e24ca10cc5bf024a4dec329868f043224ea329c1bf1a5d143e0ad850e8b4f1adc2678e3288f711ec172820b0b4d187e6528a2f030627122dcd2152d1e25fa2d3c5a70b72291c3ce8a4e8b7351043ce86fc8b4f069c36b87812bea069c18e86d70f024f5c390871f0b6616fc2d385b90f3a242413845b9920e24149c045a7a7624e8a23dc2c705ca069c2dc868f08f651543d891c7024a14242d38a4d041619622d3c5090976169c44191df27e6279a2d3c6d70f622e3c105866488f70b940d385b90d6a1a3c3d891c7024a1b5c5c793d7063a086457d8ae90bc2169a10cc4ff0e2213bc28484bb058e1cc446b888910e6149423d842b069a082c10c83fb187116e617281a70f62471c09285090dae2e3c94085b90e0e27e42cd85b30b7e187c3298a4d148e1966517815b148628d451883031075194ea2084bb0a12199444388af1106194c48f8aef15ee24bc22685ed0cb119960bd8525154e113454f4653a3be234437e461f8f624f622efc4cf244a30422dcc7af269506c60d886110dd206c41d28b0a83631ba41d282390b72061c4e685df0c3e272c47588ef0361187e09686d1053e1e6c92a89d68bbf57ac2dcc5b90dd20e9411c45b98dd20e9457685df0b7106c618f8af501fa06c497c45df8e2a1e6416389cf27322c1410a8d1511ae03fc444814d077e021c2278afe8b731ba41d2856f8ca2273a288c46b0a2221da265c50d11a210ec68f43d98d1e1a442b743a587b22cec1ec81a7074a277449c893b179a05f455543a587b2132c5748b370f422bec19d8341074a169e9e68ac28b2f10642dc43d9834e0f6449a893715f2163c59a8bcd0d05163e3ce88d111ae22244ed8453077e04940be9255025a2aa2270c79d0b250f66105858f15ee27342f684c50f32143416384530a4a220c42f91df0e661cbc270869107b204922cac0ff022e3454092458f8e2a069c163850d0f3213142c7817d0b2624c44998aa7063a331c096817524aa2f0c09284d529662c5446b844f2769164e2868c3111a1163e3cc850d0e2a27642f688d10b0a235c444922f26b627422c2c0ff022e33d4092456f98660492299c5ed2471132e0d383410b09069e3e88ca5034e29145178a370f32131420b8a430f660c7451b957b14620e949e68a34882f143446888d71112149422989ae834f23140d38ca50f321ecc0c189cd138a0c74abd8ea1138e4f344e541a7834e1df21ecc3d924722bc48df8aee834f23146528183034d0f261e48ab8840f105c55041a78f32143426582c713b2271446885db119a235c46989d3102e22244488525245e10ec4e889d5237e4624a7f8125138e02e4307916d039a081c4e581a715e9143e183957c89c714cc95e436d869e143c1b643a592ae1dea151c4e325e10a763838709074a4cda082c29d14660a5c51a402f805e041214ec29d05462b1a1e9c7130e2e2bea1b6c36d07a515ae16f8b3a88ff1e0c23f8b088a8717b42f88b6c8a431a2c44c44c995d6492c571447f961a1c4c5828215119a47b4a6792e2872f1b6c1cb444b810e28621cbd1d302620e5a0e9ca9705362a6207bc0f703a510fe8ed9530884f1324b03441da536439220bd1bf153d0f2655e91bf156d0e5e12d828e86d30da44e443818bca05ba1b4cda713ad0d8622585ef0dcd0d161ac923e851b1c4c367828d14fd0c865208971146d0a1e288847e84b3283c4eb871325c6476c10a421b9b6a428c6f842158a2252ca102c5110d2212fc46741f7897e301207bc0f703be077477d40ef81de39340718f3e83a7425c74e81eb1f4d03de7f981e51ce103be06e80d51de102de11682b280ef0f3c155403980c600e2034c5692bc61624a8280f080c7018c0de807701ee199c33a8fd903ee03bc034806300ca065405b80570fd20bc49e99407036e14cc2cb8204816f03dc03180770cea07dc05b80691c4e06fc3fd8c5703a6081633a86672cca541c980860a83ef03dc03b8675016e01a47138d2703a503de10680ef841603bc19580b700c601a4032807701ee3154ad081b729fa0c6c37185d30cca579431b841d0ef213bc2dc8093261609d409b40f7980e182471381bf00ca1ba438387fb18ae2174af2853d036e09dc36d870d099e1b2411681f707860e8c33e8d99295e191c2bf82ad079220c443f85a70b420e1c2ad8cb307d23f3a077c20b016e01a403b8e2700c606fc03280f724b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96e09482df1ad208320e0c12d23fa096c26b933302521ac436d81c0879357ac1e442ef8e2e0bbc30b90c911be238c923881912be08240ac936e879304a416f856e87670c8c0a7c12d029d0b9682c81471be904a609482e4874b2ab40be89de8253082c0944397952a05f44e3433d825a39bc985814c86430c2455840cf819a033c032816684d3323ca0c42159d3e07ac7d5420f8c36499c7d94207a3be09fa102c5ed0cad059ead18bc7052504a60b381290319069eb048b18831b184458541678252069c59f81a702ce31540c6812915f60b1c2b58aab0d9e056c10341678252069c59f8167041e04a459b8afb0f2208120c6c129034e2cfc0d3821518aa1ef40b38129166e2bec0968ac3039a0c240c68e670632421210ac129034e2bec1348215167d09a60948b36842b1e440b391d702262de4495820f025a04a40c68ba11292057c0ba805f127224ec014416782522cdc0949455034e059c62a8129167e2bec2b586cf040a0b1c8fb8159040f38bc56141678252515409481a715f62cfc3c88167040b2b0c0c6c2c72192185c0e6830911be238c8748ae9248e206437d41678db604e41034129842a08140c681670252083c59a8af706422c1a10ac205031a059c389878702520b1c94f820f024a09a457b8aa7166a161c10a426982621c4c07e83192382568c4998b350b2a2602102d3a3031b04a40c6820f02ae04a40c68205041f135c0d391f3072e09a4670833d0f810816094818d0db6059c3c381a7058e081419587c1030a083c8648a30841f1e1c28688df11ca477c44491c9245e1a3c8d38a3a840b059c102878711a223348f690c91af10816094818d0db604e4102820786325624149825d068256e2102c129031a1b6c0b387870a1a069c16387c1156a432446f88e523be22248e4922f0d1e469c57f418d82ce1e1c09482c7031a055c103929f15f2083c17e832f040a2af2103c12902ce06340ab81310e260b1c94f8aed024a2be42ca8691029a4acc61182eb284d06360b38129058e081c1798187031a4a7c4ed820f830e55020c6c2c70e260bcc0c2850d148a1b3c26290530bb60632103c1670e2604a428682c7040e083c94f8125074a163c2ca869123a6562c61184d506160c245a343a5a53e049425d81310e261e1c286831923ee47d40ba85010b1e165434894b3029a474c46b95d309aa222465d8c390a49083e10381670252069c94f8b092972533c611420782ce083c1038787148a131420b420782ce0b1c0c18207024a0b164ed87130f0e516c102420782ce0b1c26385db0f0e14340bd82c5040e535446842c588ea04a40b38183058e131c2ed87870a1a47dc0ac89db0d9e17b441a92390791083e51c81a702ce1c4c28682c7098e176c23f8b0916021b3c8df8aff299e414a0b3c1a71672069c0b381a715fa04a40d383a5041e0ecc8e688d1119a20cc556850f1589083e1d28129034e0ecc2db82c711a2233441986db0e2a04e418c828f041e47dc0ac82c5039a2b121d9c1a716190e9638a879d025214340d382c704b20b9459e859511a2235c444922f23a6135458d42599492060c4ef412982521a7c09482590673061c4ec432182fe2a9c17982c724964e6459642598252069c0b3832b0f82069c12c818713960b1c38a82f30a1a05fc36991e30642414c3479311153d0c86179850d030e1c540c286d320a626bc09683119856274212cc25905e614340bf8715058e2a6455486d3098a492c82985db040e4caa12cc2f3058e096457384c9030a4e6451a425985e6061c36989db053e0ce20c6c32b058e291451d8a63237e0c820b3c18713bd04a60d3812902ce1e743c38c1482cf2bf457b850d058e2b6c2f69531119a47b496c8ab282af1df451b412984b21c540c683d90f0e0e942658ae506221b4c8ec88df11ca22243fb8543205a049423584bb077e10ac553815b0252059c8f3851108160dac1d98157164d150ea2e8aa689971e1c26588d10cfe23321d2c7870a1a0b1c1d28ae523b2237c47285a923be2224a9885e7274604b449591d7205a03fc09284bb077e11f4215834d078e2c7c73783fe874b1e1c2a1902d024a12ec26583a48a871e1c2658a35098e0e92265c7871d590f660d383d908971e74a1143d9834e2ce40d3844b205a049425d83d88897069c52484c707b3164c4ef418d834e2cbc0c682c7161a1c54286921915ba4b8436988df11ca414c8ef888915fe465c58091bf160a0efc22989ce84b3096452e8259034e315428682c70cb2112c35284cb15ca476446f86fd23be293c8e4953107b2208450e85428997131438a850d058e176c75684cb11a2233446b91ed11124b4c7ba922f16b22d6c30794ff16ad1a9657391d911be477c4688b3488972cf459c87150d4a17b45248585098a1434468859311ae2224917844b02991a9609f85b68cb309641278a9c84b3069c62a82590cb22bdc28682c70d4a2bf43898af90d9e13142f69531119a235c8f688890ec214943248c05024a4e6430b8a588d4b2bf457c8adb0e26131c28682c70da617b4a9888cd11ae234c8f6888911221d84a3485248cb32bb412cc1a718aa09645728ae7098a0e962c989ca84b319640d38c5504b21c5428682c7074a2ce48ec88df23be2cd4a5993a3273204921d2cead167a131428683a50b2648bc4e192ad143109665838659034e) (ReplayFast.packedGroup 6 0x6ea102c5ed00d6133c36d850d0e16166c10282db0982360c6fc8b1a89831434a9888cd23da3e441cb420595b22abc7c8861711c622bc102437980d6133c28684c10d1e0de45538a97155a28bc54a94c9098e185c46b88d5111222bc5118665040a1be421d859b06ae284c55143798a8617b45ed82db06f23daa260c06b099e1b6c286870b0b3613045538a97155a2a542f682db0c2e54c4a6382048983150c03585ed17b60b6c2db83798a1a54c446691ed1f22233a10ec2532992233445283a502fa36144ea41bb95a62b642f692ec80d7133c36d846d0d6e169c13784c10a3e0c6409c96132b120a4c25b821d00d606ec1bc8275023222a2260d04d2b6a14342a184c10b6e05ec53683131462056c41d44c18a8628bc54d84c709c227120e9c4c103a6208c34141d389821ecc39186c5024a1a4441190ff04a61a640e944c1824a12ec391850d104a130418e812d12b605d447d80670a4a23cc44288911106477ca6f953715c9130639186c5104a0c74663812d27d20b9c278815f02ea088c19e8067047613040c981c503864abc65a8981293e5492412c72310491a6614d869894830e5c18686988627345c1898a9a92bf257c57c4a2d869e3dca4a2c1311e960a2a482c945120a2b6a515c617089a4f12513ca51143a413a4a7c94f15d60c0c5564a258a2a5762511c4c722e5287e56390f515a52876572844d15bd0b4657e8a4905a22b6250cc2a115d51aae38f86aa942f2b6c65b8aee942b1a1c9158224941f3d843518245045e3d124a1c5390a82153c2a3894294133db456c4959955a1e4455340bbaa2602ec05f8aa290a73ca4792827b1e210c1e4ac8853060e0bba503c7a1154d28163db86530e0d280e59a90c915f127fe55790c9159127e691586a493ef1b4c40b476982720c648e0817527d247dc06787690bc924b69e091531259279e8ed8f9093cb185c107481788a6205a1e3c3c71a2520e62f58839281d270e11d9207113d27062d99538937b2b4438649b99b52362423c8cde932301fca40412f80f604ba41bcad313922b6456a8aaf106e2b324b5c17d12d5256e4e589cd12b62722412c82502fa094c54d8aa9279e2a62412c8251395263e91789d086d30da44d7498d889e47ea4c4cafb0f3a2bda189c30b0625112ea11844b0f222cfa14ec4d7053925fe0a884d513a125c624f94ca92d7113c54f42d18e2a0b424afcae7148a049c59e44c1926e247c48d93cf12750b4616884c092bb018c894495ba79e276a4aad56b0c3d254e03190ba929f0c2c1828a98864324141904945920a2ac41848aea925f060c522490995f21e6457d482593ba27144ed89cd104a2722482c90506020c3c57e490595660c1456248fb8892114c58f48f3967622e457c46fd94861e4452446f98dfa05ec2238aa0897f12fc37c48f19c7a38a423c8dda919f05ec51848c5954e230e0be89d8914b10ec22989d48e5b144c396488f911e2cf43c88b34911f1e84996487b97aa2cec3ce8b3490ef454c660486986361cc242ac7b31ef104d6267813490a7214c9d78b7a90a71e343c88b74908b044c0a68835808a010c13a483192a6150a40dc82d055520662a085470c6a3f6240bc61727891fdeac792df26951fa68ef8ba48fcf03345d393e324251e9e17187c500711e7e66289128b7b04b44ad84d7063e16f40a7439388da1abc9d983930e1509be0cc819304dd1e0e01383472766048a3bec8cb0d3d1dee08a81248ef3066429d81930a9a1b0413746d59f821ac436a81c30d491dd6096831927d2520c6c64769825a0c6408992b3284e05323b0c3190f7a0b9c1a142ef85de1e443d08c188ebf2f746d24733899e4c0a398c7b1183d1cbe226859d170d1ca62f0895726351c0e278921e887f10fc96c421f843e4bfa37dcec10de23c0a373d52d21c11b7632493e08abb02542ae46cb8f56211235dc0d51b2d1ad63d0929c899313248f5447f894e11fa352c1291e4110b6094894486db10b41b646a384863d8a34fc129291119fe2aa943a8cb348dc7a946578daa1a8a313c12924c117ee09492328b2b04a44494593825217ea2c7c129247509d6094827484df04a4137426d825209b2173c12905cd0b8609482e085c704a4171458787ee4ca2085c129021515ae094943482f304a40bc452ba7d24be2288c01f18f904ae8e9812a884b455c212450f82522f22265c1292611132664388c28293010c0a4414b8f6a052a12ec25d19a111fe24d870c88d712b45ae4417825214aa205c6d925090f66094898e8443152c11043c994ee139a1d9c79d17a50bbe60a878d18250b7e0949552841f1e7431340638f02018a104c5190146213496281d128d602842018535001e1a341b341c1896a567c3bc412984124c9c1048187139a0f24104818707b204a40968e6703822d9cab187ab138e276c4e581cd0f460a7c83341c1825a04a416f82c729f2271c47588ef13be07343ca87170382276c3678e2f02b24b1c0b783230172533407e820f0bca27520e0c12905be135c0e083b284b70734177420982520b7c11c812905be0f2491b812d1cce096c55a8aed039a0f6410487ab1242273c58486bb01662c0405484491d3e3a5c33c960e87b304a416f820c84132c3455a8aed2a1e2c14a6789cf1612142497a8cc511c6037c21e8449089e20641048b0316022bfc30783b72bdd)) (q (ReplayFast.packedGroup 6 0x14e415793e704ae0c74b1542af819a1b5c162851b08de009c01185b92ad61c6492c8161055e582c5f095f88b731ec436b82c50b724f5c30f45b98f62008c0e88015015a151c29c860505ce19940e186d7038a00e45c78347263a16e4ab28c3928ad16e62a3854b0a9e150429c82710b720b4c4d246978cf22e9a207c907030623f2162c4e9058a23dc26b80cd0a362eb400a933323ae1b543c142c59276327426b85470a720b14207860505ce199447b81c32665103e47780cd09ae0d1c92d8927089e13a43dd851b175a103c0948038881f033400a854b004e14e41138917034a1a5c49f840f23f62e343f488828d2f04dc8184693aa660ff422b86048ccb151c01181d511e9198e8698fbf03b6416219ac33500c5160e2a3854b0a9e150429c858281870594061465f898a332231dc6cf249d16de25d850910710a4e0988c93214e0a4a128cfbf04a2439a2d3c7b50bfe34ea2cbc68f0e56197a25bc50d28a50e7ea8c87be872b0e541cf84b68b0b55cc2c28ff703c63eaa2c2c1db03d2426a2a1c18711d5121e372853f026248dc0d982911132495a1bec2b918150da616782d515d909663578ce0819f033c035925904b2082c3b3888e8637078c7824313862638fc0f68f08862707a40f38e4a86131a0c3c683a484b301ac92c80cf0c3e480412c878d125e276a0fbcaf7059e2b4a0f7c1bd1289033e0f7806b24b20e940f78a5d019e07bc1cb40cf83de033c30f81ef00d61d9c34140cf86121c5c0f7806b25ea237c92380cf024a07dc9c8923704a6507c26f815b198a25ac4e241f783de187a067c1ef0c3e0c2497a88e511120efc28486cf0e2e07bc035939112d623ac4e289d102b6414c71788c3058e1ee4067415d8632568c09c851f0f6e4b4469995891402125c4498a05003e009c0ae8d21239e074447a87490a5907be0fb8319041604e40ba80b903de4e8cb0a8157040f185c0e690c90612499a0f7c06b240207dc10581ef272204942848207166a2bdc4ec8b15089e331455f4207a722081c22982d1889a2742103c06b03ee07bc092920104160efc44091ed040e280c560420783ee07bc0928509040e1e7c48f420783de04941df888123da07dc18c93e902724704ad189810ed203fc82789fe83ef01ac18c820b2b4604e492c893f167207dc96391cd03de22ac92184f102be05740ba8b3d024a2c6c2508981067a14242ce8d8306fa48f402885e70bde549459141f780d6496412c41ef827249543ba40cf92d62744983844113aa13244e9406b819e01ac3e840cf80d6033c3a24135987232ca035c06b0f0e07bc09a81290626018a09ac06b0e4604d20f7c06b0f021c8c18d8f792b4604a403182d31312242448f91e4826b0b9c09a806283633abc6ec81e31edd01ae10581f7040e1c8c0678139063201ac09284bb0362055c9d191f502e20b4c2f684e111a214042ed89c713b6235c46a89d3039a1a4440a8cbb014e07ba0d8c72305ce0c6409c86e329ca21a43d8848f03624de401c82c585a6247a103c72303ee033c09c831900d6081c17382d102ae09648e082df05a607443dd82c503065444518830920d10b1609282c5135d0c4e1698afc85a31c8c173820703ee033c09c831900d604941688135062609fc46b938f02ae21cc8fa8171293222e41b488b70a0210ac224844f087a0d3451e8a3b147e0fecaf7866300710c4e24387bb0071081e39181f7019e04e418c806b024a12ec286815704b24e8c0b884e102b2271c184883a819f04e418c91cd258e47d48e0817505ce140419e8343191e082c3de86e315ea56dc1be81b9019e45e42cb88f483ef187c0fb806b024a12ec2868131040e32241058683062627644e685ed24721c542c2897e862705f455384e11535081e03581250a860e9493986830d220c4c52e92e305a6081c46f454383ee04a403581250e460e9446285430f7a1a0c1a1869105d6308a2a1c06b074a04c409284bb0db6135c8fe92c301fe0de434781c70e150de638982870f120b4c2f68af683ef187c1bc885500d6049425d850d04a60e949c8869705b60a1c13f80ff11ae47cc44488730d060efc45b81f706fe2a7c0be89d086f3187c035812506f20c6c39881371ef2324caa28487037a06e41a0814d01fe29ac98591e90c7623d48ee82530bce234ca3d44878d221a5c56a437980d6049425d872304a60e9434b82db050e03fc8f9814d0d8a1ef40e1825480d7082c03542218e26121a09ac2db05a62b22035c379044204a409c87230a865054394806b0c1202cc545406b84420de42a1931f253e01ac2869509026a4e8c0ab85ed09c2276c91c89d08a870de4035854284430de409c831900d61c8c17385430dc604dca0a931f06fa1ca409c831903724fa48fa91c1112646b4603822111ea0124a5545438e461d82260c51529c10de630f939109a204c41bc897519250de694f806b0a1a1a0c12983a5098a0b6c34987130d9e230413f94e311ae05f4444821d931e2762102c6f1164106ee7fd916303d63c0a035c73300d504d626384c3147501ae0dd8319027256240359465063247348fa8134837701ac434806b0a1a06ec5538a97155a2a542f682db0c2e54c446a88af0cb6114c4e241bb918a0de4098806b099e1b6c236850d0bda081434781bb05b6532426088d7111248bc58d92b1043906ee56c8aaf13ce) (q (ReplayFast.packedGroup 6 0x454092831d02ea0044009800f0dd201ac0678067144e03fc4c0406b90f655ac4474027819e009c03593db15d62bf459c8b1b15b20a6c1678211246a1cbc56288bf09be13740e688e880d71ba4096956b063a331c17391c102ea4fa4278806700d613443e68015029e52c44e1406b802a048c36282371301009e00a86e9025a033c0949399024a009cab5831d198e1de48e091951d424fa4278850126d21794232806b13024d2407f86090e4a2f2c57487d315f5009e00a9399024a1424094812d019e4f6c59c893d163616744638ac50d1e1a4423d8b3f24722cac01385e7021a4a5c1c04027825a55ac06791fd029a0544447806f010239bc25c84d1024a142401383bf1102220c44291ed0b52224442d807b00f2007459c8b1b0b3a110c91c838f1646179c1a68bf080f72b9c57c91d9167901e606793db00f22bac9b38ad880f3142405891d926ce2b22013c42b187201ac28c9638803b00540968c2b019e1b3c3c6875d098a48dc092820b016201e40a6856b00f614ac4828949004e008c347801c8163033c3ae8adb15ca2b7c38b832120a501e6105812d1856033c367878d0eba1314482807915de2acc5158af680f303fc1059237024a04b4615878d098a476432f88df0b5211f41a6842b187214640359371076e4c2c1fe406b914a30ec4ec4027829a070c13a4023939a205c57b401d8a121e3436884c523b2197c46f88e10b52224445b86f706fe274440b820b16290056066851b00f202c400a851709d21b340678ca1121e23bc0c1890309a22e6200ac8ef030e248c49d806b0822131400a80b1068e151c1a485391236327400e860b1252008c4998447281e220c442889129be245c0948665004e240c6c5859b2026070ca9d402788220054245886311dd008e2868411098a0054162842b0a4a23bc441818310c6122c481401d816203341a3834b0a8e14e428a8692802b01e449b8015016201e42a3854b0a9e150429c8271003a160c4d2878d0a2e1b344d3401d8162152c237854f0a72007428b820b03021c649f38aa50fce095a00ec93b002b1e6403c85470a96153c2a08539002a09c44d140158e4601e406680150a8e009c1a480230a7200743c389ab271223fc753899b0c1602a42f8947713063a6c0e68912816302c44918913055e12fc07b81d5030e23e20eac457082203341a581d52bde0bf4348962685fb01e415780b11316103c2628fd90856149444191df298625dc436897a83ab115c066862d01620abc03c839f0c1e1044207898b0a9614e4360834703aa24fc8a791ef05fa0f1a22bc411098a03dc03c82af0162262c22b860f0a6624a4499820fabfa083a299c4570c1e104426280f700f20abc058898b134a2674a078447110e22bc32e86b50b36265c665890a88af0abc22b84bf830e240222bc079055e02c44c5840f08221f1429c80f70a8e180c2a586c12c4e13147ec842b0a4a220c8ef86912406458c4bc85eb030e23f207bc411019a03dc22b8fd90c1e244c1a49389081e02c41578015004e008c00e892303aa24ec93b893f0d9e0bf454284be81ef02c429c82af01ee179c03c87c5081e262c2a586c103aa24cc20880cd11de114c91c915b08aa249a208c079126d103e15785090a1a268207bc0f703ab0abc03c8015004e008c00e893b126e1a4493b40f780f202c415787c50a9614e4360898b22c601e415780b11316152c29c86c10a8e008c171913503c6075484f40b18a8e14e4157820b0c0a104407b8079002a008c20787bd0a6602c44cc85b88a67151c29c82af0c0a00540118532881f151c29c82af0416181420880150046103c299c0ad0a1a01e4066834707fe115449b89330a66249a207c5470a720abc1058605082203dc1a380150a96009c01180b1133216e4207863d1fb224b4a128771068219945e581b90386071457a83ab045630e4861908b171240e2207c20b08ce10ac07b85470a720abc3028023002a02c420889990b72143403c83410cca071466589110a4a103c44191df11a2247a2dcc54b00f214e415786c10a8e008c77f916312d204a489781e103aa426a208c2af12750b161a38fd90cd63eda07bc54b00f214e415786c1019a0d1c00a834b0a8e153c011854104e20b144d489a5134221ac3c680f7111602c44ce8901132e02a41a7869717dd0b161578079019a0d1c00a834b0a8e0d2401185390f321e1c4cf89a31356222c9c488ff132a02c44cd860b01523442157c2c5055e13a4092893f002a008c05680cf123623bc2088347069610ac2248961125110461df888123da476448f42c59a6213a2157cba9055e0b1403c89370f46248a162d56b04ad0abe03c893f0f1a24da0c0c07913250576261940c81ef03341a3834911b64e244d64079858a240c47780790302248a03cc2c5068e151c01185410a720abc105891303aa18d440c807908224ecc30184670b9255940e180f680f301e42a3802303aa00540e182c5004e0474489891f039a3abc4814079855e082c2a385410c6a008c0ea8913058a14e403c860501ef03dc49f4079858a0054013811d055e082c43b85470a8218d401181d51226152c3db893f01ee01e401c815d085a08ac507891680f311bc1a5893f019a146c00a854b004e008c00e82c7045248040ac8079123e250c94940f7802a008c05680f70c2e4e8a157c54b0a9e) (ReplayFast.packedGroup 6 0x3f9c32181a683ef33a46738233199907560ac82e70682075428b85e10ea10756209812914d607420dacd1d0825056600a86091bee1d2c1a0812900360b1c06781b5024a07542ba8963255e4eec303800f002201142eb898103ee147cab5822521de26e44788229028e056451a8a37250e2922112cb4100d507de00a81290036260430f41d5836a04a41ed80cf044a18246fb874b0e9e0d045c681d5003a104c53595ff17ae223c3fd954d0c0e129c256852c83ab37dc0948c26836b18243a7874b0e7e0d0411d9375090a176424480ff046e058c0ea846d02520f6c0678225036a37dc12b8af715ca0844181833b20963ec40ee81f684af0d046fb8b8d019e111c3c883411bee2e34aff8afd1bee0d0419d95ff15d6253c4478211053a42f211dc23702c618243a7874b03aa04a41ed80cf044a37dc1a08b8d29ea20c211bc6090e9e1d2c0ea812907b6033c1128df7068208dc553801d171a53d403542378c121d3c3a581d502520f6c0678225036a37dc39f8341088e08ec2b986070bae2e343d08257003a08da12bc959267e2aa211dc6090e9e1d2c0ea812907b6033c11281b50a1637dc1a095d925464ecc266823b00d62e3211dca99145e2aa4a7182990da2281c5c342378252147c035868d099e4e0a0fbcea51a822da47b241d592c653ca0dac60907b604a458f8af1019e08946fb80cf15c208441a0833b2bfe2c8c3c883052181069eac189d8832b069c0ca843d22aa069e21d844708a6286a0cad1550892311200dc01b0a8624820c0c50d098a0a3207bc2f301ed05ee371819503320c7c09c829482a319d447a40f78f1e0b2442140b1941e594a00dc0b1068202c407b8df7032e064c0cc80cf00362e343a5833b119605447dd905503be43320a8c1970326065446c8b7d12dd006e0678919016203dcaff801b130a082c3c8897c803737dc19d95ff032e009400980210332006c10893c902a20c1495441518676065c0c981991f62412c29181df03ba42f4af685611d4903de17380b1922a05440cb81990302069c2a481930a76018c0bd80b101ee1a6c7d781df076241420bdc015033215342a48193004a004c01081950a7605ec61781b512de09e4141418182a2245419f8181034f0b6c49c4151922a054448e82cf067e06060c9819900c63f6c85d823128dd05460a8891c82f7065c0cc81952162412480a81f11299054648a81970326066416780b101ee3ebc0ef905100c61a6c3a0823a81ef02c448a82cf03260aec61740b1922a0b3c0cb8193033241247cd823120ad01ee00a8197273d01e6031910c80cf079c7d140278252033c35887b72b0e28040e286a48047009c553817b0046290a013c01d2745008e462801d8046009c00e8af8804f01e4011812d019e02c4033802715b230ac03d4027819e008c03c80b100ce01ac09680cd004e2cf2033c12d2ad60c74173817527d2019c1118c8f059e08449e490a105362b02058c023019e2b9c00ed2ad003901e6011812d00f202c40138af8816304b46159399024a12ec1168023003a01ec4ed8b3d09c255ac59d4079804604b459a802798560072011c015019e135c8eb892b179e03fc013902d0daa049422584bb0a1202c40a88bc51aea0bac01180f71672580c03c402395fa1b4c0114151927a09bc49c868f06f103de00a8bcf178a35d417580f7167e27dc4ee40f789c20b4c2f6843f13bd02c60678adb15ca2ba427089ca804f033c0139603016103368ec88df248e0c141678211019a0af40ac81cd1741009e00a91d7240e2f3c0968aeb15fa24f456c8211178a35d473380268163475c067920700f201ec3c880b119fe03dc56d8adf143a2ba426185ed0b6103de3c886d301ee249448e89390986113418284b681ef005417383d30f2204b46ba8ffd1cce237c8ef8bc12aaa2bea058c0150f22475c4958043025a033c09281230b5612ec28480f327d235d40b782eb0c2e02e41038aef15b611349e3407b802a01e400e80cf00f624645738ac7143a35d426b892b205a185c36a81250b7e2ba203dc01500f21e4400e86d300f62be45648aef123a40b42618bc51aea04941758509004501ee03c8791003a476446f88e523be2224468807b162e2b542269399077e049203dc0150d3e01e43c880cf125602c403d891515ae142c28487b7159e162c09240b189ae033c81686d5034e049203cc75d003a033c57b8ae5162a2cd418286d30986135c495807915a61b5459b844b13b2113c25b4079802a04b44988bc51cce2bdc6ba91d715ca08b41089207004f0cecaab401d819e1ba40358027003a04949cc807915ee2b9456981f7060a47641088151157d01e601386cf0dd201ac067807901ee2b6c05882cf09be38bc55840f78d9e1314067829b01ee1cbc577830523b20b3c1088ab702a3237c0e68b8081ef0a6c3ae84df09ba033457789052c0d0336167928680f300740929399004e1d7437480cf158e2b241828836803b009c36786e900d6033c28480b1019a01e403d80f7142e1a4400e8afa81ef1b3c38b830520a6197c22989d0819b009c367850901621ba40358af7162a0c1432f844f13b101ee5638ac9159a1c5c1828a1e80f3131428486952b16285c56f829b2751009e374806b025a033c013807927b62bac59c8b1b299a2b6414d872f0a0e14243bd4079a99a00540968cc709e2)))) (q (q (ReplayFast.packedGroup 6 0xcec1a0802301f2431c0ba83fd0446128c25a804b0c261c3403540f9a8d60b841a0833b016617ec173851f0bd2179c9b4869d009a012c1db83fb083203e40b885030ea2097411286130c9a190c7f640f98bd204a4254813901f205a411281f684af180c0e28d2105ce071c0a695eb0ade082c1a0833b037e04a42f485e72bfe3eb46c68223044a184c03594f5024a1bf408182571e8d180e0e385408bfb1ed48fc43958aee2a4caa383948bd304a434f89c90252061c56541538aaa054a2f2c5750c0904160828a3915960a6456e44db8aea204a206c65b0bca22cc44488ad10ca0efc5998b251626185491784db08191796226843b162116fe29e83b9081d16ee26e87728b7319bc33987068b6b16d457682d3161516d616c82cb15f516c60318d7a8b5f15641bf857f2a0516b62ac83852159102e0ee8e008047008c2d7426588da1abc26786b304ca49d432b840b091116ae985810b14d614548b4458b80c643822c1c4fd09ee140c04a91b524f6053219cc339160e00745534551a92a00a22a7c4dd0e15153670f8e0103c2371a2a5cdc71dd63a2c0028ef88a93436c378912285170a2c202825f23a5151e8a0907d03c64412184c3411bee0c245c64543809201042a0c14d0c3d07de20981f70e7a141229dd36907f914e6031912e802b0054a054167802a059a0a7c015029d0d1600a83448a6700544a8452b802a2122292c0150d95031600a80c48277005409d4523802a29d2279c0150b7513a600a879689c3005485c44df802a17f20a5c0150295137600a921a899700545aa44bf802a260225cc015178911ae00a846a896f0054361449d802a4bf2245c0152529122600a8b94890b0054913447d802a49e223dc015298111be00a917088af0054abc4443802a48b221fc0150b59107600a84ca8823005439a440f802a4c5a1fec01523290f6600a85b487a7005495f43c7802a4dda1d8c01511910e7e00a9298871f00549024381802a22c21bcc015239d044600a811086c30054920434b802a48521a4c01522e90d1e00a855080530054014421594ae548c0ef82148423084483b8e9f03ce3eaa190d6611c290c2e41a81c317160f62183ce190607051c86d42fd8a76536216dc2db1fd6076c84842db83d2078c7d14045808a5782162d11b03da3bb2022c04503d207b473542bd85b60b5458542af83d207b47314251845a270a121cc2f04a2091c1218fe0853b57ac2b74295852a359a14dcd6719fa08c46a7429599fa092c6d5428f89ae1c2a146c4a7095a31ea141cffb03ba3c0a138cef91fe2077484a4265893a12b43844263870e15548564257828e3742120ca6d059e30da11dc2d30fa106ee19f833b0375086e7d381e71d3906ee0dd82118422076ca6842119fb6078473a415982b23f6c73a81ed1fed056650881e902b106ee19f833b1d3e3eac0f395a882b3079c77f40459fca079c7774019808a0d0409481bb038a1c1c19d869f255e006409f82e72bfe0564108826527d2187a108cd390ff204920acc69f027e033c447895e803300540228341025206ec0e2870703860cec34f92af00360b9c0ac8659029a32d45358019024a013c233802918724fa4341869521e505660ac8210808b005410881bb0252006c5f68267001e00444c0804502b328f42f78a42808b06ec133804517da04a468c821102b204a44138eaf03ca08dc10d81411ca508de0a181471b5d084600a81bb046e2fb4133800f0252006c0088981008a346434f92af02b21a046ec833b038a06e414588270476084470380e11d550846145821114e229945398361261e55944b942118422107453482330152396211dc9b113664f2c4da423784ae1a7c0dd8159046e1e04094823b03860714306814d1bb21c1c7bc85e8846f00540dd825705ce1f5c29b87810252006c8b38b55046d08ee11d82632152090487d42638476093411990ca84af1a7c0dd8159068243f412b916317da1a047c582332199095e12682351f1634dc866423b9f123da411a8f768187160406141d58252307a0ddc69f0166075409492c903aa056411d81bb02b20d04a91833b16ee04a4067822328024fa418341bb96e20cec5bb83410252092c1248271002a006c1319207113206ec29b853f0d164de462a830723ea1d4211dc15916e20cec1a081d5025208ec12582490506098c12b4283825209c613880cf0d0d09c67af81dd1cb508ee5b88341067604a4a91827104760b9c07f81430bba1bf48f9868884e32dc4347824d04ae08f611e8f4284af1c1c3299206847708ec11e826304e108f67a781e51ca108ee7a182631f5107560ac81d50166252c5b88231046608d411d82e702b22dc419d8b7704f204a411e82bb04ae1abc138cff503ca39ca12bc33b0bba056409482571e9e047c3b3890484af0794728811f0ece2b942f78bea847b00542ee8b7700363e9472f8f431f521c3c3578f9f023e0f443b38bc517d62d641858bf8847705640ea80b312962dc411882e702b20d04a918237867617744474225844a08f41248fb503be411a112cd2503be3d641188f5683ab0754112873d05cd0896051833b044a51ac11b81d50252074475080a105ce1d34346850514d64c8430f4237895e12b4147815909e6327a112c0a302b20d04647895728d60892114ccef19e21412112d44b25de06547f48e6b1fca) (ReplayFast.packedGroup 6 0xc3c1f48ed304fa0aac158822d048a091c374949f2806396a187c32b1dc23b54957827d045a0aaa183c1f100090a2e3248656840b0d9c680811c8187030c30487b707b615d499787410372070c0e280b5067e0d041028023060e0c3c0a68659009e527c20294ef051632d4b1b8c39204642cc8818b8920d90c3e0598157087e16fc3788e17061e3b222dfc0b31642259c748443f81663874767830f828e56f2183c0b320324364704905721ba3ac459080e10b3a294a172d10b087e434a102c0c30aea18243db932f0e8206e40e280b5067e0b94059820503c23acc76e8ed71db639f437881f5158108160598e93210641f4102905885cb030c30487ad019e24120d3c0cf0619030e0dc81c3038a02d419f8341034e06c45f6804f01860c1c0f181ed05ca0c3c0598e8e861f0cac0a38dff1bf636cc6f382470de24c8c13e82ad1b9220a43118216860f0c1c82b81e501663ac2183c1471be607940598db6818711a418380c3061e051c71c4469a1ca051c711430f8656030c0a3830f1bfa07c46f640c3a036418470690f703c23aec99180c31e550c3e0a382471c6a37b4378827d0b0211a2061c0db0185069e05a833f0682069c3d6830e880b097c44c430f8166033c4828bca861b0e5c52083a5061e2a620d3c1b90386071405a833f068202cc0678bcb0046069c30f8745072e29040a693370bda2fb414787510d06131484c8aa103f2083a0d3c0b3003a56f45408a311d3607c474240b5867e02d475081b9080a070c9b0861e816b070c2df80b51f8e06e419f83411d4218f432081a71d6239ec761802304fa17bc57041a7834e17bc19f834113a6038455c8ae115420c3470846419c323b2c813910721b6038413e89ca8c7b1904a12833f1d42070c0e285bf016a3f1c0dc863d03da1bf473e8e411b62008c0b280db0bde27a237ec33f037216fc7e380b5038a070c7508641284a18f40f681c3038a0cfc011861f0bde053499b8ae117da0a3c34186fd04fa50bc76e46fd9d6636d472281fd02ca036c4f0463d8e9e18f475d90e51e561bf43b0463d8c7a370476c8e4b04fa07f406d89f08c7b069c30f86fd029a4cdc5f6828f0c7a1a0a3a7c7671d09190619f8ea1038607142df80b51f8e06e401186410c3e053499b8bed051e1a0c3b487790eea1d3a3bccef50de23bf23bac63d0152038455c8e3703fe388a31ec9cb13a609f4223863d22851da687b8e0d1d76406c87290f90b3a03840ff87f48c830cfc0dc85bf016a07140118ea1038607b42f787690c82187c0f6814d266e2fb41478ae104f609f47528edd1dae3b6c12f824710f1190675c86411d791da674186411d0d16fe4ab833f038607140c992c50bc207444138ea1014205e430f814d04264cdc5f685bf0efe0a3c3de443b885606548c38c38825710ec4f54117822e04aa3b3d02f1e26035c3b0c16513891d4633e91228e9f40fc378904080db12a4252847300d91b7e36f964c86373c6cb0c81e906351cfeb28873f03c607a47d0473fa116076c7f247359bba078c6f1431b86363c6a394ceef03c2422a1efc3df0e511c9605980ad07f202548b48739267919f633e8e9903da424233ec1e303c23bd2033c67d00ce078439247339f323a3c0f390568e63425c89581db1fe51cbe6b88ca903ce33ca394ce431c7e076c723472583b639b2387c6090bae47842b8860685b70b6cb2c46fd81ae03846e746fb8df63bdc75c86ef1df11bee37d86ed1d7d0abe15786fc8e1302cc47a42af82b2312c37a82af1d76079c7e246fd82b2312c5de86f529591be60f18eba8def3a3c0ed8e628dcf1b9ca9690d90dda437a375c0a30bc246840e846e5ab4252da033c0671d310c4e189963c8dbf1b7c0f181db1fb91b7e7ce81e920fd1b56020804902991b4e10586cd85ee2b2a365c79527091b0e95781c3038a06e444d436d8bce0db235fc453139113963d49343250655443178378887f1bc48824345a7de11b4266946d27261b7c1a2843f09c9182e390860a8b5f19242d745bf8a6a16fa2a7c26f0a9d16de3ce85b68cbf1e3432f420f8f3a083a31dc78f0c751ace11687c8884f1e2c21345ad806616b2017c233005d1aae02587ca84df09bc00d456b8ad6006a12dc79304b5059e098816680d3199c034469f8d561afa288c4730a2104ae094812a8d37535c011469987f61a5e02680ac817f2e4405f8c008d27543455a446988d206aa348cb6f169d1a2e6e581e31b9101b603680288d1345a40eb4665a03643dc00290ec8cbb38340f18df08cb759f432d8f9903d2418232dc1db03c63f12326d645000235c40ef8cea88ef13ec27c864d08ee35ba32bc0330b5d194e62c8c5b0a0919366ca8d930a09190e16082388c7b131437786f11b02503a1b4c36915920b2c56546338db60a3a2d5c5ab0165185630a824b0462353230accf9046a339a11fcd63047e33a2306c6eb1ee1182e28e91912681180e26895d9244648422c4c38506fe382a110cb0d16162c041108b02861301949fe425d8f4a1e8c59a42578b122dcc31940fb87da475207cc12901f6088a044c0f9011207be0e1854081130974105801904ae03e419d83410bf604a400d82e72bfe34842b1861f097e518c0a693212566003c8b481ef01121cf4111830884bb03e411c41f781ce2e0a07cc0f904160b8207ccd2104ae04a400d85e905c2)) (q (ReplayFast.packedGroup 6 0xf0c0048147016e016c01e8bcb20fe034c83d83eb20f2058e1c2953d0066573a069d55f27ca487205bc007016a051c1a0833f01860f0c00481b9201607b473b80b7200a0fac80380d18c9e008a05bc3852a7a2e0c42b80e701b622748038f0d0cfe56b4806403d8656160402d827d287a01dc403822d048a091c42892af2a7a3d745f69086801306e40e181c50656151c004803d20de402482f867d009602dc01a81fd26d23c6205bc22d048e3464849403d865600f489190d9204a07940a3827d00b607c476481a9006a012c403880b045a214441692af034a346415891110aa6449c019869506a900f619581e30cfa43dc81f81f1006a08b41238d1922b9002671a8e1703c637ea003c1c3038a02d41a08575000e002470b8dfb190231fc0f080d31b7d00260048007038a02d419f834100b600f4070802d016e078486c9105028e09f40f8949b00e102de01680e100b60cac83e905f028e09f403887db0fbe188c297882d042e06241558f1902c608b49f893ba807b001c2ba81c5016a00f40008e991a5a034a01ec009000e071419f8341065600f4a4f93f51cae3ae47648ed7048a022e0f88034807b001c2ba81c5067e05e40cf803d1dae35fc392403d833e05e41168009000e15d40e2832b03e200d475c8d5d0e4900d602d814704fa0aac1e781a88013001c2ba81b9038a02d41a090252012342c68681e101a63a0a003c5750372070c05a8341000e002462f8de91bce31840f080d31b61002604580070aea070c05a833f068200f40008df518ca00240698db2801309f46f9832b016e08b40048bed04be37fc6f786f1056a0a0480e400984fa3abc6e98077055600d400487f0816f37cca4f814d1d5e374c1228a32807b1604045800703860cfc1a0803d03c2384413e81f10356202c416808f045a527c0a68f6f1461023e19582ab055a3dbc3788bed1c3900f604580070aea030c0e1833f0682023c01e8c6d18de034c6db408f8b020cac95783f7045a36e413e81f10356202c41682ab055a08dc37880b6807b022c00385750186070c0cd833f007a023c6f0837f18ee36ec63a80d2811f160419583f11b7209f415b81f10356202c407882d107e210418b83150eba058c0b28dad27e20344ad293bb080e370c116917d0b3a0ab201ec5810116001c06183c303860cfc04783f11b7209f40f881ab100e203c428887f1b7615641a885a5007a1bc46d780b797da3712047c0070aea070c0e2833f0756023c6dc8c7118e6034a047c2b703e22e4a045c0070aea070c05a834118d638246f88c6903c2034c6da400781860f0c05a833f0682001c045808f01c202dc82b818f20b60e14a9e90a5297d063e82c805b0b020cac1f492af20ba08b41c396230fea1f6c3ee93b90c4620f483181af09b60c0439182dc816f0f0c0f090d303e200143fa90d5070e0fa486b408f8116001c06181c3038a0cfc1a0818f011e02dc758418f800e15d405a80011a363a3c069c04b0e4902de1e1808f1d660adc0f880051d6a0fa475b80ab81ce27ca047c3c307e20fdc9fa83ab02f202ac04780e721d60c1c87140ab870e1624875408f809615d44fa81f11aaa1c92045c0070aea06e405a834112ca40647ff8d051a06067c0f087251cf1001e06183c3037202d41a0814701a6001c070802d170602dc045902120020fa4047902307964872045c3c3028e03845c1802d0656078480283e9255e0f84803822d243a0e1c3ee87df0d761f94297882d1e1a02ac0c482b30116058c378954f0742403a05bc0c30786051c069800701c22e0c01681c5016a0cfc1a0832b0b02016c03887db0fbe188c416954b035e467c13d818f255e02dc37486f103ee07840fa82e5074244220fbd08320961d04a09418fa202078483c40d3828e030c1e1833f06560fc41fb93f5045a034c02d807703ee0acc37486f1031d07de415882f10a21f84a9e921d226d01de13e80772a95063e06183f707e20f0c19f818f074244ec0fb913e831f030c1fb83f107860cfc0c7913b227e0a2c8a2418fa7ea05e40258575061d034e9fa8179045a030c1fb804b07e2051c2ba83c303720cac06981f905661ba4378818f061f14c439241f9905620bc42887e12a7a4874819418fa08a40dc145903a81a7030c1f883e50096174c26d87ad0c7218d41ba93690845001e0a380c3078606e405a833f06820cac00385d309b60e843d686350afa034c73d8e89048e1bc4159882b105e21443f0953d243a39fc1f48e8081a7051c195818f1d863b7474982470de20acc414882f0c461f84069921d1c92569476a418f80b60cac13e954b100e202c428882d2a7a0aac158822d0de24abc7744007828e030c1e181b9016a0cfc0038e931d3a39dc0ff919f000a202c4068e95105a1f841f4921d061d001e0a380c3078606e419f83410656063c0038e7b1d86016c0fa954b04fa1b0c405822d1035001e06181b9067e001c3db8741080a39f474482b703f21bc45cb4405828e0f0c19581f5233e0014405880d105a1f8490e830f07d23b4c774827d048e0aaa0c7c32b1d0e3b6c02d954b04fa07c44058005105a3b9c155822d255d001e2f285cd180e051c1e184051cfa0adc0fc80071cfe0fa474080e70c9227ea003c3852a7a00cc427885910221f8c0c7800700e910160a383c3065607d48cf80051016203441687e1243a) (q (ReplayFast.packedGroup 6 0x21c2fc834907b234041f48d9a80cb4cdc0db81c92a3a17241ec94970f7900d601e8341067e001c105807700aa023c0ec861f27d2568460382fd0656063c01483fd08de03c403f806502e207240ab85030b920f643de9545045639840489491045a08ec3348d99121a0aec39980352001024612886a5271d023e30f851f2b420bf400b800f02be47041c084a3095212cc0db808f0baa03ec3ea83a9038e0e9a047c4b509464834302885d03921304128870b06164e3a02ac091016a00f42f3820b0f02008c02a87450c3e023c3de80a501a70e5c1d2830d0e26185c9288764814b0cfc14981bd2585023e02a820b000e0d040478091007a01dc05a8cb307d20fb43c087b1019e187c3a28c07014a2174a47949109a2045a052d5d90d4a074a02ac03d04160244ad08c0705fa0d04003808f016a32cc232833f27d202940c7800d00aa1ec437280d10d66034c35281b7271e02040e440d3a18e4e6cadb40d185fa0e8442e948f292256dc088842c80ab0cfc1058341000e023c05a8cb308ca00f404882fd031e4fa40118c0700ee0fa42f387810f7a12e406883a10dfe01548d6938f151e52d40c18cc280ab055c34786b7024a1f4425d87150f1203fc21680550272509a068c4b91822065402a80d3023d02461058341000e023c05a8cb308ca00f403b83e907da0cfc3a0826f01220624512848d031e04649c780cf04a102461a0833f000e082c03b808f016a00f465983dd07da0fa43db87ad0e721d042fc860102d209bc2328091031e1a0c06881a70cc6059c03386f11dba420c0ee8fe082cf146c1ee81c7037e172c12b821312e214fc21480fb02ce1a92048c7ad04160d04003808f016a32cc2328077007a02044b8801d27e24cec3308091039105a61378cb308ca146c26c861f25e6063c0ca8055023e05a40ba90c709661a943e3933a82d313f413781692786072418481b308390656006883525f61dba0c7d3e9002a0ff20c4c077007a1d0428c861f24c6034601e87410f5a001c1a0833f034e090c12940b58416008c229820b05a2008a055c023114a1a6c206408f909a00f203bc03d0416001c1a08077109a023a03bc20b007a18243d680b70e821ce43a383db000e0cfc1a080770156118c05a86b301a2512c979816918564e3c069c0cf0d490346280841502e5030e37b8eb0816b0d0419f8007041600f430487470f5a02dc03b80ab08561d0405a40ab8156065465940779d4201da055ca5b0a360dbc9b185010bae181ca5d93ad015502de922932e816b21341ed8a5b0c1232cc231851b0156187c03e808709aa4e440a681b70d4a07247718399254502ae30f807d010e4e4410981b70a5a46bc0e4408fac6e04d203bca5b0146176471391b1237646bc2b992ef0756021c30f403d8682001c47a833f1d4200f201ac1ff006900f603b803d0682001c47a80a316d6082c30f808f0156146405a8465010e084c37540b58bc2115410440ab84160d0400388f5014600f403b861f011e008c19f87450bda1cbc0558465016a02dc0d385e10efd02de25084b1025e3d4421440b59fba3b640f3910681570d0400388f516d60cfc04393370dd613bc1f3877f196a17243de408f88ce4bbc03e8f5081171a4451089ee80ef001c1a0895711e900f61a0800711ea255c1a0800711ea323c1058045004610eca8b88a4800f082c0034009a1b607947584007868202d40e18007007a002432e8e0880130d0419f80b501860f0c0038009038606e401e80770b020cac0458df31bfa37d40f6827d1b66023c05581ab101620b415582ad03621bc45f68dfe81570d0405a81c3067e030c003803d037201dc0458dfd1bea37cc0f68db3009607f49b4868a811f08b41238d191bfd022e1e18009038606e403b85810116386470881e504fa07c46db81ab101620b4047822d26fa346429b8e1d049a08d46ea88991c05022e03b85810656078c0f08e231b8209f40f882b7009606ac405883f062a05949b48dce80ef37b46f481e31bcd00f61a0833f016a030c1e18007001206e40e181c5007a01dc0f181e10156022c8178e85028e012c05b90351706036c9b48f12816f051c19592af07d608b481c921d0fbe20b415982ab0de209e48208261202d022e0f081e30786016c05b80d103e2022c002822d048e3b9468c914a81a311a40b19138816f016c957822d011611a405b921d17960fac89e40b78b020cac3ed87df0c4620b40d782b304ee09ec37890bf065a450a045c32b011502ae0f081e30786406c8728ebb03e20adc33283eb015643c203bc03d06820cfc05a80c30786001c00481b900ee436c869901903ca07c47588bd1233e435440783eb10fe557c86b4077800e0d0405a803d067e030c1e180090372070c0e2814700ee409c0f28e7b009602dc8108b8301b64da478740b7868206e40039027016a0cfc06183c300120fac068902280ef051c1e1832b00b6058c05b92af045a01dc5e5910707d6034c88140b78656444c88081e504fa07c403b954b113608b44058d19105a445c37882b0807b0d0419f80b501860f0c003800903720cac01e9057200241a40a3805b00ee552c1168807255e2144a9e906a807b001c05a8341067e030c1e18009037200f48308fff03da3a3c05b80d120b902de82c83eb20b62f449dc81fd20c656b478a403d800e02d41a0833f0186) (ReplayFast.packedGroup 6 0x82c0e78b8f007221ec36080d30e56368a069ccad03da367a047c08f0252034a047c1c5094a126c04781c3075d023e047846d016e15ec23884a70952126c1cd80fb0d921b04135870d22d603c207dc46d016e139c1cd83e909f612a493480d304d6463c078c0070539034e95780b6811f023c0e284a709361c2c07884fb09d61d6405b846d09ce129424d80fb0002070c0e783af01a6116c02a87a681f702dc23684e709f213ac080840108b6033c10640f1894a11b424d83c9016d023e0e280f12a5e097c05b846d094a129c254849b0e16492407d808f1ac2357414e83c9006a082c6af919d1ac903ee05b846d09f61294275849b07921d62078c0b709f611b425284a7095213ac24d80f1255e37e41e4850f03721d646af8d4909320a4407d8d0e81e303c46a880b7255e07b428781c3039e325a078c4fb09d6179c3ac80b7094a129c254849b255e37e428781c30372073c1d7829101e207b42d880072ba903c66568c95194e03c464840fb84f62ff2078c27b0de22ff2069c1e303c232a2068cc9b0e5632b2061c4fb09d61d640688b9f0a4e030c0f68cac81a311b458e8b31160a17c416c8d7081872e7c29381ed191611e465140b7838a129424d81c3075902b6109847108e6068c0258053009e067c05680b7018633746428d61028228cc1198d4b019e089a061c46d024a030c1a98143049a28ca061c4a70936322c6698c5d01c2051c01a81c519be1c141e289be816f11b423884a70936551c36387b7016b071438640ad893608e4999829c80d324b403440ab8186078439940a583b63232048c44708a6274a047cb3b15d20a84523408b81525602042ccfb19fa141203fcfc300fe3fec37a8fee80ff1bc43778ff080cb2134105806480ef01dc587844f13a501f60438d0080ef112422089d080cb01dc0328a5b25d6006430480b3006a08442ba81c3073e07149d2861f266e053465a941d17da30e42338d8f0d0501de03286090f0201dc2ba932f00fa4a8425084b50386055430f407d80ee1e0403281c3038a187c99b941d111d01de00c806300ca1824059807f265e01dc042802300fa192c0338cb328621e0430f933708ce563c44740858f024a8430f84b5003230ac233813480ff02cc00c806507b618242b4857100ce01f492c86a50d66094a03ec0b30032018c0118647016e01da032c019016600d403286070aea08443fd806a80ef086c0f081db1ce101962e980350c1255ac011801907b602cc1a1831900ca1d2403b81bb0d4a1acc3c88ad880ef006401a834312921824ab580230166070c0e28707111e153400e8157039a3a7c84e80e12969019600c803506862524304956b0a3e02cc02a806502d605b4296800103c2076c0e68caf191a0bbc0ab81c322fd019605980190c1200d41a1870f0baa1d544a4956b0ba6175421d92ef084a32cc0e18bed029a055c0e6869b2119015601a8038807b09d444f86d2806b00d4a3580cf006a158c01e93d301260cf498580551a42001c19f842d271e088c482860c807b0d0419f8007006a00f4059805500ca1b7c03b81a680cb0edc33985610846545c2c883cc80ab00f401a80b3076e348452a851b000e0d043d880550ac20fe403284232a2e127c25283a10eda2d948da9169082e12fc3b74065806a1ecc19f85dd180e1ec42b18d21000e0d0404993d326160cf406886b304ea4e3a02ac7b1067e177401e803501660edc2b18d21000e0d0432d805501264f4c9b495d326160cf402681b102ae08ec032842d146a088c9c789730d463eba032d1f52b6e56b41fd40558f660d040038023067e1b7c3d885dd006a02cc52a803d23120c6c0b280550daa0ff43a286830bda143491c8a9e80ab0c6c05991890bba0edc2b18a550c3e055c97b83fd218e08ec02494a92caa3dbc79680db136100f601a8007067e0d0401e87b30bba1ec452a80b31a421a74a3580650dbe0c6c011816500aa05d41fe90c7094604b4024835f085a1d7c36286f280ab19340598a550a3a187c02a86d50e7e02b41f784652bbe45a4043871f0e420f6465a4065867e001c01a803d0f6617743d8869d14aa1e042f38c072b4203c4032877f0e22140c2ea813702e6217413a86a501fe187c34f81250e8a33d43414065816612d43b5828d02ea157202ac0df025500f619f8035007a0e747508542807b00f401a869d1a4229543dc8639000e0cfc1a080550c3e0ff48638049085a088c9c7869b151d01561a0833f006a00f452a86d50d3a0ff405985190f72001c3c081a70dbe179c1fb87390e82110caec8c2b015500f6105803d006a001c19f83410c721ef4011807d0daa135c097935d14aa0e7425c80550bda019203ec69d28d61b7c30f8077a18e2412032c6df06361cc40b2820316a100f601a833f0f02179c339860905fa0fc41fb83f90d3a008c01e817507fa128c259804127f20ea4055405596be022c79b8f0b03b63c7201ec8a5019e034c3a24035807a082c003833f068201dc02a80cf00fe301cad08065006a187c047800d002202140db81c90b921ef4068809080cb568460382fd00fa021c032407f819e015403b803d0416001c19f83410f021edc3d68741004609bc907812509761424052801d00fe1f1ca7f88a50d361a0c1d2830d27b64f12052c0cf0c3e024475087c729fe241434d90811db607747ef407f89aa))))) (q (q (q (ReplayFast.packedGroup 6 0x13741cf83c0842f135c14e41d58f020754031926d018616d2104c6a70d720d1a102c1d10aca4b12101c2d3036107fe1f4820483fb1b542c19369058107e612f82fa83ef07340ab41f185ae289453541df88560ffc21d41958ab206520e9c0070d11073e019838500b62014ae841b7830e2bb20d9c5ff00c906c610589cd02fa055c00e8a9a835f11b4a8d41ab8f422c1a0b8c1c722fd03e607c81708353185411f8d3c834b04a4535930a83371b4c5694189857a1b32089c941031207ac0894195870a160408585a4831339ac77781df1d2d060e0c389ca83031e943c88b0c82e700d4170416989ae27020b3c5b3251501860c3806082cb1cc404b81e303d23e9a0afd6550e6a07a40ed8dfc82b719ec339804482a7273c0548b00829f3fa40f38ef2829316c467d81e91b45050e62482d91849050650682d9145104d61a5959b06c21dda097c6fb03c22d82095d0fd03da3b02004c009025641840f68e8e8257078437c40098012415a093c57f087a113c2cf862080c3277403089de824b13246004097a0e61cc201ec097261600f2055c0ab295d04860a6829c816f02dc4ef4119830a26ba08bcff9213a077478041139f4207947354111806a5672087c80f10fe201c42883852a7a17bc0a9410b870a225c44e88510fc254f405494be81fb1b9c07b81e316c2424c377909481f7157463d40f781e2542c87d86ed21ed03c607891630de2457a078c6f50dde4572058c0b11ec1033616989cc818700d41a1409f80be00a2030c17f065602b414e89c5288a01844e582f90512239c425809f2aee0bda04fc09f2732275a04fc9cb05f2027c4ed829f2575027e475832b0eba135c191814e80c323ac3898723065602b43ae89cd059a0bcc03080fd253e275c25d924b13b6135c8f992c30db603fc089806f09d20a1c4ea89c70d1e3ecc3198ce111c2166c3e0885b071a4b044e84061939a0bcc166812d11d61c4c05682f70302276c26b91f325861b6c07f8149008621bc1b584a500c2275c4e3810f09d200a44ea815f0d963ecc0b789d311be02e4049809f0a2a477c97485052a4e10ac2f3875a816f273405b85e9058e02b406189c51396049c8ec8305135e239c066884b2aea273a061c9cd016e17a416380ad02b64a1c4e540b7939a030c06789cf019e0a74067817f138a147c09c86db05c602dc4eb877306d64ecc3578517099e02b412c87b506720e4c71989c7219227442b688e10986113410c8602816f05fc4e2813905e61c5c0568509030a26bc078876511ca222405b9487043903c63ae94b5016e008a068d26f0c75030e06785e9139e03dc4ed40ad8f2a02b205bc4d70bf902b64e7879100db082c011400788da001c09280d0800f01b42ba81c3000e04a405681a4800f01b40e180b70186012c0e281b901f603c4003820b26d2126c253870d264a15d4236808f114213e425284230216136c4aa8638821713ec238846d094a129c2cc87770a66223c36089b881f715d404784f9094a0fc435586752bc61182078c0c30096070c05b932509fa12a49b482fe818702dc03681c3264a11b404788a101a2001c2d8884d0002030c0f08681192e325411b82b9146d034605b81c3264a0a72061cb9f03c2328c07d8c8a816f013c0e1846d08e6084c08e406d88da11cc06180d1018611b404788a109f213ac085811104c202dc085846d011e2284061811104c22e7c07881930096078c03680008223125c061410b818604a424b40fb88f232b2078c0c308da023c450847301e2149c13091ac81e311b423980d1809e097c09140c381a235246af846d011e22846c384f909d6030c20184a7095206e41488d0f04f653ac56f40d1837211b423984a90936044402781c301a204a409040d18386044425384a9052213e4275846d011e2284061840309fa13ec07880fb02162fb413d875901a207b46b58d7718da0f4411a8bf317ee2efc1c2850f08ed0346236808f1142328c0688bf7069e2fd2088c1c309f213ac236808f1142030c2019325094e12a4148846d011e228408885e9038a045c6ab8c9718d2334c6ae83d1070a040c53d4117822e0a640958119192904ae119827b199d0466236808f1142350c6338d4707a20e1453d411788da023c45081170232040c119942d1a850466236808f1142335c66c8c5d07a20e145f9411788da023c4508ca31916040ca164111a64a129c254829109fa13ec27c84eb01e203ec085827b146a51e40f68c8b028a194a085cc9703da354207dcd3f03da3252078cd0703da3242061c1c508da023c45084a7093603c400080c302162fb438580fb03c635ac6b78d77022207340e18c6d17a206e4683411181e200040f18d51038a35bc378846d011e22846b58c0f070a070c63640fb894e126c0e2870b09f613ac3ac80f1000211b46a484991ae2367c15c8c1705b21c9c60180071b45030e0788001038a012c236808f1142070c99280fb1b0e357c66d8d490a4e364c6418267070a051406182b914dd03ee04481e3018503c6025819300db06e404b8c8f038601b2061c1c508da023c45084a7095235446b58d3f1ade070c0dc932518da51e41488d07070a09ec53340b78806030a047c0b708da139c252849b011e07140e183af08b60832069c129255d023e05b92af0252023c391846d0af611c425284a709360f240e181c5000e) (ReplayFast.packedGroup 6 0xdec1bf82bf222500c600c911d001600fc64780191faa06fc813803120e20c0c0fa943f101a1f842e8805b00ea01c421c8451032100fe00c8fd5223a183c89195990ab615fc1c385a3113a1f840d4400b8032183c02c8e190016010479a803f037a071c88e9599204e4e842e8839d20e100fe00c80591c32002c79a8fd50166577c1e19113037a436c01f8567204e50e46eb8807045a09249ff88511f02493423a951e80b300640058f351faa01640188d2101660f0c04680732bbe448c889855b0afe0e140b1953d10ae200444e956d036a1692039c019037e409ca1c88070ffa2144967807322263e042b3951f0092067423a8a86811b006479a860f223a545c06e92b880e700640df92cf21b6409c88982491ef9002e00c8f351faa3b2c0ea800b00e6386400c80d5037e409c10089c680e7071c005c0190016444c891857f1faa156c76580731c320e14ab087e310fe069c2c685a280e706f400c860f204e50e4407887f034e567400c8fd52246156c89782af1eb65632005c0191faa448c2ad8ecb006e023486d81dd1c32035402c88ed03e23e04005807306f606b415f912c801700647ea8ecb006e062c3ed87dd00161ff4075956d045a207c4b641f1806e09240a289472ad906b600c90db189a06b440041dd8032436c7ea839b037a409c6eb824912da0afc7c041d580323cd4765808d223a03640ea8e1900ba06f481341d580323cd488e8ecb01b202340ea91230032447400c8f3500ba06fc81341d58ab615fc32483872be106ee00c806280bb017410087ea836b0a9c86d41a9860648720d3c035003214e20c6ca49167a033c50c41738cce19cc3bb4171803212ac28d8d6d2b6610c20aac01919f6076c6bd412980323fa489081db211d049e0ea85dd041621ea091c01901fa03dc37a81e316c100be07687ef005d046e00c8063022f1ac41b440f98f7608e43dd87b5031a03e435b87bb0f6a1ebc3478781053a04b48fe80ff00c22c3458284bb050d03e63dd87b50b69028600c820b013a00f411c80a10cee19ec16d873f053a04b4737815f070e039c18840a18032082c01e87530b0a16d4031403d803200f404ec01911ea074400c820b11ea028404e86430539034e00c872f03d207b4646407f82f2006a036c01906690146028909b03da3a7a028c1e103c63bfa00cc2e100fe0b84036820b111e014417082e7041600642fd8129038a034c0e181730e0e4c4c68c874b2a4902264ed81871611014617082e7022e04a400d81732bfe082c00c85190236014413280f9023e022434391ad26f6004469093532a49022608b81230bd2522c1128089047a2dc4119894a8237223c036411780da0b8410582e70e9657fc44780f9867604a40b985e900a21c1c93a81b5037e34bc07c861e81e30e1484a40b79c7645348af8eff208603c40ca409fa3964cd40ae406d80da0b8403fd5ff05cd01b605b807f024605cc2f48129022e01b40708e0103ca38eca4f8ddb05ce383c3a5824d1c7901b608b809f05c205cc0e28ef901a63bac0918e9f00fe371c19d806d1dbe18fc0dc80191d160f0c1834117813e01fc091817302e2085408b82e7013e05cc2f4874b1e06092c760411780fe048c0b980e10815027e17080b3022e01fc094809f1a324abc0eb81f10299027e0598d21022e01fc0b985e90252046c024930b282e026404a84d10a2a4d840aa84af185a027c5c6411b822e01fc0a6411782520a7469088bd0c3e045c0b985e9025209543098fc923ee3d9a08bc1290036012c19d853a80ff0b8403f8123025205cc2f481171d82070c73a824b049208c47818e5d1c562e6a08bc1c3008205cc2f4812924f6027c14a8255171a14842d5409f82e604a400d833b0a76025404c8d210bd2027c5bf8a6b0902045c14d877d0a0a04dc0d34117825246b204fc1730bd204a48d6861281270104049809e80ff046c1058173014e070c091807f2352085203fc173014e070c09181bd042a046c33381170cea18fc0e382710b7206a40ee82830ba23e5403f8fe90aae07d409389fc823708340b980a70386048c10a81bd0bd204a40dd82e70e9609545c6920701ea251408d41a9824605cc7d585e9213e092c8334123909a028c4ab8c8f05c2048c96281d128d61784050820b003217ec9b58401290a53ec232853d0a6a05cc094835707324fac10c870c8247048c96281d10a8a007c2ca41238252209c2f484130352028c09481d10bc2003c00f80a102461a34173421383562c220f9c4a126c9022e0458f7a827704ec02181c8834b0cdc39481ed03c63a5a0c0d2b70f561d4a0b8ce7501c23792089c1810045014602881730926575a028c11300a20b9a089c1730e0e49d40b84051825205cc357874d0e960694028850101e6207c091840300864cdc9a7801909ae07ca028c74d0d5e1cf40d2874b02e605a4094801b06f2044c1dc8403057e0144ac78b7f1a45044e3a686af0e7a069409486ad0e9605cc0b4801b06f217a446e821b038a17140e3821308ba10c410e81130452182c3808d4504623562109c51b077a084c282421d804600640b988dd08ba10c40c08d9c822704a42f18112843705cc46e874d0d5e135c39e81a50d5a1d2c0b4812900360de438684a7095a11ac28285e3077a086c22e8431022754d4089421b82e6117a10cc4ad094e04a400d8173137a)) (q (ReplayFast.packedGroup 6 0x19e00c878116a6068c44785dd063a1c6400d806300ca14642fc875506c206bc3bb960b0c6e138c32c824080ab00641cf834924d10126378909e804f006400080c3038600d428c80270e320c743aa826b0a81009e00c800101860714ac3820b034200d40dc81c3033e064c28c8023111e009c0248659029a4cdc4b881f904d6043469a87530e064784404848903fe0ca42fc808d0b3207f4160939b269101260248157039a063470080c1040d01260fb9066804f033c9fd4001803214640068097004e0004a7b928f019e006469080c3085a0ca40fe94dc800300640068097006a009c0338001111e16141f8812907ca1804039802302f2146402486d50b0629549b4840f00aa2292024c019018605e428c80690d521cec63d9169009209b428895971a550126024807080d3006401a851913f20b7c30f40678032146424186b107ee27e413a93b319c230d2000c019001a146404b80350e321d54354802728ea0fc42ee831d24b205e42b18d210c3e03ec29993d3045612a400085b100aa30ac0ed8cef06fa3392013c019012e00d4006851911ea084430080270e32177418e91ff0eaa1aa4055861f0d061bd40338069038e4cdc9504027803223d42ff8097006a08440068027111d025e106800b803217fc32688f50c7e00340bc851907861c8c04b85850cf619ac33b816505b602a400585550b9e17cc451881d014208e439b80ed22d20f8c33f927b013502a600c85ff001a025c2c2866b02ca23d4a7b80b105962acc57e861b01522bca058c0190bfe003404b85850cd6059447a94f7161a2ad430d8b030153236c9989394812f00642d394f728c101561db9528801b0064006805523d6035a039c1550001015600c80730e360034054809700aa02c403185850e761aca058c01905aa0b3c4e78c0908a61e44094858507e20842039c019001a02a404b8055003601cc47a85850046132403182d5059e04944e780bf18122e4421e831b0c361cfcad6816480e717fc011400d801a17fc06b402b80320e8c06e83de801b00640548519001a1d6438d86b2801b006404b800d05b619dc02a85190e6e57ea006c0970472006400d80b101ae19ac0508737261a03ac0b280970e7e193447a8519078603b41f180f3001a00ac69485af06d201cc0fd831a81e7006447a85190c9a035c05087370a3e46ca076c51f22d21a62075c019076e18ac104935481af025c10640b18cf6025c28c80b1016f0a740fe82388163006404b80550f86006c47a85f90c021d0426e829d0472135ca15828e814b00640008a0b03c20292054c2f71596025e00c80350152025c2ff80550162282410840b1806a02a404b85ff00aa0fc40588a09025102c62ff86bf004502a601a8019013b06c41678038812f006402a80350b0a018c04b80818da6282202ac0190e3202043d68519293a496450a85dd063a14741298019016202740558055045e398204ecd2101f601244384097859e06c2049c31d186d023626a808706e20f641d64081803253dc106407b836e273203ac987138d01ce4e3843d157501c6079811d0d7a5522019c1c50372017c095807100e607b471d914d22be410c05b8033070a016c5f6816300ea3e2c05487db01da073c8668277065901ce7758eff1df2371c745855f070a00cc02d85812b9901c603881ed028e371a038ce3b016e05145f68f8a80bf01941e1884d0032153474f908920ce4044020953d00b6065442781630c460a84ae8405d83c207342a540599dd607848444041a12a078477c403f82b251ac2c2403b8032306a01bc09d28d600641058037013a018c3ae863f0006161433587ab0f5e575433b80970e7e0b6c2e7857f0076057c1c3867f112a21f430e84090d3a0c6a01dc0190006173c0de956706364e84b144037813a00dca9080b2806f006404e862d080e018c3ae863f0006323c04b85850b9e19ec33b873f05b615fc30e88a7103a19fc1c395d302bd00c600c8e7b03ca4002001c0190a7200d400c8003225614e40188037220e1dc433587c30c720c8c9488325053a04e496d937109ae4b0c8f981bd0102071c0e184e901ea04ea01bc019065e436a018c9cf034e006401880371c3100c600c803101c23b2a01bc019006e3cd40188003225600ec5a481c311e900ee00c80311d96039488e4037803200c406b8eca80170064001800b225500c600c8003225600c479a80df223a19b410640318032000c89595ad223a039cae98e18801719ac29c4003800606e400540038032409c00c803b006e3864018911d001607148918645070e00fc79a93a100ba14a400190ac807f0064018911d006e386400581c522460e1c01d803f1d96294c6479070807f0064005803b006e3864018911d038a191489185ad2226014c9b4403b803200dc70c803105d100de0e1800b801600c60d380192b3a14e2005c031191e002a018c0191faa00dc7c0803b0ad6002c0188e1921b6016488e860f11ea010404980eb038e448cacc855b0afe55b40cd87ff100609d43f9887f0b460dec1bf9319222604fc2bb836708ea041a01bc019006e448c01881c71c3100de00c800b0062386486d8059223a3f542cd855b0afe192401b880310fe16842d18549007e44b201bc0191faa067401b95d31d95016600c805f1faa08b49ff824900363e0402180f500f6024c47a403f8032) (q (ReplayFast.packedGroup 6 0x2b8401ac29f0069057e3d587190b1e006c0af413580f607bc0db813505962c120dbc15500f60b2c0954135859600041b4800112421eac09a860f0c521894316847b02320db4086413580021eac2c989210a4a4a840e584b50dc213b47338134824b06ec092407b800201ea08cc001160503362ef80cd0b7a57aa066c00103fe046406682cd036d04660c389cb139a00042ef81bb03fe14340f788eb023207d44ec922f110e22bc446884b1106477c09684d70dae0bb49f9868f138e0a3cabb859b0d9a45fc422843716f213a44ea41ff830e276c4ee800100da061c0f787a9267e587c00982f5139a0a744eb89cb03ea2d9c28489d905ee48bc14b82c90ec507de0c4831f07a507be0fb81ee83fb1b4414f879b2c4d07ee00087a683f300048dc94c5263507de0c389d082931b5c3b8862f0c6205220fac3b1031107c60008b0a83df000457f41df80022c1a0d8c38f0e0d06ae00086508333000414e4189803606243d786d708ae1c320c4c001042d004600082c906460042095c0011601046e00085b4822f00040c441138002093a082c00104710096000802504ba084a081c5b50375009600083310002009428c81bb0f02044c38c8117024d0096036810280271c640cc8013004a064c00d893516ce1ac42c782728207000408981030256084c269810503622d9c2b741058002084c082812b0f02046c627810c820b0004082812b02261c643c093411611041600081aa820700040368213000204ac0ef810316ce0a72081c1ef00da1e0409581df267e053438c81f10c3e46e4000811f14721b340828aff160a040c51641f18256077c00086d70f02046caa641ef800201b458041df8002044a0d8c01b09ca04aa0a4c38f2a9904ae000833082471adc9a540fd8bc222ec0d880b281ef028c0ac8149272e0fbc3ec40078e0e1c3436c838e800b065409180f7000a001c37880fc813704ac0ed40198032026a0c0c0190301054600c815083bb0064b4540fd803203f2004c0190011076e00c858a83ab00644ae41d38032169a0e8c0191a7503de00c80f682b700640ad4149803205220e7c019170902ae00c80aa834b00640d241cb803251d20dfc019088906f600c8312836b006410841b380320e8a0d8c01924d106be00c85b0835b0064a7841a9803215320acc01902b1069e00c82c4808b006402241a38032254a0d0c019064101e600c8078833b00642c2419b803249920cac0190dcd064600c82f0831b00649d2418b80324a5a0bec0191895059600c8e5482c700642704161803232fa0afc01908f9055e00c939c82ab0064a7b414d803252820a3c01916d5051600c8cb2827f00648f5413b803249aa094c0191d91049e00c8754824b006488c411d80321d62086c0190ea5041e00c875681f7006479840f58032447a079c0191c3503b600c913281d7006479b40db8032399206bc01911e9033e00c8dde8187006475140c18032440a05fc0191af902f600c8f86817700646bd40b18032446a054c0192045027600c8ec6812f00646db409380323852046c0191e1d020600c8de880e7006479940718032391a035c01920d101a600c906c80cb0064824406380323c5a02fc01920dd017600c907680b300646e540518032434a025c0191da100fe00c912080730064815403580324382019c0191c3d009e00c8f3880230064886400d803200fa003c1e3213d001600c81232a15000601a801f0406009c0008ac3039a06c2000c019000a00040068007003a012c5a980110165009e00c800500020034003801d009602cc019802716a500ce0068007000a070c7008001003a012c9b48f1f003e080c06d89dc803b0064028918a800f0064002946b104e05e40e58007001a1bac0cf81a10416070c01c803304063e5c4ee817d155600743e8400580320004006803e800300d400c809d003201940068001006a213400f820315ae06c40bc80cf13ba018c10881c30a9a017c033867507d2136c59b805900d253fc59481c50032016410881c30a9a01941e181b900ba0104808909d0c320012034c01904222c640e283850081017e21e805f076e2ca2033d08f03c23bca031c3f107ca0fe400c8d2113ba017c09490c52a2a074a02fc453087a113c59b8b291632013e33395ee803f006401c4001806a006403283c3001a06c400081b90386071401c8011255e4fd402e805e801b00340d8400180ca17e496280008023006428c8f8d004d0036105801900c60034008820308960c743a24011824e082c225400d8032018c1678781001a17741058a09111e280490586b116821a92006c01100ca17e496280190022019430085f90366018c1678781000200340c98a0109961ac420884dd1412507404940118032018c16787810ea6013c105801109062804356801b1412066c56786d7093a111c2f78aaf108e2e3c22e94bc802300643c08063059e013c105888f00d64964a3a957100220744647820509da51ac9628957001e007c29a85452c6a3e5c11584b103be10a49778853017a02ec4e2404f80321e043a98519293a0204358820b111d00360d98065004e0032008c019001a223c2ee831d0f021d4c008826b03dd004600c871924d21c22006c0190022003403287088023006444785dd063a006c031878116a6003c008804b009e058403381c5001219f437a84bf13d9) (ReplayFast.packedGroup 6 0xbcc03a82f7024226bc07f89d30a1605fc4e2812d0022022426280d10cbe275c0488077085e145c08a89d913aa063c1a280408023273400580f900ea0bdc09089af13be03fc4e982f3015a135c09189d90f6a47e40084123801603e417b8121135e277c0bf89c5025a0b2405689c70d96432486789d511ca272c44486db23e64b0c9db804316fe56ac0f740ff81f203fc0bf89c48243061407c40ff801603e447589df015a2734179807501fe022409089d9138e0664096825a82430bdc3da813b0bfe066438e801102ce058a07fc00b01f201d417b89df139a1c5c17980ad11d613140688d53054a275c4708199020a22442e0868f144a483c1ae81ef084e27642ff819b03160e7c9638487008101d600580f913be273438b82f30242275c28480ff0a3201d40f7812301121b3c32f9053086a27644ea85ff000e4612091c07503de002c07c812113ae14244ef871705e602b40e989d9245e22048f694b50ec901d607c8075020903fe07c89cd0242275c082819900ea002c07c89d3097614244ef871705e602b40f7807725ce197c5d780ff011247cc4e5412181f248dcaf5400b820a002c9568012801757ac07c40018002002a081c00102a503e600089ce81ef000434940d380021b32062c001044102fe0008368816f00040e040b5800232aa055c00121a102960009460812b00048c0408f8002572a042c0010f8901fe0008adc80fb000451c405780021f02024c0010f8501060008322806f000455a402d80022a72003c02d009200040038037005a314422d959d02c2034c000816109ee13f427892af1142048c02b86eb0039001e000807d006e0fdc2fb85ff0cde19cc962807f255e070c0038057000202240908040800f4d64003407fa58a000486881b480fb000401b8193032e002c03f83f70ce601f203fc193032e295406b403780fe02140c98155009e00da042c00100fe065c0c98155005a140c1fb86670ce606d44db8caa80ff00b4281807f0ae617dc1b0817280ff0004016850309ee13f4278807f18a2567433686eb01ae15ec062407f805a012604a8696805b00b4339802d016e01240478085032e01fc05287d4811f4abc04781790fa9021601680490bfe17dc2b980b70cde199c042847f09ba1f549a7851f0c3d01f60da81bb01560ccc338404f80024692024c001005a02dc02485ff109a040c0da4049805a0f842b983e9016e01f445080010bee064c29585c706f617fc0dc81c30cce013c05a84df0696213402b81a9017e1a140208048817f012c01c81d502ae00fc07187f4809300040338141087a050a020c6fb032a07840978049008102d68328c7880fb4abc01683f3038602d40008120805b02fc957802d08b622841f3807d016b0004931829c80fb000405f81c3024100b605f807d005a4abc2e29359269602d435b81c303e62282016c0b700fa02fc31f8089037207140e180f7037e06ec01c803303aa000c01f802d01c6098a07bc00100fa02dc3ad813f0b6901f60008239016e1d6c05f92af00a6064c03e819b13c6189c5f683bb114211bc924819880fb000407b87bf0026171c03e819881ef000405f857b255e02dc2e2935901f2049c38583b90962100428a88a1259a0a7205fc001016e035c01e80a3017e10044f1851501a6046c01b87bf01f246f496240d38002040c0ac40bf800202dc06b814707ce567407b81bb01a61baa042c001010a147402b8cb119fa079c05f408580020f8404287d527ee015a042c15907e61f5404281af03ce32ba09ec4d30279049e2e2854e800b0004044800502432fb409040b780020fd405b408f88da023c450411f837606b2057c1510289015602a87f703550156000934b0d5a1a846b480c1090a049c15f811f14d605a402a848b006a02bc0a98bed1dca07a473441278b8a575c0d54035825600d40f740cd800204ac1a7886d0d1e04342f3815307ad03060008920810f000458640798002533a03ad2ad2bd501ae1bc812680bf021c0f7405180261eac95393ef0b260d82009c00102f60534009807b00a21b340c4808900be07c49e78adc80bf000402886cd02f605340c48089002601ec30882850305014600080130b6a05ec0a6801300f607bc02882eb00d6073402f807900ea033203cc001037607c44e787152b0a2634227812b1102548441988650d26046415182c280eb00040c389cb13ba07f49cc829c80bf00040a6807b00a2323c0b681bb002607bc0e6805d053a1ebca69959d0ce6495402f8069006e0e1c0e188a1034101ae000807480a300040bd806b025a0bd40bd814d00f201443d780c1011101ae0bd807b00d607ba060c001055206da035c00105ea09a403c806b2b3a0734060844f138d05ee0a68013027205ec18f81f70112046c0fc8181039507e6009814d02f607dc09b81f883971b8c18f817b02722bd42478b4303720d2c01b85710ce60652044c0010111060610f84f2829b004c03d814d03020b3430841818026053406686e903f5053600981f103be17b40008181002607c403d81ef139e1c54012814c836f2b741508a388303004c0f882d300f505365d5898c826b000410640138002004c1064035869e2c12009c0010f561c8c01a81ff1612004c9c68180806b558c3d5815502be05340f78135037604940db8b05006a2b8a0dbc1bb2ac605543d5834f0256)))) (q (q (ReplayFast.packedGroup 6 0x15a02cc0010235015e1d781ee80ab0e9c0f74053875207ba028c45903dd01362e181ee80970d640f7404586b607ba021c08303dd00e61b981ee8067134c0f740278e4e165a00ec63f0109004e00987af0dae2e3a004c4d709c900168af8e3b070a4532000c027026a00040e281c30012040405981d70bfe001c04c801b07f619ec0024009826a00040e180030086002400e81a50ce60094033401d801204d433d8675004a0072004c135004e1784004867b0cea041a004c5e1014600040218027009604744f1857900124abc02986bd0f9d00260e280450386000c01c803303de07b4004404b808604d400081c3021217840e285ff0ce6389c0c6804a800304d4021802700021784026815b109a041a026c1350146009c45d839d01fa02cc026867b07f5000600080b3015d013e05f80028097002c01c803303de03546e64049895205da022c1a722a1010e02181ef089e002a021c03d085604d42ff80070b8e26ec1ff83ab077649ea01ec00b030e00d6224812a804f145c28c803509ce009c215800b089e07bc01cc1c32b8100d601380250a3200d43a3800b016606d471380df01ca393a01ac0250a3202cc0ac80d70e8600f409a4027804a00d40538039004e010c0888158808700d40e1800303da009c01280430e86018c71d40438072009c088810c804f009c01cc035014e009428b851900721d1c01f814f00ce139c0e185750bb206e471391490212578c8d7903d1e8245641d5808a807300d405380450386145c28c8035014e01142738003021207b48a38039075601848a84039806a029c0e28044806b1464059800b0072009428b85190a0e13b4582812b077e2204441888d10ca217c3f6803b03be00d42e3804301ee04640748bfb07aa0664037836b069a32e2021c4592bde19ac77940358072146428b8b05004a0efc441885f0076077c0f78035019a58dc0ad84e71dc100ee31f813480731464059802500721d1c0138ef28073146405980250072056408880448073146405980250a2e139c0e181b9038a00cc01c81111b8d00e600182d501a61464059802502223bac77c80251dfe074404d8e8b0112043c2c0829f287900ce7708dbd1dda0eac030403183e200ae0c3800a802b04b45bc917f23fa010c00a401b80361ed401586b1004a1714018815903862fb41b281988063346407e819c803700ac2fa86b10036052c0cc402b8f6a4d2a012c025006200ac0368781001601540dd4031814a02243c0802b004a06ec05f85930f46030425b8031254e014404a40318f02009401587a302aa04ac0af8b0502061c6408c886103de066405b8c2a805700ac05a402f89aa07ba015c781004a02ac01586d723e201a2015c025015606ec02781f4803f167404440099c5a451a001c0030012007c00c813502220164059401f812204d2001c1350006007c017867b005500be001801f0012006433b802b8376056200fc009003d000e0048003026a007e33a866f0031000e09a8009038a0064336867b000606e400f81bb00e604940ea804b007203b4085867e803f007c0d981dd0012071400c80278cea04d200fc84d012e0024001801f004e044400c402783d60714067401f837600ca004c057004e000c01d80d703ba4abc0dc802b0062002400f8bed04c20594017806503ca030a01dc1bb00ae002c0138003026a028c015815902b601240f5805b0075012606d80e3019d00ae0dc81c50056012202dc00b009619dc33d866b005604a404e838700b607bcaf7966e80b70374071807080af02cc00381348093016c0ed401f803e009c02480570109012608680530af607147cb811d0e321c74024813d0a9d015e0e2935900ad01a6009861e80af007c0428e3100ae007a013c0270269018e070800a804f009c33a86730376012c01f803301c6002a013c57307ee161c193802700c619d433793dc80c713343048a5b25d6018c1cf8561003e01a47e54027864e11b42c383f7009a15cc255837306e20dbc1c880270c124bac031839f2609009e339935d0376009c01f803301ba002a034c171011d018e3a3801e80bb116c0f7405988b6047c0f7402b8cf60064003802b03de0e0c02c800f009a017433981d90376073a02ec003008a05f41c380ac80b30e0c9b992dd014100ae00c8007001600aca04819080570064003800b00b202cc273802b00ba01140de80dd01b2025a02ed1ab29dd00ae01580ae80b30dec00593a7099a264402e81bb00b219cc019803f01ba009a02cc019000e016c00180590cd6076a02cc00b003218fc02c806900c603ba02ec019000e02ca02dc63f0122002c02d801900ba19ac3398003000e07242738383274e13341bd899100d20204a53805900c6037407540818322002a034c093015203d4058867f0aaa2254aed862300d250e45a280fa80bb002c0dd803301ce00fa02dc1bb012218fc33d86750cda07540198039000603b402d85810aaa0724039867f2bb6225444e805d0c461f84a1e95dd04f602f40d1825f259101ce1bd811f000e0e0a031c00b01ba038c046807300e2155436e804d28fa018a02cc08101e6024c8c18058815b00ec06740918cee06ec0198677037619e401f80e7001501de096807480330eac00c81ee80eb04cc2a84061870a07ba020c4730a4500461b781ee8017002c07c8061001603e44ef88eb139a) (ReplayFast.packedGroup 5 0xed496a403d801e006c28580250042021c433886523be22041df8e2100962c1404484c7267e01f4018902d022e00f201cc00f02320dac259801b004a03040b784f1001a48c404f88650072220403a83bf00962c14263811500f9011e007860f006f0174018402b801e221c457888323be12c424f807b268600c4014c023004e00f2010c001006e00c4007802900b20174456849123da011a007c02b001d007601087fb00390146044807b0a26006c710888323be2082011d3f30e2a0b3400780230e590036028800c803f007c00640038006018c006405f8b6e003202ec20f0019009e013800c80b3279400640578d6a003202ac3b30019013e2ed800c809b510c006404ba81e0032023c78500190106463800c807f48e4006403da32e003201dd0ab001900d6917800c8053185c00640238bd6003200ec00310ea003200dc4470019006632a800c80270074006400f800604aa006c02b001e00dc03c8003001e00ac043800d0232186c095802500161254219400d80f6000c0158037004a004c00680410256142c0078087198a022400d95850061004e001803c801b000c007802b010e04ac012800b006e003408c80f70c36550c44080c528fe006c2628088801b000c01580370332003c043812b004a00340ae8881110647b42d491df0026006c0188a8300fe0174319868f04fe12f408b86b71609004e001802b0256142c01b800f0026021a006c003005604ac2858037001e021c00680138112331403d400d80060094015812b033204140968011009e0034a08888123da00bc01b800f010e006c0098031150601fa006c0110056146c06084c509760224582800d009616ea009c0030262004428d801b009a003402b86db1c66011c3b994730729003e01580010062000c012810500260224262812b001600d4a08888323be208403d400d80660152003c0290195000e0cc80010236002c01d8025000e008c001801900be003c1ff800d089e00fa007c003000e008c00c800b001e49ea011c1c700b1004e009802280c718fc1b1401b8036008a003c007004501762e28022809f4c04011400d8ce6008a002c51d1ab5000e09a86750cf600940068135004a001c02e86790cf619d40e18003000a078c0f6806300ca067c027406580ca019c1c2839d1dd5019e1ce8dc680cb0e7477c4063a11203c4700400faba6003a028c0370c320462010c5d317bd005e09681aa801f00840078017035601dc082401fa2c206c400f404180a2008a016c113005900a6020802880c313b427f811c809b013401140558046013402a405980b2000a02dc36b0716004202ac0510022015202bc0330022)) (q (ReplayFast.packedGroup 4 0x8c00e859b022e1a3c00f40098022000c214850103320b040164003802200b401080870182000c003c00b0192031c012860f083206ac0968009005e005436b8005000e11c402183c7008a014a00ac00f004a004e028800100610026007850b006a130c443805d115e00c402b80090111000e0168021010e002c008807f0026005c00a80030356108427c802709ae0012013c00f0a16009404480510da200fc01880410bce1a3c0304017896a05b43bf40158042021c016801100260004007801b004a0084043851d0062014436b9229006601ec0b687150ee62c141df84bb00be221c02788af004d004e007800b004a13ec27f8719084200c400180510066005c0024011801e0094016807f0042021c060849f09620dac03d8039002200ac005841b083e06ac02380130e3204dc018801500a1004e007850b004a00d444388af110a216c448888323be16a400d8021010e1ddc01d80310052004a01dc00f00360084043851d0f521a340448b050da20e2401d40478a0605ac3bf402b801e142c012802d0072004401a888510b6224444185a909860084043837709660dd400d807f018205d40b7807509e2140c025807d009a0224015862f0ee201ac023404b801e00442598115160a016c45a806f28a100e6007807b007a0dac00d81190072) (q (ReplayFast.packedGroup 3 0xc402886d7001200141df8a23160a01f409687728013003c00180250232003404f4005801e220c44388af23be0084043802500a21b5c2858033000a1c2c347802300f50016007859b001a0152001c00f004a004c0108087001218c431780030022009401680c10dae005409684d709ea001427580490ee2052405d806b022d00560078021010e002430780030022009403e84c7002a49b401b4015801e006c03e84c72822221c4578021010e1b5c318862f0c1e030403d8771002a00cc00b80312556015200bc37902c61c142f3859b0031005603e84c701820004007801b2822221c457888323be142c0188055009e) (ReplayFast.packedGroup 1 0x58187005a003c0008021010e030403d831f2b6e04e40ba803d0c1e02e49ef8119083e001a000c00f005a0084043851d004a006c00880030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34575 : (runProg 6 (evenMask 217) (s34575,get4 s34575 0) p34575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h48 h72 h78 h84 h87 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7492,(R u1 Z3 1)⟩,⟨Z1167,(R (R Z4825 u72 72) u87 87),Z1167,Z1167⟩,⟨Z1993,(R Z5710 u93 93),Z1993,Z1993⟩,⟨Z2777,Z6817,Z2777,Z2777⟩⟩,⟨⟨(R u84 Z181 84),Z3758,Z7609,(R u84 Z181 84)⟩,⟨Z1369,Z5032,Z1369,Z1369⟩,⟨Z2200,Z6012,Z2200,Z2200⟩,⟨(R u49 Z2898 49),Z6953,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z469,(R Z4044 u72 72),Z7769,Z469⟩,⟨Z1583,(R (R Z5149 u14 14) u78 78),Z1583,Z1583⟩,⟨(R u109 Z2326 109),Z6352,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3089,Z7035,Z3089,Z3089⟩⟩,⟨⟨(R u16 Z794 16),(R Z4542 u93 93),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1850,(R Z5513 u87 87),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6616,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3264,Z7261,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3569,Z7532,(R u65 Z29 65)⟩,⟨Z1296,(R Z4887 u72 72),Z1296,Z1296⟩,⟨Z2043,Z5759,Z2043,Z2043⟩,⟨Z2810,Z6857,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z237 65),Z3811,(R Z7688 u92 92),(R u65 Z237 65)⟩,⟨Z1423,(R (R Z5065 u14 14) u78 78),Z1423,Z1423⟩,⟨(R u107 Z2229 107),Z6072,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2973,(R Z6982 u92 92),Z2973,Z2973⟩⟩,⟨⟨Z509,(R (R Z4150 u14 14) u78 78),Z7786,Z509⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5169 u14 14) u78 78),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u48 (R u16 Z2451 16) 48),Z6418,(R u48 (R u16 Z2451 16) 48),(R u48 (R u16 Z2451 16) 48)⟩,⟨(R u109 Z3145 109),(R Z7118 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u84 Z924 84),Z4688,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1879,(R Z5550 u87 87),Z1879,Z1879⟩,⟨(R Z2650 u20 20),Z6696,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨(R u48 Z3281 48),Z7417,(R u48 Z3281 48),(R u48 Z3281 48)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7562,(R u65 Z62 65)⟩,⟨Z1317,(R (R Z4915 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u48 Z2060 48),Z5814,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2841,Z6887,Z2841,Z2841⟩⟩,⟨⟨Z320,Z3859,Z7711,Z320⟩,⟨Z1489,(R (R (R Z5112 u14 14) u78 78) u87 87),Z1489,Z1489⟩,⟨(R u43 Z2246 43),Z6140,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2993,(R Z7000 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u16 Z576 16),Z4202,Z7808,(R u16 Z576 16)⟩,⟨(R u88 Z1666 88),(R Z5223 u87 87),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2513 113),Z6504,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3195,Z7162,Z3195,Z3195⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4749 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1936 109),Z5595,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u84 Z2670 84),Z6727,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨(R Z3314 u112 112),(R Z7447 u92 92),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,(R Z7593 u92 92),(R u65 Z118 65)⟩,⟨Z1342,Z4982,Z1342,Z1342⟩,⟨(R Z2098 u72 72),Z5976,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2867,Z6935,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z364 16),Z3883,(R Z7740 u92 92),(R u16 Z364 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5130 u14 14) u78 78),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2309 45),Z6298,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3042 107),Z7016,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4422,Z7848,(R (R Z665 u78 78) u93 93)⟩,⟨Z1778,(R Z5261 u93 93),Z1778,Z1778⟩,⟨(R u49 Z2529 49),(R Z6562 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3232 u47 47),(R Z7238 u92 92),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨(R u22 Z1103 22),(R (R Z4770 u72 72) u87 87),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1975,Z5642,Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6787,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3357,Z7466,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3501,Z7496,(R u1 Z9 1)⟩,⟨(R Z1172 u24 24),(R Z4860 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2006,(R Z5716 u93 93),Z2006,Z2006⟩,⟨(R Z2784 u86 86),(R Z6839 u92 92),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R Z189 u72 72),Z3762,Z7617,(R Z189 u72 72)⟩,⟨Z1403,Z5051,Z1403,Z1403⟩,⟨Z2204,Z6032,Z2204,Z2204⟩,⟨(R u113 Z2934 113),Z6957,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z484 u14 14),Z4114,Z7773,(R Z484 u14 14)⟩,⟨Z1587,(R (R Z5154 u14 14) u78 78),Z1587,Z1587⟩,⟨(R u48 (R u45 Z2330 45) 48),Z6368,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨(R Z3101 u92 92),Z7078,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4576,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1858,(R (R Z5521 u87 87) u93 93),Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6650,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3268,Z7288,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,Z7536,(R u65 Z34 65)⟩,⟨(R Z1305 u93 93),(R Z4901 u72 72),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2048,Z5776,Z2048,Z2048⟩,⟨Z2818,Z6868,Z2818,Z2818⟩⟩,⟨⟨(R u22 Z263 22),Z3823,(R Z7693 u92 92),(R u22 Z263 22)⟩,⟨Z1432,(R (R Z5070 u14 14) u78 78),Z1432,Z1432⟩,⟨(R u107 Z2234 107),Z6086,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2979,Z6987,Z2979,Z2979⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4160 u14 14) u78 78),Z7790,(R u43 Z531 43)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5176 u14 14) u78 78),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2491 49),Z6428,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3173,(R Z7131 u92 92),Z3173,Z3173⟩⟩,⟨⟨(R Z957 u20 20),Z4724,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1885,(R Z5569 u87 87),Z1885,Z1885⟩,⟨(R Z2654 u20 20),Z6710,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3291,Z7421,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z7579,(R u65 Z66 65)⟩,⟨Z1321,(R (R Z4920 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u48 Z2064 48),Z5850,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z2846,Z6893,Z2846,Z2846⟩⟩,⟨⟨Z344,Z3866,Z7726,Z344⟩,⟨Z1520,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1520,Z1520⟩,⟨(R u43 Z2250 43),Z6160,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2997,Z7004,Z2997,Z2997⟩⟩,⟨⟨Z593,(R Z4370 u87 87),Z7822,Z593⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5228 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z6518,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3201,Z7193,Z3201,Z3201⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (R (R Z4755 u14 14) u72 72) u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1956,(R Z5604 u93 93),Z1956,Z1956⟩,⟨(R u84 Z2674 84),Z6735,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3318,(R Z7451 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,Z7597,(R u65 Z128 65)⟩,⟨Z1352,Z4994,Z1352,Z1352⟩,⟨Z2102,(R Z5990 u92 92),Z2102,Z2102⟩,⟨(R u88 Z2873 88),Z6939,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z376 u24 24),Z3890,(R Z7747 u92 92),(R Z376 u24 24)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z5136 u14 14) u78 78),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2313 109),(R Z6312 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,Z7020,Z3052,Z3052⟩⟩,⟨⟨Z761,Z4448,Z761,Z761⟩,⟨Z1782,Z5270,Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z6572,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3237 u47 47),Z7244,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u22 Z1113 22),(R Z4776 u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1981,Z5650,Z1981,Z1981⟩,⟨(R u22 Z2747 22),Z6797,(R u22 Z2747 22),(R u22 Z2747 22)⟩,⟨Z3382,Z7478,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,Z7500,(R u65 Z21 65)⟩,⟨Z1255,(R Z4868 u72 72),Z1255,Z1255⟩,⟨(R Z2020 u47 47),(R Z5734 u93 93),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2790,Z6848,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z206 1),Z3767,Z7623,(R u1 Z206 1)⟩,⟨(R Z1410 u92 92),Z5055,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2213 43),Z6046,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2958,Z6962,Z2958,Z2958⟩⟩,⟨⟨Z495,(R (R (R Z4134 u14 14) u78 78) u87 87),Z7777,Z495⟩,⟨Z1591,(R (R Z5158 u14 14) u78 78),Z1591,Z1591⟩,⟨(R u45 Z2335 45),Z6388,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3105,Z7089,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4586,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,(R (R Z5532 u87 87) u93 93),Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z6672,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u48 Z3272 48),(R Z7401 u92 92),(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3587,Z7545,(R u1 Z38 1)⟩,⟨Z1309,(R (R (R Z4907 u14 14) u78 78) u87 87),Z1309,Z1309⟩,⟨Z2052,Z5786,Z2052,Z2052⟩,⟨Z2830,Z6872,Z2830,Z2830⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3830,Z7697,(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1438 u20 20),(R (R (R Z5103 u14 14) u78 78) u87 87),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R u107 Z2238 107),Z6100,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2985,(R Z6992 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4174 u14 14) u78 78),Z7794,(R u107 Z548 107)⟩,⟨(R u16 Z1637 16),(R (R Z5181 u14 14) u78 78),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3181,Z7139,Z3181,Z3181⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4737 u72 72) u87 87),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1889,(R Z5581 u87 87),Z1889,Z1889⟩,⟨Z2662,Z6717,Z2662,Z2662⟩,⟨Z3297,Z7436,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,Z7584,(R u65 Z70 65)⟩,⟨Z1325,Z4934,Z1325,Z1325⟩,⟨Z2068,Z5869,Z2068,Z2068⟩,⟨Z2854,Z6902,Z2854,Z2854⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3875,Z7732,(R (R Z350 u72 72) u87 87)⟩,⟨Z1526,(R (R Z5121 u14 14) u78 78),Z1526,Z1526⟩,⟨(R u107 Z2272 107),Z6182,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3009 43),Z7008,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4383 u87 87),Z7833,(R (R Z614 u80 80) u92 92)⟩,⟨Z1754,(R Z5234 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R Z6534 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3205,Z7200,Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z4759 u14 14) u72 72) u78 78),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1962,Z5621,Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6749,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3324,Z7455,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3712,Z7601,(R Z162 u20 20)⟩,⟨(R Z1356 u92 92),(R Z5004 u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5998,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2880,Z6943,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z3994 u72 72) u87 87),(R Z7755 u92 92),(R u1 Z423 1)⟩,⟨Z1575,(R (R (R Z5140 u14 14) u78 78) u93 93),Z1575,Z1575⟩,⟨(R u109 Z2317 109),Z6328,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,Z7024,Z3067,Z3067⟩⟩,⟨⟨(R Z773 u80 80),Z4476,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u107 Z1818 107),Z5300,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z6586,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3246,(R Z7249 u92 92),Z3246,Z3246⟩⟩,⟨⟨Z1159,(R (R Z4814 u72 72) u87 87),Z1159,Z1159⟩,⟨Z1985,Z5665,Z1985,Z1985⟩,⟨(R u22 Z2754 22),(R Z6808 u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3413,Z7482,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7522 u92 92),(R u65 Z25 65)⟩,⟨Z1276,(R Z4875 u72 72),Z1276,Z1276⟩,⟨Z2032,(R Z5751 u93 93),Z2032,Z2032⟩,⟨Z2797,Z6852,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z227 65),Z3795,Z7628,(R u65 Z227 65)⟩,⟨Z1416,(R (R Z5061 u14 14) u78 78),Z1416,Z1416⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6064 u92 92),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2968,Z6966,Z2968,Z2968⟩⟩,⟨⟨Z505,(R (R Z4142 u14 14) u78 78),Z7781,Z505⟩,⟨Z1604,(R (R Z5163 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u109 Z2363 109),(R Z6410 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3134 109),Z7102,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4636,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R (R Z5541 u87 87) u93 93),Z1875,Z1875⟩,⟨Z2626,Z6682,Z2626,Z2626⟩,⟨(R u48 Z3276 48),(R Z7413 u92 92),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,Z7553,(R u1 Z42 1)⟩,⟨Z1313,(R (R Z4911 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2056,Z5792,Z2056,Z2056⟩,⟨(R Z2837 u87 87),Z6879,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z300,Z3847,Z7703,Z300⟩,⟨Z1471,(R (R (R Z5107 u14 14) u78 78) u87 87),Z1471,Z1471⟩,⟨Z2242,Z6120,Z2242,Z2242⟩,⟨Z2989,(R Z6996 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4182 u14 14) u78 78),Z7799,(R u107 Z557 107)⟩,⟨(R Z1647 u24 24),(R (R Z5189 u14 14) u78 78),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2509 113),Z6446,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3186,Z7144,Z3186,Z3186⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z4742 u72 72),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u109 Z1924 109),(R Z5585 u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,Z6723,Z2666,Z2666⟩,⟨Z3305,Z7442,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R Z7589 u92 92),(R u1 Z89 1)⟩,⟨Z1338,(R (R Z4968 u87 87) u93 93),Z1338,Z1338⟩,⟨Z2081,Z5954,Z2081,Z2081⟩,⟨(R Z2863 u24 24),Z6913,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z357,Z3879,(R Z7736 u92 92),Z357⟩,⟨(R u22 Z1534 22),(R (R Z5126 u14 14) u78 78),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R Z2294 u112 112),Z6214,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u107 Z3033 107),Z7012,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z618,(R Z4414 u87 87),Z7841,Z618⟩,⟨Z1771,Z5250,Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R Z6546 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3209,(R Z7217 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z4764 u14 14) u72 72) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1967,Z5628,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z6760,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3341,Z7459,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3722,Z7605,(R Z167 u20 20)⟩,⟨Z1361,Z5018,Z1361,Z1361⟩,⟨Z2175,Z6005,Z2175,Z2175⟩,⟨(R u88 Z2885 88),(R Z6949 u92 92),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4020 u72 72),(R Z7763 u92 92),(R u65 Z446 65)⟩,⟨Z1579,(R (R (R Z5145 u14 14) u78 78) u93 93),Z1579,Z1579⟩,⟨(R u109 Z2322 109),Z6344,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3075,Z7030,Z3075,Z3075⟩⟩,⟨⟨(R u16 Z782 16),(R Z4524 u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1833,Z5310,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6596,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3260,(R Z7255 u92 92),Z3260,Z3260⟩⟩,⟨⟨Z1163,(R (R Z4820 u72 72) u87 87),Z1163,Z1163⟩,⟨Z1989,Z5686,Z1989,Z1989⟩,⟨Z2768,Z6812,Z2768,Z2768⟩,⟨Z3472,Z7487,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,Z7493,(R u1 Z4 1)⟩,⟨Z1168,(R Z4834 u72 72),Z1168,Z1168⟩,⟨Z1994,(R Z5711 u93 93),Z1994,Z1994⟩,⟨Z2781,Z6830,Z2781,Z2781⟩⟩,⟨⟨Z182,Z3759,Z7610,Z182⟩,⟨Z1371,Z5034,Z1371,Z1371⟩,⟨Z2201,Z6014,Z2201,Z2201⟩,⟨(R u49 Z2902 49),Z6954,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z475,(R (R Z4052 u14 14) u78 78),Z7770,Z475⟩,⟨Z1584,(R (R Z5150 u14 14) u78 78),Z1584,Z1584⟩,⟨(R u109 Z2327 109),(R Z6362 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3092,Z7036,Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R Z4544 u93 93),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1851,(R Z5515 u87 87),Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6620,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3265,Z7262,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7533,(R u65 Z30 65)⟩,⟨(R Z1301 u93 93),(R Z4898 u72 72),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2044,Z5760,Z2044,Z2044⟩,⟨Z2813,Z6859,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R Z7689 u92 92),(R u65 Z239 65)⟩,⟨Z1425,(R (R Z5066 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u107 Z2230 107),Z6074,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2975,Z6983,Z2975,Z2975⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4152 u14 14) u78 78),Z7787,(R Z510 u78 78)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5171 u14 14) u78 78),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u48 (R u16 Z2455 16) 48),Z6420,(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3158,Z7119,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z925 84),Z4712,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1881,(R Z5552 u87 87),Z1881,Z1881⟩,⟨(R Z2651 u20 20),Z6698,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨(R u48 Z3283 48),Z7418,(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7563,(R u65 Z63 65)⟩,⟨Z1318,(R (R Z4917 u14 14) u78 78),Z1318,Z1318⟩,⟨Z2061,Z5816,Z2061,Z2061⟩,⟨Z2842,Z6888,Z2842,Z2842⟩⟩,⟨⟨Z321,Z3860,Z7719,Z321⟩,⟨Z1490,(R (R (R Z5113 u14 14) u78 78) u87 87),Z1490,Z1490⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6148,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z2994,Z7001,Z2994,Z2994⟩⟩,⟨⟨(R u16 Z577 16),Z4206,Z7813,(R u16 Z577 16)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5224 u87 87) u93 93),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2514 113),Z6506,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3196,Z7189,Z3196,Z3196⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z4750 u72 72),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1943,(R Z5599 u93 93),Z1943,Z1943⟩,⟨Z2671,Z6728,Z2671,Z2671⟩,⟨(R Z3315 u112 112),(R Z7448 u92 92),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R Z7594 u92 92),(R u65 Z125 65)⟩,⟨Z1343,Z4988,Z1343,Z1343⟩,⟨(R (R Z2099 u72 72) u112 112),Z5978,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2868,(R Z6936 u92 92),Z2868,Z2868⟩⟩,⟨⟨Z366,Z3884,(R Z7742 u92 92),Z366⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5132 u14 14) u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2310 45),Z6300,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3044 107),Z7017,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z724,Z4424,Z7851,Z724⟩,⟨Z1779,(R Z5264 u93 93),Z1779,Z1779⟩,⟨(R u49 Z2530 49),(R Z6564 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3234 u47 47),Z7239,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R u22 Z1104 22),(R Z4771 u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1976,Z5647,Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z6789,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3359,Z7467,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7497,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4864 u72 72),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2009,(R Z5718 u93 93),Z2009,Z2009⟩,⟨(R Z2785 u86 86),(R Z6842 u92 92),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z194,Z3763,Z7619,Z194⟩,⟨(R Z1407 u92 92),Z5052,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2205,Z6034,Z2205,Z2205⟩,⟨(R u113 Z2937 113),Z6958,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z485 u14 14),Z4116,Z7774,(R Z485 u14 14)⟩,⟨Z1588,(R (R Z5155 u14 14) u78 78),Z1588,Z1588⟩,⟨(R u48 (R u45 Z2331 45) 48),Z6382,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨(R Z3102 u92 92),Z7079,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4580,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1859,(R Z5522 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6656,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3269,Z7289,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z7538,Z35⟩,⟨(R Z1306 u93 93),(R Z4902 u72 72),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2049,Z5783,Z2049,Z2049⟩,⟨Z2819,Z6869,Z2819,Z2819⟩⟩,⟨⟨(R Z269 u14 14),Z3825,(R Z7694 u92 92),(R Z269 u14 14)⟩,⟨(R Z1434 u20 20),(R (R Z5071 u14 14) u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2235 107),Z6088,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2982,Z6988,Z2982,Z2982⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4164 u14 14) u78 78),Z7791,(R u107 Z542 107)⟩,⟨Z1625,(R (R Z5177 u14 14) u78 78),Z1625,Z1625⟩,⟨(R u49 Z2496 49),Z6430,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3176,(R Z7133 u92 92),Z3176,Z3176⟩⟩,⟨⟨(R Z958 u20 20),Z4728,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1886,(R Z5570 u87 87),Z1886,Z1886⟩,⟨Z2659,Z6712,Z2659,Z2659⟩,⟨Z3292,Z7422,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7580,(R u65 Z67 65)⟩,⟨Z1322,(R Z4923 u87 87),Z1322,Z1322⟩,⟨Z2065,Z5852,Z2065,Z2065⟩,⟨Z2848,Z6897,Z2848,Z2848⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3868,Z7728,(R (R Z347 u72 72) u87 87)⟩,⟨(R u22 Z1521 22),(R (R Z5117 u14 14) u78 78),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2252 43),Z6168,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2998,Z7005,Z2998,Z2998⟩⟩,⟨⟨Z606,(R Z4372 u87 87),Z7828,Z606⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5231 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z6526,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3202,Z7194,Z3202,Z3202⟩⟩,⟨⟨Z1042,(R (R (R Z4756 u14 14) u72 72) u78 78),Z1042,Z1042⟩,⟨Z1959,(R Z5605 u93 93),Z1959,Z1959⟩,⟨Z2675,Z6739,Z2675,Z2675⟩,⟨Z3319,(R Z7452 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,Z7598,(R u65 Z130 65)⟩,⟨Z1353,Z4998,Z1353,Z1353⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5992 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2875 88),Z6940,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z406,(R (R (R Z3978 u14 14) u72 72) u78 78),(R Z7748 u92 92),Z406⟩,⟨Z1572,(R (R Z5137 u14 14) u78 78),Z1572,Z1572⟩,⟨(R u109 Z2314 109),Z6314,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3056,Z7021,Z3056,Z3056⟩⟩,⟨⟨Z764,Z4460,Z764,Z764⟩,⟨Z1784,Z5276,Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z6574,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3238,Z7246,Z3238,Z3238⟩⟩,⟨⟨(R u22 Z1114 22),(R Z4777 u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1982,(R Z5655 u93 93),Z1982,Z1982⟩,⟨Z2748,Z6800,Z2748,Z2748⟩,⟨Z3388,Z7479,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R Z7512 u92 92),(R u65 Z22 65)⟩,⟨Z1267,(R Z4869 u72 72),Z1267,Z1267⟩,⟨(R Z2021 u47 47),(R Z5747 u93 93),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2791,Z6849,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z221 65),Z3774,Z7625,(R u65 Z221 65)⟩,⟨(R Z1411 u92 92),Z5056,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2214 43),Z6050,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2959,Z6963,Z2959,Z2959⟩⟩,⟨⟨Z499,(R (R (R Z4136 u14 14) u78 78) u87 87),Z7778,Z499⟩,⟨Z1592,(R (R Z5159 u14 14) u78 78),Z1592,Z1592⟩,⟨(R u45 Z2337 45),Z6392,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3108 45),Z7091,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4588,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R (R Z5533 u87 87) u93 93),Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3273,Z7402,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7546,(R u1 Z39 1)⟩,⟨Z1310,(R (R Z4908 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2053,Z5787,Z2053,Z2053⟩,⟨Z2834,Z6873,Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3831,Z7699,(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R Z1439 u20 20),(R (R (R (R Z5104 u14 14) u78 78) u87 87) u93 93),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u107 Z2239 107),Z6112,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2986,(R Z6993 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4176 u14 14) u78 78),Z7795,(R u107 Z551 107)⟩,⟨Z1638,(R (R Z5182 u14 14) u78 78),Z1638,Z1638⟩,⟨(R u113 Z2506 113),Z6438,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3182,Z7140,Z3182,Z3182⟩⟩,⟨⟨(R u84 Z971 84),(R Z4739 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1890,(R Z5582 u87 87),Z1890,Z1890⟩,⟨(R u84 Z2663 84),Z6718,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3299,Z7438,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z7586,(R u65 Z71 65)⟩,⟨Z1326,Z4936,Z1326,Z1326⟩,⟨(R u48 Z2069 48),Z5870,(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨Z2857,(R Z6907 u92 92),Z2857,Z2857⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3876,(R Z7733 u92 92),(R (R Z351 u72 72) u87 87)⟩,⟨(R u22 Z1528 22),(R (R Z5123 u14 14) u78 78),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u107 Z2276 107),(R Z6194 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3018 43),Z7009,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4406 u87 87),Z7835,(R Z615 u92 92)⟩,⟨Z1755,(R Z5247 u93 93),Z1755,Z1755⟩,⟨Z2522,(R Z6536 u92 92),Z2522,Z2522⟩,⟨Z3206,Z7201,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z4760 u14 14) u72 72) u78 78),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1964,Z5622,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z6751,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3326,Z7456,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3713,Z7602,(R Z164 u20 20)⟩,⟨(R Z1357 u92 92),(R Z5008 u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6000,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2881 88),Z6944,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3998 u72 72),(R Z7757 u92 92),(R u65 Z437 65)⟩,⟨Z1576,(R (R (R Z5141 u14 14) u78 78) u93 93),Z1576,Z1576⟩,⟨(R u109 Z2319 109),Z6334,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3068,Z7026,Z3068,Z3068⟩⟩,⟨⟨(R Z774 u80 80),Z4502,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u107 Z1819 107),Z5301,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z6588,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3252,(R Z7250 u92 92),Z3252,Z3252⟩⟩,⟨⟨Z1160,(R (R (R Z4815 u72 72) u87 87) u93 93),Z1160,Z1160⟩,⟨Z1986,Z5672,Z1986,Z1986⟩,⟨Z2755,Z6809,Z2755,Z2755⟩,⟨Z3417,Z7483,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R Z7527 u92 92),(R u65 Z26 65)⟩,⟨Z1278,(R Z4876 u72 72),Z1278,Z1278⟩,⟨Z2035,Z5754,Z2035,Z2035⟩,⟨Z2807,Z6853,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z231 65),Z3797,Z7629,(R u65 Z231 65)⟩,⟨Z1417,(R (R (R Z5062 u14 14) u78 78) u93 93),Z1417,Z1417⟩,⟨(R u107 Z2226 107),Z6066,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2970,Z6967,Z2970,Z2970⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4144 u14 14) u78 78),Z7782,(R Z506 u78 78)⟩,⟨Z1605,(R (R Z5164 u14 14) u78 78),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6412 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3137 109),Z7103,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z883,Z4640,Z883,Z883⟩,⟨Z1876,(R Z5544 u87 87),Z1876,Z1876⟩,⟨Z2628,Z6686,Z2628,Z2628⟩,⟨Z3277,Z7414,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,Z7555,(R u1 Z43 1)⟩,⟨Z1314,(R (R Z4912 u14 14) u78 78),Z1314,Z1314⟩,⟨(R u48 Z2057 48),Z5798,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨(R Z2838 u87 87),Z6880,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z308,Z3848,Z7704,Z308⟩,⟨Z1477,(R (R (R Z5108 u14 14) u78 78) u87 87),Z1477,Z1477⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6132 u92 92),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z2990,(R Z6997 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4184 u14 14) u78 78),Z7801,(R u107 Z558 107)⟩,⟨(R u88 Z1653 88),(R (R Z5190 u14 14) u78 78),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2510 113),Z6448,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3189,Z7152,Z3189,Z3189⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4744 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1925 109),(R Z5586 u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2667 84),Z6724,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3308,Z7443,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R Z7590 u92 92),(R u1 Z91 1)⟩,⟨Z1339,(R Z4969 u87 87),Z1339,Z1339⟩,⟨Z2087,Z5956,Z2087,Z2087⟩,⟨(R Z2864 u24 24),Z6915,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z358 16),Z3880,(R Z7737 u92 92),(R u16 Z358 16)⟩,⟨(R u22 Z1537 22),(R (R (R Z5127 u14 14) u78 78) u93 93),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2299 45),Z6218,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3035 107),Z7013,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4416 u87 87),Z7842,(R u45 Z634 45)⟩,⟨Z1773,Z5251,Z1773,Z1773⟩,⟨(R u49 Z2526 49),(R Z6548 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3210,Z7218,Z3210,Z3210⟩⟩,⟨⟨(R u22 Z1100 22),(R (R (R Z4765 u14 14) u72 72) u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1969,Z5629,Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z6763,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3351,Z7460,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3735,Z7606,(R u84 Z175 84)⟩,⟨Z1362,Z5021,Z1362,Z1362⟩,⟨Z2176,Z6006,Z2176,Z2176⟩,⟨(R u88 Z2886 88),Z6950,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4034 u72 72),(R Z7764 u92 92),(R u65 Z449 65)⟩,⟨Z1580,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1580,Z1580⟩,⟨(R u109 Z2323 109),Z6346,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3077,Z7031,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z4532 u93 93),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1837,Z5311,Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6598,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3261,(R Z7256 u92 92),Z3261,Z3261⟩⟩,⟨⟨Z1164,(R (R Z4822 u72 72) u87 87),Z1164,Z1164⟩,⟨Z1990,Z5690,Z1990,Z1990⟩,⟨Z2771,Z6813,Z2771,Z2771⟩,⟨Z3488,Z7488,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z7494,(R u1 Z5 1)⟩,⟨(R Z1170 u24 24),(R (R Z4856 u72 72) u93 93),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1995,(R Z5714 u93 93),Z1995,Z1995⟩,⟨(R Z2782 u86 86),Z6833,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u84 Z183 84),Z3760,Z7611,(R u84 Z183 84)⟩,⟨Z1383,Z5038,Z1383,Z1383⟩,⟨Z2202,Z6022,Z2202,Z2202⟩,⟨(R u113 Z2924 113),Z6955,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z480 u14 14),Z4106,Z7771,(R Z480 u14 14)⟩,⟨Z1585,(R (R Z5151 u14 14) u78 78),Z1585,Z1585⟩,⟨(R u109 Z2328 109),(R Z6364 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3099,Z7069,Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z4550 u93 93),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1853,(R Z5517 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z6628,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3266,Z7263,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7534,(R u65 Z31 65)⟩,⟨(R Z1302 u93 93),(R Z4899 u72 72),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2046,Z5771,Z2046,Z2046⟩,⟨Z2815,Z6863,Z2815,Z2815⟩⟩,⟨⟨Z244,Z3818,(R Z7691 u92 92),Z244⟩,⟨Z1426,(R (R Z5067 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u107 Z2232 107),Z6080,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2976,Z6984,Z2976,Z2976⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4154 u14 14) u78 78),Z7788,(R Z511 u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5172 u14 14) u78 78),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u48 (R Z2456 u47 47) 48),Z6422,(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨Z3169,Z7122,Z3169,Z3169⟩⟩,⟨⟨(R Z934 u86 86),Z4716,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1882,(R Z5562 u87 87),Z1882,Z1882⟩,⟨(R Z2652 u20 20),Z6700,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨(R u48 Z3284 48),Z7419,(R u48 Z3284 48),(R u48 Z3284 48)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7564,(R u65 Z64 65)⟩,⟨Z1319,(R (R Z4918 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2062,Z5819,Z2062,Z2062⟩,⟨Z2843,(R Z6891 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z323,Z3861,Z7722,Z323⟩,⟨Z1491,(R (R (R Z5114 u14 14) u78 78) u87 87),Z1491,Z1491⟩,⟨(R u48 (R u43 Z2248 43) 48),Z6152,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z2995,Z7002,Z2995,Z2995⟩⟩,⟨⟨Z579,Z4208,Z7815,Z579⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5225 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),Z6510,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3197,Z7191,Z3197,Z3197⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z4751 u14 14) u72 72) u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1950,(R Z5600 u93 93),Z1950,Z1950⟩,⟨(R u84 Z2672 84),Z6729,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨(R Z3316 u112 112),(R Z7449 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z7595 u92 92),(R u65 Z126 65)⟩,⟨Z1350,(R Z4991 u93 93),Z1350,Z1350⟩,⟨(R (R Z2100 u72 72) u112 112),Z5980,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2869,Z6937,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z368 16),Z3885,(R Z7744 u92 92),(R u16 Z368 16)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R Z5134 u14 14) u78 78),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2311 45),Z6306,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3045 107),Z7018,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4426 u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1780,(R Z5265 u93 93),Z1780,Z1780⟩,⟨(R u49 Z2531 49),(R Z6566 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3235 u47 47),Z7240,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R u22 Z1105 22),(R Z4772 u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1979,Z5648,Z1979,Z1979⟩,⟨Z2731,Z6792,Z2731,Z2731⟩,⟨Z3373,Z7475,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7498,(R u65 Z19 65)⟩,⟨(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88),(R Z4865 u72 72),(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88),(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88)⟩,⟨(R Z2017 u47 47),(R Z5721 u93 93),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2786 u86 86),(R Z6844 u92 92),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,Z7620,(R u1 Z195 1)⟩,⟨(R Z1408 u92 92),Z5053,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2206,Z6042,Z2206,Z2206⟩,⟨Z2942,Z6960,Z2942,Z2942⟩⟩,⟨⟨Z488,(R (R Z4122 u14 14) u78 78),Z7775,Z488⟩,⟨Z1589,(R (R Z5156 u14 14) u78 78),Z1589,Z1589⟩,⟨(R u48 (R u45 Z2332 45) 48),Z6384,(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨(R Z3103 u92 92),Z7082,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4582,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,(R Z5529 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z6660,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R u48 Z3270 48),Z7292,(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,Z7540,(R u1 Z36 1)⟩,⟨Z1307,(R Z4903 u72 72),Z1307,Z1307⟩,⟨Z2050,Z5784,Z2050,Z2050⟩,⟨Z2821,Z6870,Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3826,(R Z7695 u92 92),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1435 u20 20),(R (R Z5072 u14 14) u78 78),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2236 107),Z6094,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2983,Z6990,Z2983,Z2983⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4166 u14 14) u78 78),Z7792,(R u107 Z545 107)⟩,⟨Z1626,(R (R Z5179 u14 14) u78 78),Z1626,Z1626⟩,⟨(R u49 Z2499 49),Z6432,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3179,Z7137,Z3179,Z3179⟩⟩,⟨⟨(R Z959 u20 20),Z4732,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1887,(R Z5571 u87 87),Z1887,Z1887⟩,⟨Z2660,Z6713,Z2660,Z2660⟩,⟨Z3294,(R Z7434 u92 92),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7582,(R u65 Z68 65)⟩,⟨Z1323,(R Z4926 u93 93),Z1323,Z1323⟩,⟨(R u48 Z2066 48),Z5857,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2851,Z6898,Z2851,Z2851⟩⟩,⟨⟨(R Z348 u72 72),Z3873,Z7729,(R Z348 u72 72)⟩,⟨Z1523,(R (R Z5118 u14 14) u78 78),Z1523,Z1523⟩,⟨(R u107 Z2270 107),Z6176,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,Z7006,Z2999,Z2999⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4378 u87 87) u93 93),Z7829,(R (R Z612 u80 80) u92 92)⟩,⟨Z1731,(R Z5232 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z6528,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3203,Z7196,Z3203,Z3203⟩⟩,⟨⟨(R u22 Z1044 22),(R (R (R (R Z4757 u14 14) u72 72) u78 78) u93 93),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1960,Z5617,Z1960,Z1960⟩,⟨Z2681,Z6742,Z2681,Z2681⟩,⟨Z3320,Z7453,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z7599,Z139⟩,⟨(R Z1354 u92 92),Z4999,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5994,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2876 88),Z6941,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z3979 u14 14) u72 72) u78 78),(R Z7750 u92 92),(R u1 Z414 1)⟩,⟨Z1573,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1573,Z1573⟩,⟨(R u109 Z2315 109),Z6316,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3063,Z7022,Z3063,Z3063⟩⟩,⟨⟨Z767,Z4464,Z767,Z767⟩,⟨(R u43 Z1789 43),Z5288,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z6580,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3239,Z7247,Z3239,Z3239⟩⟩,⟨⟨(R u22 Z1115 22),(R Z4781 u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1983,(R Z5660 u93 93),Z1983,Z1983⟩,⟨(R u22 Z2749 22),Z6802,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3399,Z7480,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7513,(R u65 Z23 65)⟩,⟨Z1273,(R Z4872 u72 72),Z1273,Z1273⟩,⟨Z2026,(R Z5749 u93 93),Z2026,Z2026⟩,⟨Z2795,Z6850,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z225 65),Z3793,Z7626,(R u65 Z225 65)⟩,⟨Z1412,(R (R (R Z5059 u14 14) u78 78) u87 87),Z1412,Z1412⟩,⟨(R u43 Z2222 43),Z6058,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2962,Z6964,Z2962,Z2962⟩⟩,⟨⟨Z500,(R (R Z4138 u14 14) u78 78),Z7779,Z500⟩,⟨Z1593,(R (R Z5161 u14 14) u78 78),Z1593,Z1593⟩,⟨(R u109 Z2360 109),Z6400,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3115 45),(R Z7097 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4612,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1867,(R (R Z5535 u87 87) u93 93),Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u48 Z3274 48),Z7410,(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z7548,(R u1 Z40 1)⟩,⟨Z1311,(R (R Z4909 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u48 Z2054 48),Z5788,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨(R Z2835 u87 87),Z6874,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3842,Z7701,(R (R Z298 u78 78) u86 86)⟩,⟨Z1467,(R (R (R Z5105 u14 14) u78 78) u87 87),Z1467,Z1467⟩,⟨(R u107 Z2240 107),Z6116,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2987,(R Z6994 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4178 u14 14) u78 78),Z7796,(R u107 Z554 107)⟩,⟨(R u16 Z1641 16),(R (R Z5187 u14 14) u78 78),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2507 113),Z6440,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3184,Z7141,Z3184,Z3184⟩⟩,⟨⟨Z982,(R (R Z4740 u72 72) u93 93),Z982,Z982⟩,⟨(R u45 Z1892 45),(R Z5583 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2664 84),(R Z6721 u92 92),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3301,Z7440,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z87,Z3637,Z7587,Z87⟩,⟨Z1327,(R Z4966 u87 87),Z1327,Z1327⟩,⟨Z2076,Z5871,Z2076,Z2076⟩,⟨Z2861,Z6908,Z2861,Z2861⟩⟩,⟨⟨Z354,Z3877,(R Z7734 u92 92),Z354⟩,⟨(R u22 Z1530 22),(R (R Z5124 u14 14) u78 78),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u107 Z2277 107),Z6198,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3028 107),Z7010,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4410 u87 87),Z7836,(R (R Z616 u80 80) u92 92)⟩,⟨Z1756,Z5248,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z6538 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3207,Z7206,Z3207,Z3207⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z4761 u14 14) u72 72) u78 78),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1965,Z5624,Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z6755,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3328,Z7457,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3716,Z7603,(R Z165 u20 20)⟩,⟨(R Z1359 u92 92),(R Z5009 u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2155,Z6002,Z2155,Z2155⟩,⟨(R u88 Z2882 88),Z6945,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4004 u72 72),(R Z7758 u92 92),(R u65 Z440 65)⟩,⟨Z1577,(R (R (R Z5142 u14 14) u78 78) u93 93),Z1577,Z1577⟩,⟨(R u109 Z2320 109),Z6336,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3070,Z7027,Z3070,Z3070⟩⟩,⟨⟨(R Z775 u80 80),Z4504,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u107 Z1827 107),Z5307,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z6592,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3255,(R Z7251 u92 92),Z3255,Z3255⟩⟩,⟨⟨Z1161,(R (R Z4817 u72 72) u87 87),Z1161,Z1161⟩,⟨Z1987,Z5678,Z1987,Z1987⟩,⟨Z2762,Z6810,Z2762,Z2762⟩,⟨Z3418,Z7484,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R Z7530 u92 92),(R u65 Z27 65)⟩,⟨Z1283,(R Z4879 u72 72),Z1283,Z1283⟩,⟨Z2038,Z5757,Z2038,Z2038⟩,⟨Z2808,Z6854,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z232 65),Z3799,Z7631,(R u65 Z232 65)⟩,⟨Z1419,(R (R Z5063 u14 14) u78 78),Z1419,Z1419⟩,⟨(R u107 Z2227 107),Z6068,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2971,Z6968,Z2971,Z2971⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4146 u14 14) u78 78) u93 93),Z7783,(R Z507 u78 78)⟩,⟨Z1608,(R (R Z5166 u14 14) u78 78),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6414,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3139 109),Z7104,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z907 u20 20),Z4644,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1877,(R Z5548 u87 87),Z1877,Z1877⟩,⟨Z2645,Z6692,Z2645,Z2645⟩,⟨(R u48 Z3278 48),Z7415,(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3599,Z7556,(R u1 Z44 1)⟩,⟨Z1315,(R (R Z4913 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u48 Z2058 48),Z5811,(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨(R Z2839 u87 87),Z6883,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z309,Z3854,Z7706,Z309⟩,⟨Z1487,(R (R (R Z5109 u14 14) u78 78) u87 87),Z1487,Z1487⟩,⟨(R u43 Z2244 43),Z6134,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2991,(R Z6998 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z559,(R (R Z4186 u14 14) u78 78),Z7804,Z559⟩,⟨Z1655,(R (R Z5191 u14 14) u78 78),Z1655,Z1655⟩,⟨(R u113 Z2511 113),(R Z6496 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3191,Z7158,Z3191,Z3191⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z4747 u72 72),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u109 Z1930 109),(R Z5587 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2668,Z6725,Z2668,Z2668⟩,⟨(R Z3311 u112 112),(R Z7444 u92 92),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R Z7591 u92 92),(R u1 Z100 1)⟩,⟨Z1340,(R Z4976 u87 87),Z1340,Z1340⟩,⟨(R Z2096 u112 112),Z5962,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2865 u24 24),Z6916,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z360,Z3881,(R Z7738 u92 92),Z360⟩,⟨(R Z1542 u14 14),(R (R Z5128 u14 14) u78 78),(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨(R u45 Z2300 45),Z6226,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),Z7014,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4418 u87 87),Z7844,(R u109 Z657 109)⟩,⟨Z1774,Z5257,Z1774,Z1774⟩,⟨(R u49 Z2527 49),(R Z6550 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3211,Z7220,Z3211,Z3211⟩⟩,⟨⟨(R u22 Z1101 22),(R (R (R Z4766 u14 14) u72 72) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1972,Z5631,Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6780,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3352,Z7464,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z176,Z3737,Z7607,Z176⟩,⟨Z1365,Z5022,Z1365,Z1365⟩,⟨Z2177,Z6008,Z2177,Z2177⟩,⟨Z2887,Z6951,Z2887,Z2887⟩⟩,⟨⟨Z455,(R Z4036 u72 72),(R Z7765 u92 92),Z455⟩,⟨Z1581,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1581,Z1581⟩,⟨(R u109 Z2324 109),Z6348,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3078,Z7032,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z4538 u93 93),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1840,(R Z5509 u87 87),Z1840,Z1840⟩,⟨Z2575,Z6600,Z2575,Z2575⟩,⟨Z3262,Z7257,Z3262,Z3262⟩⟩,⟨⟨Z1165,(R (R Z4823 u72 72) u87 87),Z1165,Z1165⟩,⟨Z1991,Z5705,Z1991,Z1991⟩,⟨Z2772,Z6814,Z2772,Z2772⟩,⟨Z3489,Z7490,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,Z7495,(R u1 Z8 1)⟩,⟨(R Z1171 u24 24),(R Z4859 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1996,(R Z5715 u93 93),Z1996,Z1996⟩,⟨(R Z2783 u86 86),Z6835,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u84 Z187 84),Z3761,Z7616,(R u84 Z187 84)⟩,⟨Z1397,Z5044,Z1397,Z1397⟩,⟨Z2203,Z6028,Z2203,Z2203⟩,⟨(R u113 Z2928 113),Z6956,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,Z4108,Z7772,Z483⟩,⟨Z1586,(R (R Z5153 u14 14) u78 78),Z1586,Z1586⟩,⟨Z2329,Z6366,Z2329,Z2329⟩,⟨(R Z3100 u92 92),Z7073,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z4563,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1856,(R Z5518 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6638,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u48 Z3267 48),Z7264,(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7535,(R u65 Z32 65)⟩,⟨Z1304,(R Z4900 u72 72),Z1304,Z1304⟩,⟨Z2047,Z5773,Z2047,Z2047⟩,⟨Z2816,Z6866,Z2816,Z2816⟩⟩,⟨⟨Z247,Z3821,(R Z7692 u92 92),Z247⟩,⟨Z1429,(R (R Z5069 u14 14) u78 78),Z1429,Z1429⟩,⟨(R u107 Z2233 107),Z6082,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2978,Z6986,Z2978,Z2978⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4156 u14 14) u78 78),Z7789,(R u43 Z522 43)⟩,⟨(R Z1623 u87 87),(R (R Z5174 u14 14) u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2490 49),Z6426,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3171,(R Z7128 u92 92),Z3171,Z3171⟩⟩,⟨⟨Z936,Z4720,Z936,Z936⟩,⟨Z1884,(R Z5568 u87 87),Z1884,Z1884⟩,⟨(R Z2653 u20 20),Z6708,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3286,Z7420,Z3286,Z3286⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z7578 u92 92),(R u65 Z65 65)⟩,⟨Z1320,(R (R Z4919 u14 14) u78 78),Z1320,Z1320⟩,⟨(R u48 Z2063 48),Z5847,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2845,Z6892,Z2845,Z2845⟩⟩,⟨⟨Z341,Z3863,Z7725,Z341⟩,⟨Z1519,(R (R Z5115 u14 14) u78 78),Z1519,Z1519⟩,⟨(R u48 (R u43 Z2249 43) 48),Z6156,(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z2996,Z7003,Z2996,Z2996⟩⟩,⟨⟨(R u16 Z582 16),Z4216,Z7819,(R u16 Z582 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5226 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6514,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3198,(R Z7192 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R (R (R Z4754 u14 14) u72 72) u78 78) u87 87),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1955,(R Z5602 u93 93),Z1955,Z1955⟩,⟨(R u84 Z2673 84),Z6730,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3317,(R Z7450 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R Z7596 u92 92),(R u65 Z127 65)⟩,⟨Z1351,Z4993,Z1351,Z1351⟩,⟨(R (R Z2101 u72 72) u112 112),Z5986,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u88 Z2870 88),Z6938,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z371 16),Z3886,(R Z7746 u92 92),(R u16 Z371 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z5135 u14 14) u78 78),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6308,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3047,Z7019,Z3047,Z3047⟩⟩,⟨⟨(R Z750 u47 47),(R Z4428 u93 93),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1781,(R Z5267 u93 93),Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R Z6568 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3236 u47 47),Z7242,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨(R u22 Z1112 22),(R (R Z4773 u72 72) u93 93),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1980,Z5649,Z1980,Z1980⟩,⟨Z2734,Z6793,Z2734,Z2734⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7499,(R u65 Z20 65)⟩,⟨Z1254,(R Z4866 u72 72),Z1254,Z1254⟩,⟨(R Z2018 u47 47),(R Z5722 u93 93),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2787,(R Z6847 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z200 1),Z3765,Z7622,(R u1 Z200 1)⟩,⟨(R Z1409 u92 92),Z5054,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2212 43),Z6044,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R Z6961 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z489,(R (R Z4124 u14 14) u78 78),Z7776,Z489⟩,⟨Z1590,(R (R Z5157 u14 14) u78 78),Z1590,Z1590⟩,⟨(R u45 Z2334 45),Z6386,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3104 u92 92),Z7086,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4584,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R Z5531 u87 87),Z1863,Z1863⟩,⟨(R u113 Z2612 113),Z6664,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3271,Z7398,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3586,Z7542,(R u1 Z37 1)⟩,⟨Z1308,(R (R Z4904 u14 14) u78 78),Z1308,Z1308⟩,⟨(R u48 Z2051 48),Z5785,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2827,Z6871,Z2827,Z2827⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3829,(R Z7696 u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1437 u20 20),(R (R (R Z5102 u14 14) u78 78) u87 87),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u107 Z2237 107),Z6098,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2984,Z6991,Z2984,Z2984⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4168 u14 14) u78 78),Z7793,(R u107 Z547 107)⟩,⟨(R u16 Z1631 16),(R (R Z5180 u14 14) u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2502 49),Z6434,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3180,Z7138,Z3180,Z3180⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z4733 u14 14) u72 72) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1888,(R Z5573 u87 87),Z1888,Z1888⟩,⟨(R u84 Z2661 84),Z6714,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3295,Z7435,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z7583,(R u65 Z69 65)⟩,⟨Z1324,Z4933,Z1324,Z1324⟩,⟨(R u48 Z2067 48),Z5858,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z2852,Z6900,Z2852,Z2852⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3874,Z7731,(R (R Z349 u72 72) u87 87)⟩,⟨(R u22 Z1524 22),(R (R Z5119 u14 14) u78 78),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u107 Z2271 107),Z6178,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3005 43),Z7007,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4382 u87 87),Z7832,(R Z613 u80 80)⟩,⟨Z1742,(R Z5233 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2520 113),Z6532,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3204,Z7198,Z3204,Z3204⟩⟩,⟨⟨Z1068,(R (R (R Z4758 u14 14) u72 72) u78 78),Z1068,Z1068⟩,⟨Z1961,Z5619,Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z6744,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3322,Z7454,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z7600,Z141⟩,⟨(R Z1355 u92 92),(R Z5003 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5996,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2879 88),Z6942,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z3980 u14 14) u72 72) u78 78),(R Z7753 u92 92),(R u1 Z420 1)⟩,⟨Z1574,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1574,Z1574⟩,⟨(R u109 Z2316 109),Z6326,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3065,Z7023,Z3065,Z3065⟩⟩,⟨⟨(R Z772 u80 80),(R Z4470 u93 93),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u107 Z1815 107),Z5296,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z6582,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3241,(R Z7248 u92 92),Z3241,Z3241⟩⟩,⟨⟨(R (R u22 Z1119 22) u24 24),(R Z4782 u72 72),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1984,(R Z5662 u93 93),Z1984,Z1984⟩,⟨(R u22 Z2750 22),Z6807,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3412,Z7481,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z7518,(R u65 Z24 65)⟩,⟨Z1275,(R Z4873 u72 72),Z1275,Z1275⟩,⟨Z2029,(R Z5750 u93 93),Z2029,Z2029⟩,⟨Z2796,Z6851,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z226 65),Z3794,Z7627,(R u65 Z226 65)⟩,⟨Z1414,(R (R Z5060 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u43 Z2224 43),(R Z6062 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2965,Z6965,Z2965,Z2965⟩⟩,⟨⟨Z501,(R (R Z4140 u14 14) u78 78),Z7780,Z501⟩,⟨Z1594,(R (R Z5162 u14 14) u78 78),Z1594,Z1594⟩,⟨(R u109 Z2361 109),Z6406,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3121 45),Z7098,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1870,(R (R Z5539 u87 87) u93 93),Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3275,Z7412,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,Z7550,(R u1 Z41 1)⟩,⟨Z1312,(R (R (R Z4910 u14 14) u78 78) u93 93),Z1312,Z1312⟩,⟨Z2055,Z5789,Z2055,Z2055⟩,⟨(R Z2836 u87 87),Z6878,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3843,Z7702,(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1468,(R (R (R Z5106 u14 14) u78 78) u87 87),Z1468,Z1468⟩,⟨(R u107 Z2241 107),Z6118,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2988,(R Z6995 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4180 u14 14) u78 78),Z7797,(R u107 Z556 107)⟩,⟨(R u16 Z1644 16),(R (R Z5188 u14 14) u78 78),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2508 113),Z6442,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3185,Z7142,Z3185,Z3185⟩⟩,⟨⟨(R Z988 u87 87),(R Z4741 u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1918 109),(R Z5584 u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2665,Z6722,Z2665,Z2665⟩,⟨Z3303,Z7441,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7588 u92 92),Z88⟩,⟨Z1330,(R Z4967 u87 87),Z1330,Z1330⟩,⟨Z2078,Z5872,Z2078,Z2078⟩,⟨(R Z2862 u24 24),Z6912,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u16 Z355 16),Z3878,(R Z7735 u92 92),(R u16 Z355 16)⟩,⟨Z1532,(R (R Z5125 u14 14) u78 78),Z1532,Z1532⟩,⟨(R u107 Z2278 107),Z6206,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3031 107),Z7011,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4412 u87 87),Z7839,(R (R Z617 u80 80) u92 92)⟩,⟨Z1768,Z5249,Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z6542 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3208,Z7216,Z3208,Z3208⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R (R Z4762 u14 14) u72 72) u78 78),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1966,Z5626,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6758,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3333,Z7458,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3719,Z7604,(R Z166 u20 20)⟩,⟨Z1360,Z5017,Z1360,Z1360⟩,⟨Z2169,Z6004,Z2169,Z2169⟩,⟨(R u88 Z2884 88),Z6946,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4012 u72 72),(R Z7759 u92 92),(R u65 Z443 65)⟩,⟨Z1578,(R (R (R Z5144 u14 14) u78 78) u93 93),Z1578,Z1578⟩,⟨(R u109 Z2321 109),Z6340,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3073,Z7029,Z3073,Z3073⟩⟩,⟨⟨Z776,(R Z4520 u93 93),Z776,Z776⟩,⟨(R u107 Z1828 107),Z5309,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),Z6594,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3258,(R Z7253 u92 92),Z3258,Z3258⟩⟩,⟨⟨Z1162,(R (R Z4818 u72 72) u87 87),Z1162,Z1162⟩,⟨Z1988,Z5685,Z1988,Z1988⟩,⟨Z2763,Z6811,Z2763,Z2763⟩,⟨Z3465,Z7485,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3555,Z7531,(R u65 Z28 65)⟩,⟨Z1284,(R Z4885 u72 72),Z1284,Z1284⟩,⟨Z2041,Z5758,Z2041,Z2041⟩,⟨Z2809,Z6855,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z233 65),Z3800,Z7632,(R u65 Z233 65)⟩,⟨Z1420,(R (R Z5064 u14 14) u78 78),Z1420,Z1420⟩,⟨(R u107 Z2228 107),Z6070,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2972,Z6970,Z2972,Z2972⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4148 u14 14) u78 78) u93 93),Z7784,(R Z508 u78 78)⟩,⟨Z1617,(R (R Z5168 u14 14) u78 78),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6416,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3143 109),Z7106,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u84 Z923 84),Z4684,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1878,(R Z5549 u87 87),Z1878,Z1878⟩,⟨Z2649,Z6694,Z2649,Z2649⟩,⟨(R u48 Z3280 48),Z7416,(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,Z7557,(R u1 Z45 1)⟩,⟨Z1316,(R (R Z4914 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2059,Z5812,Z2059,Z2059⟩,⟨Z2840,Z6886,Z2840,Z2840⟩⟩,⟨⟨Z310,Z3858,Z7708,Z310⟩,⟨Z1488,(R (R (R Z5111 u14 14) u78 78) u87 87),Z1488,Z1488⟩,⟨(R u43 Z2245 43),Z6136,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2992,(R Z6999 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z565,(R (R Z4188 u14 14) u78 78),Z7806,Z565⟩,⟨(R u88 Z1660 88),(R (R Z5192 u14 14) u78 78),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2512 113),Z6498,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3193,Z7160,Z3193,Z3193⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z4748 u72 72),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 Z1931 109),Z5590,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2669 84),Z6726,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨(R Z3313 u112 112),(R Z7445 u92 92),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R Z7592 u92 92),(R u65 Z115 65)⟩,⟨Z1341,(R Z4980 u93 93),Z1341,Z1341⟩,⟨(R (R Z2097 u72 72) u112 112),Z5974,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R Z2866 u24 24),Z6933,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u16 Z362 16),Z3882,(R Z7739 u92 92),(R u16 Z362 16)⟩,⟨Z1558,(R (R Z5129 u14 14) u78 78),Z1558,Z1558⟩,⟨(R u45 Z2301 45),Z6230,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),Z7015,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4420 u87 87),Z7845,(R u109 Z659 109)⟩,⟨Z1775,(R Z5258 u93 93),Z1775,Z1775⟩,⟨(R u49 Z2528 49),(R Z6554 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3220,Z7225,Z3220,Z3220⟩⟩,⟨⟨(R u22 Z1102 22),(R (R (R Z4767 u14 14) u72 72) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1973,Z5639,Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z6784,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3355,Z7465,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3756,Z7608,(R u84 Z177 84)⟩,⟨Z1368,Z5025,Z1368,Z1368⟩,⟨Z2178,Z6010,Z2178,Z2178⟩,⟨Z2893,Z6952,Z2893,Z2893⟩⟩,⟨⟨Z459,(R Z4040 u72 72),(R Z7768 u92 92),Z459⟩,⟨Z1582,(R (R Z5148 u14 14) u78 78),Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z6350,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3079,Z7033,Z3079,Z3079⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z4540 u93 93),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1849,(R Z5512 u87 87),Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6610,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3263,Z7258,Z3263,Z3263⟩⟩,⟨⟨Z1166,(R (R Z4824 u72 72) u87 87),Z1166,Z1166⟩,⟨Z1992,Z5706,Z1992,Z1992⟩,⟨Z2774,Z6816,Z2774,Z2774⟩,⟨Z3493,(R Z7491 u92 92),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34575 ok34575)
