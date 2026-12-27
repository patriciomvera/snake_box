import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s32526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 7674728336952530599984) (lf 57349)) (node (lf 11068532865974057410602) (lf 819738703521300504) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8560262142083443769540) (lf 1008908579568877626) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7181262891) (lf 639585917903945736) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171595) (lf 3285391) (lf 8781713133058793504830) (lf 1171595)) (node (lf 62126769446959) (lf 864786790262095902) (lf 62126769446959) (lf 62126769446959)) (node (lf 696403) (lf 1117015860944175200) (lf 696403) (lf 696403)) (node (lf 62129722499121) (lf 9445669789237164769288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893331) (lf 123156241842206) (lf 10268893331) (lf 10268893331)) (node (lf 67624059232299) (lf 1135030259721961502) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007691) (lf 1004399484933111844) (lf 1007691) (lf 1007691)) (node (lf 1121531563521933528) (lf 855765297222090772) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368103) (lf 113262784806990) (lf 1368103) (lf 1368103)) (node (lf 4362592305) (lf 8264979110216524578862) (lf 4362592305) (lf 4362592305)) (node (lf 1990891) (lf 1004417077924724784) (lf 1990891) (lf 1990891)) (node (lf 141303956119745) (lf 6567833617236861780010) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1597575) (lf 3424585) (lf 104457765879864) (lf 1597575)) (node (lf 26941189349391) (lf 9150449835259330035736) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 9150512907644345892928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 8560027915313891016712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697611) (lf 3449251) (lf 9003074085033454960744) (lf 113811198697611)) (node (lf 92487031319406406267060242) (lf 100063074762782) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9002984002601856041108) (lf 950352988990685192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846348531) (lf 765690005736996878) (lf 16846348531) (lf 16846348531))) (node (node (lf 972861642219094152) (lf 1135014320024813612) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738222026797) (lf 9297942734051098345516) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056347) (lf 1099000915631702052) (lf 2056347) (lf 2056347)) (node (lf 70926889492541) (lf 9445498667844487168036) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11879637157) (lf 138551552344176) (lf 11879637157) (lf 11879637157)) (node (lf 1614019) (lf 9150512897748741242926) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 116012436029496) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 1098971775351849002) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3490133) (lf 1153051255569743928) (lf 1220741)) (node (lf 61026049777679) (lf 9150512885654113337368) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 1135017065582264392) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 9445498652451324379144) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5436219401) (lf 3473791) (lf 5436219401) (lf 5436219401)) (node (lf 16375906452) (lf 1008911876090232862) (lf 16375906452) (lf 16375906452)) (node (lf 1728663) (lf 950349690858405902) (lf 1728663) (lf 1728663)) (node (lf 16980582645) (lf 936826793187835918) (lf 16980582645) (lf 16980582645))) (node (node (lf 1810581) (lf 1008913531397734458) (lf 1810581) (lf 1810581)) (node (lf 69823350956079) (lf 9150449846254446313516) (lf 69823350956079) (lf 69823350956079)) (node (lf 794719) (lf 1004399485335765034) (lf 794719) (lf 794719)) (node (lf 1153060609204256988) (lf 1071946878650122276) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1400875) (lf 1008889885857398808) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 9150422830154240180278) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 134154579509308) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 9445615764733333897258) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 1153035862406725692) (lf 7305658333200028598407)) (node (lf 105015105904783) (lf 1134990677437808664) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418185) (lf 136347495825484) (lf 62127843418185) (lf 62127843418185)) (node (lf 1076488969238724782) (lf 1044909887320457224) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220755) (lf 1135014318682636312) (lf 1220755) (lf 1220755)) (node (lf 1107989974220161174) (lf 136347495530526) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901705) (lf 1099000914155307022) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 6272631656766815633428) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 1008916280780783688) (lf 352291) (lf 352291)) (node (lf 106115691372719) (lf 1008900882987483180) (lf 106115691372719) (lf 106115691372719)) (node (lf 843877) (lf 1071972721200316458) (lf 843877) (lf 843877)) (node (lf 70927023743073) (lf 765703200144965670) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8633913991695816810658) (lf 7084333434206809341976) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874249) (lf 1116992771199991862) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 1099000917779185732) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326251) (lf 1062946276330897456) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3195197) (lf 8707800048277673082928) (lf 155655)) (node (lf 130304007577771) (lf 7822257240352062128152) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 1116994970625966138) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 8781289765007005958152) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3441009) (lf 9445669822222513602628) (lf 11476787339)) (node (lf 7583834161) (lf 954858784151683102) (lf 7583834161) (lf 7583834161)) (node (lf 1728659) (lf 1117015861346893920) (lf 1728659) (lf 1728659)) (node (lf 70926083956785) (lf 9445795890026731372552) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 12282159239) (lf 136350381572126) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 8456634398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810643) (lf 116009483075620) (lf 1810643) (lf 1810643)) (node (lf 8523849851) (lf 1071938082557100052) (lf 8523849851) (lf 8523849851))) (node (node (lf 10847144912192639614982) (lf 116561319690324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362575921) (lf 864786791067549742) (lf 4362575921) (lf 4362575921)) (node (lf 1597603) (lf 1071979318672736304) (lf 1597603) (lf 1597603)) (node (lf 141304157438144) (lf 7231916403891613597738) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1597587) (lf 3391821) (lf 129749620326456) (lf 1597587)) (node (lf 61026184060967) (lf 900803495874592792) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153092) (lf 1008911877164236864) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016824881924623630630956) (lf 7674593206973476683784) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 927837190347636870) (lf 3219847) (lf 9445831973799331790956) (lf 927837190347636870)) (node (lf 12550824083) (lf 864793387331960862) (lf 12550824083) (lf 12550824083)) (node (lf 729111) (lf 116007604027400) (lf 729111) (lf 729111)) (node (lf 68727597867123) (lf 792711603769704462) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 118757524668552) (lf 878307492130979886) (lf 118757524668552) (lf 118757524668552)) (node (lf 1423172670715281452) (lf 819749697698054188) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510321741) (lf 950356289538883622) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672658288700) (lf 8560081973902582349860) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15637815463) (lf 1135043458626453624) (lf 15637815463) (lf 15637815463)) (node (lf 46734412161093) (lf 1008901981559586862) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 122608297689148) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 936842186350624810) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 1062953972912341052) (lf 13221666949)) (node (lf 105015240155307) (lf 9150539907251877609496) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092566125265038) (lf 1008916275210747976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438094895) (lf 8560081958509419560968) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1543675923) (lf 878304192119652376) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 105561572507678) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 1004396184921784334) (lf 2023623) (lf 2023623)) (node (lf 16980549845) (lf 1152999578522845198) (lf 16980549845) (lf 16980549845))) (node (node (lf 253977) (lf 107215269232704) (lf 253977) (lf 253977)) (node (lf 69823216705591) (lf 9150485875051465343020) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 116009885728810) (lf 1843423) (lf 1843423)) (node (lf 115457138711704186634616894) (lf 8560172045895129923620) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 90068884532267570048622626) (lf 83571339673624) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893181639) (lf 8265006136212335362102) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 140752454680636) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 8707908131370195288106) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10268778631) (lf 3309923) (lf 1153049056546455612) (lf 10268778631)) (node (lf 131404458746023) (lf 864785690750451742) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965261) (lf 138546921832524) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946225) (lf 1152996279987961864) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295441557) (lf 100060054863902) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136281) (lf 1008919572671741982) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368585) (lf 1004399483859370004) (lf 14564368585) (lf 14564368585)) (node (lf 66528440295481) (lf 747678906030800916) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1400995) (lf 109964250038344) (lf 1400995) (lf 1400995)) (node (lf 105565935583414) (lf 1116987274044571692) (lf 105565935583414) (lf 105565935583414)) (node (lf 942183) (lf 1153037514493132842) (lf 942183) (lf 942183)) (node (lf 70926889590881) (lf 7674638259462424887334) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1417261) (lf 7822203197156533583896) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 7822284280641524072506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915977) (lf 1062977069569114216) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522861) (lf 882802288551755824) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 8781695110963702595632) (lf 1106053)) (node (lf 11879686309) (lf 9297996766251510611992) (lf 11879686309) (lf 11879686309)) (node (lf 7181279307) (lf 900825487046672448) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 666607515668217864) (lf 16040943787) (lf 16040943787))) (node (node (lf 1417349) (lf 3424627) (lf 9445831951809099235396) (lf 1417349)) (node (lf 12953460911) (lf 1135002771930857502) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726248130400632900) (lf 138546921832560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279994892218925104) (lf 6272631653468280750094) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3825410071) (lf 10939777054) (lf 3825410071) (lf 3825410071)) (node (lf 138001528610995) (lf 6715398563727063498796) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827019) (lf 1004417077119418404) (lf 1827019) (lf 1827019)) (node (lf 16980599019) (lf 6494019616045590200356) (lf 16980599019) (lf 16980599019))) (node (node (lf 15503581351) (lf 123158389456992) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 864786793483468846) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 1004410480989077554) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 8781442906086034505770) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3408207) (lf 936853181466918968) (lf 2483101701)) (node (lf 34637770743847) (lf 954846689524023320) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197556239) (lf 1116998268758130752) (lf 61028197556239) (lf 61028197556239)) (node (lf 138554371817700) (lf 765686707470549000) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 122889) (lf 3441021) (lf 122889) (lf 122889)) (node (lf 12013838485) (lf 102262098051102) (lf 12013838485) (lf 12013838485)) (node (lf 103367511432038938879508502) (lf 950373879711924232) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724936103172250681444) (lf 9002803819577788989454) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959644179) (lf 878307492667850806) (lf 3959644179) (lf 3959644179)) (node (lf 35738356244535) (lf 8264979109117012951084) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369933) (lf 122606687060006) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245805) (lf 1062939679261130788) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15637717129) (lf 783709901133430808) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115943859833552900) (lf 1116988373153480750) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 122609505796156) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 1098971775351881770) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 936856480001851452) (lf 2617368583)) (node (lf 97318524477583) (lf 9150593950447406153752) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 1135017065582559304) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332299202606) (lf 7674647250169005228040) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7748434236364146507923) (lf 107212584878104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 109958679560222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 116008006680590) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 8707800029585975410702) (lf 8523817079) (lf 8523817079))) (node (node (lf 794655) (lf 1008913531800387648) (lf 794655) (lf 794655)) (node (lf 34638307647519) (lf 8265096202707324796972) (lf 34638307647519) (lf 34638307647519)) (node (lf 106390194929471084095537232) (lf 950367284923760682) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105473) (lf 9445669804630327558180) (lf 2105473) (lf 2105473))) (node (node (lf 102816082665643) (lf 774702703892070424) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893165191) (lf 1008906378532192310) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 1044957721847988286) (lf 16040911015) (lf 16040911015)) (node (lf 3260711) (lf 9003074050948594499626) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187370117) (lf 3228009) (lf 1099009158747635772) (lf 110511187370117)) (node (lf 8781505959783715651750) (lf 954857684640038942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7584096337) (lf 113258154295374) (lf 7584096337) (lf 7584096337)) (node (lf 70926084202577) (lf 7674728314962298044424) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14295408773) (lf 105557411520542) (lf 14295408773) (lf 14295408773)) (node (lf 1405189058262908952) (lf 113258154016798) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16711950553) (lf 1044957719029415956) (lf 16711950553) (lf 16711950553)) (node (lf 70926621024313) (lf 8781415872393642328084) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1315106069726666786) (lf 123156241842252) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1581121) (lf 7822239238048180518958) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 116010288349232) (lf 1925349) (lf 1925349)) (node (lf 70926889394241) (lf 855775192826708006) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 33538124898341) (lf 9297942723055982067736) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035271) (lf 9298023806540972556346) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016101) (lf 1153049062921994344) (lf 16712016101) (lf 16712016101)) (node (lf 3211569) (lf 1071953475719888944) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 9445804919216218685488) (lf 1597573)) (node (lf 1062946280693907620) (lf 7600923333064909127704) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1053955576127045770) (lf 1135012667535753280) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 6493992579054663139336) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 3252619) (lf 9445795929609149972560) (lf 5301854223)) (node (lf 11289668611578869858322) (lf 100060658843678) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134704470204565) (lf 1004380791356112904) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395719213236274) (lf 8781388847497343172622) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3825410057) (lf 1008913530458210348) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998078634) (lf 7600842279266732589100) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 1062972118612672548) (lf 2056403) (lf 2056403)) (node (lf 1135045111048913082) (lf 7674611236765148987428) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 100617059360903) (lf 1135030264486920288) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922736) (lf 1008901980485681198) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693637) (lf 14160461880) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 93462515351594) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 1153035862406725688) (lf 4630814725)) (node (lf 61027123585067) (lf 1134990677303197720) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929432590) (lf 1135012667670364224) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371768492) (lf 8560054936911655288840) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 663567) (lf 3359103) (lf 663567) (lf 663567)) (node (lf 11946721428) (lf 900825483422728222) (lf 11946721428) (lf 11946721428)) (node (lf 2023641) (lf 1062965519663857672) (lf 2023641) (lf 2023641)) (node (lf 16980549875) (lf 936826793187803150) (lf 16980549875) (lf 16980549875))) (node (node (lf 1532059) (lf 1116999922186387510) (lf 1532059) (lf 1532059)) (node (lf 35738356211759) (lf 7600923344060025405484) (lf 35738356211759) (lf 35738356211759)) (node (lf 16980353237) (lf 1044957720237375526) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606975724) (lf 882795691481989156) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1044931881714614408) (lf 900803493189894168) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 954873085387358340) (lf 1116988373556199470) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 129749620613180) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 8560145027595900534826) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 1153029265336860732) (lf 10134610055)) (node (lf 131403519221903) (lf 1134990677303492632) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192783) (lf 123152819290188) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407344877742) (lf 1062924286098341896) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1243039678052057092) (lf 1008889885857701912) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642841239) (lf 113254932774942) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385241) (lf 1004417075643023374) (lf 5973385241) (lf 5973385241)) (node (lf 16712130803) (lf 8781713106670514438158) (lf 16712130803) (lf 16712130803))) (node (node (lf 6510092313) (lf 1135014321366990912) (lf 6510092313) (lf 6510092313)) (node (lf 96111964126363120197550110) (lf 954857687458938924) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1013431976714764496) (lf 1044951123436044330) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 70927023841345) (lf 9003074047650059616292) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 102816082649227) (lf 774702706307989528) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729796874309) (lf 927841587252805686) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 1153044112905076798) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195179) (lf 8707664940288851722288) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3391851) (lf 8707800055974254477374) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1135001672419213342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034097870) (lf 9298167936022699835476) (lf 15034097870) (lf 15034097870)) (node (lf 62129722695761) (lf 8560226073697495678984) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080579607) (lf 109964249595934) (lf 2080579607) (lf 2080579607)) (node (lf 34638710399019) (lf 1135023662652096542) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711884953) (lf 1004393987374891044) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445145505848) (lf 7674638249566820237332) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1417381) (lf 136352529055820) (lf 1417381) (lf 1417381)) (node (lf 70922862583869) (lf 7084387489496965791790) (lf 70922862583869) (lf 70922862583869)) (node (lf 1925351) (lf 1004407182319927344) (lf 1925351) (lf 1925351)) (node (lf 70926084087873) (lf 1062940778772791334) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 59926672416805) (lf 8264961083723387158552) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 1135009369000869946) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 1153051261139943532) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 8560145030894435418160) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 8560172052492199690288) (lf 90117)) (node (lf 11068532865973856059428) (lf 7084387477402337886232) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7969930299079227113608) (lf 1116994970223247418) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 109412288176133265261412394) (lf 7010402333927667777544) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269899) (lf 3342703) (lf 9003074061943710777406) (lf 1269899)) (node (lf 7583703087) (lf 900815587817930782) (lf 7583703087) (lf 7583703087)) (node (lf 1745107) (lf 1135030259722092640) (lf 1745107) (lf 1745107)) (node (lf 70926084153425) (lf 8707908112678497615880) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10268893319) (lf 123158389325854) (lf 10268893319) (lf 10268893319)) (node (lf 34638576115755) (lf 123153758814238) (lf 34638576115755) (lf 34638576115755)) (node (lf 614427) (lf 1004400584444756004) (lf 614427) (lf 614427)) (node (lf 1153058410315186392) (lf 882786895388966932) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10846928735012479320070) (lf 1117005970372755534) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 35738222010417) (lf 837765195719196718) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 1062965522348212272) (lf 1925315) (lf 1925315)) (node (lf 141304157634784) (lf 792726996664057898) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 1204363) (lf 3457353) (lf 107756703416376) (lf 1204363)) (node (lf 61026184060971) (lf 9298023787849274884120) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249052440094493458500) (lf 927847084810944576) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68727060930605) (lf 8707601867903835865096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198697607) (lf 3473785) (lf 9445795942803289505896) (lf 113811198697607)) (node (lf 12550856883) (lf 1116992771199516702) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 1004396184519131144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315699) (lf 765690006005432334) (lf 16846315699) (lf 16846315699))) (node (node (lf 118757524684948) (lf 94568939765804) (lf 118757524684948) (lf 118757524684948)) (node (lf 68723839311931) (lf 783720901618548780) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956932425629850) (lf 1153044111160246308) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 68727329366077) (lf 792723698397610020) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11208532105) (lf 10939777136) (lf 11208532105) (lf 11208532105)) (node (lf 1630403) (lf 9298086850338686091310) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 129756532932664) (lf 15906709733) (lf 15906709733)) (node (lf 3178761) (lf 1153014971685601322) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3359063) (lf 882809985133166652) (lf 1351813)) (node (lf 61027123585039) (lf 9298086838244058185752) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297862) (lf 8265069196502723313736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574767) (lf 792708305234821128) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 663601) (lf 3506559) (lf 663601) (lf 663601)) (node (lf 1499191) (lf 105560632983582) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 1004392886386851854) (lf 1827015) (lf 1827015)) (node (lf 16712114405) (lf 1044913185855340558) (lf 16712114405) (lf 16712114405))) (node (node (lf 14765211796) (lf 102265521045562) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956063) (lf 9298023798844391161900) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 950357389318963242) (lf 778319) (lf 778319)) (node (lf 70927023726655) (lf 1153011673150750756) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 32438747504683) (lf 83570400149528) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302198343) (lf 9297996782744185028662) (lf 5302198343) (lf 5302198343)) (node (lf 7449927751) (lf 140746078969916) (lf 7449927751) (lf 7449927751)) (node (lf 3227941) (lf 8560226092389193351210) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3195235) (lf 1062977062656868412) (lf 1122313)) (node (lf 131404458746027) (lf 783720896249823262) (lf 131404458746027) (lf 131404458746027)) (node (lf 5436448841) (lf 138546787516492) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946281) (lf 1062924286098374664) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408787) (lf 107212585287704) (lf 14295408787) (lf 14295408787)) (node (lf 1107986125593821334) (lf 138546787221534) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973286937) (lf 1153044109683851278) (lf 5973286937) (lf 5973286937)) (node (lf 1117028513516142774) (lf 6493992585651732906004) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 417827) (lf 109964249923656) (lf 417827) (lf 417827)) (node (lf 105015911309487) (lf 1116987273641852972) (lf 105015911309487) (lf 105015911309487)) (node (lf 876645) (lf 1071979318270083114) (lf 876645) (lf 876645)) (node (lf 70927023743041) (lf 8707628905994274553894) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8633859947400709554314) (lf 7379481339386699038744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 100064014762038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757368004680) (lf 1044951125986181200) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375405) (lf 1071953475719856176) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3244349) (lf 8781587024572645507120) (lf 155659)) (node (lf 11611234469) (lf 8264979098121896673304) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443753096) (lf 8265042170506912530496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 9002650693891923230728) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 3457393) (lf 8707908145663846449220) (lf 11476885643)) (node (lf 11216124835161333678124) (lf 1008901980485435422) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1744981) (lf 1135030259856408672) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991999184976) (lf 9445831918823750402056) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 819738705199775878) (lf 136352529055774) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124557991190806554) (lf 1135043453861691422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810635) (lf 122606552842276) (lf 1810635) (lf 1810635)) (node (lf 8389615675) (lf 1153002877057728532) (lf 8389615675) (lf 8389615675))) (node (node (lf 88859811120685952352403462) (lf 1135023667417153620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575997) (lf 7600923345159537033262) (lf 8657575997) (lf 8657575997)) (node (lf 8929278100447367282850) (lf 1099000916437008432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303889002688) (lf 7674638261661448142890) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 130849266171960) (lf 7158066364012550996100)) (node (lf 34637904994319) (lf 9150485864056349065240) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124504285802504260) (lf 9150593972437638709312) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 110016382146554406048989228) (lf 8707610875103090622472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113261375774858) (lf 3375485) (lf 9445831974898843418734) (lf 113261375774858)) (node (lf 16308986035) (lf 927843783054671902) (lf 16308986035) (lf 16308986035)) (node (lf 680007) (lf 122604673794056) (lf 680007) (lf 680007)) (node (lf 66528306159701) (lf 7674638246268285353998) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269787) (lf 1008913530592428078) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767532) (lf 9150404810258172526636) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8389402717) (lf 1004399485067329574) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672121417788) (lf 8707655926492527198244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15637733513) (lf 136352529105016) (lf 15637733513) (lf 15637733513)) (node (lf 46734412128261) (lf 9150593962542034059310) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 116011630624828) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 1044928579018129450) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 1071961172301299772) (lf 13221798021)) (node (lf 97318524510351) (lf 9298113859841822457880) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 9298167929425630068808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332567834670) (lf 8707655911099364409352) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3422724115) (lf 864780748853870616) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 109956263641118) (lf 31339772698647) (lf 31339772698647)) (node (lf 1630359) (lf 950356287928270862) (lf 1630359) (lf 1630359)) (node (lf 16443547861) (lf 8781505941087655018510) (lf 16443547861) (lf 16443547861))) (node (node (lf 4362330137) (lf 927848738507571264) (lf 4362330137) (lf 4362330137)) (node (lf 34638576082975) (lf 1008900880974053420) (lf 34638576082975) (lf 34638576082975)) (node (lf 1827023) (lf 122606955495466) (lf 1827023) (lf 1827023)) (node (lf 115457138711704186097745982) (lf 8560226089090658467876) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 90068884478223274941366282) (lf 6420241640352802766872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503794375) (lf 864791191529979958) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 1004410481794383934) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 9003056036550084984874) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110511187370119) (lf 3342691) (lf 1071986461069115452) (lf 110511187370119)) (node (lf 131403384938639) (lf 900814488306286622) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 1008919573745631310) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084202601) (lf 7674701293364533772296) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268876933) (lf 107214597963806) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 113257214492702) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711885013) (lf 116008409333780) (lf 16711885013) (lf 16711885013)) (node (lf 70926621122665) (lf 6494019607249497178132) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1466531) (lf 113262784528460) (lf 1466531) (lf 1466531)) (node (lf 105565935583406) (lf 1135001672554086444) (lf 105565935583406) (lf 105565935583406)) (node (lf 942187) (lf 1153044111562899498) (lf 942187) (lf 942187)) (node (lf 70926889590849) (lf 8707655927592038826022) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 26941055131685) (lf 8264925054926368129048) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485861384) (lf 8265006138411358617658) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712016103) (lf 1062977070374420584) (lf 16712016103) (lf 16712016103)) (node (lf 3457327) (lf 936845484885508144) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8781713125362212110384) (lf 1138821)) (node (lf 130304007577765) (lf 837753102030815256) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 927847081589702720) (lf 5167996939) (lf 5167996939)) (node (lf 16846250155) (lf 7674512142180183867400) (lf 16846250155) (lf 16846250155))) (node (node (lf 11543855236) (lf 3178869) (lf 8707908152260916215888) (lf 11543855236)) (node (lf 12953460909) (lf 95665967710238) (lf 12953460909) (lf 12953460909)) (node (lf 102762089264516544363790356) (lf 1135043453995942008) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8255348851) (lf 738668408241160206) (lf 8255348851) (lf 8255348851))) (node (node (lf 1677893641) (lf 13087260702) (lf 1677893641) (lf 1677893641)) (node (lf 105015911211163) (lf 6862972516317008347180) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056415) (lf 1044951123033391140) (lf 2056415) (lf 2056415)) (node (lf 16980598971) (lf 765702100364902436) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282290311) (lf 1117015863829921888) (lf 12282290311) (lf 12282290311)) (node (lf 12953567408) (lf 9150449847353957941294) (lf 12953567408) (lf 12953567408)) (node (lf 7047258181) (lf 1062965522482430002) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 9002803834970951778346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3440975) (lf 1062953972912341048) (lf 4630585349)) (node (lf 25841409253391) (lf 1008889885857775640) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 1135012667536048192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598572) (lf 7010528434717234380808) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3288457225) (lf 3473789) (lf 3288457225) (lf 3288457225)) (node (lf 16443138213) (lf 1116994970222805022) (lf 16443138213) (lf 16443138213)) (node (lf 1777875) (lf 936823495659749384) (lf 1777875) (lf 1777875)) (node (lf 13724936103172250566740) (lf 9445525677347623534606) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3959644171) (lf 900827140072210486) (lf 3959644171) (lf 3959644171)) (node (lf 35738356244527) (lf 837764097147093036) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 1004407181648838694) (lf 15101305045) (lf 15101305045)) (node (lf 141304224719085) (lf 1098968476816965668) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15637815433) (lf 819738698689265688) (lf 15637815433) (lf 15637815433)) (node (lf 125908377215173) (lf 1135002771931398190) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 127557509644348) (lf 16443547813) (lf 16443547813)) (node (lf 3277079) (lf 1153014971685634090) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 1044942872669356092) (lf 4765048839)) (node (lf 131403519221927) (lf 9298167903037351002136) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465229) (lf 1008919572671742028) (lf 5436465229) (lf 5436465229)) (node (lf 110621361574202983892762670) (lf 74770817679368) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220629) (lf 927848735823216664) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 1117002666804314142) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 122605076447246) (lf 6510288981) (lf 6510288981)) (node (lf 8121147447) (lf 8781587005880947834894) (lf 8121147447) (lf 8121147447))) (node (node (lf 6510092319) (lf 105564055928896) (lf 6510092319) (lf 6510092319)) (node (lf 69823216672815) (lf 954857686519414828) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345474257) (lf 1004410480452206634) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841401) (lf 8707908128071660404772) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 129204361732267) (lf 7600833261072361553944) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 100063074943030) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1062972120357503038) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 9445795908718429044778) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490004101) (lf 3260777) (lf 1153052355081388092) (lf 13490004101)) (node (lf 8781442908838841073806) (lf 1008900880973791262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573321) (lf 1135020364251758670) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084202545) (lf 8560172030501967134728) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1745045) (lf 105564055535646) (lf 1745045) (lf 1745045)) (node (lf 1405189058732695576) (lf 1008922871206674462) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 15101272217) (lf 1062965520469164052) (lf 15101272217) (lf 15101272217)) (node (lf 66527500640313) (lf 9445498659048394145812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10773348923200854310916) (lf 123158389325900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356260921) (lf 8264961095818015064110) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 122607358115888) (lf 1990885) (lf 1990885)) (node (lf 70926621089889) (lf 855775192826740774) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 59926403964965) (lf 783709906502271000) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 864793391492759610) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 1071986468652433516) (lf 15638241481) (lf 15638241481)) (node (lf 3244337) (lf 1098975073886765104) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1062947375842558002) (lf 1138823)) (node (lf 1433647) (lf 7822284261949826400280) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 105561572606016) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 738665109706276872) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301985295) (lf 3375481) (lf 9445804936808404729936) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 927841584031383582) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9003002018649834406084) (lf 1004384089891045384) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 747675607495917582) (lf 16577896691) (lf 16577896691))) (node (node (lf 5973155865) (lf 107213927350316) (lf 5973155865) (lf 5973155865)) (node (lf 1126004372998078618) (lf 8264925065921484406828) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 1071972720797663268) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 8560054952304818077732) (lf 2072701) (lf 2072701))) (node (node (lf 127005875364007) (lf 123156242088032) (lf 127005875364007) (lf 127005875364007)) (node (lf 17181450416) (lf 1135002771931103278) (lf 17181450416) (lf 17181450416)) (node (lf 7315693605) (lf 14965768248) (lf 7315693605) (lf 7315693605)) (node (lf 3449251) (lf 855777391849963562) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122437) (lf 3375445) (lf 1062977062656868408) (lf 1122437)) (node (lf 61026049810447) (lf 83571340050456) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967755) (lf 927851479636213832) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 8707628889501600137224) (lf 1957999) (lf 1957999))) (node (node (lf 5436219407) (lf 3383707) (lf 5436219407) (lf 5436219407)) (node (lf 16376021156) (lf 105558217064478) (lf 16376021156) (lf 16376021156)) (node (lf 1777815) (lf 1062972116733624328) (lf 1777815) (lf 1777815)) (node (lf 16443662549) (lf 1062927584633225230) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627475) (lf 1135014320695902262) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 7822284272944942678060) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810645) (lf 1062972118746890278) (lf 1810645) (lf 1810645)) (node (lf 1153060609606975708) (lf 936838887815741476) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 127554490237064) (lf 83567984230424) (lf 127554490237064) (lf 127554490237064)) (node (lf 1026930679425286276) (lf 1135002772065714222) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 129757338239036) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 8707718980185845383210) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 1044949469739221052) (lf 11208351879)) (node (lf 105015105904807) (lf 83571340345368) (lf 105015105904807) (lf 105015105904807)) (node (lf 6510223439) (lf 1117015860944044108) (lf 6510223439) (lf 6510223439)) (node (lf 1076488969238724782) (lf 855758700152324104) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1243039678253408260) (lf 1008913529116033048) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 135802505322675) (lf 116553870311454) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288969) (lf 1044957718626762766) (lf 6510288969) (lf 6510288969)) (node (lf 16712130791) (lf 9003074035555431710734) (lf 16712130791) (lf 16712130791))) (node (node (lf 794689) (lf 107215269642304) (lf 794689) (lf 794689)) (node (lf 96114251527134608588390430) (lf 1008900882047959084) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1153045214564942040) (lf 1044957720505810986) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023808625) (lf 9445795905419894161444) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 129205167055019) (lf 9150359763266782461976) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120437257) (lf 954863185017077814) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 950373883738456132) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 96761050234928) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2885804043) (lf 3342701) (lf 9445669818923978719294) (lf 2885804043)) (node (lf 1450033) (lf 94566456066078) (lf 1450033) (lf 1450033)) (node (lf 123159329751240) (lf 1008922873220038740) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129722695729) (lf 8707800026287440527368) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691192343) (lf 13086851102) (lf 3691192343) (lf 3691192343)) (node (lf 34638710399003) (lf 116556688949278) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187708924056) (lf 950352990869733412) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 141303956283625) (lf 8707655917696434176020) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351813) (lf 138551552344140) (lf 1351813) (lf 1351813)) (node (lf 35738356228145) (lf 7379535394676855488558) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 950367285326413872) (lf 1990887) (lf 1990887)) (node (lf 141304224751841) (lf 1071947978161750054) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 59927477755949) (lf 819738702581776408) (lf 59927477755949) (lf 59927477755949)) (node (lf 119310502109321) (lf 927843786276061242) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 1153052361456877678) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 8707718983484380266544) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 8707746005082144538672) (lf 155653)) (node (lf 11068532865974057410596) (lf 7379535382582227583000) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8560226109437932765320) (lf 102263038017594) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 7674485120582419595272) (lf 16040960235) (lf 16040960235))) (node (node (lf 1400971) (lf 3375473) (lf 9445831948510564352062) (lf 1400971)) (node (lf 4362477613) (lf 95662612267038) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 123153758945376) (lf 1728707) (lf 1728707)) (node (lf 70926084153393) (lf 9445777875628221857800) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12282175639) (lf 10939662366) (lf 12282175639) (lf 12282175639)) (node (lf 67624193450027) (lf 136347495825438) (lf 67624193450027) (lf 67624193450027)) (node (lf 104576584825608356753915930) (lf 116009483042852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153058410180968664) (lf 1044916484390223892) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10847144912193109418018) (lf 1135020368882270286) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362575929) (lf 9150422825756193669166) (lf 4362575929) (lf 4362575929)) (node (lf 1925283) (lf 1062972119417978928) (lf 1925283) (lf 1925283)) (node (lf 141304157634752) (lf 792726996932493354) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 1335435) (lf 3490121) (lf 114354578489400) (lf 1335435)) (node (lf 34637904994343) (lf 864774699795087384) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531386436) (lf 8265096213702441074752) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129722466349) (lf 6272640657369000624136) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95667109314694) (lf 3506553) (lf 9445831971600308535400) (lf 95667109314694)) (node (lf 12282388627) (lf 1135007169977434142) (lf 12282388627) (lf 12282388627)) (node (lf 729159) (lf 1004399483054063624) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 8707628892800135020558) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972861642219094152) (lf 107213927465004) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570860077) (lf 7084369473998944649260) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 950352991003951142) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 7010555471708161441828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15637733541) (lf 13087260784) (lf 15637733541) (lf 15637733541)) (node (lf 1663171) (lf 927837189206294574) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 130856849883192) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 855777391849996330) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3408215) (lf 936853181466918972) (lf 1613957)) (node (lf 91277957943850287122137102) (lf 8265096191712208519192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191291231262545068174) (lf 927851481917931592) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856700463) (lf 7231916385199915925512) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1225023082331226120) (lf 89620398456856) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 34638441930803) (lf 1116998268757737502) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023647) (lf 1004393985898496014) (lf 2023647) (lf 2023647)) (node (lf 16712114389) (lf 1062927584633257998) (lf 16712114389) (lf 16712114389))) (node (node (lf 4228112399) (lf 107214866874426) (lf 4228112399) (lf 4228112399)) (node (lf 34638576148527) (lf 864785694911365164) (lf 34638576148527) (lf 34638576148527)) (node (lf 1040479) (lf 116009885696042) (lf 1040479) (lf 1040479)) (node (lf 69826975227967) (lf 8707718976887310499876) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 58827831877675) (lf 1116976278524903448) (lf 58827831877675) (lf 58827831877675)) (node (lf 6912860231) (lf 837769594705231926) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 140751649374268) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 8707800044979138199594) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899151881) (lf 3228003) (lf 1071984262045827132) (lf 4899151881)) (node (lf 131403384971407) (lf 819749693805658142) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192781) (lf 8456634444) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202605) (lf 1071931485487333384) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268876933) (lf 107214061027358) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220062870) (lf 8456339486) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901657) (lf 950352989795991572) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 738671706776043540) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 1117002671837872200) (lf 1351843) (lf 1351843)) (node (lf 864796144299327662) (lf 94566456623148) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 942181) (lf 1098994318964588586) (lf 942181) (lf 942181)) (node (lf 70927023611969) (lf 6567833615037838524454) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8633913990596238000266) (lf 783709903146827800) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 1135007170112225334) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196226605860044872) (lf 1062972121565462608) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391789) (lf 1153018270220484656) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3277117) (lf 9445669811227397324848) (lf 548883)) (node (lf 130303739125925) (lf 837753101091291160) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 900825486107148352) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 9445372551661757775880) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624500363) (lf 3482023) (lf 9003056050843736145988) (lf 13624500363)) (node (lf 11879702701) (lf 95665028186142) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610181) (lf 1135043453861691504) (lf 64327403610181) (lf 64327403610181)) (node (lf 111225898279995991998988336) (lf 666610814203101198) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1253401) (lf 138549404860446) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 136347898544158) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 1004407181514620964) (lf 2056413) (lf 2056413)) (node (lf 8523833403) (lf 9445795896623801139220) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282355879) (lf 116561319805012) (lf 12282355879) (lf 12282355879)) (node (lf 4362543153) (lf 7822284274044454305838) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 1153044111965552688) (lf 1876069) (lf 1876069)) (node (lf 1157563659344150720) (lf 8560081977201117233194) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1089541) (lf 3490125) (lf 134148203708472) (lf 1089541)) (node (lf 61027123601455) (lf 9298059816646293913624) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695823) (lf 9298167925027583557696) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 6494019600652427411464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113261375774854) (lf 3391869) (lf 113261375774854) (lf 113261375774854)) (node (lf 133603213631667) (lf 954865381221548062) (lf 133603213631667) (lf 133603213631667)) (node (lf 974919) (lf 1004407179635572744) (lf 974919) (lf 974919)) (node (lf 68727597867109) (lf 8707655914397899292686) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2080595987) (lf 107214061568046) (lf 2080595987) (lf 2080595987)) (node (lf 1423205656265465900) (lf 819749698637578284) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 6241820749) (lf 122606687027238) (lf 6241820749) (lf 6241820749)) (node (lf 141304224768245) (lf 9445525689442251440164) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 11879620745) (lf 138551552360572) (lf 11879620745) (lf 11879620745)) (node (lf 97926681079912863791333380) (lf 9298167915131978907694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 122608700391484) (lf 15906676933) (lf 15906676933)) (node (lf 3195157) (lf 1062942977796046890) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1098982770468175932) (lf 1105927)) (node (lf 131403519221931) (lf 954846692342661144) (lf 131403519221931) (lf 131403519221931)) (node (lf 1712209) (lf 1008916276150272072) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 9445525674049088651272) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 954873077803057182) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023575) (lf 1004399483456716814) (lf 2023575) (lf 2023575)) (node (lf 9298276040563618513108) (lf 8781532962685419290638) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6509813785) (lf 954870336271843392) (lf 6509813785) (lf 6509813785)) (node (lf 69823216705583) (lf 1135001672419475500) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 950363986388828202) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 8707800041680603316260) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 90068884532266470469812234) (lf 7084324427007554584600) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13490512007) (lf 864791192469504054) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 950373883335802942) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 9445777894319919530026) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490004103) (lf 3178857) (lf 1099008059235991612) (lf 13490004103)) (node (lf 131404458745999) (lf 94563100622878) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 9150593980134220103758) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913489) (lf 8707718961494147710984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295441557) (lf 102265520603166) (lf 14295441557) (lf 14295441557)) (node (lf 1405158271937331224) (lf 1117005965339246622) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14564368537) (lf 1004410478975811604) (lf 14564368537) (lf 14564368537)) (node (lf 70926621122617) (lf 765693304271880212) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1351717) (lf 116559171977292) (lf 1351717) (lf 1351717)) (node (lf 105565935550638) (lf 6863008546213539004462) (lf 105565935550638) (lf 105565935550638)) (node (lf 106994141370981130044981282) (lf 950357389721616432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889525345) (lf 801731997163995174) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 33538393350187) (lf 783709905562746904) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912455614661) (lf 864793390553235514) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 1071984269629177960) (lf 15638257865) (lf 15638257865)) (node (lf 3522863) (lf 1044931877553012784) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 9003074054247129382960) (lf 1204357)) (node (lf 15906250925) (lf 7379562404179991855128) (lf 15906250925) (lf 15906250925)) (node (lf 15772278987) (lf 1008911876090331200) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 8707529810309797806088) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3195253) (lf 8781695128555888640080) (lf 1171471)) (node (lf 105564995961004) (lf 837769590141796382) (lf 105564995961004) (lf 105564995961004)) (node (lf 102762974726248130400632852) (lf 116009886015530) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 7674584203072756809742) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825410069) (lf 107213927055404) (lf 3825410069) (lf 3825410069)) (node (lf 138001528610987) (lf 7084333445201925619756) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826971) (lf 1044957720103157796) (lf 1826971) (lf 1826971)) (node (lf 16846315707) (lf 765702100633337892) (lf 16846315707) (lf 16846315707))) (node (node (lf 15503646887) (lf 1117015865977405536) (lf 15503646887) (lf 15503646887)) (node (lf 140750441922736) (lf 864786794422992942) (lf 140750441922736) (lf 140750441922736)) (node (lf 7047258149) (lf 1062972119552196658) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 9445525692740786323498) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 1098986069003108408) (lf 2483200005)) (node (lf 61026049810471) (lf 83570400526360) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 105561572900928) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833233580) (lf 7231889363602151653384) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5435940873) (lf 3506557) (lf 5435940873) (lf 5435940873)) (node (lf 16443138197) (lf 1135009369000722462) (lf 16443138197) (lf 16443138197)) (node (lf 1827033) (lf 1004417075240370184) (lf 1827033) (lf 1827033)) (node (lf 139104933028083) (lf 7674647253467540111374) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 35738356244511) (lf 7379562415175108132908) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980386013) (lf 1004410480183771174) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653533) (lf 1153011673150717988) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 96768164659336) (lf 837753097467183128) (lf 96768164659336) (lf 96768164659336)) (node (lf 117111478853765) (lf 95665968250926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 129749620514876) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 7231979454286396899370) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 1062957271447273532) (lf 9597689991)) (node (lf 105015240155279) (lf 1008889887871205400) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434569) (lf 113257214492748) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407143362735) (lf 882780298319167496) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1243006692703223812) (lf 954870333587488792) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730989123407757334) (lf 1135017065582231582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 1004407180038225934) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 9445669792535699652622) (lf 8523800691) (lf 8523800691))) (node (node (lf 532505) (lf 107215269527616) (lf 532505) (lf 532505)) (node (lf 69823216672799) (lf 9150539918246993887276) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345441489) (lf 950373881993625642) (lf 141302345441489) (lf 141302345441489)) (node (lf 70927023841393) (lf 9445777891021384646692) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 102815948431499) (lf 7822194189957278826520) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259987013) (lf 1135007169977614390) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1071979319612260414) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 9445831937515448074282) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13490135177) (lf 3309929) (lf 1153055653616320572) (lf 13490135177)) (node (lf 8781505959783715651726) (lf 94565516541982) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123159329751240) (lf 1008922872280514644) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856716849) (lf 8781532959386884407304) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408773) (lf 105557613084702) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 116555749425182) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 1062972117538930708) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950943320) (lf 792714902304587796) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1315106069256880132) (lf 10939662412) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 35738356260913) (lf 9150404811357684154414) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 116010288382000) (lf 1876163) (lf 1876163)) (node (lf 70926621089857) (lf 936839987327369254) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 59927477723179) (lf 7084369463003828371480) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311039013061) (lf 9150485882748046737466) (lf 119311039013061) (lf 119311039013061)) (node (lf 16712016073) (lf 1099008065611399276) (lf 16712016073) (lf 16712016073)) (node (lf 3162419) (lf 1153018270220517424) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 8707718984583891894322) (lf 1204359)) (node (lf 26941189349415) (lf 8265006119719660945432) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 8265069192104676802624) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712109) (lf 7231862342004387381256) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 43433863667727) (lf 3408249) (lf 9445831958406169002064) (lf 43433863667727)) (node (lf 11289920813158002606098) (lf 954863182198259742) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8117540287063797563540) (lf 1004392885984198664) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 7674593210272011567118) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252196339615170568) (lf 1116987276527599660) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998013082) (lf 783720900679024684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 1071979317867429924) (lf 2056395) (lf 2056395)) (node (lf 68727732084797) (lf 8707628904894762926116) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 127005875298439) (lf 123158389571680) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 8265069182209072152622) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 116011227922488) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 1044928579018096682) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 1071986461069115448) (lf 10000343173)) (node (lf 34637770711055) (lf 8265069170114444247064) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 1008916274136842312) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574827) (lf 8781415865796572561416) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 401417) (lf 3408255) (lf 401417) (lf 401417)) (node (lf 16376021140) (lf 927847081589604382) (lf 16376021140) (lf 16376021140)) (node (lf 1728711) (lf 1071979315988381704) (lf 1728711) (lf 1728711)) (node (lf 139104933028069) (lf 855761998687207438) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 8265006130714777223212) (lf 69823350956087) (lf 69823350956087)) (node (lf 2072797) (lf 1071979318001647654) (lf 2072797) (lf 2072797)) (node (lf 1153060609606910172) (lf 1044925280483246116) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 127555161342088) (lf 927825091356770328) (lf 127555161342088) (lf 127555161342088)) (node (lf 8412670170696942895236) (lf 7084387493895012302902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986815079) (lf 130856044576828) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 7674728333653995716650) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 1062963868517138492) (lf 13355835527)) (node (lf 96218744414351) (lf 9298275989428408090648) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965263) (lf 1135030259721961548) (lf 7583965263) (lf 7583965263)) (node (lf 131407344681134) (lf 882780298319200264) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10268876947) (lf 107212585173016) (lf 10268876947) (lf 10268876947)) (node (lf 855784546461073558) (lf 123151745384478) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967257) (lf 1062972117136277518) (lf 8120967257) (lf 8120967257)) (node (lf 16712130743) (lf 9445795893325266255886) (lf 16712130743) (lf 16712130743))) (node (node (lf 303139) (lf 109964249628744) (lf 303139) (lf 303139)) (node (lf 106115691405495) (lf 9150593961442522431532) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564942032) (lf 1062965521945559082) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023808609) (lf 6494019617145101828134) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 129205167022219) (lf 9297933715856727310360) (lf 129205167022219) (lf 129205167022219)) (node (lf 57730333745221) (lf 1008906379606097974) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 1062965523690389572) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260715) (lf 855780690384846896) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2885902347) (lf 3162479) (lf 8707908142365311565886) (lf 2885902347)) (node (lf 3288719405) (lf 819750793317302302) (lf 3288719405) (lf 3288719405)) (node (lf 15034097864) (lf 1135023662652325972) (lf 15034097864) (lf 15034097864)) (node (lf 70926084186193) (lf 8781587002582412951560) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3691241495) (lf 113262784528414) (lf 3691241495) (lf 3691241495)) (node (lf 67624193466427) (lf 123152819290142) (lf 67624193466427) (lf 67624193466427)) (node (lf 761931) (lf 1004396186398179364) (lf 761931) (lf 761931)) (node (lf 1153058410315284712) (lf 81367887446036) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1876133) (lf 13087260748) (lf 1876133) (lf 1876133)) (node (lf 4362592313) (lf 7600896323561772761134) (lf 4362592313) (lf 4362592313)) (node (lf 1892547) (lf 1004410480854859824) (lf 1892547) (lf 1892547)) (node (lf 141304224751809) (lf 1153012772662378534) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 59927477723173) (lf 9150404799263056248856) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 1008908578629353530) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1153055659991761012) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 8781505959779352690736) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 8560226095687728234544) (lf 90119)) (node (lf 11879686315) (lf 837753098675372056) (lf 11879686315) (lf 11879686315)) (node (lf 8560262138234951729288) (lf 9298276008120105762874) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 8559928836122088685576) (lf 16846266603) (lf 16846266603))) (node (node (lf 1663115) (lf 3408241) (lf 8707800059272789360708) (lf 1663115)) (node (lf 7583703085) (lf 927837185984806942) (lf 7583703085) (lf 7583703085)) (node (lf 1990867) (lf 9298276029010826690656) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 9003074032256896827400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159251) (lf 13087146014) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 138546787516446) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827037) (lf 122606552809508) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 1062930883168141332) (lf 2056315) (lf 2056315))) (node (node (lf 10847144907794593103878) (lf 1008922877850550356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 70922862567481) (lf 837765196658720814) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990851) (lf 1071972721602969648) (lf 1990851) (lf 1990851)) (node (lf 1157563659344150720) (lf 7010555475006696325162) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1597579) (lf 3375437) (lf 127550328635448) (lf 1597579)) (node (lf 26941189316623) (lf 900803493458673688) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285802504266) (lf 954868682575216704) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68726792233005) (lf 747672308961034248) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113259295359110) (lf 3187075) (lf 9445804952201567518828) (lf 113259295359110)) (node (lf 16308953267) (lf 100064014286878) (lf 16308953267) (lf 16308953267)) (node (lf 974937) (lf 122604673761288) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 792711603501269006) (lf 2007157) (lf 2007157))) (node (node (lf 118757524684936) (lf 864786796906020910) (lf 118757524684936) (lf 118757524684936)) (node (lf 68723839311917) (lf 8264961094718503436332) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321749) (lf 1004396186532397094) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419804) (lf 7674638258362913259556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11879637129) (lf 1135043456478969976) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 9150539919346505515054) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 140752454680632) (lf 15638241477) (lf 15638241477)) (node (lf 3293455) (lf 882798990016872490) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 1044939574134423612) (lf 11074183301)) (node (lf 97318524510375) (lf 954846691403137048) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297806) (lf 954873080621727816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 7674638242969750470664) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 107212584501272) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1135012667535654942) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826967) (lf 950352989393338382) (lf 1826967) (lf 1826967)) (node (lf 16980549861) (lf 1071934784022216718) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572064459407374) (lf 900827140743299136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 900814488574951468) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 122606955462698) (lf 778271) (lf 778271)) (node (lf 115457138711704186634747998) (lf 7674728330355460833316) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 90067113590792198824411146) (lf 1134990677302820888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302181895) (lf 7600923349557583544374) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 140746079068220) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 9445669807928862441514) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143286557491204) (lf 3260771) (lf 1099005860212703292) (lf 9740205143286557491204)) (node (lf 105015105872015) (lf 837764092583575582) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223437) (lf 1135043453861691468) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946257) (lf 1098953083654209544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253525) (lf 100066497314846) (lf 1253525) (lf 1253525)) (node (lf 66524816023607) (lf 954876376337989662) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272277) (lf 1004396185324437524) (lf 15101272277) (lf 15101272277)) (node (lf 66528440393785) (lf 8781388850795878055956) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1368227) (lf 1135017070347386952) (lf 1368227) (lf 1368227)) (node (lf 864796144299327662) (lf 9298276000423524368428) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 876647) (lf 1099000916034355242) (lf 876647) (lf 876647)) (node (lf 70926889590897) (lf 792724797909237798) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8633913991695749628042) (lf 7600842268271616311320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754491495030974873608) (lf 7600923351756606799930) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13282196226605860028488) (lf 1071979320820219984) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506477) (lf 855780690384879664) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277119) (lf 8707908134668730171440) (lf 77978150488493595035746308)) (node (lf 15906218155) (lf 9150422813661565763608) (lf 15906218155) (lf 15906218155)) (node (lf 5302231115) (lf 9150485886046581620800) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 6272559592575707807752) (lf 16040943819) (lf 16040943819))) (node (node (lf 1417355) (lf 3506545) (lf 9003074065242245660740) (lf 1417355)) (node (lf 106114751783085) (lf 1116988373152940062) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135043605) (lf 136347898544240) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991730552880) (lf 8781316789903305113614) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 31337759301653) (lf 138551552344094) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015911276699) (lf 138546921832478) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810587) (lf 950373881590972452) (lf 1810587) (lf 1810587)) (node (lf 16980599027) (lf 747687702123823140) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745419399) (lf 123156241973344) (lf 11745419399) (lf 11745419399)) (node (lf 8657575993) (lf 8265006131814288850990) (lf 8657575993) (lf 8657575993)) (node (lf 7315726437) (lf 116010422599730) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 8707655929791062081578) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 140746078781496) (lf 1409359877)) (node (lf 61026184060943) (lf 900803496814116888) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 1008911878103760960) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 765686707202113544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927837190347636870) (lf 3416479) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8929061901273685835922) (lf 1008908577555300382) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 936823494854443016) (lf 581655) (lf 581655)) (node (lf 68727597867093) (lf 8781442890692871716878) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959676955) (lf 107214061682734) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 7084387488397454164012) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 116009617293350) (lf 8389369941) (lf 8389369941)) (node (lf 141304224768237) (lf 90163980468260) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15637815461) (lf 774702701744472088) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115941660810297348) (lf 1008901982499110958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 116012436029500) (lf 15906676901) (lf 15906676901)) (node (lf 3227925) (lf 1071950177185005610) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 1153025966801928252) (lf 2617319431)) (node (lf 105015240155303) (lf 1008889886931681304) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523156041) (lf 1117002666804641864) (lf 44535523156041) (lf 44535523156041)) (node (lf 110621361578709332567638062) (lf 801715504489578504) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12013707411) (lf 900827138058944536) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 1008916274136809502) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 122605076414478) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 8560226076996030562318) (lf 2023543) (lf 2023543))) (node (node (lf 532511) (lf 1008911880586788928) (lf 532511) (lf 532511)) (node (lf 69823216705567) (lf 9150512896649229615148) (lf 69823216705567) (lf 69823216705567)) (node (lf 8657838161) (lf 1004407181917274154) (lf 8657838161) (lf 8657838161)) (node (lf 115457101795695841518534718) (lf 9002947946860493013028) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 90068884532267569981440010) (lf 7379472332187444281368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503843527) (lf 900819989488533558) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 1004417078864248894) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 8781713122063677227050) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268778629) (lf 3211625) (lf 1153051255569743932) (lf 10268778629)) (node (lf 7010555477762724118670) (lf 927836086473162782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965257) (lf 1135020364117442638) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913457) (lf 8781505937789120135176) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220741) (lf 107214866432030) (lf 1220741) (lf 1220741)) (node (lf 1405189058732695606) (lf 1135020364117164062) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101272265) (lf 1004417076045676564) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077753) (lf 765693304540315668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1315075282931302404) (lf 116561319460940) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 105015844192430) (lf 7084369475098456277038) (lf 105015844192430) (lf 105015844192430)) (node (lf 1892581) (lf 1004400585250062384) (lf 1892581) (lf 1892581)) (node (lf 70926889525313) (lf 91263492096038) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 59926672416811) (lf 9150368770466037219352) (lf 59926672416811) (lf 59926672416811)) (node (lf 110514274869385) (lf 9150449853951027707962) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 1099005867393450088) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178801) (lf 1062946276330930224) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 9445795912016963928112) (lf 1335429)) (node (lf 15906218149) (lf 864774696439644184) (lf 15906218149) (lf 15906218149)) (node (lf 13893197963) (lf 105560633081920) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 6272631650169745866760) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154370575) (lf 3277173) (lf 8781713142954398154832) (lf 3154370575)) (node (lf 1466419) (lf 864791188308672542) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 122607358337072) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896947) (lf 8707601871202370748430) (lf 7986896947) (lf 7986896947))) (node (node (lf 31337759285257) (lf 1008900885470511148) (lf 31337759285257) (lf 31337759285257)) (node (lf 855786745484361882) (lf 783720898263105580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 1062965521542905892) (lf 1728715) (lf 1728715)) (node (lf 16846250171) (lf 7010528450110397169700) (lf 16846250171) (lf 16846250171))) (node (node (lf 15503515783) (lf 1135030262339436640) (lf 15503515783) (lf 15503515783)) (node (lf 17181450430) (lf 9298059828740921819182) (lf 17181450430) (lf 17181450430)) (node (lf 7852630117) (lf 1071979318806954034) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 8707664936990316838954) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 1153029265336860728) (lf 4630683653)) (node (lf 34637770743823) (lf 1116976278525280280) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 1116998269160849472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554371817644) (lf 7674611221371986198536) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 401423) (lf 3539325) (lf 401423) (lf 401423)) (node (lf 16443023509) (lf 102263037575198) (lf 16443023509) (lf 16443023509)) (node (lf 1777863) (lf 1044957718224109576) (lf 1777863) (lf 1777863)) (node (lf 16712114419) (lf 78069352562702) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269899) (lf 1008913531129298998) (lf 1269899) (lf 1269899)) (node (lf 69823350956091) (lf 864785691555921964) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843421) (lf 1004417077253636134) (lf 1843421) (lf 1843421)) (node (lf 139104664527069) (lf 855774093315112996) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 127555161342116) (lf 864774695634059288) (lf 127555161342116) (lf 127555161342116)) (node (lf 1026937276696404162) (lf 9298276001523035996206) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9003074085041038983332) (lf 129756532932668) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490073) (lf 7674701312056231444522) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 1071964470836232252) (lf 11208302727)) (node (lf 131404458762415) (lf 1116976278525575192) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465225) (lf 1008922871206674508) (lf 5436465225) (lf 5436465225)) (node (lf 131407344877774) (lf 936823494652919816) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10182981044251920580612) (lf 1008889885857439768) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642841255) (lf 109959619084318) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 1004410478573158414) (lf 8120901717) (lf 8120901717)) (node (lf 8523800631) (lf 8781695092272004923406) (lf 8523800631) (lf 8523800631))) (node (node (lf 794649) (lf 1116999922857476160) (lf 794649) (lf 794649)) (node (lf 69823216607263) (lf 9298113870836938735660) (lf 69823216607263) (lf 69823216607263)) (node (lf 9445746397716005191888) (lf 1004417077522071594) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 70927023841377) (lf 8781713118765142343716) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 129205167038635) (lf 8264916047727113371672) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874311) (lf 100064014467126) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1099000917376532542) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 801737494722134064) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900803497552822404) (lf 3342697) (lf 8707746012778725933118) (lf 900803497552822404)) (node (lf 8781505959783715618958) (lf 1116987273641295902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027440328) (lf 9150593983432754987092) (lf 14027440328) (lf 14027440328)) (node (lf 70926084186217) (lf 9445615746041636225032) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1237015) (lf 107215269134366) (lf 1237015) (lf 1237015)) (node (lf 34638710399027) (lf 1117009263874179102) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 950350791846445092) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950812216) (lf 7010555462912068419604) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10773348923200854310916) (lf 13087146060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592317) (lf 819750798149206062) (lf 4362592317) (lf 4362592317)) (node (lf 1876131) (lf 122607358148656) (lf 1876131) (lf 1876131)) (node (lf 70926620958785) (lf 1044926379994873894) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 33538393350181) (lf 7379517368183718068248) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035269) (lf 1008908577555447866) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 1099008066416705644) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195187) (lf 7231979457584931782704) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 9003074055346641010738) (lf 1335431)) (node (lf 34637904994347) (lf 864774698855563288) (lf 34637904994347) (lf 34637904994347)) (node (lf 59929625468997) (lf 927847083871420480) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722662989) (lf 7674584199774221926408) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 81605370723245044522893318) (lf 3424633) (lf 8781713156148537688168) (lf 81605370723245044522893318)) (node (lf 11289920815357025861650) (lf 1008906378532012062) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406036) (lf 1004393985495842824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 6494019603950962294798) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122707067016) (lf 1116999921515298860) (lf 84122707067016) (lf 84122707067016)) (node (lf 1126002723126591642) (lf 9150368781461153497132) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 1098994318561935396) (lf 1663131) (lf 1663131)) (node (lf 70926889558077) (lf 9002776810074652622884) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8486322024707295297670) (lf 136352529055856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 927837188266770478) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 122608297689144) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 1062942977796014122) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 1099008059235991608) (lf 13221568645)) (node (lf 61027123585063) (lf 927825093638864920) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858267791) (lf 109958679593032) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574823) (lf 9002776794681489833992) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 663561) (lf 3441023) (lf 663561) (lf 663561)) (node (lf 134152365310100) (lf 954868679756480542) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023635) (lf 1099000913752653832) (lf 2023635) (lf 2023635)) (node (lf 139104933028053) (lf 882783596854083598) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269909) (lf 107214866579514) (lf 1269909) (lf 1269909)) (node (lf 35738356146207) (lf 864785693971841068) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826911) (lf 950356289807319082) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703836) (lf 1062939679261163556) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 127555161325704) (lf 954846689523646488) (lf 127555161325704) (lf 127555161325704)) (node (lf 1026937276495052932) (lf 8264979114614571089974) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 130856849883196) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 8707746001783609655338) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 1071971067906097212) (lf 11208417415)) (node (lf 131403384971431) (lf 1116976278928293912) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 123153758814284) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407076245678) (lf 936823494652952584) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10268876947) (lf 1116999920173121560) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220161190) (lf 7516815390) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288921) (lf 1071979316391034894) (lf 6510288921) (lf 6510288921)) (node (lf 16577880247) (lf 9003083042754686468110) (lf 16577880247) (lf 16577880247))) (node (node (lf 319523) (lf 954873085252239432) (lf 319523) (lf 319523)) (node (lf 106115691405487) (lf 9298167914032467279916) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564909264) (lf 1062972119015325738) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023808577) (lf 6567806593440074252326) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6862972516324592599178) (lf 774702707247513624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 1008906380545622070) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044900) (lf 1062972120760156228) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 936845484885475376) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033517067) (lf 3244399) (lf 8781695118660283990078) (lf 5033517067)) (node (lf 4362477615) (lf 837765192095219742) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 9298276022413756923988) (lf 1728595) (lf 1728595)) (node (lf 70926084186161) (lf 9002947931467330224136) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 84022336846697872777953286) (lf 116561319460894) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33539064487979) (lf 1117015860944044062) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 950356289404665892) (lf 1007709) (lf 1007709)) (node (lf 1153058410315284696) (lf 1062930883168108564) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 15369347237) (lf 1008919579315667022) (lf 15369347237) (lf 15369347237)) (node (lf 70922862583865) (lf 7822257252446690033710) (lf 70922862583865) (lf 70922862583865)) (node (lf 1892515) (lf 950373882396278832) (lf 1892515) (lf 1892515)) (node (lf 141304224555201) (lf 9003074048749571244070) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11068532859376786292772) (lf 9297978751853001097240) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 128107132035209) (lf 9150593969139103825978) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 6272532570977943535624) (lf 7449960491) (lf 7449960491)) (node (lf 3178809) (lf 9002866888664269963312) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p32526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3a435c56d0f3221aa5abc5fd039120ce31888198c0e182429148158f0a3a023d0c6050cb11e6e71b8e47218e087c16b8e6a8f2b162c015819d0b1600ac370810905c91e3e3e686b391521f62166c1a10599107e12381e0859b0b3472f440b81960a62178c2310f1e38da166c40b1cd60b3473f841f05ee0bc220fc41f0d6638da3c8c7950ff51e3e10d823f047a30ea359ce290422395c2058e6b05920b3473f815f2206384c0b28085035e0acc73c8e510b82032c14c87f70f221f340c2821b047e078c3088e7c883f395c2058e6b1c520b241668e7f02be440c709823105f206bc1598e791ca21704065818522120a62205c2cd1cfe107c72f8e7b081638dc0fa85fd1c52057c8818e131cae0acc72880cb058e0bfc14c87f90f261f6c87c81cc88170b3473f8e292206084472b81650492010c0d782b31cf2394416380851c26394406585c102be32c465a81e303be160c30a861105ea0c4c73e82990fee1e443e68185081609040268e05005603442658443015d107e20f8e5e8d2742d406a441f859a39fc2d98e2902be440c70982111cae05946588cb5083e38dc0d782b31cf239442e080cb058e0bfc14c87f70f221f3405686931c0a0dc41ea4693859a39fc10882b31ca20bfc714815f1cae0b1c8818e1301960a643fb87910f9a06bc73c85c10d261bc4740839107aa3112349c2cd1cfe38a40af91031c26395c1598e5101960b1c17f829905de1fd445387fe883f182c124863303c2078c39b87310626228a178c2b31ca10b3671482f1059a06bc73c42cd8422395c1648e6b1cbe057c2e082cd0e361c8c38f8e7b1d0216bc1c886330bf218143058e7d1c6e08d41ea8e0500f602b43e687910fb2073c19281ca87ab095414a42cd9cae170437785912206384c40a85e307a6443c35988930f1e1f2c72b86ef0b22440c70985c1102a178c1e9910f0d66225c3ca88190bbe0b3416582c907ba0f5473843dd8742012c2da83ba87ab440c70983d3221e084472b86ef0b2239ac3538cb3195e32c41ce83a7006e0f741ea83b10962210c42387a10f36215441988bf22162e9c3498e7b083e189433b855116ae3a043bd8b508d2721f443085c10b22057c65985af0c6a17e4302860b0ada39f471b8e750d2619ac05687490ca6103c21a4ba7842217045aa817d0c4a39ec31a86050c1638dc73a80ad174e0954702510f8916123c738910d8742012c2da83bc902b395c37785912206384c4378791112a1acc245848f1ce21eb61d0804b0b6a0efa178ce292206384c72b81af1cf2164437785c10f5a122c2478e710742012c2da83bd07a6178c439879510060bc23d6ce29035e39e42e08e570dde16448818e13102a39c41d0804b0b6a1eb42f183d307751eb60af886d10de1e3c3c887cb0f5a102c000800901b120568818e13006e0e9c1ce81af1cf217041088e570dde16440af88150f1e1f2c0c282f110021e4440b8895075e443435942f185e2395a886c2110e36443473d87231cbd44362d786330c0a182c73a4815873a164440a886d11260ec42ef86b30c421c6c31b8e7aa21714ec2515105914e1f5a178d0b505e1440e1088e57220a39ec2d781a1035e0ac415b8e291cf2397c7288e7f02be170416385910d2a440c38d86330c0a182c73e8e37046a0bfc0c2829b22131f34883c8a90fed441615882b71cbe394473f87230b2e440e34a81631cae06840d78e291cf20b1c37786b111261e3c3e587f50816002414e510189760b9287fc4e921fb14ec24f50fb8492077a87cc21100f240e60218092a0631f2c3c787ff05dd409644c87c29c7b185404681e4988b02b470248658f2621942b64c3b9c0a39f4044861103c518e629984e70ab118de31b85710c7102b60b080510466061a055c0ab003602b21bfce3d06fe30fc2298c4486ff11a422e8c3a86f30dfc818902506f240e21bfc37f20c20dcc83d437f86fe0e1c82250f79cbe3a041c38e569c7b11bc231845718a9380e02785c1030d313e34183e1189d229625a84b3026e228e046852290471a7c2d286cc8f6f1edc4118e09046e38f2411c243047237fa3dbce331c0608ec737479f8ba21814330479d914622943ce879f10461edc1f484af023943d645190f3911a208a863ce291c8e087471b4e75a18e08d473e83d91ce9431e71b83d91c6935f62a590c68cb7097c308865a9af735f46bd84cea1e30c34157858103cd43be1b68d0ca1db438c32b46a1899e148c35086e2a1d70c7c38ac7170e2a162a205c5c10311101620584b7080943a61d084990b620efa873c3a10b6a03cc1df50e58436025c86e50e38c1e183429150e1882a148c306844aa1bf13dc09250dd9362026c4de50db826a04dc01550d989ee049a86bc8570bcf22bc41e45e58bce15842f250d5915e215a869c40f0845434620b844aa19f05940b381ba906f1e7c41b50cd83a20a3413a50cb8e2643260e8831ca18f0f2422450c5879215242398444a1871c4c39f465f8c22079a32ec65f0af2197218cc4f9024d04a60ef81e30272184c30a8522823f04a425d811e862f0c642908316a18316ec2ff864ca17f16942fb50bd8c5a18bc2c550bb89ca0ba437b50b98cda199c83150b7a16e056c0a78afea16f2b140a88c2aa16b384c08a8e56a16739f473d86691c8d42c604180870a4542be0b0823905f20722856c15d02e5) (ReplayFast.packedGroup 6 0x5ac1668e1f02ba1d0471b8b151c520bc487b912c962b1d0471b841f05ea0b3470f815d035239e42ca8b150436094c8a08e7c962b0b3470f8e790b2a1d0471b841f061e0a8c17a8e6b02d60b3470f815d162a067c2e88e7d0bfe08e489f4b159cd6016c7028237162a2c4419d8a628e83107c735830f1cae397c1b9816f0f7e0a8c4538b250f9645a458a83531689107e735830f1cae05ac72f837306ce05bc3df88a70f96107c59782f91c6e45a458a834b14d1107e0b5836702de1f0c44c880b1cae0dcc16690f903760c3c20f8e7b22a61d0471b441f82d60d9c0b787c31132202c20f8e3705f245da20fc291059a43e40dd8e79061e05ac20f81df0c2244ec0448e7d0586381433182431651454e305841ea1f306a471490f91cbd452e12c8294a1f305ac18782f11cae0b241668e1f02ba0d9c0b787bf114e1f2c8b181851c6e171487c8e7d0c22078287bc8a70f7e05ba658c5d11c0a1a4e02d819e86cf0b348a58e1e861f0c3c1038e36861f0d9c0f48e291cbe05bc3df88a706ca39f41878e8121ee1f0c44c880b03d2085473d872106590d962ff8e12861f0a4c0f48e5f1cae0b3470f83671c5205bc3e088a9100245f48bf8e0504aa0d940868cb1196a454c1c282ed05e60b0c372830f0f161e1429a90e286cf0b3470f81e902ba05bc3df88a70fae0d9c2e88693228f39f470291218bfe08ec03d81ca86cf0d940868e5f03d20b3470f816f0f8222a440091210f7e229c3eb828d052605ac0ae819f00b6381403d91471cd645e411d8e7d06ce0bd40e685f90cb145e603d82cd1c3e05748bc81c6a28f01ec19782372301448672b82c305ae0bb41b98e6a902b1a4c0cf436582d6451c714836500b609441038e3703d2395c72f816f0f8622644058693033e0b5c73583730e811a4e02d816f0f8a22043d887bf114e1f5c2bd857d032a174473e85ff224205ac1668e1f02ba0abc17a81cd00f2002c01580410d250d968a38e29102a081c71b8e0506ca086c11d91859cfa460e2e8865886cb081c71b807b228e38a40f482cd1c3e057472f9181049e0b5c0b787bf114e1f5c0e382f505260d920b7c2cd1c3e05740b7518183d20b3470f815d1cd60be40e387db11321f0c0b8859b042a39ea8a3c2071c6e07a472b82cd1c3e45f48a38e0522ff0144119815d22fe061c2b0856702e2456c8bd517f82ba1f2c3e688a711521efc3ec81710ac645ea8bec2cd1c3e07a40ae8e6b0592397c8b188a70f7e05be0b8913502de166c73f83bf1cf5454e12a917ca28f09541498181102a0b348a99146a2fb444c0dd51539cae081c71b81e90bfe08d470988a70f7e454c4f083851cbd454e1668e1f02ba42d40b882b522a52036440880ca28f451c0dd430f861e0d928a3d1131cf920560f482151cf6397c40a82c3228d45ee03d82330395451e1668e1f02ba166c72b81710f86226440587c1115220041c282ed216a0ad473f8723065920560f482071c6e20547148e57059a387c0ae82151cf6166c72f81710f7e229c3e587d7228e39ac3e1889910160a4c146917722f30bd41b351779cae0e141944e13846a384a890c0c7019e1a4a709c5c522411a4e1668e1f1c2600d434951478592451a40ac2cd1c3e085473d859b040e38dc0f4815d02e2397c2fc81e9059a387c0ae87bf114e1f5c40a81cd05ea45d240ac7c31132202c3e088a91002395c72f82151cf615e40f4816b00f6381402d8251033e0a4c16182d71cd60dcc17c832b05de1c6c39086e5102945d62fc82cd1c3e05740e681cb05f2086c73582d7227545ce0ae816ea2e314cc24f516f8dba45b627a85f50e0145ae0ae823f030945a612382491c5243e473551578112455a8b3c53d0e75459645387bf02e9458e3e587d7228d45861668e1f03e2057485781c71cfa01ec12c8e04a2bf159c0c5515d83fa397a8add1050f7d456610a86369037214c40d51578496078a8aac71b0c6215bc32c51538b3e39fa8a8cba70f7d453e1668e1f02ba086c12b911b0391453629e8142a29707c40fe8e371cf602143059144a29301440c5514784620be40e481c70ace001c0c55145840e0792899c6632265450e1ce848f075d45062ff913fa27a0722893c22100f6449a89ec7db11321f0c0b8513b82d615e42c0819f003a0aba857c5ff215d44e63e08c3b051544de00d8023033e15ec15743bf8b560b3470f802d007200d47388e13074212641df513582ba167c0b851338bf618a2898c2cd1c3e44be0fb8e5ea25b1f5c3e581c9038e159c0038186a2571f0c44c912990160ca2893c15d03d6071a892c4e9099d43a60ae859502ed1c1602490e88dfb1bf425c870490e32264438413d827a04ec015512382f218d2166c179059a40e2890c1610f961f5c0c380070395447e73e826d1c0944763ed87930159446e2ff8e7ca233160432c42cd8102381416680b71c8d2ca658e818d1651445e17a8328a22b04ec18d51138b8e1962888c15f058e0a6a3d7c7af221f2264405510b8a7a1cfa881c15f043606140c382cf00a239ac1308e04a1f3086c0af82c9030a060c2e280511cfa09947024e758cde177a659c0b71c090ec61ce859d091e0ec23fac8a70fe91d0617c83288e731ce42868740995f01742674c4587420efa44bc881112d30ee45487f090f739f470280890cbd1e663cc887a974f229c3e547938f26)) (q (ReplayFast.packedGroup 6 0x140ba422d839a39440bb8e7f0d2a0b3470f822b1cd6086c0ae82f11c6e08b4714825106ce381403d81cf0fb622643fc829b058a395a116c2f11c6e073472881771cfe1a541668e1f045639ac10d815d059e0a6c3fd88810fa21f741df8e0504b239f42ff85c504590efe03d805122be073a178c1cd1ca205dc73f8695059a387c1158e6b043605741258247049a38147148e7d059e01442e2829b2212062a0bbc2cd1c3e0efc0bb858d0b3639ec17882090d27182c31a42f1877e05dc1158e6b039a39441668e1f1c6e0c0c3e78e0504a238a434982cf0fb622641784693845639ac0e68e510606086c34942f18aca057417847cf84561f3c1668e1f077e05dc2ca8e79012a06a413c47cf877e05dc2b0822b1cd6086c0e68e51059a387c0ae824d04a6096471b8e291c0a0c0c167805100f6062c3c781ce877f08ac735821b039a39441668e1f02ba159c1b38e29059e0efc73e824d04b238dc702830300a2062c3e688a90fb21a4e8b08e5e877f0734728822b1cd6107c10d82cd1c3e05741b38e290ace0734728822b1cd60b3c2ff8e3704963814028818b0f9a22a43fb856b05350d9e1238253223638da0bbc22b1cd60734728817706ce0b3c71482531cfa16ec0d48e7886cf08ac735821b039a39441668e1f02ba0d9c73e824d04a6096471b8e291c0a0c0c028807b039e1f6c44c87cf03050d9e2b4822b1cd6086c0e68e51059a387c0ae85c51c52091c1288e371c0a0c0c03d81cf0fb62264178c7f9053505de1788e7b045639ac10d81cd1ca20b3470f836711521f043ec87f7077e38dc0bb841f85ee397a0bbc2cd1c3e45740e68e51045639ac1238e29059e0b3470f815d053200140bb43bf82ba0c0c0f98b5686cf1f341788e7b1cae08ac735821b039a39441668e1f02ba45a471b830303e644f45ab436582ba05d2178c3bf045639ac10d81cd1ca20b3470f815d1cbe0bc40f88e370496091c7028e2900a20b3c58a818a85e3073472882cd1c3e08ac73582f7043605740bb87bf114e1f2c3eb81c9083e38dc714824b059e4524702422d8316001c0e7422b859a387c0ae822b1c52093c12d826904ce391c71b8e7d1c0a07ac1b391208457397c1168e37059a387c0f8822d045638da116c1cd1ca20b3470f824904c6391c73e85c522061f2c45387bf225e05ba115c16f0f7e229c1668e1f06ca45fc88f41cd839a0b3417881b4843f010401541cd839a08ac0b787bf114e1f5c178816b059a387c0ae821f1cd60b5c349913b221e08b40f38e051c6e448473e9113037d1a4e10f8e6b045605bc3df88a70fae0b3470f815d04b609a413391471c6d08b634981be84570bc48988e46843f395c1788e4706f607341668e1f02d6057410f821b045638dc12f87411cf642cc2cd81f9051608b40b847418c16021410781e48457087c1788e47059a387c0f5816f0f7e229c3eb822b04d632ca115ce47059a387c0f58740843f0bc472382cd1c3e08ac71b81eb02de1efc45387d7043e1d0673e90af1cbd087e3a082cd1c3e0bc4723822b1c6e087c0f5816f0f7e229c3eb815d0f4239ec2fe81cb00f638143e1c05b01491e862e887a08e830bc4723822b1c6e087c1668e1f03d605bc3df88a70fae057403c81cb0bf217fc8c2422b9cae0bc4723837b045602140e682f11c8e05ac0ef865f03ce07a430590b3227205ba116cc3b0f8108ae0e682f11c8e05ac116822b10f5073672b82cd1c3e0bc472382f5039a39ac1bd8e5f03ee1d023cdc2c90b8a45aa349c5cd0d250d9e3ed88990f8605ba0e6c2f5059a387c1788e4702ba0c3471b81eb02de1efc45387d7039a39f411185ff039107361668e1f05e2391c71b81eb02de1efc453815d039a086c134912d1c51073672b82cd1c3e397c1788e471c6e07ac1c1816f0f862264405832b0f7e229c3eb81cd0bf217f48aa8e7a839b0bc472382cd1c3e38dc0f5816b02ba07340e4807b218e1e6c658430f8116148a178c16b21ee0bc41b38e5e85e30bc40b5830f21ee384c71b88151cbd384e04290fa902b05bc3df88a70fae0bc440a8257223644fa40ad0b51cf605bc3df88a705e205ac89b91411cfa17fc7098e2905ae016c40a5141859a181432c85d10b8e06ea89bd0b51cf643dc0b787bf114e1f5c178830f02d60b3470f815d1c0a01ec8bf8e2905ae45d48908e7d0ba2067c00e82af0ae618d2887c16b226d42d60b787bf114e1f5c178816b059a387c0ae85fd227e42d400d80790102443c0e5513f859a387c0ae821b04aa072c03d8e04a16b0c3c0b787c31132202c72b8093008242d408f838513a20cb431089d8a1f3004404950f785e20c3c1668e1f02ba0bd41868e371cbe07c40b787bf114e1f5c8a790f71cf617f487c81cca1ef0bc41868e37059a387c72f81f105ea05bc3df88a70fae453c187815d21ee071c87cc07900f643e470250f785e20c3471b830f02d6086c87b801b0102443e702823b046639f471485d105ae067a87bc21b21f2381411d90f70c0a39f287cc0930022029287bc21b047608cc73e91831c5139c62d5873a85e30bc41668e1f1cbe07c471b82f1061e395c0b582cd1c3e05740428e5f012607f401680451cf639c430585a103c645a458ad1650f95107e10d824722c238da178c2f106e2107c17a8b149653443c3e14b159cbe1d06895816e85e3107c17a8e6b061e) (ReplayFast.packedGroup 6 0x58c205455182c22d5a0c1c15f03050a860b182a0853b058c14e429b82c60a6a14fc163053d0a660b18298830f057c0c3418b82be062a0c2c15f0309072e0b081ca838f05840e341c982c207220e7c161039d0eb61ce83ac875f0e741d7417182ba05c221ac5430869125624084948923120424845418a8215423a4c5450e91051e2a381468e9715143a547478a8a1d1a3a7c5450e9d10e62a184388867150c21944378a8610da3f4c8130fd1212e42f884a908b217c422482590be2092426c8a91099219e4548894902f22a440b4809915220223e0c8a90f8120ae446882a8f5322343d4469991421a62258c8a10961218e450889e8c0722bc3014847915e211a414c8af10511f9645787e4909322ec424480591762012408c8111105214e4088876903b204440e47a790a61e9a3d2c8530f4903fe44080fe901f220440748039102200a3d8c8810f612146453885090c3229c43e469991221a62301c8790c0515b6433856c90a321842b6484f90d215b2426c8630ad91416427850490972144282484990961412423c84d0a0912c642384b0908b212425847b3908a12c207fc7b301fd470e2e0818982be06228b0c54122c11d362a2874ca1771b4c85d517189f2470a115c4830455455e2a49170876300dc1d8512182c24482868c16922ad196e2e8865a9c3f152c868465f82d2197a1dbc3a1076d0ef61d083bc8d4b121c35240d1891203420cfc167033d077e0b481de8abb15242ae45598a9215622abc5490aad128e24184a2893b120c24e44a18906128220cc3a508310ee61d083b887770e841dd44458a9611122afc5490abd079e0b481e683c305a40f041e582d207920f1c16903c5111e2a584468887152c22144498a961122225c54b08950b361668e1e855f05ac1574319820a0c623a0c1690e8138f60b48e3ca3c300ac58a81010241477e29b855b8a9213bc2ad51dd8ea221ea8edc54909e2156a24fc4eb093d17be29e84f50d821bfc37e873b0db617bc8e5449f8a76120c079849e87cb0ea41f2449f8d8a127a8ecd17d0ded466629d848301e646628ebc4cd024547562a583c9099d474e091811f099a018c38085d707d5474645a882d90be20b2420c84111691f5e1e190d307ca1f5c41451cf820a04928e6c2df0e51472e388870f0b15472628791c78a421cfa410c8a1104145ae37c889b117322ec2a288b90e9122662a4916a8ff322643fc51c58dba1b0437f48078e1a15141a486d70e911f3e3e78806a3871b7438151b38a9246ca8e0c6d30df146fe30c873ca23f13b488f44938902124a8d9c535236546f62a4855aa3770f0c1f447eb911a1fac12248898d22227c45088888f2f0ea41f1400f801e214c3cb511f8d92447a8dcc48101a612528dbc4cb0241210642f8840a36b15248d9c4f30ab520be45d882ea3631c4c86a51af8a8a1b448d74e6b82d239aa8d7c6430d1e1d348d6ce511109222e446888aa3571b1c39f51a98afa00aa88fc4830a72447a3f6c8130fd922b644687ea85bf0b7c45651a7a3261bda89bc0e1043d03d607a9136a34b132c26482e0a34710342915179890614ec0799178a34314bc41e42df915e227216ec2dd099a0b7a41ec7090da2120426b86af1079453e8a786f4a33f03a408284ed02454676286850f0635466e24086af09294666364849ea32f1774347519589e645560829154907b125441e8841115e217c44e88bd116a1bd43a386630e4d464e2f3889ca3231b441df50ff890643fa8c7c8af100d463624083a90921462e3848cb2a31300ec0494e058a7638128c3c36f230b039c8c1c13922994606070802aa2fb394444d48439176210c25850fd890643f28bcc4ed093d45de073914ca2eb230441ac88d106945c63bf916b8a6a156a8b4c4e10bba1be2658c715196142d62a28357216945961ae8392a2c7039c08f516189b611ac2a84cb186c60c6c18e82ad1961457e858802aa2bb13e437f84cd22ab039c09151538e1e1cea43dc54909e221ea8a7c4ad07d1452636e86fea28f200c2b6888110cd45062419170a27f0b443fec8a10ff91ed645087b4a27b188485451398db61b642c5513781c600aa898c53d225f1c4c39d512d84763fc2895c483093d126e241849a90bb217c42e511f81d2127a88dc3cd099d442631d868ea2070a8c18b50fb8e160c8c39450f78a7a1cf286ac2a30635431e27c8122a16b190c3a550b389f21ef273fc537028539f63e7883c9cf30404081802a8fef152427887f69cd7182c0f14e5790aa394645d88b89c8f0a8c1704e2981ce050a702c0e9028532ce2a286d706aa1d22658c1db0b1530ee36b833d077d2c5607280dd0055107e2a4841e90f714dc2ad4815879210223fdc8af11591fde29b87810ab51f761f587d9907a1f5e457881e877f15143848759077e1d2445687cf915e22f220fc4f1083d1f2e86a88ac8f7b041409146bd8d6a1af42c5463990be1ef220fc5350ef6156a1dfc75906cf1c2439442f18a9218e20b9c03902e508ae274853b093905de3e588a70f4505d6308865882df0b3470f81751c8e44bc0b7822b1cd605d47238e5f06ea05dc895422d8b4618d20bbc22b1cd6073420f8e5082eb08ac735821b039a39441668e1f02ba05dc73f859f0d2a08b41818e370496091c1268e051c5239f402882cf0b8a062c3e587cd114e22a43df87f7053a))) (q (q (ReplayFast.packedGroup 6 0x293a979c1d1062d4bc6389831a96af118420783c316ad4a8e36992a2a5df1c2c310872aa5db160431a525f8a5a0ea492f52eb82ae271a8d3c6d3234d4ba6313872a97cb1b4c3688be4a5cf07ac0fc81f71f59042e0f881f31fdd0336066810aa5cb4b949738357069a2a52973ca7d069e2db2972d2e106920d5453f52e38bba2232970c351068a0d4c55b52df94aa4b760a48b02a5a713749694a018da6280296dc04918894a8e3ad92a2a5b31d3496bce570a814b563ad8bfca5a7135c2728a44a5a314b424a52cda59a1112967c4610fb9137e52484df18ed4b361368442a5974acc57d52c9949e052457e4a018da2280455352c783fa4af2944c5a525114b163b98b08a58707c495e52c182c207ac0b952bf83e207dc7ca52bd82e22ca419652bb8dae22e645c8540a57327e40a48a9ea56f2abc0a48a0aa56b0ea42494a0182922802959c14914994ac61aa835716e1476638491d90e91280636886d314014abe95689c502a22942956c15702922bfa955c149160139ae1078e6aa5532974953c1491615469e26b86af0a5e469a952c521028545f68be8806a27f44fc45f52a3a3b2201a950c075020a4362078c3b501e208aa93fd27f08014a7e3638738a33b0d74151919ca53b0d541ab8b10917322e442a529b85d2299294cc6af0ded4a5e0098076a52b0d841ca52938c861d32948c2830c861a3a947c08900554a36036802aa5171b0437e52898b461ce2943c5d704f61a42942c621084d4a0e386834d0e914a0604281e2a4ff00fc622527d8b661b3293cc75716d149de2f591caa4370d3490d5273897612e41ae8e46a4930d748cb51b180e600aa8cbc13923612d162f685f30b152d060c781b4967f18142c54b3d85220e5259dc2dd03420aea59cc7090da21c9c37a86630e8d2cde2fa870283b7076c18e49cda15a207640e87c890972cf44258751139a2cd62798a68965f16b41dd484b939a212c074884b167a273429984f3093a2c9689585b1164a49cc1dd4b258a6613cc24e82f107f2047a534c5372379212e59d884b167e27340738b3d083e2d0426b8b370a5a12044e68b3d09e62d1429a91e9165e1c3420f8b410da215142ac844d229a4654095851f164a29a407e8cb306aa22f445f88c11186211c258888b0c72103c1e0814716720254239844b166a18ec05b91969097212c5344b43807648c2425d24910962d0a92fc49123f610aa44ac895084d464e41688c290972cec59b852d0902273459e84f30a6e465493b8559164a464c26a8b3508e62ce45a2840f1095464e4e68b3d09e614dc2ac844d232a2c94296927d167211cc59a8b3f075249e4256925f16821abc2ee849123261bd292fcb45231622f445f85e71042497a93ec40f0a5a12044e68b3d0a6e465493b8b25168a212e2a387091096462a93ccb3d139a46545928547090249e293dc827084d49e65a280fd23161b5c25888bea4ef04ac0a1527589da03a429d849d225616c408f806f077549ce29d9271808a1272264c4c9081149be1e48442a4db0414093522b8c4248ac210526b8a7a1a9c39d5269808a0ee2933c04524cb16c41de51f98a4e134c22f83a923f1498e29e91c7a38e4532930d0db0285497e4e684930922034c3538890a4bb10e4059868ea36f12dc8db52518dae47ca2f8c5f10b15442604a80b32212112a092c4f902492cf69288b3ca4b714240a148238572208c1605259906a216a92bc403081249562d39253808a3112928c15114d1493e2808426a3c3040c8f0524d879211e2925c6050c69492607389cca48f015c0db5245874e1a9c24d524389061274920c045242148fe2739198a47b20d4460874c8fbb0ea429687dd0925469e8d38494a477010490849cd939a0524534523981e6127291bc045077548d64208726a41f483c4605233886645d43a352318102024a917c4ef0ab148b6213922b8a021c9a914c1950dc21752913c03f00ed48962fa85f10775487e09c8713243d488e02a8076a4431d9c38492178da2485a88dc0592235487e39e873b0a4616ac3048634a3731a9c8dc521d8c3210aa90dc6430e9548663848746a42f19043a3521589921c0a352c6df054e1a92909c1d9063948468588092a41f20d421b520d8e121b443a351ef8b4a42fc2bd86cc8fb30fac3ec8490820f041c8f7520b8076024c00d8076a3830ba48e0520987921112903d1cb0e7548162ef884d10dd480e01f83b8a40317748a7489f8212227a8ffc4f10ef6155a8fec7090e4d435e86b8490a3f720ac41f51f98926179c42b85409097212c4614837906e223a8fbc0f30d9947d636891f38e121d228f8c6210d19439e8738406a3df0a9406851ed8b620eea8f5c5370ab147a609c8142a3cf149c3b486af0a82435c24a51e58946213e1ee82c0801f003c42751e38e1a1d228e9c5a7077546be0c682e4a2f745ec37a51a18bba0faa8bdc4ad07c545162078432a2670ac40d282e2a1e30a8c16e50e789921c02870c64306a61d32709c18d05b92d5e3208432917717d420248af8e1242d2454c6dd0e01229e3538726914300f401f849c913f041c0154895905e209a448c4f923a522363ad91ae907b1d6c41e479d89c61e72094c1690251220e3ad91a09103152c870487d8086439a43cc16b21e105ce2d0817290ef163c8994869840e384a42fc1692289204e0af917a8817) (ReplayFast.packedGroup 6 0xa9400e8193055e4b946b782f7170d0a9619784c5098e067c16182e11ae60a941b982ed005600ec0208ca5022e33a26bdc54b0b8a08fc0c3804d00a202bc6664743865a07a42a587431aee350417c88770f7e2e9c88290af1b12197410d81c9038e159c003807b030e33341358d2a90ef057426184c5098e12d40b99173226a35ec01a8d8b0e0a33a23a1c32d03d2152c3a1828d1a2a1efc3e48ba7220a1e644298ddf10ee42bc89080ab19a521de2cd81e90a92352c6fb8d5b0cc616ec43b85df0e361c8437287831ad537de0d48d470f36349a6efc1e926c642bc10a8d5e9a2b05740f4817322e605c401880350b2a167c2cd9371042a33d665d8cf51bee377c24c925e9a070a3c0f4854b0a92352c10a8d5f0b3617ec0b887c90f32340c314866708f2355a681c5490e361c843c48d6a8e870cb40f4854b1a0634543a18d5b0b2a05c43df8ba70cba0964664821b04a621c4693532780a2061a3a1c1e9264e02548bf823721de094c10a87430bfa34ea993c54b264e085466e825901554dc610a8deaa6c708546dd532783d218642fe90ef0436094c12c8742a1df152c32e4d1583d2152c6b18ded1b7e08542ca82f91be605c42fe87bf220a072410d82370156337a681c32d03d2340c6b18dbf042a0be46f985fd0b3605c43df9105264e06a469e4d038a960a3432e47438e8633746698cc50b360be4993915b02e11d0e03d917f039634ec3ed859b204a05c2196c179065a340c68a87431a3a43bc67c827b04314d862a48c3518661d5c6144cf98b8e152c30286568e8734543a18cf921df0a346804cf98c76152c13d827504e2020402d80a68e87345467e81e90e86340467c8267016e330a67cc1e919fa34543a18d010c76152c1398081014e015405e8c9c8e87093c3a185c519f134569b1854b1a2a197468e4d159a1633f42a580ab21de330c68a823b26c20dac5be82f91a194d8e1499362a6df17140c350ef99fa152c0558cc326ca08dc68690ef26d34d841b553658a964da2681c179065a4d5c6814d158a2a144c877836d063a4b92681cd1519fa145428984c50a92141c25a81431a064d9418f4b7d8a9629fc04c8b7c9a07342c68a8515098a152428384b502864adc17f8d0326cb0ad46838d210e021bbc957535781ce4d5a43fc081014d1d0e127825704aa33e468e8cc3015a1e3c890432d82f207a410782071a163464680887f26ca1d0c1c4820f1a2a081c68081d3043607a4196487180a217040c3432d9a3219ec14587f310e2163c68585130a92141c9b785df0dca0cb4691873d0e4220263ae8c82865b19ec14587f1101215243c1871b06594dbe2a585b90b76195c68e474384364dbc67c825f04b63474686866906ea1d0c1458d230fe220249b8832b069e0d240c68aa0a6e3152438d87231a421bec3c1536fa6e24dbc6615371843602142a5826104ca343468e83750cd2171414587f30f26061c02680a6a6df152c2a480b301763274688936d87fe11ea9b5c54b26d94d9610393638a964d9405b8d0090ff05e41038d01041e3464042854b26c621fc9a88cc326d634749b6c6110ba219829b5c54b045e4da65498ba581322e9243fcd0119f206dc9b38d1d0bf619a4114887ea6cf152c30885c70cc14d960558cc2a6c705e41038d01041e346426284c726c64d9468e826304be343467c82e51a0e0b2455353658cd22c229b1c21b1a023464042936326ca347243fc54b10fd4d8e131826526c54d962a585fb0cd24d9467c887f8b8a192c43f8793030e013402880a719854d9612d825d26c734340a28cc2a6c3145428982a3063d4d7e0c3935d8bc24d6e42987d4a6b3015405353578a2a141c0a153559be634ec13482d706dd4d4e15b8142a6a3152c044805b015d4d3e27c8702a69b0d341ab8a66a6970aec24c82b8a69300c48564153829a054c50d534792de25b401553458da21d6c3a3534389e6048a9a0c6050c614cfe27585390d7e126a8fac75323e9497e1fe85a7007e0ef2873c4f521cd496626a925ea4371c3490d443388b2190499f8747094e12b42a0925908654cfe46088c3106a217421984a50a8148f63208b570dae48f299ec08503cd4cee01f85a707fa0eea106c60b0b5e083431a5339851e196299bc24d03c54cd6074849ca667222c42d53318b5a16c439c4f299e523eac79e81eb1fd93ca679481ed03ee3c6a794cf2903e23e32997c61125014cb6160932b819e0aba994c11300cd4c9e11881c8989f1bc46274f559f9a07c47aa4961932a17744b04f259f0e3c940f88fe6a64b4c949938f4503f63cda993c1f703f24122992cf251ff607f47f352fb9322258422a897ea56f4adc0ab92faa647093430881e0a64301bc034802aa63f14cc27391bca63b119c2388a34a3c71b448f1531b8a5211942a042d382be058c16953198a7647a2210c53108414916280843288431c2431084e70a6646f43a882f1089a103c91088bd10521fec9228420a62f39443a35245a48a1c9a98ac40f0c82109c8c98746a62742f439e53118a1a143c18e530f83221752986c41700554c2e3048418a61315e42fb5271808249c2775ce2d02263baa983c08101514a162349284a60b0d94981c5e12603214c3e452ff8e1a22e2952c53d254a1cea97ec4bb0996101a97dc151136921d63d28874a5f3110423c52f7881e10da97aca550eb6)) (q (ReplayFast.packedGroup 6 0x9942dc85c700fe19ec66e93271a7501fe69c932719b501f60f4854b06e20e0403e83891b7636fc6d4859b0c224dac330836d02e234c42dc82c30f7e2e9c0c2407d87020e246df82631b510016152832d03d2152c3908005041e021405e830100fa0a2c03f80ab014e098402a8cad06ea32aa03fc32d054a1c840f48005041e02f4180807d051601fc0e883830702170c3a2407d8cd201f465d47459a62096c6d445c3816e170a1c1c38322a20bf22e1ccdd198a19a412d828b06ea33521c1c63b04f606042e28505030a09dc66e82c30cd20da41b8828a80ff07a419682a50e42001410780bd06020e0c03e807f05160e242e142fd82ba05cc8b98171226a00d42ca859b05f9170e6dd8cd30b3614148a881708ac70e2466980bb1b6101fe0f482a5065a1c84002820f017a0c0403f8383995632ec334828b0706329a03fc1e9065a0a943908005041e02f4180807d00fe0a2a03ec54b0a9219a4337807d08f60ffc6f5407f854a001405b807e860302140b485150a0e086c114822f00fe036464c8cdd19a6331401d859b00ae05c43e2880d06520bd499e8583005603840a140d98a9602aa03fc07f19a60e0c667407fa6a20e24698407d8cea19a46f24005865a0a9413d817903d2086400287bf0f8e2e9c88288611036036403e807f0fe6152c29f80b30182336404080a7009a016c9b78d36853f17fc0e5407f80c6152c2618549096a11e4201407d83d20a7c01c85a10c321c8403f83d3153601f203fc1e906020eb40f483010fe6152c2a4853f00fe115c2368c528a7f152c2a4847480ff152c03f43018fe6152c2a4847500fe152c2a4846708a6118c621407f9aae32d42ff91210396336403c935880fb0a7c1e983af075a120429687f30a9614fc2b185ff224207240e58079000e01fc03e936f0b8619d4213882710920c141808da919a634c465582670e87015405445c38a7e1d0c2138827105e2124386864f0c96170c21a47438a961524233869988a631aa2b1cd4b1946356c1ff8d570cea0a2c1c18d46853f1a642ff8d5281b3001402285ad188a0eec1e980d915360a7a002d173000a05c214fc7f30b5a01141dd829f0bfe31143df87c5220a1ec40e580030ac603cc3a140d987a62a6c14f85ff006203648ad9172853f356c3a2829e9537165433785bb260605c206cc3d30fe600c48b987c50f921ec442980d90b2a23a633788778b7617823f9c54b0436088c114822f1a4e332402d930681b303646ad874587ee03046ab40d98916036406080f319e20fdc67746998a96354c6d682232242072c8578cd700f2001c6e5936f1a6a016c13380ae8ac7011462283bb09160a7c11180d8853f328c1fe8d5a81b3072c00580d8800b167c2ca85a10aca158c2c6802d0006001401880350d32088c0e587db0ff21d146d68ced1bc20ad46c882ff053d1d161dd87430e0a37bc99d8cbe8e87326c1fe8cf08e4305740f487f30fde4094882817322e605c40018031006a16342b185950b3e166c17e820f0d32088c0e546999aa6339c6b3849925b50bf667a8dea854b0bf410382a48a0b0144120936e854b0cb417e8d150f7e441415281e90a0a1c843a2869922fe1d0c66a82591ba91d0e12b825519bd1a6610d87430d311d166a782571ac51d0e0f4807b0396071c2fe82f526c60bfc10a8d9526aa374a390c21b1a2a1efc8828ba703d2340c2ff91210396001c9b786998d3209541278cc48d3333541288d328a0b0cb417e8d150f7e441415281e90a9614146a790ef1baa44840558cd48a0b0cb468a87c90f321efc882854b0c8e0dc41c880ab0a0a19746fd8d631b7e08546f9859b0e424b0a282c1e90d3217fc8908ce319a6085466e859b0a091a660f48d4b1ad608546af859b0bf61412323d36906d90bf6152832d02f207a42a58d7905fa08646a088770f7e2e9c88286470d3236248908ccd010202bc02d804d1a5608d49b746998a961e7c695917f01563332323c6471b1209a41368d2b22fe3332323c21b0bfe44840e58ccd000e099c9b78d2a85fb0a946bc832d03d2083c6c2859b02e21efc5d382fd0436098412d8263199a34ac6c4805126dd141633287210c510bf66c2859b02e21f144068d791aee0bf4161836d06de0dc488b42fd9aee0bf4218c3851ae50bf66c2859b02e21f1440688031aee445c99e85710b0235cc17682ef0dca4af438d87231b16045436680f319d10a96196817903d21454289832f054a0bd418e831b03a20a8c1038d77041e36142cd81710f8a203417e843116ee29f41a1839316dd10c66bb843106760ca2218c32f15260cf41c98a8085fb0bf46b982c91a564d449b58ccd0486362217ec54b05fa2a6c55386491b124d9c9b581b685fb0cfc19442a58e86081c15242fb868e2e1a152c743065a07a46bb820f1b0a166c0b887bf0f8a2e9c40182a505f634ac17e82c91ae50bf610d8185030617140288d8904ca333217dcd7703d2083c6c2859b02e21efc5d387c510060a943e4879902ba152c12f825d1b1233340c68ca505f60bf4578834915350bf62a5834f068e2f6217dc431028a325c6bb832f03d20bec553833107262b2217dc2fd05ee0bec2fd853f06921d14323864111d2214431586290a621c8c34c8504994b152c0a28ab71556190455842a5810a05a40f3865f0af216042c18d891af634ac9a88ccd0486) (q (ReplayFast.packedGroup 6 0xe3c2628549098e12d46ea8d631b7e191c1c881f11bf634740d681af26ca2e7c09387030eb64aba58cc38f00fa00142a5884b19ba0e4458c80950a96131425a90ef1a0608ec6628d471ad606a43818d5b0de22d3c3248b689a07358c1198d3d035236946fd854b098a12d46f687030de22d3c04e8a7699bb0e3c6a780050a9614fc58ccb190132298a29fc54b047619746ea438f800a14fc1c74ca59a3a068469e438f871e01f400285150a26141c0a180f3010a077c18d82b1056a32946d48dd31a1a340c6bd92c6994b0e3c28385150286144c002808503be0c6c15882b50e7e036499780e70a962c4c66e8ca519a636fc1218145152633a65438641151933762a48cdd1be6090c0a28a8b19cf055c4d84ca583fa330c68e8d2104861c8c6744b13800a339c5318b23253a0d3c6528b1299cf00146998a7b19ce32949a64d33800a0d5c1a58351166632945964d2d85f64b849728aa699cf29ec531835314c914fe30592808863026c577438f800a152c26184c70a0e10c40d681a10156018429f836f071e47a229fc4311ace05a41ae8868886310c4673843102d200142a584c3098a131c25a8391015621a429f830d0e060ae40d98061071d310e6408c8d0e431d5c6474431898a12d40d4843107221c0c29fc169000a144c283808510d239ac0f1830d0e7a15c42c082b923ee0aea218c1a70e4200146218dcb05720e3e0b480850082078c2c1918080fb0dc41c787f31b1237841c7843100fa0dc42a48d351a660aec6c882a30f1606cc0d485f51bd614fc12482551a5a32ae6d880bf195534b61c28d2d1a0e333c6d68d469b1336246c64deb8a2a144c1b6831d1bcb02147354de1871e10c41b881af1bc234ec69a4de1871e0dc43f94dcb8986131c0308dcb03260db26efc16b02d20c7a6ebc15f1c05372e26184c7031e01826ddd15106c9365e151836c9a174c042ef474382d207942c1802a870707ac685407d86e20e0c1b4836b0a92131c25a818d1b2e10c43a1838f00fa1e246c881af0366049c6dd8cd3016232aa6ddc549070a4adc6678d2d1a8e341c190917e871f0e3c1c583851b4d0e3e6cd838f1b9136b60f8917e8fe71fcc03e4d9786e20e0c1b58249086136566dd8d7703f2342a69dc4c50a9212d469d4d239b9235ac0f88d229b2313142a484b50e66354a6c6cda906fa366a1c1c371098a131c6c48da90706362e8d785c29b130ddc1c28d9e9af716342d0859f24a637826bcc18d05c535be04281de86eb37641ba8d8c9acf09240d08ce799ce0db26afcb5f0eca2daa6a9c7010f1534ee3c587f30e010dd626284c706e934e63d287c69a6f15e431a4d358a26141c39f8d338a921e22698cc910eca320a64fcc9f0a9230b461c8761186534ae58381511905349e19783929a2b0d841c94d039bae1c8c6e944319a060e242184d039aee0e346cd4cf580ae01541394849957e0ea455c45c3909233d43cf85c3159133d64248a97179a33c61a78bbc99df159414e4ced8bfa072a674c549175a2a440a689f099cf131426382e505c6310c3234cd7985a05445634c6f842a1cf25bbc64117451d163248c6e870702bc5bb83830e892ee65dc8bb5199b1dcc5d74cc5998a090411a8cc8998b331411d8d26996b131426382e496ef32d4057c0af16ed32d63a28aa917e70d5c5f94745972a1d146528cb4993f1c6c2a48ccd193e4d843b88c84993f15243b78c9e999b1c6c3aa875926c132f665e8bb4997f19045434b9f8a962a3404c8b9e997b1d5c3aa8ba8997702645c54cb7840e0c7265acca715020cf453e4ca786860d545b74b7796ee2e1c1a18a7e96ef0cd419b8a9285f74b9454982fb16ed329628a851321a9327e3b68c2e9937326c66482431ac5326e11c823719bd325e8a8850498870c341b54bd982d606340c7932b0b0e00aa54dc59f0d2a1ac2424c84906860cf419b8a94909321245e28335154d2126198833b156d1fce2a487330f111fc60e8831e833b0674171479f86aa0d24554474596f22a041a78b948e8709541b5472184ba4d4232dc04f26dd170e1a38bf287070d2c1a68ac886eb0dac1b4824f05c50cb6164818485fb08dc03d81ca854b1de43b1876f191502be1a0833f06662ada002c2a5017a001203fc04f031101f628985490a0e1e243c586c10e7d001600282a504f60cb40bc854b00fa086403f821b05fa020413480af1946016c10e8c9e85fb086c2a582fd0f3e0dd4664821d19890dd611082271a4d0bf66b1822119bd01fe0f4807f1ac636fc65e81e904d2337c8bf8d3d0a9615240d58ded0b2a05c43df87c1220a1fc489382f505fe0be46cb8dd505ae0da41b8828b0d0e11e46f342698a960e0a03fc54b19f209a46ad8cb700fe0e0c66d407f99f245fc03f8d3884d3152c2ca81710f7e1f0488287f105fa328c6558375193245fc8938c9f05f21e7c1348cac86eb152c2a483750d0e197497c816e86eb152c1458375195a158e13680aa85fb152c03f830105fa0e0e040935885fb16540b887c10fe2158c17e828a8603152c2a4847885fb1a1c6ab8cd922fe34da03fc6050a96174432b407d841e0014152832d03d2021417e87c10fe201f410d8301197a01fc05b8cde8603086c877407f8a961d0a03ec1e90a96152403e828b05fa1efc5d3807f197a37cc33d86811bda4db46f3407f8a96184432e865b0cae) (ReplayFast.packedGroup 6 0xaf2499c7f70aea15f42fb89810ece188429883a11ace34d42a390a1211e17744c689690e1205240698727119e4d0c45581051ca2462c49949818fee34d446983a10b0e15d44cf89a11ab6052429b86cd1312237429784d70d5e13cc2ac89a5130211cc4b189770752423c24886271076246c72882931a4e47d24c0c537029223744d284f30ab2234c4d087f7133e356c4c486af0aea161c3668d350b06009c2be8021014e260432b80991db63b7c324892d1ad625da6bbc36104ed35ae313847712360a3c75880bd00ea382a6b3c4e70a66126a6b1cd530d99356e1d08d5389ce14cc91c4d4f874233126a5c179058134d62ba858311a618c24b4c95f12c625a44418964989f1abc627496182a22672469c8d30efe258468e4cab8a7a03cc36491c692c3234c3bf8751195634d40a889609a8f152c66a4961874214f46628995133a261c36884d701ce471c8f4811f0d4e25041a7870d0e9222fc43186f500ea25826a0c0751a3134f684990070cd2425269dc6d125fd34d646987330b0615d40739123058134ce0528d2d8cb2112a691c1ad0581234e29e85830aea234c1cd80e70286148439e82150c69234e68e88d3073534760a8814911b5234e29e8cab00320e942c183a3004e15f4010855b11a6024c1479339014a112a469c1490afa160c32b80270042029c2ba85f711ba238c68e88d30c82026476b4d218a421cf268ec8df0bba233a497c6450c8224ba4b0c961132134661d083a309ee101a686d2fd21b1341e0a8899099571df42c185750d8232ac681c77d0d821ce410a839a9a030a3c94a4cfd8a42459a67cc3130a45338e231925899b71c4c39e4cd58a7a0e942428ccf82721c4c2914cc589da4cd25bec7510b16328c5be876d0ec226b42c589ab198a244a664c1af05753316360853d0e7614840a6914d01ce238a661c151122532fe27c848507461b7408284ce996b1fcc18f4cad82f20a4c0df4b7d8b162df44a8876313392df62c58b7d194626543a8899d0eaa266414986c1195718d439c4c9f993e236a651c7730eb6267264fc149120526364be89690752263242fc08510bd327616e8193032a04f438a831a993705e415d4c99882e1112636c4d30a81313e29792350929308623491f0893b14cc24e4c1d831a0d8c172449989320ef22f8c5eb0be12f1e2e3860d0b152f1626e91e6973b395c4034b7d8ea20e6a5a7c1510292275a589c4e522fa47021c1cb130706352c0fb8cfc870707b41c14b139aee34040f88d408fe70214735835f0e81141e008801b01250bee6ca82fb03ee07f46c242fb9a0207ec68c407d80fa14542838e2905f514fe02284c38b5a31121bacc1508c6302a17dc54905f62b040ab89b685f705440a48a1c81b335e41b5400581b2130c12b82490a7e01f4002854b098a152425a829110960bec1ba8b7d1a461fcc3c58701036617d423d8b13195607c468880bf19392c4e65180bf1aad0dd66df8d6303e2347217dcb1301b20a4426182570a7e01f42a481af173a1e2c17d8dfb1bda1bc4618876118550bee2a480d9052206bc5ce878b1626130c124853f05f609ec03e854b0a2a144c5be8b4f1be21bbc6fe82b3063e0dd25cec4c5096a1c0c3f987009627001403e80d90522212c2618257049214fc2628549096a351c6cd8da503e22df46838da7035e1fcc6a944c385f6367c002807d1626212c29f82fb01b2152c2628549096a130c6ea8b7d1bb21fcc3c58701173a190460e85f508f611c46e74b9d896a2c4c17d853f000a036403e884b098637545be8dd90fe613142a4878b0e02152c60f8549185217d423d845b1b9d2df603e854b0a2615242838751193e1cec3608b4f0eba1d6c6144b4f9862190461044c39b52130c26284b5049a353c0fa81f11ba6343467c81ad060234ec6e88703081232b46e78c4f1bb121ce3ad8afc8a7f15249ab853f16324b7a29fc54902a24b7a17dc07d16260bec2a4838f985e054456442fb96260bec19780d900fa1454289887304a60944123831d1992358c29f838e90e72c4c03e887326ae26dc2a48157158121ce589832f01b201f426284c705ca0d5419785150a26170c18e824d04962f2c1aa854b178e19044394b1982ae2722589c29101b121ce0a28cde8c8f055c4e142fb865e036428a851303820c7417d453f8a960d3c55e864115850e3e0a28aa885f70cbc26284c70522362a06cc54b0a2a144c1c7853f065e2c4c18e82fb196a03640d0865d1936191c4398cd303e2330a439c54b0cba2e7c5be936505f20d3c65f8dbe8c8f152c32e8c9b1992358c5cf8b7d26ca19041a78a8685f74b9417d8d2d25c20d2c5e2453f8a7e21cc32380d919c62c641808cd90a9e43bc66f81b319c6333c2a584c50a9212d466d87030de22eac644864918d92c6606c8ce3199e152c2a484c7096a326409381191632153c23c8cd89633152c2a492df13d628f432490ef19bd21ce06c8cd48a7f2c6404a838f098a12d45a7853f21de2e7411d8cc51a8e35ac0d08cfd10e606a4381487380fa15240d48d5b0b7619ac37885950bbe21cc4018ca5a55a0bca5cecd631b7e08cc0f88ca48a7f0e3c323853f1a9d191e1c783910c8d2d3e8778b4f173a4d943208b9e973b152c28a85490a0e2a1c5ce814d1c52279a5dccbb91a062eac3ad8ba89a071d743b08bb099bb02645ce4b4f9632))))) (q (q (q (ReplayFast.packedGroup 6 0x109a963c04302f2024a5f1c6d117c54b0e0ab8a58a49b101c92684048f5f1ebc06a4d2b8e1222e21dfc3bf1852054456143bf9a5647fc1df8afd09ba241c482853101ce047c01d926115ea1abc22f913715a10efe38d86e5077e467c8aa84f724d21e0c23e815118ea312423192ad8752422294ec393034e0b921dfc0e7023e00ec29881511322263c5ee8c8524c2462c63a88bd09ae1abc2f3849107520efc624526181ce4a7286bc7fb0bce14c426b86af0922498476f445f88be0ea486b8540a53b13b493a8e051be2436a8f2c44708960f2423e512ba3ca44aa930c41b0e4d479627491e4a45b1fec41485310c4e48b2695cd2b23fe49844698151131e493a94ac165057149864838905249f039c8bb9239823e04d409b9320a43b14f407388451caf45dc08f8135026e395a5c1c097170547fe8ff921ca46b13a48cc523383860c2290ec9c302ae2bf2007c6ab001d47fe0a892c8a3e31864353873ea3cf0244930483788d219148f088371841478632292f68027004400980a4a3af13bc23988149113222437c47f182721c4c3f851c79ca232ca27fc885110e3944414874909fe493a8e0c13906c6432a8d7c36321e14606234862508561a448bec82d111d0b7e16f8726a2eb103c1e18de0a2b73cac0858f8e9eb33f4483681f11eb144de07383bea24f2b1c0a48a22a19304e48644ea59d8a3a5c0f88ea4a24b05e40da501d829223da7cbcf971f76407417f90489f2f44947d682f71f2d449618182f92035445e7cf86ef1fa143be312868c860f24cc27691ed060d438625d91e081a30aa406850d58966130409040d182020342826c4b30982048a7ffc4b923ad3fde0b5816705c53bde77b838106ee3c067f48ff3091e3bd277bcf0107123ffc77b848f1fed3c067809043091e41327f2cfe5070a0e347fa4fe59fca0e248174fdd9fba0e141be838d1fcd3f7686a8fdd0712408286ac38106ee3f6a857c409080642562d38c44a11f04dc09a80e7023e395e01d8e56a11b04d40b582af0b0e436a845c14f02b62bca76fc4810a5a211a2b6c7910ad93b6e23085dd0fb93b363688eb18c823a3e3a68e6ba2ea4bda627c4d7189d395e0498e0b82f2380e16082b90d3e0aba6fec0a11c3d37de47388eb005537ce486890f005537c6081806b0241211609c8e288c0707640e88092877f01d408f430781d243f216ad21d24c50b4e36884d70dee1aac16982d5060e0b421cfc33706460efa183c6d10a8a120426b852d108a1be437b839f0b7e014c2c8870d0a8a061c3e6884d0c3618f42088603060e211a6f7d137229937b629d81391bd703cc0a14de18da21c3432092329ba7460c0208dd2877f1b4429686af077d376627784730ab13756310862714e9374e38990cb063a07640494dd186c6465a6e5c5371b95373e0a789c69b97139c079912a9b5b053c4d74da98a5a4ad26d3c14f02b62702219c7610865366e29892ee9b2b135496747dd89aa1f723cfc33d0f3d329e1ab8ca69b231b5c870410b83d6042a26fd2d309bd22be3aa88ae9b1b13948e04d7b8ebe35ea636c52718d912662d8849882e7184499b415d82ba05ca434c16910d1362e2a28882893b139c24e4d8989e6455a6c2c53523fd35ee38683371ac535e608293429ad71904922874a9ac71b443a44d358892111c1e8930c9a67222c3484c9d854605f40bd8c9c9a0f120c8924ce185820ae434f86cc998b0e8429d9238935b26b43b8876912ad26b64ac877713512636386843293070c8c977497b8efe4c7a4b5c77d12d31b0439c49219f8a40240f6905c92370d7c1c94915922a24844bd86251341245648a86210c4e246a48ac9770c4624524b0c83d12c2260c469883d12d60e8468e89330b0616242c3857d0aea341c5be8d3512d205444c389ad131a1abc4c58994931b26348548cbf0f0526b63108972931b009c010854b014e25fc04c8ce09317039c8594969930620f468e80e7058225a408f81ad072525a64c188d3107a25ac6838d1d074a160c2c380290746009c2be802101ce0af415791e906be34cc4b44983907a260c6834985850e3fba4c1cd1d0aea161c46983a112661b344b084f922aa1a9c4b58151130e14bc38485830b12161c2be857516fa24dc4b9918b0c42260645e897d8ff61c9a4b5c151133125a629281510e12160c2c485870afa15d45be893712e625fc36b895d8c4224fe2289314926714ec662483d91a60e842c385750fee358c41e89810fee34d42c1857d0a6e25744b589330c42156c32b80270042029c4be8969130626ac04c893e92fb3b6c0a280b721060e4480a496b804e008441e80a70742359c4c088d30b0615f44c589850292026447089ad0cae190476f8ecd091e039c747495d91a625ec0138021107a029c4c085830afa25744b4896b013225f432b86411dbd25763fb8978927f190476c483d93021fdc469857d0aea349c2fb893f12f625e44b4883c927f1fdc2ba857d1a4e17dc1d08d67130234d446989331352259c4c581490bba0ea4470908b0c4a24840738d4a907b1d9c1d08d67003200a401380210a8e14dc9a3895d0a5e135c2ee908d131a1b4441e86f501a6226c8f48e51127e0d3c8fa49338fee006401389330292237c0738d4b012524ce4b489329a4f13bc23991ea92d30e846b3858700521abc0a488d501ce465429b91e9055e) (ReplayFast.packedGroup 6 0xbc4226853b228212742d88393065e48dc6ec814914c2290c04c8ecc988f20a42124bdb827e148a5e7ca61142228b48ba8a42970716c491b4b7f829229623e7c0f30f9d2dc627f90ee947f15cc97649d583ee3d6a27ec60b03c9109621284fd085522ce459834f068e2f7a459cc0106aa2efa458ce151dfd1f3e29d802d08521b2489544298292294a185c4b909760b8a016c02d085242ec5bf830b00821abc3538a3f0c421f3c59d8b7126ce22c43778bdb17060e4c18b829105624ac445990491e8a3eec17481f113a92e0e197835f11660ba44ea89e908d20a1c44648b1916241025b8c293193605e41c9830d043122c6049808127123aec1c880b71fc11f3e18582f50d5e1a9c51f871b06e218dc8ac821703d245941c9832f06be326c18887cf0dde2f6c45982e9116227a2459cb71116311a4405c28311191f3e31085310f9e1c248fa88bd10521fec39583291016409489a8d0508d23c323e7c6af25650c2e35786a7147e034c5c188b1052605e41c982bb04320cbc14b81c102922824526830b0f9e47d2185c12f0e160c2a458c6af0c4214c45e7827b11621bbc0a4933d08d234cc45948b1a0820e44458903302920d3c5044bcf8d5e18840a48a0926e627525c1c6a70e361b9431b93750526023c5c1839296ff42ec9b7842896531e0c1cd4883a72616b429187170c6120961fb91d2885300b485d938f0a6e28fc31080d30a62151c4128b29207e2dfc59d84291106260462392b0885314c42144b7f8c4214c45e78981069e2dfc623c32f17c70a441c94bcf8c4222c2594c531147e1884412853701a61c6c1b8863703d20a4c1c9832f13022f8c17a91650a7e085c594842997b6135c8cd8c4f107e179c280882b113a10a421383a9089a48bc5e74b299e6640b481a8329165205725f1c71b0c6e023c9ba86e5170703840778179057605ac99582d7036a06dc2d186310af2160c94685f696b3135c8cd4825947e034c38d86e526f62e0c07080ef056a0adc62385370dca1c6c09c937b0c4214c45ac829326ce0c7c18b8707065e0e444c0855b104a41025acc5370dca1c6c09c937b0c4214c41c99165065e0d7c4c08b59011e08640b4831517c606dc65691a9033d2f8e5c185490b4a1b342bd8487217e148c6ec841896b304e43109367063e1c1c6278be316b12f6e52682e917b5311e2988621272e0cbc2988621130222c69c0870b189e4aca412c6210a62313c3938c47149a22d44588119104a218c8a7539787260a4c14881e11f2e4e045bfc547110626041ab8b7ea71f00b451f86210a624e3a9cacf97256d4e3e38d86e50f064e3c96f50bb81e600b25e7cbcf217628ba9c9c5ad0c1218c29c8c29307354e3e4c0832f072d453e27085dd08c2453a9c5c5a30bee468e2bc8630947f468c07980d3147d4d961478d14947f14c451f51a381a603cc0a48a5b0e12468a59dc35d22ca0a8c59d4a3f852628fc1c9832f0292291c9b28a5aa347291c4ec8627189d1a7634e8718886b026421a4f0d8a6e152409f91a3084d00b6786802d058205e41608043270f14dc0a18137012526063848980a58f05245234e97842e18da5f1c28722b52e0e2b885810d9928fe26b84e5148d20063698be2805b3c3429b86e5147e1c6c0a18137026a4dec8f492c70e360dc437282930522024c9c38011005a010c01d80a519c2208c15c81bb0ae6163415782c305ae2e0c31093891c2a0bb440087c106ca388c0588e969c2b045408c8e1497074e2c3138ea517060c940a29048a71b0454783538b829227629c4d033028a3aea963c6e50e360e4c29b8143026e04d48f492c719c2208c15c81b70ae60b5c1575247842618da656d247195940f67f0903b0cde40f29b9c28726e54e1e042936703ca010c9c2c57119c14dbe357933582922912786c371077e188451f871b26de4cd41cd915920823c3485481150d5e291299ac6210e361b94353937b20823c341cd8397022a0cbc234829313ae48b499a8a54a707081c9b3537f8b62494a9bdd37526c128fe29d937b09ce0bc48a0849d2632113435383a70b6248dc6ec8a3f0c424dfc3858709270305245094a3f8292283452d834f147d464e1c9828f0422081c32e82b90c2e05ac3ca82ae947f14c451f8a5b21a6464c8fa537f8a6210ac8e8872685b716c431b93750c6216140a191e722b2085c91b813507260ae41e682af05b30b6c16c84cea6fb0a0c4f5537b8a7644ac353936f06e20efc310853126320e5c19792b725be1c2c4c0c98123e94de625a8522a6ef16ac2d684a2a6eb15cc2c08630a6e70c947f74eff9dfe044c72c5371864a282a9b7c6e50e361e0a9b6c6a725a14dae30581e0996b0ad465a831aa6d30ad418f5367810a024a9b2d1f51cfa466a9b1d363069e0d5c5c0536398020d2c5d747af865200dc3d753618b561b32168c2e90da6218c3fe90bb05a21a9c14b82bc9f2b3ecc7ca81f71e414d5e1e8844aa6ab14ec29153518c3249629a6c6af24b14d1e051802aa67b282497489d4a67308640495315a62a06fa99bc1c31f654cd645e91f4a65f0cbc8fa52e98e164ba2993c4b922014c569238076820f04d40835117a22e3f22986c157137d4c061a791e2a5d30c9497452ef85460c5c10582b8a0730a8c18b82b9010a40e2970d0611f8e07d484c51fd8d5e189c8fe52db82a2055c4d952cf8c4e)) (q (ReplayFast.packedGroup 6 0x302c215812d223e30941d4852d01ce118c2708c2f12c21c346b188bd1052179c81a8490825b00b43fe8bc9185a14c4215810d0a8e30bc384918b117a179c3fd8307184a135c35782db21ae2d6424891fd02590c1e016842b060e25444a788a181e249823fec42b25420c1a3f4c7e9116d0b6e16d87fd11790c1e0168c2d0a6210ac60584e1060e2f2493a8c2507521abc248883b1ca2462c6174307805a10ac0738c0b09c230b42988951129e0c1c61283a90d5e124441d8e5111422fac1518c2f057247d41978c9c914300b416d8c2c860f14ec27680e9060e22848e74a4d89c2367a521c3632191279e29890fa885700b42158a429063025c41848ad8d8e1ae42c5442b829e10aa418c09913cd10ae0a48a250292349c368842b1432103c04c84531d4e286c2968a1f0c823ac421b8355069e0d5c41889f51406278441491c1149910ae0a48537209a05247538a1b1a4e287c23486d10a6e17744568a030e260ea429684d72306034c95a883f0bce20ac44e842b23e21bd2456c34f115941366ec8a149ee349a484442d581a61a9c16a4ecd831a06e2753d23f1a4d1e5e23087968aaf13bc23985569b3f124441f85e721e622748bd4d27829e349a6cec6150831365e22990d29b1b1c542914d278292288c50f84691a4e28642078099144a4884320920e9a4f349c0a48a23143e18842348a1518964d3450d4d2d8bba3632691c4e7228131e627783c908e6100a637c18d235d312e0798bdf8a6e139c9388b7e979f11cc1e484ef24fe475a526ca4d10950b5640f882905a9227e047889e96e306340da4a4d88d218942134a4b8956211a523c1eb1e85228e4518128948705240168da7143928be2078ede945b14c49744a1186860cec5ef49f9858216ac67047298d5e1ca216dc2db23ea30ba4f6c31f1b2e0c724f4cbc906aa30ba4b0c2db17d60d0c60042db866a0d3c617402d805a0b6c48dc537232a039c422908f1cfd23662e881bc91af15bc8d1488d8aea15f42fb480b874a105c58a43678afa0e8c2c183a51a590b6e01682db0a7a45dc422908f01ce202c8bb91631ffe1b94082929d07220d9a405c39b0a7a047c0a1904d007614542908c6f24210d9e08f803b00ea01a41b385770afe059c0b285f7036d0d9e09b813512c200aa16dc02d06e20b6c1b3880b18f20efc234913724d2312c23e92ac901700b407383670736458c16d8371077e202c3538d22901718842988397065e260463d91371015176604085d88f5f2f7c1a88bae86cf1b943c1412d86ce04b43d7480b8a6226046718c4c8ffb151c097870b21ad180e10486368bb3015405242db805a03a498c853b1a9e13b449982db24ea00b216dc0f11be238148cf9261211a05949a542d381d224cc08f8075007e0c1a016c02d05b60b4c2ec81490c0614dc3bf855d089a455c277939108220e5c13d8291065e1ff44f18a2f139e190c368862516e11ff62ee87fd0a5a0ea48c089cb111a277a3fec9e9111a2932301c02d05b60b4c0a485d90a6e298436887fd1bb2290c23480990c823b3497b832f06ae0d3c41a89f11422230409c91e90e8e1c1c020860306391ff601682db05a605242ec8a2d0bba292c1d4852d0ffa09ec149918113b91ff651685dd14c211841c9832f0ffa22b4508835f101627c2456c3a908c2177426b8547025e1c346b188bd117e23044618edf1042222c31c840d07c60fac1e084af2212051a3feca2d08c229845e78a4322ca48f44ff47cf8c16079a2ecc5370a9217640a48a5922ae1dfc25984ef076e291c51483a905260a441cb89d9243e27b44348a0d03863f022ecc14908222962240c3a914110ede99883b688231dfc1cd42d38f9e10440a482d30bb2282a169c2d30292295416d8a4508220dc41df92d30a8e04bc386834f1ac622f446085e71dbe222c240829113d51bde3128690890314b413d864308d21ff494842d38292295416d8a4508221f3c1b883bf25a611a41698a0b05221c4c36889eb0c860d5c3a68481117e0e44431926b0ded0b4e13d870d069e0b4c6b189eb1182190c44590ef0526275a2ecc5db0e2604e429e839123d217649b4912e8bb71c4c09c831d0bb314f48f484b180824e0a240c713027214f418e8085040e04e46ce8d9f02520c72208c2db06e20efc9698149148a176452a85db08221b44234852d0902151c097870d069e358c45e88bf1182230c2f38edf111618e4206840f147a34544fc80fd028e12c404a80b70782112c31d868f0ffb1a34377841b0921176e368846913d64df404b864306ae22343a685d711821ea44568245030206f403180c48bb30dc41df814908d20b6c52292d314aa3a9c16984119236282a169c21b0da2236446b8547025e1c341a78d63117a22fc76f886308221be437b85d90bb61aac43587d505a627e40c28361031a3dc2169c34f0e1a358c45f87fd10c6230c45e80fd05a53a9e4f5937d012e190c7ef8fe325f23a9a81ac6a705a9409604281e49e674cb415d4f0d8102029277fc5710ae61c62251c53b094643fc9bb92369c2b15dc2c286349a674c5403681be8f9f00b421442db805a1f3c6f682da998b17744054cad81e62dfe273914123da127216dcb7f01e64c7c1c884e722ae33142a4853b0906450424e81430b620b6c93892370a3e148409a81371bb2484435d919296ff03cc273915716fe) (ReplayFast.packedGroup 6 0x3ff43318ffa86770cd419d4b25964a148a85cd27507712c8e5bc8a81068e2dba167c30304620b3c5b64b1d8202457a58dd0e30876106258bcb1b0d771aec58e8b1724ba212a58bcb17164514e629c90b920b6198c82e4539a0be419433c906a821714e4973810b1f0914e67918f3f03de3c52275c4eb0a724e9294ec10522aa458c25c929ca78b2a2c9e28bab072205244f593ad89f2039c9d68fff0e0532d665a9182a7934e9c08082aea78f039c8b181ad05714f165458ba9175e1d6c0168b98a7871b4485d9300a7834f0437886ed20cd4f0683a86ef20d14efe3aa8baca77b27341d647d788c60ea43eb519b805e16441ef848f075e466c2f1407f806201fc8a890aca77708a432653b98c8211743848c21110a4ede4178e51228a12b43a34b538c4e18845a953b5820a0b8259ec35f16792576298895ca767075401553b183420e4a9d7c35d072d4eb68b181b3073532d609c877d0e264ab465a9130a4671c2c1929232a7570a049714e478dba391a73cd3a70122023c73c53a989e647aa9d3c0e7218d4e9639d86fd0dfe17248e550d9820601ac86c53a3a0de3d0c0f98fb2a7431b0c2d186fca73f1c243aa8746a73b078c1af81e4a7370964220865ca23b44744095261a4c230a4617875518594e662d383bc85fb17f417e526b883a0f6c1d64c9783d218d23bbc42f0ce2307c635876518e11d7e935875f0eee1dcc3ad8c2e935b26b44a889990ed62652344cc9706c919fe33986890cfe425a9cbc1e504e54e3e9c7803500723c0a9c7cee5006e3ce22cfc59f006a0d929c4c59506c94bce16392f2a7031f543f08007830e001c0e5537d8eb21caa9bdc75518414dd607493189d631144758537382aa36b29b7c0cb01a949369b4924d08f9369e6d389b702a228729b6c3cb080d009601380190125005e012801701254da627a84f108f94d3601c87c1102e057431283aca6971054225526ba4d64d2c3b1877919114d2e6408765191d1dde3af8c350eba30a23afc75f0eea1ddc642526ba4d630aa9a3c35f25314cf63b68b0aa65b086439f90c30e22079a979cba70fea01fc2b4829ca25f1da43a987671909327604481de81fb04bc07e8347028d272e2c98dd7075a205c3e646cb8b4244ba35dc9cb0292298a0eec35d193a0a8c18b82dd05720aec0ca819301ea1b2c35d81dd0b1532761ae8c9ca5df2c6c0a88a628c27184c0f252ed82a2241a974c151156d4ad6278855e87a3110c22383d101494ace27c86fea5630144113818683c3184c0f052ad8a7a336a94cc28f07254a4e1a09292847317fc11c81c8a3af0f7c1d641c780f6071a32fc30d0cbd0dd68eb8374a52b0c640d99170a5230554425525d829e298a8f8c61503c53fde8f882bc9643049c0d38392963f33f48bb4b17962e1fdc58f4b179b122c843aa854d162e00b45314bfb820a1b747fb4be797ce0d3c19a8c2297cf2f9c1a18bfaa3c3007c01280a4a27714ac3b69088a21f11448f0508d827242324c1c76f130536a626a8da89be313dc6f842d785ae096c186910f2276079a59cc7531671490e22e925ca43f14ec9214c9d82ca32725ecc53d243d1f660678bd88faf13543ec444f889e1f5a4c6c7611319260e2988982a2034404381528d89d61df435f9148a42b12dc90a4ba18132025c5d04ca786360c7c130836c979b329c5e68351172948f691e8a60855b0ab42f8527f8db61c0a2f4c5e90e051cae384872a9ad71d342568d6aa4fb1c243a5526b986e1d846185261a4c230e43b68c34a4c31d843ab8c32a47f48f452d876d14c148f63b0875714b148ae52f876114ad1c86915876d0e4148ae64687611925448e2d7912287d317741f45141808a45028d0c3a92341484e0218306a41f05e415c520186962ef28fec4f723a947c693e82b8a3af11b42388c0c8d17177434551d3a0da3ec40f78ff2a383041406c51af833246ba8d5c16b252946a62448487055d422638586232111437e03a90dea0734bbc81c421f83b2087a8d1d02f208207d47d140a181424d1a8cdc81710dd1bde14386f6820f0384083519380ca48028c0c6af0de945ee1b08b3c89471b2407984a30e7145ae8b588bca2bf1304081915e827b04f4909802aa2d7463c184514f82d6059415c82bb01a64db28a0cc45098646aa451c1391bbd0476069811c8117228c04581e2893300c42cd836487d3018c1f44049809212626b1c19300c10cee19d8d62a26b20443ea4a078da245aa240c481140d034606f80d0a25f1f041b24a27805a289a5acc2a316b127ce19f834313e544260b58169062d43ee9988c44a1eb03cc36484a319550f8e1f190f522d143be03180d3023d126e2d685ab0935435e1a58b94a1a7053450b50bb917e218c37a4e7da3ea39f45265089864a1caa826c055005540d626b92989d4f1abc2154e578a6248aa6cfc23b039d04ee018836481a304ec068406f80de03ac08f4ba381322e8a06cc0d905c1358e19f8b6c8f571eac06a4d278a6e2112678c53723d12d661b192f2964b42c420c4a4d8a5e2d623fec8110f9110ae23087fc825b13cc07489330a6e2c92016c42b025a14dc59a802d0dca039c8ca88451cae1e124a7c35519e122de09c8dd289230ea424847fd8a5a0ea42ee8a4c825b053c096449189ae14b4248430784164d9a16dc1e9242104b62159137025a10ac8c2802d17d6))) (q (q (ReplayFast.packedGroup 6 0x24bc11d8b9e8f7710d494e87b9926e00640148027004205446fb4435866223f46f987f711ee10d420f8958886b152465f8931013203f43dd88350f7204bc3858949081e114c29884349be70cc46f987f711ed37ce19887f702922332423c14911a10cc60a7815b1206107c0ad890302aa231c01480190042009c2a48cbf1bee0cc417a8df30646241c1b888fd0b0615f4489865706d2190482544ab866e25fa21ac543108e12ac21a497f8e1a19043a5494b82720da247ec97f1296053c47e44a18d8a1282276c54919a9128627684a092ff25fc41e88fc92ff25fc0a888fca3b31ccc31845138a32144c2674d21831a0a52638cb09013231c2611c50f1a41194661186451729193e32785670ca10cd619a8c04a2fb1b743c548958b220f7c01b44378c4214c4207845122fa225421b517d8c4214c405b8c2122fa109a329c5ff0ca5465e31d91e4a3031b049434ea78ece3a9a87cc4d50bba460281bd24323753bf67218dd5816e38026b5c08121f24c1a5dac75d0ee62ed25b3c75323b121ae0af85c510d52d3626988b8963f2c7c77e81191c212c7e08a81131ca5281e32093b6923b177450342a188420f4c53c841f054214d43b4891d1b12212c0a78a7714ca29ec48f84e105ce0cf4503870d108a299a48eca79054224724ecc291082124769b9884b0efe107c5a6931f08420f4c3b48149163e29c49348a6d075240da150ca79123a0a844ec884a8543465415049d99b12277c0a48a7a923b29e44ec891c96bf0f0c22a8641248a4d124ecd19516be27645b391dd10952d9e8ca937293b32d7c0a589d8889f14b42274b5fa32a3744533870d083e29dc4d7842109c60f4c2a68769123e465c50382eb13b3212c3bf917a8d4b1ae4352491d94f224744ec8b5f1b12107c425814f14ed2d7e20f89da93b327644258d89169b47744d749d98a9a2c5c8ca89d908422d262378b46923b055453c854d162e14d4425877f07360e5c210841f0aba09ec197844d16d64b8c48e4b4786824eaa53cca79168e05445af44a181da12825a3cb4d168e2d9c2a68769005a29e25a3c7f71096053c53c4a6f9ca220bc320845d1ad5274e22886210e124df432093b71155273e38485310c4211a44e7442193a644dc2104a4b829e29ea4eeca4b1179274e4e98b490a9a1da45a3802d14d5274e3fb884b029e29aa4e7c40f0c824edc93d4421884237544e74421884229bc6ea89d110961da429b8dd913a60a2492789dd2772277a927c9d10a9a1da420f89db005a26ba6eac42125212d3e8a88dd694df1084425815513b110862108b4e92fb14c449f442189de455c3b4924f14f229b429b87f70a62376453b8a751baa29bc53d842124421c2453888bd0d5e25f2927c14923bb15343b489d10fee00b44ed4b4f939e0524535491d829229d23b4c91d0ed21d4459a8b4f13be1d6c4ec4b4f82922d3a5b4c3a914d92d3e48e8a7b0eb629d248ec91d169d2d8e3a891bc969f29dc5b48b630eaa2d9c3b48763109636240a489da963f29dc94d89ae923f29d453b85dd14d524768ee8768923301943eb4917849632723fcc3ff08f91da63b48b4f0ff2245c360891d123e493a48bc7690ea22c7c5a747f99232245c3b4924f169d1da63b48751169e1fe49d6884aa80b040c0934b4fa8062d3ca005403969e29caa00c157135d164e0198592a7ff052453953fd81ce46aa7b2cf671d5208cc7c24f5d9eba3d9c17f8f64923f24943ae891ea7f7460c1b7491da7f6247293cc0410285113e1d4844e8faf14b43eb4b6b829229da3b4d2790ed22d843a98b5e8ed31da43ae8b6aa4f32d7493c8b66a7f7245c3ae89229abf14dc2ae47f99abe1dc43ac8b60854305544ef400d82c2073c3ed87f910ca003415043d187a202aa9fccb9117521d945da53f78b4e48da9fac5c100a208cc7de53f3822e00bc03353f18b7617844368ba7046a375a9adc5c10bc24d6c05653ef90c219329aec2f5055d450e2e083df006616644e58dd70c4a4d7201bc03722854bce06592f2a6bf1704028935ea7db0fe485c8076a7d715243c550ff808a0eec87f8c448d971b2c43753e98b823ef2597c03f165d21d62f1887500cd4f9e1e98076a7cb18dc31a853d0e2242c29f1c14f15c930760828c1ca7c309443e153df89ea1b7459b53dd8b420ebc40e815ca59f103c96751d98d5e1b448ec53db9ae235b41638d288d4b1c3c35253d78ea24c7a299c5331bb149de2fa93d697bb1dfc2ae4bcb8f02476a550c6c10e72459c9d092770df9183e27887848833183c20c49fb93f62f2c0a78aa097a71e1459a49fb95422f4c0a489fa97a72f4c550815117b94f6608090c697c343840934bdd97ba2cd43fb8751005a2f829ebc4f50811475e0b5816705b9164e2c991d68ad315a40c440078b8a17fc11a800690272e9c88280ad0ace204a9eacfab1eee08cc7614fbd830e4d6c2ef4e379f7a0f7c71b53d387be3d1a9e8c5a30c614f3e8398fb3046a3df28c8c52f0d5e464206fc10101be431a09ec1bf037a05ec0c7813ca50f1df44b586fd073618649435197865e29cc9e88a65232e299c9e7833714f54f469e8833d14f54f4619793cf90961dfc1cb53cd875210929e5cc3105062e4a92ec27f1761457e60b8ac31ffb00b46184a958162392a19dc531259d0ce619d8339152a0ccc53e433986620ce453f4ff99ff2) (ReplayFast.packedGroup 6 0xaea66fd3e3183533662b785710cb133562368471187d330e24193549947008401380a498df13548c64bcb88d211c461e4ba38112029203fc5c500fd07262ff823503912e7e2ff82350cb61e3c0e54315862a33e237dc78b0f121bec39f4b5f812e2e8a248c6af092124b60328e7292530f7c73d427f84fe2554141892884ff0a2413f892c86570bbc19582c326b902a6040844100b602a2591c3391645272e01989ca966f16849a6494f88c2253a49ec75b127920de141883691a700e446944598a621162470c75b11c1273e01c93dc9357166493549818ec64a4a22fc52908bd00de2ce803692bf1d4c906465f84c6197a1b3c367005102360468d9c92b702348f8495189c2464a168c0fb05a11e568eb8794929f135c8d04945802234ca4a0c75b1bc124f62289174906f026c41b46f788d21bda497c753130124ae1a1894e91fb1b6c2e6934e8337066c17248fba60645ca472c11700cd238e29d8c4491a716849de48c98b3642b2423d31d149e11a4519483d8b364d22276c1131df1116622992ce887313dc038812083cf045417641e3958e2afc3578ac4813b160c2c380270aea0d748ce82a31a9e0c5c36682a318de326c0f14029887200a42768d1d03ce13b422c8029013a1b942ba93750032009c073809319c208441cd875102a220be016897289db00a404e86e509da20f459a44ed805202742a68019004e13b401680930f731d449c844ed908e00a221cc4590052027421c882f12b2256c3a9843488b300a40a784590052234c3dc445989da079e014809d08b2079c372883d91a620f43c141e783ce24f4417c14f0051116601481e708b205444a044598052079c59a8149119110e60a88028886f23944af443385463fda014c02911fa10cc481890708b2160c04e8ca309ba079c477857d1226195c3208dfb19aa243c29592d7244100a647e8433013a00a44838ca3120611641d0893311fe31b442a8e51105e244c5af913711f100a60f388ef11fa10cc483809d0dca238c489878b0f0619049248cd5118e00640148027004237dc1748da4886715240f388ef013a356c29b8cd511fe47a448780d31226362c483409d887202743fb843303ce23bc04e854911fa244c66a890f120e23dc3b18289277223ea219c14f0866256c04e87f7087110ce04e8537029e027421c88fd086624ac3a8877b12b210dc4aa492b8872476c04e443388722f2c04ec433133a10cc481843911fa160c013857d0042251432b809d0132029c66f8ecb06aa24dc65f8d1c813b161c2c485750b0615f4219899116fa24bc4a8890303ce250447e832f06be0d744958937013a1b5c7588972930f0d5c7654945886623f43208990925f10cc59b49158eaa273a21bc641086e2522471c5830afa195a219c43911fa10cc471854d08f2008401380a711fa116c2c1857d25da195c76986411985238e04c815b11ed10ce2a684790042009c05388fd0b0615f44718657122a026447d8907122610cc48749158aea160c318845b1da23b4c48a92ed125e19a41478eaa91c7153423c8021004e029c47e845b03ce160c2c385890afa15d43be88e311de251404c8b7d1da9238e3be854d08f2008401380a711fa116c4c38099120e238c489498788b6336466a44338a52103c3848432895f0d740828e468873242c4c3890b029e20f44ab41e7895e079c48584af03ce10e44c3c151132910e6257843903ce20f448548e18e1a485a446c70d069222e2257c8e1095e223468e48e1895e20f421c48d591aa1abc470496793121abc4d048e58d5e259a446c3a1126612bc21c81e711fa160c2c3857d0aea195c41e815111a626444ce898713321b343c18ca30c821abc85547bb9f523e2c0fb8f18895f23f42578907121e1d9c47d89cf122512be48381e7087212bc29b88fd0032009c0108d890efe231c2ad88f9111a177420880a700ee0a440328e0701362392257c7bb095e231a3ddc8fd1206241c22c877309ba079c1d08027004224cc47f8c6d014e2164410913711f2223423d85dd237602c476744af82ae240a21cc4af173e053c48184af02aa10e40a788fd09de14dc2ad85590ea2113448388c712260a2419b864114de221434785d71a8112ae3b184aa88ab055446f4439895e10e40a78906887312bc0f388fd0f7625944d5890b078611543b184ab0c82230441a809908711eee25788fd0eea379c47c89131af6190445f88c1104220d444587ba9bcf053c2574d19829e231a64fcfb31fea07bc8374b9f82b612ba46dc15511b52cde0a7890292631abc4a648d182ae2542257c95511fa079c4ab895b0c821c349a288c1106a230c31c845d11a212bc47b812f069e02640a348d1a28a25223ddc45d09c217741e19036886b00b44a4433189ea2cda054c26b0151079e0f387bb0662055c46843318f7623f421a81e7066214a4207898d02ae237222fc4d308bd238e47e85830b0e16242be857516fa190432b847921351eee0f38435193d0cc647181571339079e19882f50052161c0f382c3055e160c013857d0042195c053916301ce0ae49e3839306de160c013817903464e5a198c435066219823dcc15112a1079e21a833103ce19864a8815111ed079e21a82f511fa160c013857d00421eec3dc8cbf06c2029c0f38661173e11ec498845b25f52e7e03a85f51a3124c66f38cd91aae)) (q (ReplayFast.packedGroup 6 0x14fc6a8859d073a0ac46a1869502c605942438485097e12cc37287010be21ac40d282990bf2224c6928d610b8a2142088c02f1a7e04440048cfb05ee06c40d184c28ad3002467d82f7056e35946a4802f1a7e14642848d5d0e7e07ec6d245618ac2002467d82f7056e35941588d430d2a351428c851b063e00bc69f8165097e13042848569036206948998ca11a4a0b1c8888bc30f221cfc3e8829905e635822b4c00919f60bdc6a282b71aca12fc25985688ac3002467d82f71a8a0adc6b284bf096615842b4cd590e021bbc0048cfb05ee351428c851b05620c7c6a184bf0982039c50781191942068c69282e3058e2f022b0c00919f60bdc15b8d65090635243918d5d0a7e35442ce839d0b5e1c6c1588d430d2a058c6a28165034a0a646928d610c6644442e285f90ad9130e6ac8d251a8a002467d84bf098212cc15b82b11aca1c046a182e30dde0b1c5954127898212cc093447f890612f425987ad080d00be23f8ca1001233ec26182b719ca00bc0d081af1a4a35146ac804f0b8215846a883df11ca1e8c5d38189058e0acc6a14561809e002467d82b719ca00bc241910d07a60acc4728cf91a85130e23f800919f6120c6b284c3034206bc6928d451ab2164437787ad1ab21704650804f001233ec6a883df0bc621b45d38189058e0ac46a144c39a8a11fc6508ce5005e002467d8483022e06840d78d251ab2013c2e085910dde466c6a8910d07a621d223fc009035a33ea004c0091a890eb62e092b0865700fc26143298b2a17042f042f78a36496a179c2290cb50a662e3829883cf1f343e0938882772d3c1b2404d89060132029c3df139500260048d250276079c0294299890e12142d18b3e83cf34fc0b381e7198e02f414c41e7816606ac6504053827634fc0048d2502ce079c0298ca083cf04ec0b68063037d04ee0048d2502ce121c242813b1ac217440d38ca100620bdc1b881e70c0a162c2c685a30b560d946ac8d650f8a1bbc401811905e5079e0048d250352002469281a7194200c417b8d491a8245cc3e28897101a200c6ae8371090e12246ac81e71aa20ca46b286ef0e462a6c1958d428653120c9bf41e78012349409d8d61034e32840188d491a8245cc3e3881b1aba26ac0f342f79a920e140048d25027635840d38ca10ba2059c2438485097a12fc25982f70c0a162c2d185ab0b5a35646b287011aa2101c37783df181d0bde0048d25027635840d38ca11a9235046ae81a91ab20bdc194867903cf355405481e68653002469281a7194200c48b987c90f32166c1d685670c510bde25e8d491a82002469281a7194206a46ac803122e61f1c40d8d5d090612cc3918d6505ee4dfc6a8840707be303217bc4830c42164c9bf8d50827704ec17b80091a4a069c0d48d590b760eb433183af1ab904ee09d8329001234941c88d4d028a0dcc663413b801204ec69243af842a0a52194c0091a4a069c6508329098212cc093811913910ca619482f71a92002469284c109660e140d38ca1024e04644f08643143d0eb62ca8483194200c49c487c910a6177c2f086ef07a60f7c6b292671aa10ca60048d25065235341c8813b9ad206a46ac85950de216ec33585df10de069c3e0813b19410ca631d82f70a361464197831d06520d3467480091a4a145c25e844b06e702049f0432994fe190c55842f7852235240048d25049e146c28c831d090e122417b818d055d0bde6a68373097e13046a182e105ee0b145de41e78162331a088c0bd1941014e6ce80b7198d01361e983df24d23542004c4830ad215843e387a50f8a20340048487091212cc3fa8d510072013416182c71a8605ac15782f51a92014c6ce8ca1009e044412a8385023202fc0338d5507a60ca40f48d41052a18dc1c8889908f9044602682c71a8605ac0298d9d194202f469f405380a615843fa8d510072331c3448d61001201341618d490f8a200c25f850909660e1405b8d3f036635640888d69237a1c0c3788ca48223095c1c8836c80a7331c0588ca0809b35242b087f51aa200e43e288030f7e2e9c1c281e705de0bb467286e5021a046408d8111008232840298d3f03ee4af41d6804d1ab10eb638d816d090e0eb46b282bb0e4605ac6ae8d9d0b46378466343ad8b4a47da029c04d03663562026c7c710361efc5d38c9508fe470c374804d00a6014403b87b3198e0f4c2f38d9d075a453c1d741e7870a079a6f0c487090a014434481891ac216e459f4da58e4629e23fac7c910a61f1c3d28483008a36946aa87f51ab2497c9cc8ca107a600c4027811900cd36960228483104a35649bf83b90b8235941e986ef0bc51fd6241853f1aba01142e086790bc2177c1e986ef24ca35922b0c4830ac2120c2b44009890600242b4c5a10b36354429f8d5c801300243e687c1090615861b281710072354429f8d411a9100266a682c9090600243fa87bf0ad2470c0c48d590ac20d9401c80311aa2497c6504569890600040278365271232842d08d5924be354214dc051047a060a004c0091a910a666ce8ca08013353416484bf09820604172851b0a32121c244831d055e350c17b8299053600242b44d9d8076121424480812099353e6a08d1703ea33ea6a0c1fd03e23572675cceb022e32a2699c4b326f134762e285050c9b44d43264cf9a5e61e8a47dc5bb00620f8447d417f82fe) (q (ReplayFast.packedGroup 6 0xea487c8c50a22328d40a48adea1f3189c5a983a90841423e84782a1186618940a48ae2a11f188431189d1029229b27bfc9cb1efe420e8ac839aa09702dc07e4d9b9602366c56e4f7f939641bc9c88c5c9ad32bf43108adc98bb3dfc6418d6918b9407e2c793e89eff423c5ad862116952fc61b58a2f209d0b3e7e8901f21060b3c7bf4befa0962c324bfcab5100e2a92424c8491575150e3868543117a25fa5f4cbe917de1abc5f850e983d2430c39f8613021542ae01d9314a11f188c3138c58a11b0e4494a419b8dc2066a826c35324a130ce6198a590c4e28d2619c6230c4a28e260ccc330c46189460c4c339866189c60b4c1f812e3b2254dca9b1b512e961188f849717025c5d246df8c821b7a470c45111c1192632486430c822e2a324cc1f0c922e42747c64908a6026c747504b961e2c245728ea715ad40e61c88fda8df31b4c17386f8a06f18ec70f4d398062019c69c89aaa0571bbc7f64ff78d4e4d42435c86b0fa93ef62d0836493a714c44e94e0f9c1e4f2a7d0c5c527752c6e28b8b1a9a6b351c69a4b6789ae2d9a152c2a524c126ae01890e8904b00cc4d54771808a209209ec77102793e5604793e489d71afc275495188de2542365c0350d95274e3ac89d2963b131c58e4b1b8a162c6a795c139211d3c763b390f89e2316549af4eef85ce0bac4d94eed885e3ade1208d1c97432e84547809b15d92b6e1d183a515b531f68158f9904763ada5a9cc7d16a629e23a2c7451765126e241849b106539d622280289bc318846f041d798022ebc0e18b6083ab39d415d419d83ae07542c5802b0dc206720bfc6c702fd3b5636e93b49d9f45b47674ed3a69611da767cda9159d307632e80ab0c923b2a5e0c6dd183929be22e864114de2f0273dc65d01563aba73ad1b9057134c689c87008ee3059c0b281b4854b0a9469887710eb23212633c6250c46319a735c3a915a5383e144925c9c0f413c1bd902e9bf716b42024df79d5244b47c24df39eee19dc7bc4de7a3f22a0a6f0c4650d19369e32484531cd6257a4c0c6d113012386386854511c11b7e22892f685c31b7c170496f92de430a6d2c97d15cd35a63128a7889ff13fc610497d8da21884384875512f93596141864306a613fc3464c7d96a6189463e4d61a3ca11e26a6c51d0a3e0c6a662c50b0a3a1cea590c35d1641315e2378cc48b53070c2d44b3f8dba4aca2d4cd251f6510ce2d485b30e0103ae01580eb08652b6e22580289463026c757496f856608624b6cadb12da054462b496d95b605245188b351a9a2cfc2a98149146225bc4b680e72686040c8f34d4d829228c40738c73a2c600ec9c34b3f82924ea4518421f86c6041c59f9039043e440a5eec53517b92dde046831492ff0d3c4bf49dd93ba31cc3228bba93bb190c5bb48e191c2103c4ee89409a9305a40b5835f062d143e287831e8f771eec6a681f11a9135366a68f3a8d371a6c3714d5d9c8607c47164d599dea07ac7774d559f5e08bc7514d518e260c7a6a6c7bb03da3c9a6a4cfa903d63faa523cf951a92291c7fa4d49a57e07b47964d4787460e9422180288217042c6a38d4903da07ec78e4d499e5607d47884d4782164b9c0fe915a9a8b0aa488a4d43810a35063a086130e7934fe4598a9f155e0d245814d37810a4e72637c52d18dd12062408a049a4b4dac0f0873c99f700e42d08688945f33ec9b18a8b069a2c0a2a1c543145d089e1138f608e8702143a14cfba6c62aba67cc461279933a63b0931a99cb14d46999156998f331c08981151c5d331e70781191dd932de26e8540994b18148894ca18dba0b9264ec2930725325609181011c052c869398105164243c261dc76d2479303615c8e03028600748464bc38af644625e0c8850d192ef63898cb696d313dc86c8b1502452d3e8d68c20967f0a8c0cc82dc8c1f1564307855c96474c8408f4a9ba1de253a525c52f0e121d6417586d10d5e473481a49cb9b4e272c0ab81491581272e0aa8da686730ce459189cb068a0d4455449cba4022a5a472cfa11f461bac7ce48978a7a430a449d1cb22cd224625f90e3227121d62f886fc90cf110423b48518ade34da40dcc49075231d2406c5351bb1200e02c80a489bf137c96984d309b229423face5b1c620c0c72747cb868a2a2a3d1c5c122391e4624d86308d631f2c393459380a217041138fbc8adb08cc11d8f7a8ad3351c014433d9496262c19e8569029e29922b4c6a70542349c362814f0ad229c42978c3a8ad30c8c533433d81ce0cf40a790b314c90cf6073814f1a460a843b48a7b14e20cf492893a9117e1084226882109aa2da4448456384c232722b0c2c10e6627e2088c2290221130e6f48df50dde368a14fc229053d0cb640187d0844b089419644858882158a23fc5bb0b221bbc73a429f858e04462e28184809b0b1c0c2402f84460a7a004c00919f605e40048cfb05ee0adc6b282b11a861a546a28d49005e34fc0b284830ac215a429f8d510b3a0444192804d1b3a06c40d18cc71ab234941d686ef0f9a219c358404d890a002467d82f71a8a0adc6b28ca10986356423f86ef009a039c08c8a2a8987002467d82f7056e359424185690a7e35442ce839d0562350c34a8163005e34fc0b281a5053234946b085c505e61f3442685f9224512166a4856102220c940048cfb05ee0adc6b284830ad2) (ReplayFast.packedGroup 6 0x24c83982930cc6287a301c15d0f8e1e94018860303523df2301c04f0bdf055c03344179e8617bc82c80450b3639a441e87c90f32119c2389383082e18aa2f7cf430b3639a401889cd104916a60d18f7c89fb4be40d38ec91efa204c3df815c89cf08243018bd926464dac6fe84fc882f17f47d944158c4631021dbc5ad246d0ab61f083db20d24fdc82c422f8c6a182c52341c787a606cc0d383f920d23df483086790651046e0588ec881f339a404980b301023b2203fc1c700fe08bc59e80f923be046a117c5ef0736071c8ef85ef1fea09fc03f81c70a6e04e46e28dc911920edc07c822f221216a427384f10dba1bfc38185a50bd61c54291831b082a0ab2117c8c904fe14dc09c8dc51b920cbc32984f1256a1b7437f87030b4a17ac1178ec923c210f46c6422f8b4a04e46e28dc9045e148c18a87170e2a3ecc32c81670ada249a117c1391b92147420a84171636228c35e907327a208bc83786691721194e70784e715722a045618c5715910ede34c83b68b532a041418ac289cf16a414184e68bdf01fc0e385370ca61a642f7869900fe071c329811b966a14dc98f91bd24d213c408d90588d3303e40e34653966a37146e491df05264c7c9348bd920b218dc628906e8bdf155c055843f1d910ede1b6904f179a2a5c5408353159108e62ae89b881f3477c07c41c9982a30941d48c0a838f01fc40d81c71fea28ac4e582390392413c4058bc11c0e0eda0e4cff500fe289c0e88fb3043617bc21681e905ea194c764826d04ce41cc7be85ff039217149c087db10221e4c7d082f30cea2e22329cff5017602cc5c4423995fa0a2456041c7944e206c0e88fb3043617bc21681e902720bd414789cb0d32413c86581c704b209448398f7d0b8a08e43f088110ca61f7c4058343020a32841db47df960235a410a906e838f289c34c90c90a3a0744827828f1f66086c2f7842d03d20bd476491e500f6071c12987df1efa1e9c028809f16b2202e50889e88d3317bc09c825504ae3b248f2851d1146142c2f78e05028602c4072880b1cd201ac34c481b9456272c09c8e0517263b2400991370d3311f485c906120b21a6440d8c58972728ac4e580b901622e268308e6900ea11f2515d391144f37146e48bd92229276605e8ff493a707a40494961820e00aa34ccf7f08c22f2a2f7c47920c217bc34c8c588bdf11e48308469211d15765138a2a887f10fc04b8cba887f2af404d8a80876f30540168c2a82370edc42440f9a63e49a482c8b35029e05545f7407f80fe10fc07c89cb083e01fc21f80f91396046c0a783b782920c2208dc55d0a6a4c7c2ad811b076e41642f782eb205d17be5708e6b15ed157629a931f0ab60edc2ae45a99ffa305a273cb89005a2e4a184ca17005a288208dc535263e156c1db8c3481f301fc07c841f00fe03e421f811b13b205248ef8a6909ce49a482c848106124e4429a871b0b520a82184c9e5005a27ba08dd1df14d2139c9349059205e2fbc08c8e692722482a07cc43f00fe4b2495b896101f245ec08d92df2572201c460888b0292211c8c0411b955e2bf456e8b03153e240448188071182222c2f7918108c22b3a07cc961145e413c1b7928d205e0e6c9e2811b25be4adc964870d243604bc45e88c3231e18e418481c313a603e408c81471cd208cc5e8c1a71ef9274e9c889d6823727045578afd15ba2c0c57981150236486c45e85e725a236a43538acf09ea45224b0c9610d9e270457f89d322f62a7a4e9c2e9205d2586367853d155e2a2c4b08d25266e29ca4b0cafd15160a0c1498ff48d9f43e401692ae887f01fc8d9843f00fe1b3c27c89d312c2413c8e283688d9f274c36790b693a72b045578b03066e413c1b4810513a612e48aa49d395ba2bf46e2846920c211f48fe84788d9f00b488c443f80fe37146e493910a7a45dc8b18521031b00ec908407f8d9e063403f8b3516062c045578afd1b3644546b488ab20de10fc728915915fe4cbc1cc46cf831a01fc59a9115087e1b3c0168c81190e188484146cf887e317c5fb8c591efe316c980834f09ee230c82786390d9e45541b746cf86c20a3c5e8904b1fe910fe1cd8397051e42341b7418da24601fc6e28dc9166a2c0c5608b01155e2bf456e8d9b222a2fc438489d31ad20cdc4558ae920de413c728836923ea1d2c3a4810515fe18ec36784f922e2475426793d1159e182c146818d08c209cc21f9060a24701fc59a8961209e0da488c802d216e1b748598b3f056a470288cc14f1829445631b8c5d20dd43e60a48a32a11f11e4629845d20c13dfe23e8c3d08de418261ad05917df26ec4df83a913712fb60a48a1691930dfc23b90608e572fbc57d455d909241621cfc5310e550ce655d8621158d0cd61cf8339066a30d21cfcac316120cdc558433986860d3c5f6407fa11e3dfc03f8ff5263e14dc8ef855d237a13c41cf88c9271641a43378338919314dc8ef88c90ab90e7e88890f915862c245838b0515620e7c57a50f9805a30c40a58a56919341bc7fa8669067341cc43382fd816e3b2203fcf7f211e01fc8ac906e80ff14dc98f91df24d241642ae8c510b3207a4047820704223ecc7a18039051a23241b587bf209e441419c82fd05863b2443385d927c241cc734807f1ef9423e7bf908f2107420c837508fa63e477c934905927223146847911116a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17bc32646998b82177a326c5a9000118ae5be85d48c5307bc7cc45b386920d54558421d82ca1bf410e8702844f127c3d6422197ce2af210ec5b3112102ee05d8ea3043a3a6a05dc221044d02ce05980ba8c0742ac0df4601a2c6272a2f7c9690549179650f875914b117564aa89a50eca26422dfc757258516a61cd875e80b3029c02c8cae8acf1b043af44fd997a2eca273c4b7089513465d88bb5175111d635e91390e0612dc2ea442f8e720adc8a6405980b2029a20ecc43225e20246484007a20a001a0ccc19912c1104e05e8dd48447355411182211d8d02ee70080bb1cbd0ca61e98476860f16ec2e28f7685fb02dc762422f8ba6067a0e5c1cb1fd5079e1e983ba8183030482e41cb816a3aa2059c0c101663b020e3c0c701a905de2e2864d0cb503260588ea880ff4a248e590f680a7021412e87c2806709343088010805f00e43444011840e4a02000c07f00660044000802f035a3d0a017cdc91b8a000410a80110076024c0299069010e020409b93831f6600bc83080c922b2046c428853d241243b2064d0611d9241cc336842f0bfe08ec68e8bd080a7168c7ca402f80020854008803b0126020476493831f6615346e28dc90ff203248ac9069266241640d380391efa17040f380ac8003004400082170b5e00ec6e28dc900a50006008802f20c23fd401d8001012602042df4001802200bc8308f431fea00ec0f4820f011e3ecc0e390690d0e072c1e9817720b20e8429f85ad11c600041178f7c80030874000422f82ce015c86d80f5028500062ca85c1065221b44378ba70f82061c00090ac83972cbc82c83d902ed071e0f4811b07a64cec82c817788ce234a017cf431fea00ec30c854d089a071c9b380931f66291c03c8081005e3b248398221249611f431b933107a605da0e3c54d089a18640f4820f1f6600bc83992f908fa3b241e983f9044201ec0bbd0592582273c46987bf0a4e31b48828857039620a43008426805f1fe48348595005e0f4c1fc88e920b221bc3e092c0805f088c3fc90690cde11d4597842d20b243043fe92c0802337146e4802f0022010c2d780c9842a014e7ca80928023004483080bf1cd100467348f43006200bc10a827b0c3215346e28dc9089a11f423c915910a20f4c1e484e70a7a3ecc06490690b2a004431d92f90c0a492c764933120b2101c26886590436094c7be935b00a61a340b9d33326350046734803107a60f246e48dc509ce456429e80c920d2085400885ab266241d439d90590a3a4794040809300823c2c07cc59f103a2252008c3c9042a37146e48f950c6a024c9a580110082011405292fd08720a444e540c9842a37146e485a3249608b48398819027e06a47858f7d279e044c027865b02ee019a017c02f0086085c07c8ff4805f39a47fa81731cd23fd47a180310a9a00bc834859508fa0f4c1b285950f92214c05988e91d924be4839402f9e863fd42d1802f03d208ba017c77120b216842a6847d07a6113430c9349139e234c3df852718da2e9c8828857016620a4764842725f2104c839802f05e63ecc7be825d1bc900ce03f8033019206b47a1906f0a9a0bf434c82fd20c200ec9c18fb303e60f4c20e90590b36071c43787c102e10bf601d93831f6607cc2cd87f920d211f41e983f920b213f40ae90730f92214c32940c9806601fc064906f1fea153417e90610d0200ec1838fb3193e17f42b383d3036241a42c785ef0b51159e2a6869905fb3fd401d8307193e11f41e983ff0c060bf2064d06f1fea3d0c019807f0c5603242b345bf81763b222dec5d104be05d22b3cff50186418220ec41d11a503261e981f90b36370c6e3844d07f20ffc82c9069007205744e7867b0f8a1f242698c6d0f621e64429885510b217842f288630ace16f42df862910862f1481a810f01920352315c62b0d33418408dc46719a900ce08d80331cd241bc0d790690422010c9c180931f6602042fe8ec90d3206847be8233228641642da804311c6024c09b887d02851a660d087a31ef900ce08d807f008600cc0f49367193d0ab629e92ad1a8500ce7fa8e690a9a00cc0b98ff51cd211f41e982ad0c0741bc834858f1fea19ec02180810126082c7d985fd0bde3df4054907311d216ec111847910da10b49f745ef843a17042f08853270100ce7fa8e6902e63fd473482ad0a9a39a423e83d30ee2416401992f920e6180c02782f30fa61e942f74603834a3df208dce6900fe046c4ec42ad81663b220b9c0c120c1046e8378f43023607cc7d9808503d205cc839859b1cd2153415683d30c0641849c18041008a3c2c82c869920d21b2c3294699a706011482c83d3010a05cc83983f108f210b434c895b0026112a34cc5fb0436092c1238ec91efa34742828b370f99180e0f98fb303d2113430180b51d91180e042817321a2092c30a926f1ad50ab62a682ad08fa418220bc7c109310ab60428173055a41640229382855b0ab4839906f0cce107461f411b9e86166c734854d082e418441e86030f921dc442990690d320f4c08d4699a0c218ae2a6847c8c074164830859b1cd215340ae87c70f921e94429847d07a6180c0208f0b0c5641a408dc65320e64be408d46538cc621da315c1a91efa40bc02793f28c074164830854d1cd211f41e984790792180c834840709ee41842a680b11d92020497c815b02ae) (ReplayFast.packedGroup 6 0x6f41988279248e004a198c33125161a0e05d8279035e0e6a05dc6830176004c13c8673808619ca341c2a5066209e40d7928a8ce7085c91845d39fe219ac7f645cd8ce61a148324331866216a22b6d2f514a10cc600982790426010c918856d0ebe0a445dc4279866209e41cd43318ba60cc413c85cd036a06dc3fc80c3131d174e152801304f21d7c05d80810d0618bc3168271036a06dc2e9803b0ff217d42f5853d1a8e01dc3bcc4f90ef205ac5fd87f106d11a0e049803b036913f627e86830ec24efa341cbaf0eda2eea13cc2790d060a4c3e182790d0615b45dc801315b60a4c70a8aa122b11a0e1d780128ce31a0c338906484f309e4040828d0fbe024c01d81ba8fbf020414682910366024c020811f13951e8e6b087a30a1614747384279851a1f7c14882a513961ff48b8934f04f212fc2628bd88ffb06cc8b147df85221d7a3d1c6350c1235822dfcd091aea07ac004442f885e055c156442f8b7e10ba3ccd22b0ee61d7452d47798d7a4e9205dc0bb04e60cc22e9c05519ea02ec19845cd9ece3e1411a8ff0883b1af49034331a7f210743bc8763175d088e1118df6839717342e988fd0662180a059c0b30396390a390d17111fa067a209d39d0731032677e841301911c0e1e9847c8cfb02fc82e40bb81763d92306c6f10fbd17be6308c590eba319220ecb950ec22e3a117c22f083910be0ab8a5a87ff05444e142ad9876294c3aa8a54845f08bc3908c890eaa321a117c75b0ee61d9c645421d99d6366203fd0630cca4192009c5ef002606842f78013035a268c1088043035e059490980250a0e024c86d8081010e10bc03f84791ac2152c1179369249a08742da88e2845f00045a18df317124f5433b8fad04663b1203fc5ef000219f45a18a27242a0f7422289d906fe3dd482e905120b63ea4760858f139d004e00085ef00fe25a4156847d045e183400992f9006617441ff829303521da4283881b09a21ff40cf86f127be2e2404b933d15fd004e306822f0bde0ab423c847d12d201fc00082930352004c3b4881b0dff19ac33b906a845f17bc156847d12d201fc000860d045e4be401985d1052606a43b48507103613443fe819f0de24f7c5d88097160908be30685ef055a11f44b4807f0526141c37f8b4327be08bc19846ff8a7a1cf43e1851d1ac118362f782ad08f211f41e4896900fe0a3c12982511ac237f440542ad80fe00042f782ad035219f2156c5ef000201fc4b4860d055a0a4c0d481a714221da4283885f002235bc2bc93af033d0ab62f7800100fe25a414981a7083a00043b482ad10111836147824704a227343b443ff8a7a0ffa03fc9690bde0a4c03f43ff8e7a061e306865880ff268c1ff86e5000217bc3b4807f0076005c01285072706024c86d81b30d960204043881b166e25842e086ff26d211f423c83f91ac21c0c1e9854b097e1b6c2f1865910da21bc8718ba70f8205040c3938f06ca225237fc81b12c2485436586e50cfa11149f4865d0ad901fe000876907fe17bc0dd85f508fa4fdc03f8a2b00661d64469879907b62f2a03fc025002e17bc4d183ff037617ac03f85f508fa00043b4885f0066256c3d1844709fa0dfc37f485f88fa2022268cf99205207cc79743ff92d200042f784d116a62e4423e829117120a4c3b48bb3273600cc3fe86cb10be08cc1ff8fad0cee3eaa5d9c29308f211f4009856d0102024c0398bb280270f24008938300264d2a5d9c29308fa15b404081bb01262eb62f980f1172701046704b9196a625a400085ef145619f40198293036620243b44b8997122eac3b68bb697131dcc3b38bac96a713445a1c41d0001217e46980b10ff920263ac80bf11a513464b480010bde4ab429e873d0e221c3c42f84d110120a4423e83d305261da400b80250f861b2c5a287fd1036258433b85c11f5a08cc05687d510a6178c3ad8ccc901328ac33e85c705221962268c5ef255a14f439e871110be1c3c4b48001101211f414884d105261da400b80250f861b2c5a287fd103608cc7cc81bb0de201d4640815714ad20262f792ad0a7a1cf4388885f0a3a308c4b480011346134414987c31012197432c85cf0889268e2f7829112d1263e7ba8fa9046a417a3b2c98f12a61d944d14b3d88de2f2a4b4c001054a25a43af8000966f013c02888d316861ff233ec67d20ba19dc82d467d8cfa1a0c8314a2b9456417c332905c945719c433e906a84f30da413c49cd939a1d62513c1ad1423485493b49e99e8207cc7d746ff8dfe3dd24ecce271cc6398472e8e011ca638c42cc86f127e9273e1ef935a8f331e6482a4927939e414c1f08e5c9193249c46449cf87b20f6c73049cd81721ff24b0c58f0b2a3cfa40dc81b20c5249e4938e9b04623a8a493c23d046e3d82469ce1b1cc607cc71848c99d7a3dcc1198fa4912b3c5478782331d251d663ac905c901315b4040880890ef41947d5823b1d8520f605880b902dd20967d28f3703e64122365c6cb1ef1206e79e81f31f55204e5af8a909017142c28f8809a4f2024a3fecec50fc33a4c0f98ea28fbf165468589aa8f87141c78647a392b602241e8456d8ada3dec7b0823b1d3515b63d1856d046a3b1a3d1cfaf04823a8a3cccf3903e63e9a3accfa903e63cea37fd05f04823b02365cf0f03e63d822f2c5e50eaa1d8c511464d96a625b22f7c39b0002)) (q (ReplayFast.packedGroup 6 0x2aca400c14915451f2e0a48a568f3305245524779829218d23b0c45915991d4e0a892ea869737c486d40eb88ce03aa1a3c347153e0d2c5b94347868e1f2a2b6c7990ad91b163158a5e8d7b29444e0802d146519460a889c6899b05444e442df8da21c243a986af05be40d2257c9b306a626c2250c14914bd0e8e2a6862b07462f943698801154e1de45eb43a382922b945878a93161220dc22c83a286cf2bfc4398b0283bb1af432887670eb62c3a076cca306cd027625080ed235602740ee44a181da1b1425090df099a45b2153d14705d907663b092c5161903ae2388ade81a312bc6a4835f01a2041404e91af22060a9c0ec80ea91231b4c78e48778e9649443218a7c8ec31d743b08b0490eb21945878761160d0756151835d21e24ec40ea48658eda1d5c584484fa07240ba404c643273d1dce32192d8894303b4362884f09411ab60b5816505751aa6331900a8c7f20243b08773181118f64af8b390c7e18f435686a910c90b86360870f0e223ccc2f8817d1a610a9e15382e0896b4f048174129896a04a235fc451140d18d631a86be8f2f00fc9f6465389aa1e5a2c7c58f0ca521be0848d628a23144458d419d82d2067242fd1e918191ef63de8c94898b1314448480b8136369a0edc71703b52026602875d180520163b68de08027004c7fa474593ba1d1464847fd8ea2004a3fcc14f14e51f9e0a58adc8fbf3e6c08c8e328f4728243578a0e869b0cdc1a647a195fa053c614479f82a2299a313cefb200a123c80a450382a22aa219dc1c30c4e08043f187e7100a20b4919850306751e765838aa51a5a2b52094c4b30252078445247798ece00b23b2c15513711d8e1d48a1487331d541cc444f89aa113a35aca210d6a295a390c7750e411afe35f8a568e6f138c032846307c91ca636e810505c51c863b3875b18711afe31a8a5d0eaa297a328c65116151af65828b070ea62c2235ac7750ec6297a342c76f14c11a0e608875b181d19c62f28a248ca32c343aa8b048c6b18d4530875b14b118d63a9876714b509e629782788c07180c52e46338c46189c56f462f8caa4c3a2a1c12f0a8518ae4e4802d1475180e4e3802d147117be0a48b0c8bab280c40389f48ba72a54756434d869e0d34540426b84d630da2dfc571261116a632486508aff1c348b544eb81623aea209c92b082511d6501834f136d116623785dd00ca1e748b4441d89c22472209c79f152d0ebe0a789ba87472b5c6ec8af086f30de452b439f829e270a1ccc621073d0e560a7815513850de64e1802d14690dce583802d18c50cc60a789b4861328b48e8845884f314c44b6427782aa26f2137c155137d09b60a48ac484d72b240168c1a84cf0c244db420982aa373a0e5c52f0e51015e0aa814f1389007e2248447096e142c2ac40018002004e02b801306e6007a0dac6952409063649382768027007c00980570167016c786401380ae007c0b3801304d6099c0c880b3035609e41ca8269007636743af86fd054a175435a87310e6e42f490840b381661d7c00f805704ce02cc0c681bf0bea11f47ee83751cbe02f47f5418d80ae19cc00940b3803e015c133839880af007c05981a70b52007c0598057031a06ac39081a30396180c9ef819e816703240598013054a0a4c31b40b38166063400f8013036a06a410a87a10f4637945dc887718fa1bc41bc8c81177217bc2338b05012e3b020dac1b5031a004c6f280b304462ee20dac18d066102ce0da818d00260ebc0598413003e059c009924d074216b4275853e836b063400f801304da107437e9215037e1afc149853f036a22ec3d0844906fe397c0588ec0836b0d9c13787a2831b063423a81b50ebd063614885a908ea007c06492150dfa004c9d081a30322059c1cd83a315b60a9410491cb0e6e1ad485e860b26961da43d185d30b7e06321d1d3a102ce18141d182a488eb10743af8413803e06ac0d485f50825107600f81a90735104e23e80b287471bf410486b50c550de6338866b20bd0cc600f87a1002509be0b386050ba233645e1858a84db069494542098d7a1bf205dc20f0b99007e05d8013003e32942098331073606d694582a4803f104c1cd801f054a0cc400980bb074618bc0da853d25164be413682a5002618142e385f526764cfc1048b3d06f241440e481511091082615287650baa10720dac0130746085c20981b4803f0a942098331002602ec30293a12516171c2fa83a3041e085c23e826f036a082400f853d0ef1007e01d8077003e1a121d1c0bb00260e8c19844138176004c302841304b219642bf857d178633641988475052621d43608632882711d419880130176104c66c8605052618cc32c857f06ce2f0c360887488eb004c1d78413866202ec009828d07474e8492543318ebe0e6c3af801301761814149829110a2196213bd05b1cbe0f7c828420987460e9473a40bb802602ec10782090662004c05d860b04ee022420942778fe609dc6f243318d06082413c80130176182c0b4875f054a175423a4209802602ec198820888eb4e8423a4209802602ec10482a50c161d0431a85ab22611dde00d92968d2714f4667447588ea1bf2342c6bd11251a0e0098683041e02ea341c0130b461a4c05d45d39b7e36c43bb8cd28b9b02148c443318522379213cc5cd0ba502ee13c8331035a0e6c05d43318d06) (ReplayFast.packedGroup 6 0x28da05bc22b01fa02dc585890f1602243473c92ea816f03f405b810915fa1d545814109816e03f443240b781fa02541aa86dd016e240c08483610745042607e80b706aa04245578afd15ba2a2c2148b02816f055c1aa80fd016e02549b280fd06aa025407684ff138627244dd89b10c860af4442888f1ca2217490c84a719d115165428de71511150e63689be86ab03f4115809515fe2c1423892af160a2bfc8cf936515ee2a3c63688551ca22c343c1921b275e2aca07ec14902a20d5404a80fd0ea2340407682ad09ff2fec73c4355845e03f60a88355132e266411580fd190d12be09c831c88b32cf4624846318b10e8e8eb8091011e0dcc0cc82e486e7024444f4355829202549b2837306aa05441d189b9141627ac5198a4f0853486c3218283169d0e8e084835486e705444b4835582a208ac04a8993132a294408380e7011e2c8a084c09506ba475c04a810706ba391c8818b5901da042404893b286a70efc62c422b8dca268a08ec151137502563dc8373012a04743fb880106e604743cc8095023a27ec1b9854d04560d4c1d1854d13f60d4c29b91e917be0d541478393065e10a2115c095023a27ec1b9854d06a608ac1d1c0d31b1603cc1d1422b8a9a27ec1a9853709de156422691e906aa0a3c1c9832f23ea22f441487fb0852348c11586a7074e395c0a48a9888530e8c6c5811516cd0dce08e8095085224ec1b989fe8853025408e89fb0fee10a43a88767166a27f2214c095023a1fdc3d7893913fa0dce04880e706e50e8e4b6802d15390dce9a18103095d0d4e553802d17ad0b4614182931fc504b6310846906a60a0c32186d709fd04763dc83a3012a1fdc09692a7025a0e8c04a85370a9a1b4c174811d06e605243ce8b0f15aa226c22c8e5101a647a44bf411d89ca0ba436980fb0a6e15346ec837302922c3c5718aef08522a441479347072625fc19788bf1d621ed416880b1023910a61a98e8e825b0e8c04a808f0fee04b44d389a914ba02442798961162a12ba096c3a3012a023c2148b07121a243c4e3809109e62f84571812d00c62be42a18ad51db610ac06986d888530e8c04a87f70a9a00b421485450bde180c1b98c4117f213842ee93c301ce1b663538d4a8bdf0e8c63445458a9a00b49a38351173631a41b98c57188110a63fb854d0a86180a1d1c7b9012a10a43fb83a30a8a17bc38486d902922b845598ad3160a14c44038621117a20a43fd87270d4e372c67c8af68db31b5c3fb934702922b845698b05151e11bc3108d648bdf1fdc2f745458746025421485370db20ba436980d3234e0524079876115e90e8e04a84290a6e1fdc6ec83a30bde1b5c384814915c22c144ae8aec8747025429b8dd908520ba41d1854501a6469c0a480f312da369457a4545812a10a429b8dd9074621dc17485370a9a47a406991a701e625b40168af5122a2b9a1d1c42905d202542a683a30dbe034c8d385448dbf14dc43b43a388520ba404a810d0a6e4d1c8f480d307451516079896d005a2bea214c0950fee10a404a85370fee15342a286c506f21c243d789c5146e462c2988621117a230441487fb106a1c9c3538dcb14921b7c5208dd919f208e236fc0990dbd21de0a181351c151ebe04a854d0fee15141bc86c50f5e034c6c580f312da00b44df47af812a14dc36cc143026a47a4705454581ce02547958e7e8a87024429b8dd921b200a407384af9cfe46ac86d44298ea22cd431a4355852624aa15ec2830c86201204ac095057a4ae44d18095057a24dc49a8e78857b02544d1815702a226cc47388eb1cf1025625780951332265c4d18b0101fb39e421440959346127c04a84af057a03f4384827902922bf45798add0eaa18849a38d3f24a222f42f387fb0e4e1a9c0bc82c11e66034c36c8ece857b025425787af25ba21dc0a4809481fb025408684af25bd025625789a306aa025405bc901120639e44e04095934612bc4b487090a8a0a3c24f934707361d448c588bd1182230c3fd888b0c720af45198a4f148a282c097854301fa3b7c51e8095016e103444642bd893e09e407393fd01be39e42c3899112e60abc31088a7057925a652a899d133639e21aac4af134626e43d789eb1466293c52a82ad06aa4942446d19726f521de3848a8b15fa2b743aa887706ab0a0c3218354869738141a59274895f055c257477388e21dca257c4af02a22c3c4e38b0710ea11c4446897f1186217463682d315f1223636b9375268e2be445d8a9109a62732257c1511346273c0ab86d70eae127c29584af111a4ff44dc92991cf20cbc47788ff01d625a2446c6d7137e270c4da84d308e22232257c7090eae14ac0759347093e26e44df84af1699273e4d181511222244c73c8b18939b190c1a992d8937302449d393fd01be023c08180ed0055268e1498b288d631884358931a931f2c3c56a8b071522315c585496989a64bfa2f5c5eb24fd2586034940492bf0b0406782ba8db72ad45489283161d17a636d84f50bd10d568d6937a86a30d441aa8bba868f0d1c557834717020d445df42ad855a293a3d7c7af06a60d5454547af8f5e2c0a495c36f0725249e86c8ace923b1b4435790bb23e923f696a8c00917714a4293896c914b0efc56f48959c9a02dc706434b81d203c41a5489397fe2abc0168bf68ca319440ab92aa8ca3194452948738292))) (q (q (ReplayFast.packedGroup 6 0xbac0968a6306c22f8a175ce5101d21da490d879e85431da44578d9114c9052e53a812d82a203a609682a10296212c1758511067a034c0748e7d1b160cbc1c98291162e0d5c53a40e996ca04b4175851105420cf40698a4d0bce227441f90f30d5e03a4210876908de22444a88f1d165a277c25684f307d249b219ec33d14f612440a489de89230cf409685370286248c4929238867b04b40a5884b0a6e47a4175851101d210841e987f705421da419e8a67092235e448f8a6506922472248c12d0296212c19e82a105d61444357842107a61fdc4d78065123e1f5c536433d85d61da4016812d0a6e050c0418093007605248b189d085d704b40a5884b0fee0bac4ed8c73025a052c42587f705d6039c4ed42eb825a052c42587f716d503a6096814b109610843fb84d509c2138c27f80e913b5052e0a79373025a052c19e8a7682970bac248814b14f50bae24882eb025a0a842888a4b06ee2d9a248c12d0922349c6d64491825a0a8428886af0ed2053c210852f27c62ccc248884113cd14be53382a1066e0c8c2a1412da80629cc5b091630ed204b4593898b0a8d04b60968b310ed2201c45e852f0a8f2d740168b4a8a5f1fec0738fff09f21ef40d8852f0e0104b63b493ff13ae151c2ae8b270afe0d7c58b8b61230a2d2c53c812d16b515fe422806f26ce4c422aed3ff13ae2c842a3c7f9109514be3538769093e1b0427f8a790e1214bc62e872683ab179c0ea4545869e15fc8f1452b8a5634aa2a1c2a12322144628884fe81d303a421083d317bd144621083d3189513fe27f814f14e113fe4258a7109fe2d443fb8b550ed200b44b644ff82a229c2185c27b06161162272c6bb25dd12a60fd81ef1f563ec43778f9889434e8c2508f5b03ea3c82250c1f103fa3f4a249c493200e403c33390108927124c33c866d2025124e354900888b334f433a8681213d0c2e3378687212d06560ca830a885307d4748441b998e22c40fa8b1e874735bc08543678dae134c96c43538e1249443a589fb0c862dca1a5ceb91d6a0b1c74e42d1812e337204ac7b901290a4e506875b1425076629a8bdd0ab611da0dbc56d029207641b3419391fa2ffa0a3d1cb2625046e5a281bf128a46c2062d1531e6502560628d03012903b695b8b190c8e486c461885d01d6055c2a140c5818a0254076814702362bfa0a3c09501da051c08d837106a5051e04a811b012a0314076808f120624040a3936507462c0c5458a2f18ae2b3c1498107012200ac0c9806d2249051e0a389c109ca14f40478a9f05d232741498b0305a24d1c4498b132546175c353809102f2217c64d87d9036d0b46581853d011e2a2c1b782830c8604e43898d731ae20b4456e852308d214447ef41479b12051c9b283a316062a2c5178c5725422b3a0a3cd89011e2a7c64e82d315e62c0c0a3934711262b7440388bd117e179c4108a9b051f44dc56741479b122c0c197890112062a2c9fd8c57124e2c52076c0c5012a14f40769365268e051c1478b0512162a8c5598b9d06950a3e04a80c50a7a03b41479365268e0e4c0a380eb065e106c21490f5117510a636884dd0a9a4bfc95b441b8da21374075853d011e10a497f80e711de050c09a841a88530b4c45d441b91da2c8a0a3cb19012203f60bc80e710bd03b60628095028e03b407e8a8f160a0d2c42a8e511b22486c55183a315650d2e238890902ae31b44e2834b15ed03f62a6837108362294214847107461b4426e919f11763274197877301f9106e2a68371114a106c214cc9d065e055c36884dd136226ec294877288371b4426e808f193a0cbc9fd836f01a603a409c87131176377c3b98b1521b215120a3c0c5161a03145848471028e03b458c89111612023c082919f15f631b4572885710b2179c4108a9b16d22b5a0a3c0c5163202548c38c9c81fb4bfc53f40c5812a340c04a80fd26ca10a40a88147018a32046c487ca828f2eac6c4814913dd031604a80fd085211640a880c502364aba062c64305060d5c04b83a30a8e36248cf8bff18ee04bc90d870d18b622f446088c308d214b476f85e70f52222c31c868d028e106c25480c521de124a22cc151191236242504429812a03f49b280ed02a210a422c811b0d9d116601683a326ca0dc46c4810526c60d4c5cc8d89005a023c62b8c3d12e22da2214c151005a025421481490c5510a66c48c5e87470d7409c8bbd22c903f604a80fd02370a4c20840fd812a05440a4921d0d7902de08d8458812b02dc3fb810901fa025405b93650a6e1fdc1d184291bb2263c1978c9c885302541d180fd26ca2c1c5878a910c860a0c57780ab0cba026c1498eae874703f404a80b70fee15348ca81490c050d56649802d18d108ae0a489f081fb02dc3fb80fd02131d440ee8b350ef103f61498095016e1fdc9b2809101fa08ac8b28393065e042429b91f5117a179c1aa8dd907462b7c5688491195a2bd21d1c3a30a62188449786a70d5e372c556842915110e8e5428c5715950d56055865d06aa2a3456f880b15d50d561aa897d155610a45434355950a2b641418643146108ae29b8b0915262b9441b8af11bb232b439540fd82920a4c05b8095232a4d943fb854d22ca0e4c19783790d8a03f42a686c506f214dc01689e5012e0a0c3218c570aba376473d4109951e2acc5708429160903f64f78a0f0852) (ReplayFast.packedGroup 6 0x1e0c9d3898b01be040c4fd856900561b5c0a1808501d61434295832f095e16ca31cd179126618e45c1431d8272460c389831d25e2379415a88968db318cc38046cf81ce1b046a546cd80121b340f681eb1a111b366ba81f119fd1b0e29a873e8d773dcc72d9043208e450c82446b1941e0c9452e46a9990e0c945ff42938526283a345d0290dde418a343c1f51f0d191e3438647201d1a1e0f681fb1f9110ce219868703ea474c8158fda8d0f3e4c7c186ef1f1919e60fa8e2c8cc341f47dc81f5208d191e0fa8f8c87d30d749d890f083270fa40c94007974e001a31fc7fd20dd15160a08bda825f04bc2a241d58c2214ba00cc01903a918e600c88a08237006408d41478032051a1b9c01906e5028600c80a085c300641704199803206620cec0190339087e00c821e8c67006489c44c580321312318c019154104f600c813c8c57006445645f180322c722f7c01921c103d600c80f48bcf00646f7458b8032479a2c4c019178d161e00c85f08b0700645a2457f8032472a2bec019162915d600c87948ad3006486d455d80321c522a3c01921d5150e00c90bc8a5f00642c5402b803200aa293c82919f11446158831689ff07b488b4433a01e10cc7f041938c7e064a273c4e71ea607c47e444e783fa07d478d44e583da385a26bc0951a6d135644b8b28874702541d180e8892b0c341c9434d869a435c564449189f21c0222ecfd51de6123c7e0445b8eaa2c0222ad37114a5114e95b83250ca110863198420886f27ec312862317a90ab691f82ac886b343c688852288432c1c3128ae287d3070c5dc43a587d20e94229845b18b10fa622e846908e2314a1d2cc6b08ce31521d0ca6909ce07621a1cd330ab108662c285770c61042e10c810b01d109fe7a68f4f0e663d42132c6231f2d03f638988a2811f023c0744077a19203a2014c01902d24a3a013cf5520d1009604a80e91e6a213c0f88fa2804300648bb80e727fa48e200cc02500320e844998d5b07d1006607e8027003200843b7876b133d008600c8027068603f44d4877513410066014845504ca2cd400c80210a6e155c03b85750afa03f42fb834304fe10d4210843700ca0e947428491135110de132802908aa14dc2ab834301fa10dc4b243a584fe108403283a48843099422a8b35068603f446a88de874b09fc014845504ca2cd400c80210a6e155c03b83430b0615d473487230c623a2213fc02908aa099459a8019004214dc2ab80770aea15f407e85f7004e161c1a186cd07424294745909107be1082132c02706e20d0c07e8784804f009c1a1802512b1009e012802701fa24c44ab4027804e00944a4402784fe009c0128494804f15d41a185830c62115401483a100320e940138c7908e643145e78d4704b209940d8933884ff15d41a185830c6211542c380fd0d9a00a41d0802512aa12543108c79179e09fc0d99014892b03f44ab894d128e3a9c4aa44558686009422a895901fa255c4a686af129226b42c385750d9a160c318878d227a25520b9c173100911560ad80fd068600944d6845489230d0c2ee8436886b0d0c07e8967133d10ce3779014868712441a1854d004a10cc07e8495086a255a24ac14f09230d0c0128569086603f4014890b11ee23fc47789131af6135c45f886302aa2034463890711f246542ee86f911d510860aa88ce87d30fa4210446b89420adc39c445581fa26544178902886710cc4bb802501fa25e43ba894888671d4407e80290032160c2c38589004e15f42ba843316fa14d42ab85f7166a11542358095012511562be85890b0e15d42c18b7d0ea22cd407e877508a911ae00c802100ee03f41d08957129a251c46685dd075224b2219c4330ea200a44c889890a6a155c4b183a90aea15f407e85f7133e1d441d0801900422cd403b88dd00ca39cc3788e54886703f42c185870b1215f42ba854d16fa267c3ae89a4871b10cc1c4838d205110ce7f783851fc103f621980fd004a34644664433804a055480e442191a223321f4c15b11b50e2e0fe8f2c804b025401240fd8052152c65f8019004e024c1a1853701f90d0e013801901260254330814f02b6240a19fc38b0ff904b60968a7f170e0d0c5bc412d825a0cfc5f9412d956e0d0455440e9825a03a40a88a7a867b1b0c21982c085d714ec6f5412d81d2055c074815102590a8626e8d3a825b26bc09684ff01d21da48cf937502a2299453388071186217453680e90ed214a4233854109ba127c53b412d825a212c0ad80e883ab0d8c0cd8cb08297134c29386b0825b04b40ea814b14d603a4950940083ab03a40a882a110aa394417581d50ed20cf453c9251209a0cbc5f18a62867b04e4074917728010a863b480e918da0a8407441d583aa0bac074852709a61b5c3b4834925fe0a86233815114d907563cf80e882970a840ea80e90a4e1da40a5916110aa394417588070f3d0bae21080e88543075407485270ed2052c8b088551ca20bac19e82a117c60fa2210c15114c90fa63b48b112316298a19ec769065e0d7c92882a116210bae0ea80e90a4e1da40a5916110b6222c42b85e710aa394423584d314f232d48c180d3092a1a9c44b861905d60d7c2728d910c861a2c59542eb827229e435388970e260c745f18de483ab0bac07484d30a4e1da40a5916103aa215a175c0e90a4e1da40a5916110aa)) (q (ReplayFast.packedGroup 6 0x1bb453491df166a357c98f84b708ee3c340f0830f06263d640fa81fd1e3d0c4e8f790bf1846179c2e38e1e861f025414988d302320e7c3ad830f01623a92187c39f012a189451d41e189ce206a094c76d062604a20e8c4b52782409c375902c80470de40f0830f03a10056011801513a520065d28fe68ff307dc78b47f18fe207d40f88f448fe33c5c0fe8fba86cf02541b383a28fbb15a40a147d98eda12ba046c08d2616042a3ebcda923f633e23b6c1430ebb01041a5418b90d6062a36cc6ad0db1052e3b6814a85431d7415041738eda05ca33fc635012910763ad841c8ceb19fc33a476182ce1d820eac16903a905ae0b5869f0a5d04f66a2813c86770c9419d440da1d210320ccc16703311f2e2bf873c8a1f143428747c39aba38623dcc0090f7207b40fa8d828f7335d40f78db68ee71dcc72247b5a0620612115c22b152110c621888128f5f38040fa8dfe88632d7c21847a9a1ca20c44d847a180c200aa3cfce5903ea38ba268c4d10f3e3c4c0fe8f9e8f3f07c40fa8f308f3b1e7467f8d1703f634223cec79d03ee07f46c1479d9b6e07e46ba47999a9e00246db81f31a111da63b48442806f207401b40ef81de0384015479581ea2dfa3c6c7950f321e3470c479983f207ec70d47959c96388c0fb8e628f1b07f4721477983ee3d223b9c1f71c391dae0fb8f46857f0abc15f4769896e47aa3b3c5ff00f6367a3b0c08100b600aa0eac5c703a9184e15186128e9f1b04160468185460ae221dc6dd0921106621d84188ceb1d3c33a8681214d1d3e84c866921351d2e351871888cf1d2c233846900411d2e60a8471182d1d0e8458abf02a23092240c3df0902070c4f1472ba1a6305238acabb0c4a2b0a343c713095d124e24986871ff607b47dd468783f61a1a249d0491f4a07bc7f344598b0e1bf2185c493061619ec22c46f98ffa3712367cd9903da35c21ffc15b00410e7e1ff839f143d0ffe1ff8092877f305c1df8c3081d31b3c07441e983d248ea36fc1e91a811b5e0f490248c9b290c074437386e603a204ac09501d118de0f49230825307a409443d583d20f52283c1e90a0d17360f485cc8c6b07a43e1462d83d23172309d20f01d1075e0f481d6833b0674074417f82fe03a22f8c96f01d116f60f48d428b1707a4428408b83d2022a2b1c1e91add150e0f489168a6707a42b1452583d23482280c1e91ad508b60f4822c898f07a492544b183d24902213c1e92295108e0f4861283c307a40f0440da65a03a21bcc1e912b5005e0f4801686cf07a49b5435d83d228fa1abc1e91c290d2e0f4936686131fc407442df8b1603a214ac1e926450a4e0f4920a851b07a471e4217a19a03a210ac54301d1084e31680e88423085c074420f842603a2105c20b01d1081e10880e883cb085407441df841e03a2048c09101d1077610380e883a7074c074417982f203a20e8c1e903bd072e0f48294828f07a431b411583d20792084c28d01d103ae0e880e881bf051c074409d881a14748df84268127024c01087f702120272068c6350292077204ec093004214dc068809d1386037c8da409d8fee2c1404a86370a6e03a4583842116122b7c38480eb05d227ec04e8ab1064a4e3408a80f3189e2bd204ed1e922ca12c404e40eb8a620b7c57a80eb1bda2ac2075c09501d20c24575853318950346010809301a200b40a480210fee0de44ba80ea81a31fdc6468c8f01a2300c69387ca81a31fdc0a48a570fee025407480d1232a27ea068c709196622f43fd8a2d18c1024e01087f7012636241bc8021012603440a480650efe477c4bd8d89012a49a456f8af50752482c73b40d18efe477c6c48a2902922b42049c0210efe477c6c481cb0126052451440938042072c4bd8d89258e00840e58d890fee1f2c0e5814903960d5c1ae8e510efe362429b8a5b06961b4441f882b146a2f742269157096e12cc3bf8d890a6e1fdc04a8549075207645ec80d108460a4c0a18501069e01043a78093246240da1abc35703950d7629681491b1228d21abc83b0efe362429b814906970d2c3538cfd0286034c6d48a34869731bc51a41cb97ba11343bf91df12f636243fb809501d249a456f89c3120a2c1457a8ad107520194068914d06ce482c0698e351cba1f740fa86eb24b103466118ff719f902761ae910280434b240108c830f420254074809d17fa0c943fe81cb13f6041494e93a722c62bf41b087830bb2307c5d4409d839627ec3d0802106ba0274151910321e203446a691a500a616f422583568397131c3d081cb06be2f8a0e5c02119061e8404a80e917fa0c943fe870b15fa321465992c9117a039c16987fb069631d40e58c80898f2bf42638149149d131e3d0809501d22ea413e802122c6176457e80970c6e31742e68ea5035a3ab21b3c53d1a864ab48988851147e182c2d5852e80430084964435795fa2ea404b8c8506ae3074635434ba7fa431c081811f007615a41a5850d02850d2e08f90c7020600ec08080950e86132c26390b313f63ffc07484f90be200ac90f850b0a4a020431b87bd036206b4248913703460e4c159847d016e0cbc1b792cd12420d2c1398c5d0c9a31c431d83668b670504858452b82a222ca269cbd30f19037e48280df15fa03ae073916300d239fc01d856881bf0084583854d120a1d4416980e722c62bd401d84d31612) (q (ReplayFast.packedGroup 6 0x90a041c3910522033411e853d0cba008c0bd8095022a147c2908083027e04d4160885f0e661b1c35c86170ae9045600286870a7a45dc0a182eb05a21cbc39981150a7e07a415d84b3098212fc25e800905ca069c0d48479074a42bc0e68de31bb6368408c848085a314040ec80b908f2090a11ec095063a158a11bc437048503368ac802302f60a441c88095019a11e41d2830f0485033604a850108f20e941218355019a17347689079028222c411b409b85a22a2c04d8ae8804705ec14883910efe1e0401183f0846f051486e4023812a456429b85070046033463382791e1a07640a28a8f016208dc11e8e3b034e3d8a176c6a50ae90b3e66c84c685370ad48b64231970a0fa45ba41ff8f3e394a0c2ce831cc207d471c4183809e046416482ed065a060a0bdc17b248e1cbc39a877f0efa1ccc0c281ad035e0254021800522c64abc11881ff1b320b6a118c0431b660b6a0ffc6ef1b820b6a0c2c17b012a16bc64b8609248e1cbc39a877f098e0e440c28043000a18dc16d84d71ac237320c2c17b248e1cbc39a9213030a002404a8043000a0b6a0c2c17b248e1dfc0d6921307220be43439163256d05ee0d081ad035e484c1488391012a05ec20d82b7008e07fc0c281f50fbe08c43cf863701623a82118c09506e2046471f8e391c4a1bbc31b82c905de37fc3ff8ba7053506160c290210232396a0c2c047056e06147b790271ca63e64118914310fa408a0c2c1191cc2399c7138e310b221bbc16485c1046206143ea863710a6380434c81450c4a2a120ffc33b012a0b3c0ff81191d0d0cee81981191cd907fe04a8371059e04640ff8e3b046238aa167ce590c6e13aa0ffc1191d0638ac37782c90b821ed20bdc1ad059e047c9098165072202540bd81ff05660c5c28385690286453429b85f283ff05ec20a81ad059e047c0ff921302ca0a441c8827b012a498c2838569028614dc9888a0b108e28cc4f58a53068e0cea20ac1ad059e047c0ff81a1035e05941c88751012a0b74993817b056622a435e83458a0e14dc3ee42cf83420e442e89213072214441c89213012a0a440d082b1056e07fc0d68751068a1dfc3c091631b9630cc3018f970f460b3a1a2c09524260e440ff81ad0ea2458c35e877d0be507fe0d081ad2426059414883910ea202542a681ff0efa010c343853d0a0e18dc4e98569010e050c15b873f0e0e1c4415882dd068a105432c865d0b9e11148b190f5089a4abc26f84cd140222ec45c441589ae35847db907903ea41121a2c54d25ca14ac9748aa7068a2a4a0ffd213072210542a681ad072209ec04a9163073e30cc3a992b703fe1fa489d45f398664e522e8c2b105b9135e22683a51afa02da21bc0b903b110a639982c0840b039c4fc41ff82da02540ff820503820c9495b8415a62214448f443f18a9a024a1a8c4c1097a12243d0430f80de4e0a13cc7f11049076675287e103fa0762131c3a504871d6412181f503fa3c62121cfc503e23d3211cce1703ea388a0ecc4291d4904560a087330e5e1a1c15d91a903d1008e3728095004604543bf814709a20d2c29b8045008212748f48238822b04540118095072e14dc53491df1abe076425b84770486134208ac1150735090e04a80cd09ae098c130934a822b1b9404a877f028e042c1a580850a6e0114020849d23d204542b88095028e042c5c9834a80470254011853708220e4c0a3810b0eda033409c8135027e0d847014239a70a1b5a011c2910a9a0c3c04980950efe051c1c88239004614dc6ec865d0a0e4c1c06681e104f23a9421b8145052a1d141218a93150a245454342959f9e41ac0f88f5684f3197431286230cc610846348b9b16be261a066c56302721db2011c239012a0c3c2a680930efe0e443a885f30bda152429b8295019a1db428d8022819b17b42f98537052a13bc2ac83f1089a37640d481b30bae051c13d86e50a921e6400b8507260e0d444e9856905b6021c0a1870701a603cc8b180cd05ba0ad41aa8f590dce09e21aac421029230ca13ccea50d2222144438e510ff610dc0a286db04f2313c8448aac819b033435043518dca2eb214ad109027215743ec4239812a0c3c2a680930efe0e443a886e50472175c0d981a90b7e14dc28393f7002217446b3841523d23c340698b3b028e153414a8ea506a20d5421bc7f120910d560a280b115062a246ca8a8486a33a9446487f1046e02c471d42958dca10843128623052a10dc1aa835118ae2e6a2e8cc4b23dd10560a386e50b7e00443cc93f70a92359c41182bb00821d2c16d423984720c3c1c8854d012602543bf81470a6e47a409c876d03c20c5c2ee86ef052a0ad47ac42958c4a105211cc095061e1534049877f028e1d4437285490f6e0a543cc81e10bba14dc48d82930376174432c823921c604fc20d47b7812a158c04a830f0a9a024c3bf814707221d4437281e10bba246c2838f0d0a9a0a4c11c811911a61edc5cb832516f50c4e2b1831290172e2c578809b1525171e0a386090b8d0c3e0ec830e8b8f331412ac5ab192d076604a81470a6a29a41cb81d9096612dc2e3880b0896095433f480b898e095c66c480584aa3c322e3c5490a3a139e28f84b583d2050a187c291061d0c4e0f086f109410c3e189830e862b0de418a80228627025429b8a6902520e5a187c6e5012a128400b85070de2) (ReplayFast.packedGroup 6 0x62e1ce818a868f17bc09043458cde420219dc5dd09c20f8a196c5f50f150c6e33a90172032199c80643178e562aea14dc36d053509b63af83170ea209b459a86b484db055413683178ea21b94390875b0eea1d7c29a83170bba156c60843178eb61b9466f87750636309c3af8751166a28948ef83170d061a9c48c431b8dca4f5c3af43178eb61dd4372875f0ea22cd4512872123be4a9434180d300ca3652188cfb51c660f7c7dc430f82ca05a408542f981424d5c01542f78a5a24fa177c6a504290bb60a192710ad10b962818bea85c7028469a42d1808618da167c713084508e6469823903fa07c471d40999826026455d427f83ea3f547e686ef04fd0a6e15a813f06350a667618e9b0f5e0a568a18ebe84ff07d4391845d18fd099629f8400847b27a414a421d8a7a4ab436f420f8046072a106c345012907460e8817b03ea23947e586ed1f9905ee0bd91a3207e1bac81d417b82f642a437790a282f71bc437690a0824f1844302810a824b01540154117820a0494151868103461ca2030c6c10d5a18c2023c2f700c2011c0d68127041e16bc0e68025098e12f428484b313a618dc70f84770ab2272a030c06105620bda030c117040e010c0b2851b0a32122425e84c1063e0684042802b035a18dc0304117840e06bc24181cd221a12fc259821d0012045c15b870102f607d46d58db31b8208340e181ad1952450c0d08d2e841b081c10e800903ea36640d78db30dde120c0e6910d1b562fd41ef81ad195105ee25f84b3035e1c0428c85090e7e087400482070906364c2618db71bea0bfc60383270e3e2fa40bd8df8822f087400481af0906073488681ad21aa08f46ee8da319e6364c6f48cb907be045c10682ff140908f610381f504190876103804302ca06840428543035a0d42106c1af0906073488684bf098236646d58d8f1b6606b40d090d5195208741718d2f07be0b1c4fb41cd839a120c3d641cd82f2073410692130f71083625e84b30419073625e84b3039a08360d781ad080d073617b82b1056e059424381cd1b5637046ba8d8f073a167434a820d03620a642c181a5195236f42fc8d2f10d60bca106c2f7039a366415b8dc1097e45b42d781650a2e12f425984071b6636740d184c70dde3344225921304e62e820e6c0250b5e059428b84bd096607342038d9d0346131c2259213001209cc0f686cf070a10fc66541cd85ee0ac40b2851b0a3212fc260913305320694106867300120c7c13981ed1ada361c69493db19960bfc1208b6c82c7023c015416182be05840b18f5e82eb09340ba40c58f8607dc11e4027839a03140138113047b139470c41cd839a08f40898d58847b35740f5c1eb1c61073677281131c3503160fb81f11dd5009e77181ed1dc1009604a823d0d5a051c2c5853d004e16bc021857f004a453428d8236804b0954013823d012a051c356858b0b5e0d74297802508221fcc29e813f018a152c18083a504c636c2062c255004e08f404a81470d5a162c2d7857f027e0d742978609098e010c01284110fe614f429186090c6e358426b82631b5d009e01282550fe608f40e6839a804b025412a81470a7a08f41c88cfd0286010431b86ad0b161cec2bf85af2742168c2e3827b0fe6031416783a109ae358471492af036e025401380250dde4272062c53d072244c41b080c484ab0e4c0118396847b08f439982550735098e13188191b0207b46ab4263801207b46bf4255847a14f412a8143026a147c28d9183000a1ccc1cb87f30b56025426387310d4e186428382db100a010c037803b0742358400084d7256e1b04701917b04c607c40e18bb904fd098e7e38cc70ad90956002823d0e660e5c3f985ab012a131c398853d008204fc15b82550c12206467286f9001207c431b84d71ac2343a12ac255012908f60a38094846f145416d40f1812a03c40e68733028d0736011809501e20454366838307260b040f485210e5e073477f83110575073608a8819192d045639a814681e3008c08540ed82823382041c42118660534316402380460454041817b05220254076854b046e4564167872f0a7a03c422340ed852219fa011c23d012a0a440e681150106152c011817b07221d44283847d1e1a099429e829b0f32098c076429b859e3584078c51709cd03b62838f0d04f21e640ec8a2f05b6051401d804101e2106c07689b084cb141c786915904f21e640ec8a2f028a108413192b708a63eb40e18ce684c701bc03a89d30b66047a11ec291039a0454041802302f60e443a8823d0efa1cbc39682bb012a1ab438785210a1a050c020851d089a4cac067929d05d64abc26f826319b209944e9426384f228bc268870f0e221c1c29782ed079e020470f81d9117618ec2c481450a82078407688550dd24c5c549423d8a4214340a18095039a04540118391047a1604303878304c60a6c995916f08f90a6e0bd82ba84c714842868143056a38a4131423d839a05ec11e426581024792131d1ff0ca2099495b423d8e961a7415d41cd822a020c011817b05220e4488493110d0e0c5c257813923d21a8c28e8717039a08f48f2878319b2131414d847c847b111422383cf0cb1073604085d927c21e0c2c381ba822b0254148808306f200cc011863523c9033623c82628107008c0bd829107220254066823d0106010423c83a50852))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c0b480110dae1f943d9906d20aa04e407b82cb0b6200644fd402f86a6398c7628f3f0366418c0d385951ef2141c3cb802f20a90d4e0318ec50162398a135c5051ef105ae2d2816a84470f743d682231a0d098e02c839a83d30e0c36681e883db121c36681690c1614ba04fcf2503da1fe203ccde513d9009e29e86070426009403c851b0a2a04d409c813f05b600ec021809f21ea009c3a786011c0614942b093272379009e29e80790a361454303821305b600ec01283530c1614f403c851b0a2a181c10982db0076010c09f8027004a1804012891b073e09b42148a46813f1614109850700f204fc29e809f096e0bb428d85150c0e0b6c01d91b70086009429e89cb083e15848de409f8a7a01e428d85150c0e084c16d8043007604fc1318025013e09aa1a9c41f0c0109ae09c836b16e2252a04fd0f5004a1824109860507aa1d3c6b0934b08ee15848ef40798a7a050c02086070c1234cc131802504261814305830103d2274c31b8cc3097a002416b80791c3e358429f86cd08ee153448d841f237a072c3a8821b067e0d0c0f88d1b19ee330402885050f9a1f4c35987a70ece0c84135915f04ce19040a4809e868734246d58cd11b7a33ec697433f8352069c20342d7897a181433981cd1da5098e30482130c0e14f413182ff05ae010c2a4853d0ab212cc16d42ff827e0d0a16bc2631b0a0bc42b08d5e84c7098c01291371395098e01282130c0e14f403e80b705ae010c1318daf05b5098e16b80430c0e0094109807d016e14f4131851b05b5098e3058819008e098a16bc6070c120094109860b00fa02dc29e82ff05ae04fc19f854485af181c012853d05ae1d442b3873a85af084c30580b708520b5a19fc43503e2002217fc6070c12009403e80b70ffa41846d787330a8a0b0216bcf5120c207c47e342cd8a9e090a153c1d102f61bc40fa88e484fb016437d423b867e3f920e4d0b70e861abc77b8cd682a701044e9414d909207240a6876302a5049601d8081024908de36e9100846302544e5422389721322106cefb1dea07f477141c3808a0d2a0decee71de207c478441918a6a1f2a09ec1bd032206fc0be855d027906960d786fc83174f4c16640f186c63b5202cc059012a1d740c580f10571062e04a805900860d2a0b0c2eb0f590166011839300b20094085830f012a08c48ff823b255e05f411b822309aa0fa495b81a5036209f431186510a7a32ac39f87110e1e498c2bf85890b060ac42dc910d02c20b5c0118095041a046433c8e4282c3058404a861d0b2e008c1b8828706ce3d7410686ab031607d47c08f89058e0e74153418b9f0a3f5c7218ff11fd2070c163804f031509f604a8025004608c402c823b046e47fc4c2809502164abc1f481b109aa05f48ff830f08a614f4655873f0e221c3c931857f0b0603842e485cb09f6144c0858043061e0a1c1b085d308f602040508802846f025401180250462016411d91ff0216010c3dc82b705fe09f429e872d046e4532106c023012a08340fa8f8285ff460c594423b80b208c48ff80250046042c04a877d04760adc159827d0a1e47a213ec6510c46114c4c2423b80460094085849f0f5a025401180250216016411891ff0efa1944111849f0c460e4c1978751050e3f847f7900508a61c74392835f22ca0d9c1d0848d05623f6411d827d02ae11c496d92bb099909f67f092b913820b1c21981a31ed508ee8ff815102924ae496f835313d60b1c46080970c861faa118c059004600940858043061e02548b1913700d211f405b8569124245dc31681510841088e1f18396841b025481486292071016604a80250046042c106813f05620adc1f885370efe1e0418780590ae615ec2a38e2904460fa414382310c464aa2118cfef1f1e3f6435882ff10e5088e04a810b0a921ee40d285f71bb20b448768273044508ae0f68e3a80b3008c012810b041a0ac404a82b7027e0fc429b877f0f0238a402c842305a2088e0858095050e088c75685d320263fbc7c78fd91fc206c40d182ff04760fa47b582c70461088e04a862304560a1c085822303ea09f47c881b10cc6191a219ce4b02323f82211c05900460094106813f0a6e02542118e290a921ee4187865d21c6376429791130526236202cc023072600940858043041a025409f85370efe15243dc835f00b2438c219405980460e4c1af80250a6e025408580430efe15243dc80590af210ce38c82da86c3248405f8e4a85af07ec0f786691f5d0166011839306c200940858095084614dc3c085490f720c3c29786e305ae06942df82731bb213bc040805885af008c1c9835f004a083409f85371c52042c04a82b707e21dfc3c0830f07d20b5c077808118ce09cc81e81a3050e3fbc72581190d61108e012802302fa042a106c023004a042c021830f041909f613e8e9f04fa02c4716441581863fba208cfef20c619bc83543e988660f8c25484ff0d150e5e8e9839720290f8e8e981fb03da3f421d0c6271e021c8c1cbc1f51f250d9e1b3930d15e50d9e0a8933485af063c67a81bc81e3008c07883930046025404283970d3e0c3416b85330cbe0d9c6bb83a0872f00941cb43a1802a0aba1cbc02302161254011810b012a0d9c36b85811a2a3cca1a2cff9068a19ec334907e868b0d1483e400d8d2a00321c8c15b16010d4683b83df1cd9) (ReplayFast.packedGroup 6 0x254250842f04c6030406b80950046128416680e70f7a13dc23e40d781ae098a07fc0ff0456392a07fc1f503f638b207bc0590736008c61180ff229a0254011896b01ce03da07fc53d004616f404a40c184c6030406bc86904a903060608021012a098c01180ff01ae043c08886b702464f1c4c593c882470254131802301fe043c25084530ff9044625087fd22ba114a087c0950042030407f80d704c6008c0d6800122c6115420d82b70562332437e40ff84c6008c4b58c23012a45dc8a680f7836e11aa06bcc870d52188c00c40c18182032e14882628183008404a80cb0746008c06084a10eb6035c39c853d09461ae49bf873d03ae31ec62f87110c4a3efc1d48c4d09a2266c2c1831281af032c1d18023012a1b94060822f0941032e04a856304c61b940108095004606bc00080cb2346035c33b81931f3d035e81d81f51f39032e0d69163012a008c00081af01ae032c0e840d7812a008c00081af0de21bbc06b817b03ea3f5206bc1ad22c6008c00080cb856e032c611914c8197025420d84548183158c04a40b9854e05ec13f91a2816707ec1c540ad9d5a07d474f40a9a0b63f0c0f88f4a811303f44a1832112a5019e99f8d670f1501361e7862e80930d2c0209182806b02c4759402f90023d9a014c0590f0900660148fef05fa00bc00c906b088200a47f7808126b20122017c035005300648358029012a008c017863f1abe477c9cd8ec501620a4c7314029803241ac0198fad00523de40af827b009a019c76280b9016208cc73181b3035a072c83190291e7e095c2e08595209202b40a2837d05921f343e8880f06b20d6c17a81c5060a23d45618413109a1b5404487510d1a46b43a34089a0de08dc1364067809a0064213906a809b00a47bc801920d60134731806720ba02e476282590bb1019e103801920d600cc7d680671d8a45fc79f406780aa09642209306809b006483580bf016241749cd8ec48053006483581a71cc600a405483528053069c33e8e62803300647318029017a3fba00cc0291fde006417e402f80b22cd431f4019803200bc1688094805f00640bc801905a200a40178019009a068c7bc404d9d8a3fbc7d680190c7606042e292b104e61f343ea81b10d66214c831876720520bd423f906d05660dac7cb402f8032082c0e0801900523fbc31d81b120c610442dd81a320523de40178ec5009a41b423f886d174e089414f904920360c34299404d803207040d890632052068c7bc802f1d8a022402a82290b760adc78382b3203601341638ba326b21f343ea8261085a441c40890491c26193c205837b069e2a5a017c2290b7600640b68db51b720eb402887cd0fa21f548838853102211fc83682b71e0e0acc80d82c70196102c14e85650ad61a5c2c988e91d6e192c37886f3078604bc01788430fc6080a017c10f01fd00a600c80430052398c0588ec50102274c1034029835a006600c80c1005202cc7bc40298182019c00c80290bb2398a014c02f1fde00a479f82f322a203da060c067005e042c7f7802900323cfc31d821b04ba09847bc9049070203043e68ba70f821fbc0ae828b20aa1dc420840c19fde1714112902880cf00bc0858fef0b9a012605e8e62805f01240178e630052006479f863b0102019c04a80f703ba1efc3e48fad10a6001c7bc816700b606a483185950b7640a4060906f01ae178c372878b20de154c07782de81af02041e983df20aa01141dc879508f9030637f860c80cf19fc0e540499e7e00bc73180310052006410d82511ef2196c3e687c101ee05a401ec0450c6d00be0178019007a020401d89d2807b3cfc2ca81710f7e069c7bc8007040100d620a905c805300640338e632052015479f803d1e0e46ac01a80490182035c2cf836520da168482a83fd24be00fc91384970052040409140d780ce398c00c8f3f1e0e00d43e287b1271a04940e38f068183012479f803d1e0e00d400c80671cc6015482e863b20c614e42ca85bb27121f143e482c10f62214c2f083d307b2415401f85b1077a489c014848b021a031c06b40499e7e00f47838035235600640338e6320ba18ec01d8125018e08d483185390b2a16ec9c487c50f920b043d888530bc20f4c1ec922320aa04342d883bd0916035a01ed02900ce398c024906302ee1efc11a80671cc600f400c8055035600a47bc80c7019e406c16381b31fde04443e680c1220e33ba0bbc04920c6019c7318ba703563de4814801902ee0ad480d829f03663fba11ac1b3021505de356895f0249012600c80671cc6417479f85d70b2a16ec33680c10f92214c2ef85e10d16012483640c1807a3cfc31b817080930f4c1ec804920a9019e79f80670182417431d90630a72165447d40c180ce03047f78f3f03523de40bb820183ba3eb20bbc031000e1efc8b94067a0ba03047f7820100ce0064125863b01120de41e840679e7e06a47bc80311f5a019c08c902880cf08d432d87d30f4a17fc027806708ae11bc0bb42019e7e00c482e863b20c614e42ca85bb07c24c120b4cfbd20a903de4d5815d20c61dc482a401980320bf47f740199d8a0d4c731801903ba3eb489087db0f26069c135402f8366418a00cc63b06a6398c13d8ec51e7e36d46dc802f034e06cc814905d0a723de48318eed00a209042ca85f90bfe4fa47888fad0402138437486ef07b2)) (q (ReplayFast.packedGroup 6 0x33b42a8800306063f5c1588ef510ce0f4c994437186de06e410880190cf602f4730436f83720cfe16880c8839b07347f8867b20c9098e72182631fd90c5e18b8a3284cb12f4241826484270cfc78240c38186084a19fd053091e419a100c39f040218840fd43178fce08ca0acc54d02b20c5a192c2f124ad0c763318e65057f02c476342ab9cc202c4761426387be3fa2109cfeb017e390a061c0c3017a397a0e6c6690cc63fb20c6ce6520ae0f7c832411b838a41ea07ec405031a032a046c1fb064a075a00fc733003e00541ae82be80f33ccc38786c280df042c046872f0a45007e48d85370a9204e400f84ef101a01bc03c830902d24bc203cc08f23061c4c07e8139019e0ad444b821303ca08445928487023501be8c180410e260bd416d834b0c6e12f424181cd00120bfc34391410d9a095c19f834303e2346c6608cf70a0a1e3c3b3401f827214dc8c180410e26152400f82db0696274c25984bd05fe35443438559056211dc36682571bf9007e04791830a6e01bc03c82ff06120ad444b930b04c60aac00f42ff82d20c72155c71301fa03ac03b83090caa095c2f882ab0429098e047918301fa04e420c829b112e077c0f282111aa21a1c06781690143034467a8b4080f314dc8c1806f0e2603f409c85490a8a0bfc25e848708ee0a6c2258897042a195403c406f80821c4c07e81390a6e098c06782b5112e077c0f282110d0e05a4050847700de0bfa14dc1390a7a050c38982b506120a6a1b6d23501950dae03680ca86d30f2406543618ab6032a08bc623022d0d7e27780ca86b701941004359820e03420fec1fd029b05240ca4005800a05321aac00506e9019e0028066811300140444079800a01e20e4c00503910cb6002832c86a700141c7434f800a19c2172c00505c902660028098862f001418b426d800a09b214dc00505350d36002915e868f00148934339800a1c5219ac00509a50c5600283be86270014233430d800a0d32096c00502590c1600283d485fb001420942f3800a11d2166c0050ba908860028220859700142d44267800a099a164c00506690b1e0028338855b00142f241e3800a078a153c00517d90a960028c18853f0014324429d800a183a06cc00501b10a46002917c85170014292427f800a4faa135c005084d098e0028ca684bf00144f6425d800a170a12cc00511e9095600288f08483001447941cb800a072a11bc005119508d60028aba8467001460a422f800a2862115c005157908a60028a1a844b00146124203800a30b2100c005142d07f60028a2083f7001451141f9800a28720f5c00513e907760028a2483af001450141d1800a2faa0e3c0050f0d07160028788838300143c541b7800a0daa0d9c005171906ae0028b8e834b00145b741a3800a27820cac0051589064e0028ac0832300145614181800a2a5a0bdc005157d05e60028aa882ef00145404175800a2b1a0b8c005159105b600289b682d300141b64163800a0da20aec005186104be0028c2a825300146174123800a2f22062c7c3018a07ac70d407d800a01f208bc3270031030606084050195044600285c306d2124a087c065019501d603a80ca81ef49bc065406f811e0232034ce2922c601bc03440d78c420062034c0690ad1032e06b814f019503b638981390a9214f425a40d7800a03b406b8151157103b60028ab91236052450a40e581ce045a06bc0051816053c56740d18122058a065c0cb02b62b3a065c91b0ec903063dd8f2907c203140c640b98dae042a059c25f0215025609c854680c34ff427c8346804b00143af80250ea2018200dc01b13a5024e00289ca8107001466b405981ca037404780a126ae15f2012c0050549008e16482c51ed9001602c8005012a009404180c10046024c25092ad045d024e12a80050106098c1248093004600442b880b30a7603b2059c083018204e43b680948127009404192ad0181020e0128095010614d466d85bd0106009439c86c70a6a336c611873d000a02540858017052215fc534914d04aa0ad406b4083804a00140418095094229a427884f301a1020e04a8a690a6e095413182490251004e009808301ee3d0a041c0b313a9004e00980b3202d008e01282630522008c0028095010615e42f585e926d202dc008824281070a4401180b9000a02542838f0d01260de40ba84d723ca3584000809701063d440fe9098812f3a540fe8ed08127001404a84a103b213f404b88751606116c04940b9996a030204dc1110031020e218809b0eae202a002c263035a0014012810f00b21fdc04a916305a20d540688e8901623b72002c0c100b202540919131008e032c12a80950172050404180050629020e02c81af035a030404a8123034a08bc0608095004a020c9ba87ad1a1a11f405b92e081074abc041817a8173016404a80c1024606940d68001035e010c08f9319004a0d2c3d680b9255d048e09c804305660adc0a1834b0a1d0446834866320e5043e0be8255019601640b2853522ae00940c8873919b60acc06b407f8dfe01fa07bc1f90031035e0ca836e8183009413180c1035e035c01180f7012a044408781ad22c5044613180c101ae008c09181ad0221048e131802301ee0254031800122c6114a088c095000239040fa8e88821f08bc15681ad0dfa0adc20d40c181ae098c01180f70182) (q (ReplayFast.packedGroup 6 0x9c2c286070c12049c00280d105c61d8402e800706fe0e942778324800f042c3038609024e05bc05e8d811afe402c7c58f271ed215140188b9f000e13b477c800b0f55001600e8489026a21fc2a5876924de110c2a28cc3004a071410880cb016e3dc48db900d1d020e24002835a80f7042c0138127060201ec03f8273011a028c23c847709de477c88d86dd005102362c28027028e0d6203fc10b004e051c048808f033101ee2c2810b004e051c093848901a233d45b84053833209ca01bc03700a2458a01bc037012501462e6810a806f141c0858085061e03bc29b891b0a9a050c8f48569007600043c680bd041a044c01b90e9043a1b043a8803984ce0c841984037811a0c9c6e740338382004a011c139063d004671b81f51252421a006c0af061a04b2001d00107be401a000c00322c60e7c58f8001056e0032001c0330022014c00080c5035e03f40d0800300fd003600082b1001a00cc00c801100a6000406281af034239747328e531c4e39847338e4f073a166418385fb0cc6057c37781b4801b00041588053018a06bc0e5821b006600640d0800d023200dc18286bb05ba039c011837d03d500de02980c5000206bc05880330032068401b8295055500ce000802f8b5e036a008c001002216bc263401180a6031400081af01fa072c12b821b273600cc0d080190532004472e8e311ca6389c73085fd00f6014443887cd0d66205c0e787f505660ac47338e110dde0ec4312901e8023014c00080c5035e03f40d0939b0396086c019801901620a62006d0272046450c7b7400180a600040068253039500360dd8053000200cc006823904d6031a006c5a3098d0006029800d0022000412581ca8023014c00682470022158c2bc834b0a0e0104340819e8003014c01c800d039a02fc0e5824900021d0445b81468003031407e8001005e026e92681c0805f014c06280fd0396092435d80190002154c017876d02720b22017c0c5005d0006000813b00ff01fc04d413b8a6e246c1cf806506c102fe0628e5d1c3639947138cfb1c0100e600680c500a606a405f8e5d1c36399471380390b42072c1258160817f014c00681cb04960afc0e5824b017e02c474940bf8352072c10d824b02b2006401b865b082e1f3201bc0b11d3500360c48159018a003482b8189030603f40c680cb01b6021c2d581bd006e41c2006c1890306031402980bf1cba38c42d085ff027639840a381cb0b7600541ae80db043616ac73381c30516093c1288e531cb61a1c70082af00f6393c3fa82c50019070e05f8183027606ea0b0c6891c0104ee0628e5d0072168402981a91ca6389c34483651c021efc1828ba70f36396a05fc0c5027603f40c18053038616840e581a9043602fc01881611ee9070e05f90508277062406280db0b5604ec0e18f03008218dc0588ebe8387034c160413b830606240ac80db0b5616340a38285006204ec0699377038600dc83385bb27121f2442985e10bc619ac372856120e9070e06d8147050a4ddc2d58159018a0f4c03283df08fa084c48d8229029e26fa09dc1590276032c1ef8f05008218dc155413b80a6056406280871e0a036c2c681cb043600c40588e8d04a204ec7744087802a141c1ab8159008200ac31b80871ac213bc8ef8407097a045201bc0370b3d06260c18053003208e411e81f303123ecc10780c7043600c400c859b04a205843654189803219943fe8751040e031a0c1ce1b1e82062406381890386014c70d81a90d96072c10d84d1060a09e41be81828387031479c81890032166478a8e1b00a607841ef85bb0cc64fc4787858f10da441443085ff03960a2c10d8251049e27ec32581d904f20d243b34189818a3ce470d815901fa3cf41ef80cb25fa02c42838e930c6e010421c887f08e6024a0b0cdbb0cb503e60428286818b011400b85070ad20584022863706960314064c239018f02c40ec4081893e071a029c053010203162d680da8187101c06540818186014c0638159018a3fa402981591fda3c8c7218147004e325c2d58ff30102274c02080f91de9020604080c882b3168c06dcc9701ab009c0a340c780a6010c2d789d300fa325c16b8f9480a70cfc3c680bd0216031c02980c8818f042c0e181590196098c3c68f67010a1d7406580651dea013c79180310216006424c87bf0f8a2e9c3d880db26de03547808fd7018e169434f81d51fe2171432d8189043608fc1618879264905663c68f67009e00647918031021602141e989d300823bd424c87c70f4a4ca208ec31702b20472143c2cf03890a1629a8735000103161438285017a0312108c1c50001031665480fd060603143fe8210818b051c01380ed192e1d042d780c4860700643c681ef00860d2c7184211a49a0c52103c5070a6e246c1cf806510fe155c06541cd8436072a017c02f0555000e00181cd040e011c02181150032188c4e9830300fa0842181c30302ca010c10385070ad2011c08a80190396086c286871302860aac43e82b1063a095c35d82dd04b90c0e1038043008e045400c82a5040e188c312814f15c508462d982db0a6e14f408f8650822b051c08a83010e5e0b6a0e6c00305a2081a017c6631cca3dec8a1905680070dbc0dc820b042200640e683711c863fb47b38f85009e17042fe911d1d5212140178fe71bae1f343e986b30f4a) (ReplayFast.packedGroup 6 0x2cba000c0010012000c028800b00221dec29e8003001200040d886c10e7e430c07c801308760442009c00900060044360853d0e7e430c000830f052613d48b782e0802300442e680008023002c0e0827f0026246c00840138002000c004810b0362004c01187b9001600ec187853d07d21cb4858891b0222041c015806d0196177400a40138c8e00647f681ef1f55002e00480030a7a308c39e87390e221c4c9a980b88007000405d802f002e000401d85070ad214f40a189d3001207a43978a47004a246c8ef87768003002429e8001004e000c00980310e5e036c2d1800b0d9a07a4076801d003d002e0058031804e00e2009c027001214f4009873d021602141674013804e0004004853d002616f406d85a300620076766801c802714f40194003804e002429e80250006291c2de801300671c4c39d85ab01b5000e01380090066036c2d185ad006e379404d8002806f036c2d685a3007900ce01b802700121e7408582fb006618543494033804e002408582fb0f3a00dc29e8713004a022c13e84b1000649340194037804e002401b87110e5e02e201bc027001200dc0ac8027001214f43a083830d9a0b6c022803d81360302013c0010012484c168802f01fe02f40134039801200da013c0b10159008e29e871321860acc0114003880a032c0008003004e00e41ed8e4903ee388201cc7792005000e20280cb000200e401e83e10ed6000a01ec773000100e61ec83df02dd009e7a581f7200d00561cf839502920642008c05703f9002600480110b9a00040399213002a072c125816f0162025a00ac009010a274c0208011043a1d442e68015051a023420f891b0a9a000401c88b102aa0d3419c8625054d0056024800880230024005c08500161d02004c01512361524004853d0022009c116802f007a00ec14989d309de0994858872f0abd00f6013822d001201cc01e8095076d00f600080a9080a032c71b81f10315004600480730486028405781ad013e032c1ee80110001005629e801700d2024a004c03d01ce024c01e801502b2036c07380410c6e16ac2d685af0b16009c2a6841f008e11dc32b808723be069c3a8811500120d0c0f88d051a26347c1c286ef009b053413340478a7a005401e8041009a036c0ac80e713a618dc2d781cb08e6387c1498046809b12dc25e81152379011e12981ba807b005406d85ab0b5e0b0200ac015007a010e43e85b50f5a1b2487f403d802a141c3cb803d0191005604487510a7a010c3cc8507002a152420f80ed0aaa011c23b887f03b202c411c803b07e60b6c26887070e5a0aec033807905b209e40a2837d05920ce40b88099032a05ec11086d105ed011e48d854d08e6032c14980010472019405881d9060a1fc41bb8266802b010c2838017002a1e64044853d08fa03342a583c903820cb49b4924d007604942b482db11021cb42db86d8808714f4021873f0e22022486191c9035a06bc0b281cb02fa15fc02381c121ce18cc026847a808f06b40d781cb0aaa050c9b682b1019606b400081af00ba011c188866103ea0d42023c1af04ae058c370922909960362021c043008e022429e872d00fa0b6a044c53d18461ce404480250169022605b8089008a4cc41dd83f514d102de48d91df0525022629e87391846022405ad35309410226000891b083e14f439e87110e7209b41cf80890c5602d40d785ed021e08e205ac0b500ca032c277936c816b00040c281ff0de20e1c0ae40af9f86424c0fa905a814306bc121407380e6032c231846d01420d54051c14f15b9028603980cb08c611bc48d9110813f06bc20292350f59025664b822d1bf501ce0e5844d0a7a01cc91783a480e7113403980a3089a027c04a83c90a7a02841828687059209e2051c44d013e028c039c3570792005406d85a30b5a101403981251932274a051c47108d2113404a83c90a7a005400b80a1007a0494182800118f20c4c343832117ed02863cc854b089a11140ec851d016a0b6c01d8238813f092c1268d7c812b0f242a58095035a06bc11184bb102902560d681af080902361078479049609348f2407b88e6032a030c1d300090176197800d1c260972029c083029e0e4201ac0bd006900c60b1825d013d007600681b7013d002e0a99182800f13dc06540058b0a042c0298127000e01743038cf501a212243048005004e002c00e85230a6e330c2a2809327b2081200ec54906020974134802509ae058c08d40078216009c2b88061027e0504018801d00f600c42c2810b00a602440478609024e0be43b083a508f2001a03dc03102161824303806100a6002c0028091024e15242a2848900f501fe41e80bd1d5501862c0810b00a601fc29b8025012215c4471853b011e002c0138005011a018419a936102c609740e49084811b01fc29b80530461007600e848910fe152c419407f828604d4029809100160014093803100f71d840b1827080bb00ec67a856880a7042c30385710af207b430483830a8a002c0028581002a0abc15c403180160014093816304e9002e08580d5021615c42bc8585012a009c3048127011e002c29b81c50552009404880d105f233d423c83a51d02009423c83a5017a4032005c5790b0a15c404a812723d2033c05040058ae2042c09380db011e02440298585000a041c09240058ae2042c06d809100f6)))) (q (q (ReplayFast.packedGroup 6 0x520b1c4ab00290586753801482bf245400a415d969200520accb470029054e9cf8014829b253c00a41478dee00520a2c42b002905064a08014827f24f400a413d906e005209dcedb002904e64448014826b263400a412f98420052096c9830029049e9a28014824b24fc00a411f96ae005208ed21b0029046e85a801482330a2400a41178c86005208ac6410029044e30f80148223186c00a410f88a20052085c46100290406232801481ff11a400a40fd8d1a005207cc5dd002903d63aa801481e31dbc00a40ed8d1e0052075c281002903a6141801481cb1a4400a40e38eea0052058c01500e2045a023c157005900fe00080e700860124058803f0416011a057c0e7015d031e35380e70582031c0d8811e81a333d406840df82a205b2016c02d032503664f989b106822722016c025046600b409740d78292064a04cc15102ae05b2013c0270185007600e8098806300c404c4017802e026206ac21f0131033614d809881970bfc04c40bf81ca026205ec0f1013102ce09e809881631a0404c40af8c260262055c64d0131029e0ed8098814b0bd417e409f85ea0bca04bc2f50599022644b80988103461404c407fa3d2026203bccf1013101ce12f809880df220c04c406180e6026202fcdd10131014e03b809880a3460c04c404fa2620262025cdd3013101263898098808f0c7c04c40438272026201fc2a3013100f617a81b6806f0d8c04c4035802a0d3c1568684805f014c48d80c8801b042401a800d04e2002401781df013d00be01a800d04e200240ef9255005e0bc401281c1009500be0229224801b00bc004800d24a500be01a8009001a023c01780cd267600fc04f81df04e633d405392cd0a3e0baa017c53b001200340218061006e042c066802f23321e4201bc009001a0984066809705e202f41d2807e806b01140478167001200346228035031e03d201ac009001a3114066802f02ce063c044400d8b5a169c04f40098086032c0238049002a00240068037007a042c0758ecd0372096c01a403d8212002201bc0090212010c004800d006e032c0248047037100de12980b2806b09741a2400d819600d429b85ad001201ec2a48037008614fc0ef81e5011e4c7c002806f23b204fc87e4009819600d429b8009006e2d8a004c0350a6e032c00a807b008e010c047804f0012017c32e82cb010200f402891e90156003405240518a6e1c1420680ab00a2029676580b11cdd020629b84830a32450201ec0350a6e032c03d8549007a00dc0b481b705b204e45bb8d5080bf002402780cb006a020403d80ab002a197406480a5029220c410080af1db1002602780cb006e00d429b91bd011e020400a807b0a921534021930b00be1f3c0f280d500de04fc87e87330192029424f8008814b05dc11a8837045501be241806f0935017e09c853f09061a4c24d405b8646035a027c0cb006a020400a807b0092011c02180390cba013c0aa87a880a30cbc2ed800c809f02ac1448155029e26f44d8910f0c8a20e476b8e091d323b1c3f68d3906ee013c122403982aa0eba01ac035093e032c01a80470086012423c854b219e06ec0288039090600f401b805b026a04fc2b4876121fe017c43781970d36133a02dc2eb006b0204929856f011e4dfc01a80d9019600f4023804301be038c88580b708f207040c3844b014a016c05f40e3838a037e92985770ae615c49bf80352662009408e83670192116495786af2152036e31080148103032c0239162806b16b492980f3006a16b492990ff0e66020201ac53f03ca032c028848308f2152c2d68049008e00dc021853b006a10f40dc8761026a038c4198cc30e6243f201ac0250069036602181090196011c02481be81ab14fc08540cf8a3e04d417c40cb81961c0a066c04503cd01ae022806a8197011403581e70b62372a01ac03511290326104834680970c6c00a40438f5a010c0b286388087089c3d685b50096079c017804311c6024c01491bc818f3ffc24840c587ce12941f540c1829208aa05fc013037502f61d2847902dd00c615a8016805700c401540bb86be2262015c033005502e60758098816f142c28e873e816b085c04c40af845e19140d140ad82060404068401b8076006c9f340a18a6e0d7c2ac409f86160052001c05d0006019a04cc099013e05e204cc1490131027e0aa8099813e028448d80988153136c2a6802508be0ea435383eb0bae10ea050c54d02b60b9204fc9b5029e075a04ec3c107ca0da204cc099155d026e4e981088133053c0e8409786d2112204ac02106d2019a046c067212a015a045c50b0139022629d82ec810f01b42f3408580020bba03ec00101d101e600082a480e7000418440718002051a036c001011d01ae1e983b880cf1024065405d8802032a02bc403019501461da80ca80930fdc065404787f2032a01fc3ef019500f61f680ca80730ecc065403787ea032a019c06b019500c603880ca805f13a40654027879a032a011c3cb0195008627a80ca803f000406f4015803e246c00a401f87fe00840a88190803b1a94151800102fe067200bc0eb063d004e2fa80ca80231a9c39c400b800215fc10a873e8013053c0a482668007010c01f800323da480c07982c0800714f401f933b0086000c1fc83fb246a311487d86c70ae6430c79988a90ab20702001c32b246a) (ReplayFast.packedGroup 6 0x23c02680b900fe3a5c8ac8219000a4f4400b80270a6e01fc0708040809b00e40078027123601ec298812d116a20b40cb840f0097053c13b4041801e02c438d915903be086406840358652003c01c80b10012046401a80410752012c19181e51fd1012e0078039004e02c40048047806a010406d802100ee009a020c027123600ee007814f04dd00d66a98026805b003c05880090e36235c013863b268218142d58d67006a00b448d92cb0072003c0788119025e221c3fd88851ca249f41bb817e806b009c03d8656805b00e4007863b01e2036c1d48119025e311c443402b801e009c48d8155029e26c2013c039001e03c40a380b102b6053c0aa8027138100a60ad800e804f039c05640218072034c0c78178801f00840078129123607740a48170804315340078352803b001c01a91ce802f009c077401386be00ea007c00f004200a401c854d0042003c01582290036004c386809f04ce005c27881fb040200740ce818b0d4e207c45e80970e9222a425685d702dd00ae079853b0042003c0a1813702da05440fc82f103321272010c2d3007203fc00d801300420104036802d02a231b442a88591ca2208440393fd008e060401c83192166018c06e80a90055011e01c8013003603fc010802d18da215472893fd023a215c414803702a2010403680010a5a246c38681c1045605dc0ca81270c76011c04880ce808f00e429e80010286022c02c402d9236010403e802c808300e4010852d1236006c009870d008e080c06d81470082048c40388bd0ff6031c39340418072246c0208202808f00e448d80ff0036004c0a88c6d10aa394440381750302010607390b3028d008648d8020806f00e4294840f0269005e2a6801680270104040802f0086010448d8e05002600860d08224802700e40098043001e03d401080410e36246c0e280370e1214c406d80c70e4e052c4558123238e064a020c0390026003c00d804703f60804384802102da01040f58cb3117a230c24f885d0452062c00e81f9020231b200ec00f03f605e400e822e808f018402882b50132013c0fc877b04cd010611b80d4804300e40108146806f041401b80bd167e45c4053819b02d500862a6891b04cd004e0098081004100d6047802a8043003c010802981be07e2010c013001e153448d801b002f107c13340138072004c085800f002e246c0fd81a3006a0804384811701d203f44428e51023605b200bc0390026042c02580210e06011c05740138072004c0c6801702f20102009c013002f00e40078017123607ec0d18035027a08ba00bc025038a005a009c1790026113402580bf0043012c01280210052080a010c02102a205d2010c0390a52036c3848021034a013445e88c30ff621743938c6d0d4e45e40d9404da31605da010c0210071012e01c800f03f6068c0fc8021822e03a40c38173110a129c7288152802700e40bc81c5004a0da4010800f0026025402e805b01fe426403a8200808f0094000807100f2071484c403b80ce002406140118c320042014c039024606ac074904d022e021200bc03901fe11e414f865d2135003e01c801b001e005c3728029007601060a38082807700e429b8149263e46f40ba817b02c20d7a00dc75101ee009200bc0170036030400ec15f0071006e007810d0191005e0a48195002e00e4007817501ae04340bc801d00ca042c278817d075206740c586a7103e22f401d8737018a4f9c25685d700aa06248f98153115205dc19780a50c76006c05a401d8072003c0ba80d702f20194271810b09e209040be849f02f60ea40ce818b0d4e207c45e8737013a031425685d7031247cc0a988a902ee0cbc052863b00ee02cc6fe80410135005e24f817a801f00e4023854d02ae063487a853d021a03fc0c2852d027613640bc804d02921b4412c82550456103c00b870d02ce05040c18125025604cc09883c7078a209c41d81110226050c6cb80d30756003c968401782ae0634023854d021a000409d8179009a1b440a4822b022a010c024801d00be012c00b8181065e0a5c07d82e9227e1d3200ec05101c20124021824100020244065807306e60072026c18d009904ee01c90f502ae0634023818501fe15340868065009a00e41d4852d0276051416a814c830b05240bd417980f60282023c04702af107c06bc15701ad0236003808c81471c340bc4039814600e40c240a3833e061448d80a2833f056c0c240ada7fa02b48634185846a061448d82a6830b067c1194147828e00b406d871b038e08ec8ac9041070a00620a3c1510a6204040d38cb710ae1fec06d871b028e1c2c09687270d4e078c29d80f32255051e2988101034e32dc42d888b10b2218c42b87fb10aa394426e871b038e051c0ad853104aa09640b8817f030a44a20a3c0db00e2051c91686ef2081069e0ad8194834305440bd419f82a208d20cec0db19c50666004804513a503de43d818c810b46b4097405b8b5a4e4c9a080f6803f0e147ef400b8d4a0214005929f003d002e35281c1052213e4360833d0015005602d8014832f4a1400a4191867600520c7c7d70029063613680148297052c00a417382e600520c5c527002906264048014830f0af400a41858c7a00520c1c6bf002905fe1cc801482fb0b1c00a4179883a00520b7c653002905a6537801482cf238400a41659302)) (q (ReplayFast.packedGroup 5 0x27040bc80f909c204e430c80cd0111001e000800d0032000c00489c50036231400589c903821b4401d8015117e2304431888b000e00140bc844d01f2010427080a3004e01b407286f51362012c07686190d4e041c048863b016e0be2003c001001a00640018009138a272401d88c11116002c0e0801b118a26f4010802d0282045401e83c1004e03b42eb8091000e0dac2b480868017000c00c800b002a2722005c00d0032000c00489c5001626f44e48037007a02ec4e0400b8032000c4e48005089a00640018009138a1b4401d88bf1182218c445800b138200ac150400b801a00142268019000600244e2801b02f203e427080270dea00440724009801a107c00c800300522702003c0010025000e00c800d0052246c88f8af3003a0014574800300c6013c0054003801a000400f80291236447c5798003153e00740028ae9000e2404073806d024202442f740078052246c01284f9000e2bfc01783c300121b4c0c8401d923600a448087030065002e48d8029051d000e006803f123600a448080e7004e007c012853d003a2c0c00580050e1a2ba401c8045022a221446080ed106a175c01a80070046000a00ec001020e039c48d8703003900ce0068001000e14f407382df020600cc090400180020032007c0d9001d00e60c18038809f113c01c404d9d1e00e2025ceef001d011e0b2800e808b058c007404182b2003a01ec13f007100ee6bd800e806b047c01c402f875200e2016c40f007100ae2948038804f04640074021821e00e200fc0ff0071005e0aa800e802b0cdc007400985ce003a002c005001205e4049400580120da4003800500ea015a002c00906d20014022807501190016002802f06da00260078009001a14f448d801902b62404034400d800a00ba004c005019200e4007800901fe04640008109003e3faa004c00f0032024c0048d8502aa003c2a689b1138a038c0ae86c480130324002c00f00721c6c06d80b1004e152400280eb001a03fc29b80150086005c00490091afe01ba00bc039001e009c48d80f1000a04f400b804a8033053c0074017807200540238026802b003c002800d01d6086c1918333007a3f9a006c039001e009c29b891b01e2001409e80db0162079400a800d029e055403f89bd0042354c4df400d801e009c058800905e201ac0504005807203fc0158039001e001400b827b001a005401385371236036c00c80f100fe0ddc0a781551392354c0b4803b004226f2006c00f007203c405880db074e0034212863b1052221c09740178072003c06d838c800b1c6c00280270a6e0a72002c02b006a003c013853706be00b405880090e36) (q (ReplayFast.packedGroup 2 0x1c0218049003627240048053065e05a4028861900620222004c019000600244e289c90da200144de801b1362003c02640058032000c4e48005089a00640018009138a006c00589b10082011c0bc88c3138221740158cb68017000400680070092000c00c8009138a02ac02586d1000a113400d80270052) (ReplayFast.packedGroup 0 0x5c000800d004e00640018005137a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32526 : (runProg 6 (evenMask 217) (s32526,get4 s32526 0) p32526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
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
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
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
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h79 h84 h90 h92 h94 h102 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,Z7667,(R u1 Z3 1)⟩,⟨(R Z1119 u6 6),(R Z5001 u127 127),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1884,(R Z5746 u127 127),Z1884,Z1884⟩,⟨(R u49 Z2700 49),(R Z6739 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3823,Z7812,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1210,(R Z5225 u79 79),Z1210,Z1210⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5863 u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2856,Z6873,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z542 107),(R Z4234 u79 79),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1475,(R Z5305 u79 79),Z1475,Z1475⟩,⟨(R u45 Z2309 45),Z6304,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3102 u92 92),(R Z7257 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z936,(R Z4660 u120 120),Z936,Z936⟩,⟨(R u16 Z1633 16),Z5537,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2515 113),Z6472,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3309,Z7567,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3654,(R (R Z7733 u92 92) u94 94),(R u65 Z27 65)⟩,⟨Z1151,Z5018,Z1151,Z1151⟩,⟨Z1964,Z5771,Z1964,Z1964⟩,⟨Z2748,Z6788,Z2748,Z2748⟩⟩,⟨⟨Z342,Z3861,Z7844,Z342⟩,⟨Z1280,(R (R Z5254 u79 79) u120 120),Z1280,Z1280⟩,⟨Z2205,Z5978,Z2205,Z2205⟩,⟨(R u113 Z2930 113),(R Z7097 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4364,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1521,Z5429,Z1521,Z1521⟩,⟨(R u109 Z2327 109),Z6344,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3173,Z7422,Z3173,Z3173⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4716 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5569,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6546 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3341,(R Z7595 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3713,(R Z7765 u92 92),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1167,Z5039,Z1167,Z1167⟩,⟨Z2032,(R Z5794 u102 102),Z2032,Z2032⟩,⟨Z2795,Z6817,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z372 8),Z3884,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5272 u79 79),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2234 107),Z6110,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2985 90),(R Z7139 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4536,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1581,Z5470,Z1581,Z1581⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6404,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3210 u94 94),(R Z7458 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z1042,(R Z4932 u79 79),Z1042,Z1042⟩,⟨Z1784,Z5660,Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z6594 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,Z7617,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3765,(R Z7786 u94 94),Z139⟩,⟨Z1188,(R Z5056 u127 127),Z1188,Z1188⟩,⟨Z2061,(R (R Z5832 u102 102) u120 120),Z2061,Z2061⟩,⟨(R Z2839 u127 127),(R Z6851 u94 94),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4116,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1409 u92 92),(R (R Z5289 u79 79) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2250 43),Z6164,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3045 107),Z7189,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4604,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1603,(R Z5502 u127 127),Z1603,Z1603⟩,⟨(R u49 Z2490 49),Z6438,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3272,(R Z7492 u94 94),Z3272,Z3272⟩⟩,⟨⟨Z1090,Z4969,Z1090,Z1090⟩,⟨Z1856,(R Z5702 u120 120),Z1856,Z1856⟩,⟨(R Z2651 u20 20),Z6648,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3525,(R Z7648 u92 92),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3599,Z7674,(R u1 Z9 1)⟩,⟨Z1125,Z5006,Z1125,Z1125⟩,⟨Z1888,(R Z5751 u127 127),Z1888,Z1888⟩,⟨(R u113 Z2713 113),Z6745,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,Z7822,(R u65 Z232 65)⟩,⟨(R u8 Z1221 8),(R Z5229 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5867 u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2860,Z6880,Z2860,Z2860⟩⟩,⟨⟨(R u107 Z558 107),(R Z4242 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1490,(R (R (R Z5309 u79 79) u120 120) u127 127),Z1490,Z1490⟩,⟨(R u109 Z2314 109),(R Z6314 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3108 45),(R Z7262 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4680 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u16 Z1639 16),(R Z5543 u102 102),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2520 113),Z6484,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7571,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R (R Z7737 u92 92) u94 94),(R u65 Z32 65)⟩,⟨Z1155,(R Z5025 u120 120),Z1155,Z1155⟩,⟨(R Z1968 u6 6),(R Z5779 u120 120),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2756,Z6800,Z2756,Z2756⟩⟩,⟨⟨(R Z349 u72 72),Z3868,Z7851,(R Z349 u72 72)⟩,⟨(R u90 Z1286 90),(R Z5258 u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2214 43),(R Z5994 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2947,(R Z7109 u94 94),Z2947,Z2947⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4384,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5450 u120 120),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2331 45),Z6354,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3181,Z7429,Z3181,Z3181⟩⟩,⟨⟨(R u84 Z1022 84),Z4724,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1742,(R Z5577 u120 120),Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R Z6572 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3395,(R Z7599 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R Z7772 u94 94),(R u65 Z70 65)⟩,⟨Z1176,Z5044,Z1176,Z1176⟩,⟨Z2047,(R Z5807 u120 120),Z2047,Z2047⟩,⟨Z2807,Z6824,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1365,(R (R Z5276 u79 79) u127 127),Z1365,Z1365⟩,⟨(R u107 Z2238 107),Z6120,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2991 90),(R Z7144 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4560 u102 102),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1585,Z5478,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6414 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3234,Z7469,Z3234,Z3234⟩⟩,⟨⟨Z1064,(R (R Z4936 u79 79) u127 127),Z1064,Z1064⟩,⟨(R u107 Z1815 107),Z5667,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z6600 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3496,Z7623,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3773,(R Z7790 u94 94),(R u84 Z175 84)⟩,⟨Z1192,(R Z5212 u79 79),Z1192,Z1192⟩,⟨(R u8 Z2065 8),(R (R Z5837 u102 102) u127 127),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2844,(R Z6855 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z498 78),(R Z4207 u79 79),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1423,(R Z5293 u79 79),Z1423,Z1423⟩,⟨(R u107 Z2270 107),Z6188,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3061,(R Z7206 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4620 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z5507 u127 127),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u49 Z2496 49),Z6446,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3276,Z7506,Z3276,Z3276⟩⟩,⟨⟨Z1095,Z4973,Z1095,Z1095⟩,⟨Z1862,Z5711,Z1862,Z1862⟩,⟨Z2662,Z6674,Z2662,Z2662⟩,⟨Z3534,(R Z7653 u94 94),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7679,(R u65 Z19 65)⟩,⟨(R u70 Z1133 70),Z5010,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 Z1898 45),(R Z5760 u127 127),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),(R Z6755 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3837,Z7832,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u84 Z1232 84),(R Z5233 u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2176,(R (R Z5871 u120 120) u127 127),Z2176,Z2176⟩,⟨Z2866,Z7069,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4250 u79 79) u127 127),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1505,Z5419,Z1505,Z1505⟩,⟨(R u109 Z2319 109),Z6328,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3139 109),Z7411,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4696 u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1660,(R Z5547 u120 120),Z1660,Z1660⟩,⟨(R u49 Z2524 49),Z6508,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z7575,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R Z7742 u92 92),(R u1 Z38 1)⟩,⟨Z1159,(R Z5030 u102 102),Z1159,Z1159⟩,⟨Z2012,(R Z5783 u120 120),Z2012,Z2012⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6809 u94 94),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3876,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1341 90),(R (R Z5264 u79 79) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2225 43),Z6006,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2968 u26 26),Z7116,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u45 Z637 45),Z4476,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1573,Z5459,Z1573,Z1573⟩,⟨(R u45 Z2337 45),(R Z6368 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3189,(R Z7449 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4923 u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1756,(R Z5581 u120 120),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z6580 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3417,(R Z7603 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R Z7776 u94 94),(R u1 Z100 1)⟩,⟨Z1180,Z5048,Z1180,Z1180⟩,⟨Z2052,(R Z5812 u120 120),Z2052,Z2052⟩,⟨Z2812,Z6833,Z2812,Z2812⟩⟩,⟨⟨Z455,(R Z4092 u102 102),Z455,Z455⟩,⟨Z1383,(R (R Z5281 u79 79) u120 120),Z1383,Z1383⟩,⟨Z2242,(R Z6134 u94 94),Z2242,Z2242⟩,⟨(R u43 Z3005 43),Z7159,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4572,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1589,Z5494,Z1589,Z1589⟩,⟨Z2456,Z6422,Z2456,Z2456⟩,⟨Z3264,Z7478,Z3264,Z3264⟩⟩,⟨⟨Z1070,(R Z4958 u102 102),Z1070,Z1070⟩,⟨(R u107 Z1828 107),(R Z5682 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),Z6612,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3503,Z7628,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z182,Z3795,(R Z7794 u94 94),Z182⟩,⟨Z1196,(R Z5216 u79 79),Z1196,Z1196⟩,⟨(R u8 Z2069 8),(R (R Z5849 u120 120) u127 127),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2848,Z6863,Z2848,Z2848⟩⟩,⟨⟨(R u78 Z503 78),(R Z4213 u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1437 u20 20) u26 26),(R (R Z5297 u79 79) u127 127),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2274 107),Z6216,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3070,Z7224,Z3070,Z3070⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z4630 u102 102),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1625,Z5526,Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R Z6454 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3280,(R Z7523 u92 92),Z3280,Z3280⟩⟩,⟨⟨Z1100,Z4977,Z1100,Z1100⟩,⟨Z1869,Z5715,Z1869,Z1869⟩,⟨(R u84 Z2669 84),Z6688,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3546,(R Z7657 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7686,(R u65 Z23 65)⟩,⟨(R Z1143 u94 94),Z5014,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1939 u102 102),(R Z5766 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,Z6781,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z309 8),Z3854,Z7839,(R u8 Z309 8)⟩,⟨(R Z1275 u26 26),(R (R Z5250 u79 79) u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2201,Z5960,Z2201,Z2201⟩,⟨Z2916,Z7079,Z2916,Z2916⟩⟩,⟨⟨(R u16 Z582 16),Z4352,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1514 u94 94),Z5424,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),Z6336,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3153 u127 127),Z7417,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z979,Z4704,Z979,Z979⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5561 u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2528 49),(R (R Z6534 u92 92) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R (R Z7588 u92 92) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R Z7758 u92 92),(R u1 Z45 1)⟩,⟨Z1163,(R Z5034 u102 102),Z1163,Z1163⟩,⟨Z2021,(R Z5788 u127 127),Z2021,Z2021⟩,⟨(R (R Z2786 u102 102) u120 120),Z6813,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3880,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5268 u79 79),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2229 107),Z6014,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2979 90),(R Z7131 u92 92),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4504,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1577,Z5466,Z1577,Z1577⟩,⟨(R u109 Z2361 109),Z6384,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u94 94),(R Z7454 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4928 u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1779 u102 102),(R Z5585 u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2575,(R Z6587 u94 94),Z2575,Z2575⟩,⟨Z3462,Z7607,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R Z7781 u94 94),(R u65 Z125 65)⟩,⟨Z1184,(R Z5052 u120 120),Z1184,Z1184⟩,⟨Z2057,(R (R Z5828 u102 102) u120 120),Z2057,Z2057⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6844 u92 92),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4103,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1398,(R (R Z5285 u79 79) u102 102),Z1398,Z1398⟩,⟨(R u43 Z2246 43),Z6148,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3028 107),Z7167,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 Z796 16),Z4584,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1593,(R Z5498 u127 127),Z1593,Z1593⟩,⟨(R Z2483 u80 80),Z6430,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3268,Z7484,Z3268,Z3268⟩⟩,⟨⟨Z1082,(R Z4962 u120 120),Z1082,Z1082⟩,⟨Z1849,(R Z5692 u127 127),Z1849,Z1849⟩,⟨Z2633,Z6628,Z2633,Z2633⟩,⟨Z3519,Z7639,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3803,Z7804,Z194⟩,⟨Z1200,(R Z5220 u79 79),Z1200,Z1200⟩,⟨(R (R (R Z2099 u72 72) u102 102) u120 120),Z5855,(R (R (R Z2099 u72 72) u102 102) u120 120),(R (R (R Z2099 u72 72) u102 102) u120 120)⟩,⟨Z2852,Z6869,Z2852,Z2852⟩⟩,⟨⟨(R u43 Z519 43),(R Z4220 u79 79),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1468,(R Z5301 u79 79),Z1468,Z1468⟩,⟨(R u107 Z2278 107),Z6296,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3077,Z7232,Z3077,Z3077⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z4640 u102 102),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1629,Z5532,Z1629,Z1629⟩,⟨(R u113 Z2511 113),Z6464,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3284,(R Z7535 u94 94),Z3284,Z3284⟩⟩,⟨⟨Z1108,Z4997,Z1108,Z1108⟩,⟨Z1876,(R Z5730 u102 102),Z1876,Z1876⟩,⟨Z2681,Z6698,Z2681,Z2681⟩,⟨Z3557,Z7662,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,Z7668,(R u1 Z4 1)⟩,⟨(R Z1120 u6 6),Z5002,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1885,(R Z5747 u120 120),Z1885,Z1885⟩,⟨Z2705,Z6740,Z2705,Z2705⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3825,Z7813,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u8 Z1211 8),(R Z5226 u79 79),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5864 u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2857,Z6874,Z2857,Z2857⟩⟩,⟨⟨(R u107 Z547 107),(R Z4236 u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1477,(R (R Z5306 u79 79) u127 127),Z1477,Z1477⟩,⟨(R u45 Z2310 45),Z6308,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3103 u92 92),(R Z7258 u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R Z957 u20 20),Z4664,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1636,(R Z5538 u120 120),Z1636,Z1636⟩,⟨(R u113 Z2516 113),Z6478,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3311 u120 120) u127 127),(R Z7568 u92 92),(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R (R Z7734 u92 92) u94 94),(R u65 Z28 65)⟩,⟨Z1152,Z5019,Z1152,Z1152⟩,⟨(R Z1965 u6 6),(R Z5773 u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2749,Z6789,Z2749,Z2749⟩⟩,⟨⟨Z345,Z3862,Z7845,Z345⟩,⟨(R u90 Z1281 90),(R Z5255 u79 79),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2206,Z5980,Z2206,Z2206⟩,⟨(R u113 Z2937 113),(R Z7098 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4366 u127 127),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1523,(R Z5430 u127 127),Z1523,Z1523⟩,⟨(R u109 Z2328 109),Z6348,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3176,(R Z7425 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4718 u120 120) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5570,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6554 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3351,(R Z7596 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3716,(R Z7769 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1168,Z5040,Z1168,Z1168⟩,⟨Z2043,Z5797,Z2043,Z2043⟩,⟨Z2796,(R Z6820 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3885,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1360,(R (R Z5273 u79 79) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2235 107),Z6112,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2987 90),(R Z7140 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4538 u120 120),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1582,Z5471,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6406,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3220,(R Z7460 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1044,(R (R Z4933 u79 79) u120 120),Z1044,Z1044⟩,⟨(R u43 Z1789 43),Z5661,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2587 49),(R Z6597 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3491,Z7618,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3767,(R Z7787 u94 94),Z141⟩,⟨Z1189,(R Z5208 u79 79),Z1189,Z1189⟩,⟨(R u8 Z2062 8),(R (R Z5833 u102 102) u120 120),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2841,(R Z6852 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z492 78),(R Z4120 u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1410 u92 92),(R (R Z5290 u79 79) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2251 43),Z6168,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3047 u127 127),Z7190,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4608 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1609,(R Z5503 u120 120),Z1609,Z1609⟩,⟨(R u49 Z2491 49),Z6440,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3273,Z7497,Z3273,Z3273⟩⟩,⟨⟨Z1091,Z4970,Z1091,Z1091⟩,⟨Z1858,(R (R Z5704 u120 120) u127 127),Z1858,Z1858⟩,⟨(R Z2652 u20 20),Z6654,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3527,(R Z7649 u92 92),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,Z7675,(R u1 Z12 1)⟩,⟨(R u70 Z1127 70),Z5007,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1889,Z5756,Z1889,Z1889⟩,⟨(R u113 Z2714 113),Z6746,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,Z7823,(R u65 Z237 65)⟩,⟨(R Z1223 u20 20),(R Z5230 u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2155,(R Z5868 u127 127),Z2155,Z2155⟩,⟨Z2861,Z6883,Z2861,Z2861⟩⟩,⟨⟨(R Z559 u79 79),(R Z4244 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1492,(R Z5310 u79 79),Z1492,Z1492⟩,⟨(R u109 Z2315 109),(R Z6316 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3115 45),(R Z7264 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z962,Z4688,Z962,Z962⟩,⟨(R u16 Z1641 16),Z5544,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2521 113),Z6488,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7572,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R (R Z7738 u92 92) u94 94),(R u65 Z34 65)⟩,⟨Z1156,Z5026,Z1156,Z1156⟩,⟨(R Z1969 u6 6),Z5780,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2757,Z6802,Z2757,Z2757⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z3873,Z7852,(R (R Z350 u72 72) u79 79)⟩,⟨(R u90 Z1287 90),(R Z5261 u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2216 43),(R Z5996 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2949,Z7112,Z2949,Z2949⟩⟩,⟨⟨Z618,Z4404,Z618,Z618⟩,⟨(R Z1541 u26 26),Z5451,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2332 45),Z6356,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3182,Z7430,Z3182,Z3182⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4728 u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1749,Z5578,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6574 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3412,(R Z7600 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R Z7773 u94 94),(R u65 Z71 65)⟩,⟨Z1177,Z5045,Z1177,Z1177⟩,⟨Z2048,Z5809,Z2048,Z2048⟩,⟨Z2809,Z6825,Z2809,Z2809⟩⟩,⟨⟨(R u1 Z414 1),Z4082,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1368,(R (R Z5277 u79 79) u102 102),Z1368,Z1368⟩,⟨(R u107 Z2239 107),Z6122,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2992 90),Z7149,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u16 Z783 16),Z4564,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1586,(R Z5483 u102 102),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6416 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3235,Z7474,Z3235,Z3235⟩⟩,⟨⟨Z1065,Z4952,Z1065,Z1065⟩,⟨(R u107 Z1818 107),(R Z5668 u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),Z6604,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,Z7625,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z176,Z3774,(R Z7791 u94 94),Z176⟩,⟨Z1193,(R Z5213 u79 79),Z1193,Z1193⟩,⟨Z2066,(R Z5843 u120 120),Z2066,Z2066⟩,⟨Z2845,Z6857,Z2845,Z2845⟩⟩,⟨⟨(R u90 Z499 90),(R Z4208 u79 79),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1432,(R (R Z5294 u79 79) u120 120),Z1432,Z1432⟩,⟨(R u107 Z2271 107),(R Z6198 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3063,Z7215,Z3063,Z3063⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4624 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1622 u79 79) u127 127),(R Z5508 u127 127),(R (R Z1622 u79 79) u127 127),(R (R Z1622 u79 79) u127 127)⟩,⟨(R u49 Z2499 49),Z6448,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3277,Z7508,Z3277,Z3277⟩⟩,⟨⟨Z1096,Z4974,Z1096,Z1096⟩,⟨Z1863,Z5712,Z1863,Z1863⟩,⟨(R u84 Z2663 84),Z6676,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3540,(R Z7654 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7682,(R u65 Z20 65)⟩,⟨Z1134,(R Z5011 u127 127),Z1134,Z1134⟩,⟨(R u45 Z1899 45),(R Z5761 u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2725 113),Z6758,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z3842,Z7833,(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u84 Z1238 84),(R (R Z5234 u79 79) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2177,(R Z5872 u127 127),Z2177,Z2177⟩,⟨(R u49 Z2898 49),(R Z7073 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4252 u79 79) u127 127),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1506,Z5420,Z1506,Z1506⟩,⟨(R u109 Z2320 109),Z6330,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3141 109),(R Z7413 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u84 Z970 84),Z4698,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5548,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2525 49),Z6518,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3322,Z7576,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R Z7744 u92 92),(R u1 Z39 1)⟩,⟨Z1160,(R Z5031 u102 102),Z1160,Z1160⟩,⟨Z2017,(R Z5784 u120 120),Z2017,Z2017⟩,⟨(R Z2782 u120 120),Z6810,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u8 Z359 8),Z3877,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1342 90),(R Z5265 u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2226 107),Z6007,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2972 u26 26),Z7117,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u45 Z638 45),Z4480,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1574,(R Z5463 u127 127),Z1574,Z1574⟩,⟨(R u109 Z2356 109),Z6372,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3195,(R Z7451 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4925 u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1771,(R Z5582 u120 120),Z1771,Z1771⟩,⟨(R u113 Z2557 113),(R Z6582 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3427,(R Z7604 u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7777 u94 94),(R u1 Z104 1)⟩,⟨Z1181,Z5049,Z1181,Z1181⟩,⟨(R u8 Z2053 8),(R Z5818 u102 102),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2813,(R (R Z6839 u92 92) u94 94),Z2813,Z2813⟩⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,⟨Z1384,(R Z5282 u79 79),Z1384,Z1384⟩,⟨(R u43 Z2243 43),(R Z6136 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3009 43),Z7160,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4574 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1590,(R Z5495 u120 120),Z1590,Z1590⟩,⟨Z2475,Z6424,Z2475,Z2475⟩,⟨Z3265,Z7479,Z3265,Z3265⟩⟩,⟨⟨Z1072,Z4959,Z1072,Z1072⟩,⟨Z1837,(R (R Z5683 u102 102) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6616,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3505,Z7629,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3797,(R Z7795 u94 94),(R u84 Z183 84)⟩,⟨Z1197,(R Z5217 u79 79),Z1197,Z1197⟩,⟨Z2080,(R Z5852 u127 127),Z2080,Z2080⟩,⟨Z2849,Z6864,Z2849,Z2849⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4214 u79 79),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5298 u79 79),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2275 107),Z6218,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3072,Z7226,Z3072,Z3072⟩⟩,⟨⟨(R Z906 u20 20),(R Z4632 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1626,Z5527,Z1626,Z1626⟩,⟨(R u113 Z2508 113),(R Z6456 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3281,(R Z7531 u94 94),Z3281,Z3281⟩⟩,⟨⟨Z1102,(R Z4978 u127 127),Z1102,Z1102⟩,⟨Z1870,(R Z5716 u127 127),Z1870,Z1870⟩,⟨(R u84 Z2670 84),Z6692,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3547,(R Z7658 u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7701 u94 94),(R u65 Z24 65)⟩,⟨Z1148,Z5015,Z1148,Z1148⟩,⟨Z1949,(R (R Z5767 u102 102) u127 127),Z1949,Z1949⟩,⟨Z2737,(R Z6784 u94 94),Z2737,Z2737⟩⟩,⟨⟨(R u8 Z310 8),Z3858,Z7841,(R u8 Z310 8)⟩,⟨(R Z1276 u26 26),(R Z5251 u79 79),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2202,Z5964,Z2202,Z2202⟩,⟨(R u113 Z2921 113),(R Z7086 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4356 u120 120),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R Z1515 u94 94),Z5426,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),Z6338,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z7418,Z3158,Z3158⟩⟩,⟨⟨Z980,(R Z4706 u127 127),Z980,Z980⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z5564 u102 102),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2529 49),(R (R Z6536 u92 92) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3333,(R Z7589 u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3707,(R Z7759 u92 92),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1164,(R (R Z5035 u102 102) u127 127),Z1164,Z1164⟩,⟨Z2025,(R Z5789 u102 102),Z2025,Z2025⟩,⟨Z2787,Z6814,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z363 8),Z3881,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R Z5269 u79 79) u102 102),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2230 107),Z6016,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2982 90),(R Z7133 u92 92),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 Z663 109),Z4508,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,Z5467,Z1578,Z1578⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6388,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3207 u94 94),(R Z7455 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (R Z4929 u79 79) u102 102),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1780 u102 102),(R Z5586 u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2576 49),(R Z6588 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3464,Z7608,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R Z7782 u94 94),(R u65 Z126 65)⟩,⟨Z1185,(R (R Z5053 u120 120) u127 127),Z1185,Z1185⟩,⟨(R u8 Z2058 8),(R Z5829 u102 102),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2836 u120 120),(R Z6848 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4104,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1399,(R (R Z5286 u79 79) u102 102),Z1399,Z1399⟩,⟨(R u43 Z2247 43),Z6152,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3033 107),Z7168,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4588 u127 127),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1597,(R Z5499 u120 120),Z1597,Z1597⟩,⟨(R Z2484 u80 80),Z6432,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3269,Z7485,Z3269,Z3269⟩⟩,⟨⟨Z1083,Z4963,Z1083,Z1083⟩,⟨Z1850,(R Z5697 u127 127),Z1850,Z1850⟩,⟨Z2639,Z6630,Z2639,Z2639⟩,⟨Z3521,(R (R Z7643 u92 92) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3817,Z7807,(R u1 Z206 1)⟩,⟨Z1201,(R (R Z5221 u79 79) u127 127),Z1201,Z1201⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z5856 u127 127),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z2853,Z6870,Z2853,Z2853⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4224 u79 79) u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1469,(R (R Z5302 u79 79) u127 127),Z1469,Z1469⟩,⟨Z2294,Z6298,Z2294,Z2294⟩,⟨Z3089,Z7234,Z3089,Z3089⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z4644 u102 102),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1630,Z5533,Z1630,Z1630⟩,⟨(R u113 Z2512 113),Z6466,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3302,(R Z7536 u94 94),Z3302,Z3302⟩⟩,⟨⟨Z1110,(R Z4998 u120 120),Z1110,Z1110⟩,⟨Z1878,(R Z5737 u127 127),Z1878,Z1878⟩,⟨(R u49 Z2682 49),Z6708,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3559,Z7663,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7669,(R u1 Z5 1)⟩,⟨(R Z1121 u6 6),Z5003,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1886,(R (R Z5749 u120 120) u127 127),Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z6742,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3826,Z7817,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u8 Z1215 8),(R (R Z5227 u79 79) u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5865 u120 120) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2858,Z6877,Z2858,Z2858⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4238 u79 79) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1481,(R (R Z5307 u79 79) u120 120),Z1481,Z1481⟩,⟨(R u45 Z2312 45),(R Z6310 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3104 u92 92),(R Z7260 u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R Z958 u20 20),Z4668,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u16 Z1637 16),Z5539,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2517 113),Z6480,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3312 u120 120) u127 127),(R Z7569 u94 94),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,(R (R Z7735 u92 92) u94 94),(R u65 Z29 65)⟩,⟨Z1153,(R Z5020 u127 127),Z1153,Z1153⟩,⟨(R Z1966 u6 6),Z5774,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2750,Z6793,Z2750,Z2750⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3863,Z7848,(R (R Z347 u72 72) u79 79)⟩,⟨(R u90 Z1283 90),(R Z5256 u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2212 43),Z5984,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,Z7103,Z2942,Z2942⟩⟩,⟨⟨(R Z615 u92 92),(R Z4368 u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1528,Z5444,Z1528,Z1528⟩,⟨Z2329,Z6350,Z2329,Z2329⟩,⟨Z3177,Z7426,Z3177,Z3177⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4720 u120 120) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5571 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6560 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,(R Z7597 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3718,(R Z7770 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1173,Z5042,Z1173,Z1173⟩,⟨Z2044,(R Z5798 u120 120),Z2044,Z2044⟩,⟨Z2797,Z6822,Z2797,Z2797⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z4054 u79 79),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1361,(R Z5274 u79 79),Z1361,Z1361⟩,⟨(R u107 Z2236 107),Z6116,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2988 90),(R Z7141 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4540 u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1583,(R Z5472 u127 127),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6410 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3229,Z7464,Z3229,Z3229⟩⟩,⟨⟨Z1051,(R Z4934 u79 79),Z1051,Z1051⟩,⟨(R u43 Z1801 43),(R Z5662 u127 127),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),(R Z6598 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3493,Z7619,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3769,(R Z7788 u94 94),(R u8 Z159 8)⟩,⟨Z1190,(R Z5210 u79 79),Z1190,Z1190⟩,⟨Z2063,(R (R (R Z5834 u102 102) u120 120) u127 127),Z2063,Z2063⟩,⟨Z2842,(R Z6853 u94 94),Z2842,Z2842⟩⟩,⟨⟨(R u78 Z496 78),(R Z4200 u79 79),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1411 u92 92),(R (R (R Z5291 u79 79) u102 102) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2252 43),Z6182,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3052,(R Z7193 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4612,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1619 u79 79),(R (R Z5505 u120 120) u127 127),(R Z1619 u79 79),(R Z1619 u79 79)⟩,⟨(R u49 Z2492 49),Z6442,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3274,Z7501,Z3274,Z3274⟩⟩,⟨⟨Z1093,(R Z4971 u102 102),Z1093,Z1093⟩,⟨Z1859,(R Z5707 u127 127),Z1859,Z1859⟩,⟨(R Z2653 u20 20),Z6660,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3528,(R Z7651 u92 92),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,Z7677,(R u1 Z16 1)⟩,⟨Z1128,(R Z5008 u120 120),Z1128,Z1128⟩,⟨Z1890,(R Z5757 u120 120),Z1890,Z1890⟩,⟨(R u113 Z2718 113),Z6747,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,Z7825,(R u65 Z239 65)⟩,⟨(R u84 Z1228 84),(R (R Z5231 u79 79) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2169,(R Z5869 u120 120),Z2169,Z2169⟩,⟨Z2864,(R Z7044 u94 94),Z2864,Z2864⟩⟩,⟨⟨Z565,(R Z4246 u79 79),Z565,Z565⟩,⟨Z1503,(R (R Z5311 u79 79) u127 127),Z1503,Z1503⟩,⟨(R u109 Z2316 109),Z6320,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3121 45),Z7289,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u84 Z967 84),(R Z4692 u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u16 Z1642 16),Z5545,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2522,Z6492,Z2522,Z2522⟩,⟨(R Z3316 u120 120),Z7573,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R (R Z7739 u92 92) u94 94),Z35⟩,⟨Z1157,Z5027,Z1157,Z1157⟩,⟨Z1996,Z5781,Z1996,Z1996⟩,⟨Z2769,Z6806,Z2769,Z2769⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z3874,(R (R Z351 u72 72) u79 79),(R (R Z351 u72 72) u79 79)⟩,⟨Z1293,(R Z5262 u79 79),Z1293,Z1293⟩,⟨(R u43 Z2222 43),Z6000,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2957,Z7114,Z2957,Z2957⟩⟩,⟨⟨(R u45 Z631 45),(R Z4408 u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5453 u127 127),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2334 45),(R Z6364 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3185,Z7433,Z3185,Z3185⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4732 u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1754,Z5579,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z6576 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3413,(R Z7601 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7774 u94 94),Z88⟩,⟨Z1178,(R Z5046 u127 127),Z1178,Z1178⟩,⟨Z2049,(R Z5810 u127 127),Z2049,Z2049⟩,⟨Z2810,Z6828,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5279 u79 79),Z1369,Z1369⟩,⟨(R u107 Z2240 107),Z6124,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2993,Z7155,Z2993,Z2993⟩⟩,⟨⟨(R u16 Z784 16),Z4568,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1587,(R Z5486 u102 102),Z1587,Z1587⟩,⟨Z2435,Z6418,Z2435,Z2435⟩,⟨Z3236,Z7475,Z3236,Z3236⟩⟩,⟨⟨Z1067,Z4956,Z1067,Z1067⟩,⟨(R u107 Z1819 107),(R Z5671 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6606,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,Z7626,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3793,(R Z7792 u94 94),(R u84 Z177 84)⟩,⟨Z1194,(R (R Z5214 u79 79) u102 102),Z1194,Z1194⟩,⟨(R u8 Z2067 8),Z5844,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2846,Z6859,Z2846,Z2846⟩⟩,⟨⟨(R u90 Z501 90),(R Z4210 u79 79),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5295 u79 79),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2272 107),Z6208,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3065,(R Z7217 u92 92),Z3065,Z3065⟩⟩,⟨⟨Z883,(R Z4626 u102 102),Z883,Z883⟩,⟨(R (R Z1623 u79 79) u127 127),Z5521,(R (R Z1623 u79 79) u127 127),(R (R Z1623 u79 79) u127 127)⟩,⟨(R u49 Z2505 49),Z6450,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3278,(R Z7513 u94 94),Z3278,Z3278⟩⟩,⟨⟨Z1097,(R Z4975 u120 120),Z1097,Z1097⟩,⟨Z1864,(R Z5713 u120 120),Z1864,Z1864⟩,⟨(R u84 Z2664 84),Z6680,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3543,(R Z7655 u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7683,(R u65 Z21 65)⟩,⟨(R u70 Z1137 70),Z5012,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1930 109),(R Z5763 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),Z6760,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,Z3843,Z7834,Z300⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5247 u79 79),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2178,Z5903,Z2178,Z2178⟩,⟨(R u49 Z2902 49),Z7076,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4340 u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1507,Z5421,Z1507,Z1507⟩,⟨(R u109 Z2321 109),Z6332,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3150 109),(R Z7414 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u84 Z971 84),Z4700,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1673 u92 92) u94 94),(R Z5550 u127 127),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u49 Z2526 49),Z6520,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3324,Z7577,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R Z7752 u92 92),(R u1 Z43 1)⟩,⟨Z1161,(R (R Z5032 u102 102) u120 120),Z1161,Z1161⟩,⟨Z2018,(R (R Z5785 u120 120) u127 127),Z2018,Z2018⟩,⟨(R (R Z2783 u102 102) u120 120),Z6811,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u8 Z360 8),Z3878,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u90 Z1343 90),(R Z5266 u79 79),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2227 107),Z6008,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2973,Z7122,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4494,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,Z5464,Z1575,Z1575⟩,⟨(R u109 Z2358 109),Z6376,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3198,(R Z7452 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R Z4926 u79 79),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1772,(R (R Z5583 u120 120) u127 127),Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R Z6585 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3434,Z7605,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7778 u94 94),(R u65 Z115 65)⟩,⟨Z1182,(R Z5050 u127 127),Z1182,Z1182⟩,⟨Z2055,(R (R Z5819 u102 102) u120 120),Z2055,Z2055⟩,⟨Z2832,(R Z6841 u92 92),Z2832,Z2832⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4100,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1385,(R Z5283 u79 79),Z1385,Z1385⟩,⟨(R u43 Z2244 43),Z6140,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),Z7162,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4576 u120 120),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1591,Z5496,Z1591,Z1591⟩,⟨Z2478,Z6426,Z2478,Z2478⟩,⟨Z3266,Z7482,Z3266,Z3266⟩⟩,⟨⟨Z1076,Z4960,Z1076,Z1076⟩,⟨Z1840,(R Z5685 u102 102),Z1840,Z1840⟩,⟨Z2626,Z6620,Z2626,Z2626⟩,⟨Z3506,Z7632,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3799,(R Z7796 u94 94),(R u84 Z187 84)⟩,⟨Z1198,(R (R Z5218 u79 79) u120 120),Z1198,Z1198⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z5853 u120 120),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2850,Z6866,Z2850,Z2850⟩⟩,⟨⟨(R u90 Z505 90),(R Z4215 u79 79),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1466,(R (R Z5299 u79 79) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2276 107),Z6220,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3073,(R Z7229 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z4634 u102 102) u120 120),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1627,Z5529,Z1627,Z1627⟩,⟨(R u113 Z2509 113),(R Z6458 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3282,(R Z7533 u94 94),Z3282,Z3282⟩⟩,⟨⟨Z1104,Z4992,Z1104,Z1104⟩,⟨Z1874,Z5722,Z1874,Z1874⟩,⟨(R u84 Z2674 84),Z6694,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3553,(R Z7659 u94 94),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7708,(R u65 Z25 65)⟩,⟨Z1149,Z5016,Z1149,Z1149⟩,⟨Z1955,Z5769,Z1955,Z1955⟩,⟨Z2738,Z6786,Z2738,Z2738⟩⟩,⟨⟨Z320,Z3859,Z7842,Z320⟩,⟨(R Z1278 u26 26),(R Z5252 u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2203,Z5972,Z2203,Z2203⟩,⟨(R u113 Z2924 113),Z7089,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z589,Z4358,Z589,Z589⟩,⟨(R Z1516 u94 94),(R Z5427 u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),Z6340,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3165,Z7419,Z3165,Z3165⟩⟩,⟨⟨Z982,(R Z4708 u127 127),Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5567,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6538 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3335,(R Z7592 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R Z7763 u92 92),(R u65 Z63 65)⟩,⟨Z1165,Z5037,Z1165,Z1165⟩,⟨Z2026,(R Z5791 u102 102),Z2026,Z2026⟩,⟨Z2789,Z6815,Z2789,Z2789⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3882,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5270 u79 79),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2232 107),Z6020,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2983,(R Z7137 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u109 Z664 109),Z4516,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,Z5468,Z1579,Z1579⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6392,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3208 u94 94),(R Z7456 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R Z4930 u79 79),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1781,Z5653,Z1781,Z1781⟩,⟨(R u49 Z2577 49),(R Z6590 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3465,Z7612,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R Z7783 u94 94),(R u65 Z127 65)⟩,⟨Z1186,Z5054,Z1186,Z1186⟩,⟨(R u8 Z2059 8),(R Z5830 u102 102),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2837 u120 120) u127 127),(R Z6849 u94 94),(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4108 u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1407 u92 92),(R (R Z5287 u79 79) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2248 43),Z6156,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3035 107),Z7169,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4592 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1599,Z5500,Z1599,Z1599⟩,⟨(R Z2485 u80 80),Z6434,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3270,Z7489,Z3270,Z3270⟩⟩,⟨⟨Z1088,Z4964,Z1088,Z1088⟩,⟨Z1851,(R Z5698 u120 120),Z1851,Z1851⟩,⟨Z2645,Z6638,Z2645,Z2645⟩,⟨Z3522,(R Z7644 u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3818,Z7808,(R u1 Z211 1)⟩,⟨(R u8 Z1204 8),(R Z5223 u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u120 120),(R Z5858 u120 120),(R (R (R Z2101 u72 72) u102 102) u120 120),(R (R (R Z2101 u72 72) u102 102) u120 120)⟩,⟨Z2854,Z6871,Z2854,Z2854⟩⟩,⟨⟨(R u43 Z531 43),(R Z4228 u79 79),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1470,(R (R Z5303 u79 79) u120 120),Z1470,Z1470⟩,⟨(R u45 Z2299 45),Z6300,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3100 u92 92),(R (R Z7248 u92 92) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R Z4648 u102 102) u127 127),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u16 Z1631 16),Z5535,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2513 113),Z6468,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3303,(R Z7538 u94 94),Z3303,Z3303⟩⟩,⟨⟨Z1113,Z4999,Z1113,Z1113⟩,⟨Z1879,(R Z5743 u120 120),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6712,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3575,Z7664,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z7673,(R u1 Z8 1)⟩,⟨(R u70 Z1124 70),(R Z5004 u102 102),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1887,Z5750,Z1887,Z1887⟩,⟨(R u113 Z2712 113),Z6743,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3827,Z7819,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u8 Z1217 8),(R Z5228 u79 79),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5866,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,Z6879,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4240 u79 79) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1483,(R (R Z5308 u79 79) u120 120),Z1483,Z1483⟩,⟨(R u109 Z2313 109),(R Z6312 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,(R Z7261 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z959 u20 20),Z4676,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1638,(R Z5541 u127 127),Z1638,Z1638⟩,⟨(R u113 Z2518 113),Z6482,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3313 u127 127),Z7570,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R (R Z7736 u92 92) u94 94),(R u65 Z30 65)⟩,⟨Z1154,(R Z5021 u102 102),Z1154,Z1154⟩,⟨(R Z1967 u6 6),(R Z5778 u127 127),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2754,(R Z6797 u94 94),Z2754,Z2754⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3866,Z7850,(R (R Z348 u72 72) u79 79)⟩,⟨(R u90 Z1284 90),(R (R Z5257 u79 79) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2213 43),(R Z5992 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R Z7108 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4382,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1534,Z5449,Z1534,Z1534⟩,⟨(R u45 Z2330 45),Z6352,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3179,Z7428,Z3179,Z3179⟩⟩,⟨⟨(R u84 Z1021 84),Z4722,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1731,Z5574,Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6568 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3388,(R Z7598 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R Z7771 u94 94),(R u65 Z69 65)⟩,⟨Z1175,(R Z5043 u120 120),Z1175,Z1175⟩,⟨Z2046,(R Z5806 u127 127),Z2046,Z2046⟩,⟨Z2804,Z6823,Z2804,Z2804⟩⟩,⟨⟨Z406,(R Z4056 u79 79),Z406,Z406⟩,⟨Z1362,(R Z5275 u79 79),Z1362,Z1362⟩,⟨(R u107 Z2237 107),Z6118,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2990 90),(R Z7142 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z750,Z4556,Z750,Z750⟩,⟨Z1584,(R Z5473 u102 102),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6412 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3232,Z7468,Z3232,Z3232⟩⟩,⟨⟨Z1063,(R Z4935 u79 79),Z1063,Z1063⟩,⟨(R u43 Z1802 43),Z5665,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2602 113),(R Z6599 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3495,Z7622,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3771,(R Z7789 u94 94),(R Z165 u20 20)⟩,⟨Z1191,(R Z5211 u79 79),Z1191,Z1191⟩,⟨(R u8 Z2064 8),(R Z5835 u102 102),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2843,(R Z6854 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4206 u79 79),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1420,(R Z5292 u79 79),Z1420,Z1420⟩,⟨(R u107 Z2269 107),Z6184,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3056,Z7199,Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4616,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1620 u127 127),Z5506,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2495 49),Z6444,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3275,(R Z7503 u94 94),Z3275,Z3275⟩⟩,⟨⟨Z1094,Z4972,Z1094,Z1094⟩,⟨Z1860,Z5710,Z1860,Z1860⟩,⟨(R Z2654 u20 20),Z6664,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3533,(R Z7652 u94 94),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3610,Z7678,(R u1 Z18 1)⟩,⟨(R u70 Z1131 70),Z5009,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1892 45),Z5758,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z6751,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3831,Z7828,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1229,(R Z5232 u79 79),Z1229,Z1229⟩,⟨Z2175,(R (R Z5870 u120 120) u127 127),Z2175,Z2175⟩,⟨Z2865,Z7050,Z2865,Z2865⟩⟩,⟨⟨Z568,(R Z4248 u79 79),Z568,Z568⟩,⟨Z1504,(R (R Z5312 u79 79) u127 127),Z1504,Z1504⟩,⟨(R u109 Z2317 109),Z6326,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3137 109),(R Z7402 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u84 Z968 84),(R Z4694 u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u16 Z1644 16),Z5546,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2523 49),(R Z6498 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,Z7574,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R (R Z7740 u92 92) u94 94),(R u1 Z37 1)⟩,⟨Z1158,(R Z5028 u127 127),Z1158,Z1158⟩,⟨Z2006,(R Z5782 u127 127),Z2006,Z2006⟩,⟨Z2778,(R Z6808 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R Z352 u79 79),Z3875,(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1306,(R Z5263 u79 79),Z1306,Z1306⟩,⟨(R u43 Z2223 43),Z6005,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2958,Z7115,Z2958,Z2958⟩⟩,⟨⟨(R u45 Z634 45),(R Z4420 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,Z5454,Z1572,Z1572⟩,⟨(R u45 Z2335 45),(R Z6366 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3186,(R (R Z7444 u92 92) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4922 u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1755,(R Z5580 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z6578 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3415,(R Z7602 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R Z7775 u94 94),(R u1 Z91 1)⟩,⟨Z1179,(R Z5047 u120 120),Z1179,Z1179⟩,⟨Z2050,(R Z5811 u120 120),Z2050,Z2050⟩,⟨Z2811,(R Z6830 u94 94),Z2811,Z2811⟩⟩,⟨⟨(R u65 Z440 65),Z4088,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5280 u79 79),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R Z6132 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,Z7158,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4570,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1588,Z5491,Z1588,Z1588⟩,⟨(R u16 Z2455 16),Z6420,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3237,Z7477,Z3237,Z3237⟩⟩,⟨⟨Z1068,Z4957,Z1068,Z1068⟩,⟨(R u107 Z1827 107),(R Z5679 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),Z6608,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3501,Z7627,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3794,(R Z7793 u94 94),(R u84 Z181 84)⟩,⟨Z1195,(R Z5215 u79 79),Z1195,Z1195⟩,⟨(R u8 Z2068 8),(R Z5848 u120 120),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2847,Z6860,Z2847,Z2847⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4212 u79 79),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5296 u79 79),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2273 107),Z6212,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3067,(R Z7218 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z4628 u102 102),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R (R Z1624 u79 79) u127 127),Z5522,(R (R Z1624 u79 79) u127 127),(R (R Z1624 u79 79) u127 127)⟩,⟨(R u113 Z2506 113),Z6452,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3279,(R (R Z7522 u92 92) u94 94),Z3279,Z3279⟩⟩,⟨⟨Z1099,Z4976,Z1099,Z1099⟩,⟨Z1867,Z5714,Z1867,Z1867⟩,⟨Z2668,Z6684,Z2668,Z2668⟩,⟨Z3545,(R Z7656 u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7684,(R u65 Z22 65)⟩,⟨(R u70 Z1140 70),(R Z5013 u102 102),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1931 109),(R (R Z5764 u102 102) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,Z6780,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z308 8),Z3847,Z7837,(R u8 Z308 8)⟩,⟨Z1254,(R Z5248 u79 79),Z1254,Z1254⟩,⟨Z2195,Z5906,Z2195,Z2195⟩,⟨(R u49 Z2908 49),Z7078,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z579,Z4350,Z579,Z579⟩,⟨(R Z1513 u94 94),(R Z5423 u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),Z6334,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3151 109),Z7415,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u84 Z972 84),Z4702,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5557,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2527 49),Z6524,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,Z7584,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R Z7753 u92 92),(R u1 Z44 1)⟩,⟨Z1162,(R Z5033 u102 102),Z1162,Z1162⟩,⟨Z2020,(R Z5787 u127 127),Z2020,Z2020⟩,⟨(R (R Z2784 u102 102) u120 120),Z6812,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3879,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u90 Z1353 90),(R (R Z5267 u79 79) u127 127),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2228 107),Z6012,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2976 90),(R (R Z7128 u92 92) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4496,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1576,(R Z5465 u102 102),Z1576,Z1576⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6380,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3201,(R Z7453 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z4927 u79 79),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1778 u102 102),Z5584,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2574,(R Z6586 u94 94),Z2574,Z2574⟩,⟨Z3437,Z7606,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7779 u94 94),(R u65 Z117 65)⟩,⟨Z1183,(R Z5051 u120 120),Z1183,Z1183⟩,⟨(R u8 Z2056 8),(R Z5823 u102 102),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z6842 u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4101,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1397,(R (R Z5284 u79 79) u127 127),Z1397,Z1397⟩,⟨(R u43 Z2245 43),Z6144,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3018 43),Z7164,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4580,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1592,Z5497,Z1592,Z1592⟩,⟨Z2482,Z6428,Z2482,Z2482⟩,⟨Z3267,Z7483,Z3267,Z3267⟩⟩,⟨⟨Z1077,Z4961,Z1077,Z1077⟩,⟨Z1843,(R (R Z5686 u102 102) u127 127),Z1843,Z1843⟩,⟨Z2628,Z6624,Z2628,Z2628⟩,⟨Z3517,(R Z7634 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3800,Z7799,(R Z189 u72 72)⟩,⟨Z1199,(R Z5219 u79 79),Z1199,Z1199⟩,⟨(R (R (R Z2098 u72 72) u102 102) u120 120),Z5854,(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R (R Z2098 u72 72) u102 102) u120 120)⟩,⟨Z2851,Z6868,Z2851,Z2851⟩⟩,⟨⟨Z512,(R Z4216 u79 79),Z512,Z512⟩,⟨Z1467,(R Z5300 u79 79),Z1467,Z1467⟩,⟨(R u107 Z2277 107),Z6294,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3075,Z7230,Z3075,Z3075⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4636 u102 102) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1628 16),(R Z5531 u127 127),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2510 113),(R Z6460 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3283,(R Z7534 u94 94),Z3283,Z3283⟩⟩,⟨⟨Z1106,Z4993,Z1106,Z1106⟩,⟨Z1875,(R Z5727 u102 102),Z1875,Z1875⟩,⟨(R Z2675 u120 120),Z6696,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3555,Z7660,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,Z7728,(R u65 Z26 65)⟩,⟨Z1150,(R Z5017 u120 120),Z1150,Z1150⟩,⟨Z1960,(R Z5770 u120 120),Z1960,Z1960⟩,⟨Z2746,Z6787,Z2746,Z2746⟩⟩,⟨⟨Z326,Z3860,Z7843,Z326⟩,⟨(R Z1279 u26 26),(R Z5253 u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2204,Z5976,Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z7095,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4360,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1517 u94 94),Z5428,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),Z6342,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3171,Z7421,Z3171,Z3171⟩⟩,⟨⟨Z988,(R Z4712 u120 120),Z988,Z988⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5568 u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6540 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,(R Z7593 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R Z7764 u92 92),(R u65 Z65 65)⟩,⟨Z1166,(R Z5038 u120 120),Z1166,Z1166⟩,⟨Z2029,(R (R Z5792 u102 102) u120 120),Z2029,Z2029⟩,⟨Z2792,Z6816,Z2792,Z2792⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3883,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5271 u79 79),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2233 107),Z6024,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2984,(R Z7138 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4524 u102 102),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1580,(R Z5469 u120 120),Z1580,Z1580⟩,⟨Z2382,Z6402,Z2382,Z2382⟩,⟨(R Z3209 u94 94),(R Z7457 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R Z4931 u79 79),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R Z1782 u102 102),Z5658,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2578 49),(R Z6592 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3488,Z7614,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z7784 u94 94),(R u65 Z128 65)⟩,⟨Z1187,(R Z5055 u127 127),Z1187,Z1187⟩,⟨Z2060,(R (R Z5831 u102 102) u127 127),Z2060,Z2060⟩,⟨(R (R Z2838 u120 120) u127 127),(R Z6850 u94 94),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4112,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1408 u92 92),(R (R (R Z5288 u79 79) u102 102) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2249 43),Z6160,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3041 107),Z7170,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4600,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1600,Z5501,Z1600,Z1600⟩,⟨(R Z2486 u80 80),Z6436,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3271,Z7490,Z3271,Z3271⟩⟩,⟨⟨Z1089,(R Z4965 u127 127),Z1089,Z1089⟩,⟨Z1853,(R Z5701 u127 127),Z1853,Z1853⟩,⟨(R Z2650 u20 20),Z6640,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3524,(R Z7646 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3821,Z7809,(R u1 Z213 1)⟩,⟨(R u8 Z1209 8),(R Z5224 u79 79),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2102,Z5860,Z2102,Z2102⟩,⟨Z2855,Z6872,Z2855,Z2855⟩⟩,⟨⟨Z533,(R Z4232 u79 79),Z533,Z533⟩,⟨Z1471,(R Z5304 u79 79),Z1471,Z1471⟩,⟨(R u45 Z2300 45),Z6302,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3101 u92 92),(R Z7253 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u90 Z927 90),Z4656,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1632,Z5536,Z1632,Z1632⟩,⟨(R u113 Z2514 113),Z6470,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3306,Z7562,Z3306,Z3306⟩⟩,⟨⟨(R Z1118 u6 6),Z5000,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1882,Z5744,Z1882,Z1882⟩,⟨(R u49 Z2694 49),Z6735,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3581,Z7665,Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32526 ok32526)
