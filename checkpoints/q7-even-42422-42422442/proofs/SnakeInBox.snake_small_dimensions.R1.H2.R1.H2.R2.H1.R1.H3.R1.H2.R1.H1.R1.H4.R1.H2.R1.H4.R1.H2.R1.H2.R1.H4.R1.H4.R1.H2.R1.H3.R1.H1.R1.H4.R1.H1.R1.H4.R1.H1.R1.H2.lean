import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s32247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372081034555501134010) (lf 936839987327369254) (lf 57349)) (node (lf 1368103) (lf 900827138461597726) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 139648580960286) (lf 55530505183301) (lf 55530505183301)) (node (lf 8302034753247350751392) (lf 1004407182856798264) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 92919001391241) (lf 3449251) (lf 8781695110963702595632) (lf 92919001391241)) (node (lf 15772115115) (lf 954870335869190202) (lf 15772115115) (lf 15772115115)) (node (lf 13893197963) (lf 109963645616186) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040680) (lf 7674647250169005228040) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 97317584773257) (lf 3293509) (lf 97317584773257) (lf 97317584773257)) (node (lf 1499191) (lf 918826692624613416) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 7822320309438543102010) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192090831) (lf 792724804620124198) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080595979) (lf 3416479) (lf 2080595979) (lf 2080595979)) (node (lf 1564735) (lf 1144052853481914492) (lf 1564735) (lf 1564735)) (node (lf 1843417) (lf 116009483894820) (lf 1843417) (lf 1843417)) (node (lf 1675407238955417700) (lf 747687702123823140) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 1597579) (lf 1153060609606910172) (lf 8707664936990316838954) (lf 1597579)) (node (lf 26940786663461) (lf 1144021519011135528) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 9371810767442782191646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 140752455188542) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3408159) (lf 8707908139066776682552) (lf 11476885643)) (node (lf 12819243175) (lf 1008916280780783688) (lf 12819243175) (lf 12819243175)) (node (lf 15906513101) (lf 112163608428616) (lf 15906513101) (lf 15906513101)) (node (lf 16175145161) (lf 7674728314962298044424) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268876947) (lf 3473749) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669479) (lf 16912613500) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 8265060184905422045248) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 1071950180540858410) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1810581) (lf 89620802043934) (lf 1810581) (lf 1810581)) (node (lf 12953575607) (lf 112160387203096) (lf 12953575607) (lf 12953575607)) (node (lf 2056413) (lf 950352990869733412) (lf 2056413) (lf 2056413)) (node (lf 8523800631) (lf 6789194542823244169252) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1613957) (lf 9445881521099733975230) (lf 8707746001783609655338) (lf 1613957)) (node (lf 31339370061833) (lf 14228676692) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874309) (lf 116559507521576) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 87970057519112) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961593097067773902854) (lf 3326247) (lf 1062977062656868412) (lf 9961593097067773902854)) (node (lf 1071961176731369638) (lf 1144046259834699888) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405666967695) (lf 139651802185806) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 8707601871202370748430) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282159251) (lf 3162467) (lf 12282159251) (lf 12282159251)) (node (lf 1405154423445192728) (lf 1080966174814896186) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 778263) (lf 9298077857433082495048) (lf 778263) (lf 778263)) (node (lf 132507192074449) (lf 855785095008075832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15100813471) (lf 131954482741360) (lf 15100813471) (lf 15100813471)) (node (lf 1581121) (lf 8265006119719660945432) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 950352991003951142) (lf 6241820749) (lf 6241820749)) (node (lf 17248985321) (lf 882795691481989156) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7305658333200028598407) (lf 141304224686273) (lf 1044931877553012784) (lf 7305658333200028598407)) (node (lf 128104984289445) (lf 878304194132918326) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668971721) (lf 9298059825442386935848) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 7674593206973476683784) (lf 1892455) (lf 1892455))) (node (node (lf 13892837519) (lf 3178809) (lf 8707908145663846449220) (lf 13892837519)) (node (lf 16174686353) (lf 10604380190) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 9371810780636921724982) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 855765297222090772) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715631349911) (lf 3375473) (lf 101715631349911) (lf 101715631349911)) (node (lf 94905178124558541550600218) (lf 927853683088670796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 9298240000213807661152) (lf 2023623) (lf 2023623)) (node (lf 9445818464107210014896) (lf 1062957274937262148) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 303139) (lf 1008913529116033048) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 92369580261406) (lf 141300197695665) (lf 141300197695665)) (node (lf 778271) (lf 140751649718314) (lf 778271) (lf 778271)) (node (lf 2056315) (lf 8707908128071660404772) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675347516) (lf 8707800042780114944038) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1080971123556745246) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 7084387480700872769566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 122608297689148) (lf 843877) (lf 843877))) (node (node (lf 6198790635083801870468) (lf 3293449) (lf 1153055656837546032) (lf 6198790635083801870468)) (node (lf 7315267627) (lf 1135014320964337722) (lf 7315267627) (lf 7315267627)) (node (lf 44535388921925) (lf 123157785346106) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960214593576) (lf 8707691939896383438856) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7674638256168252850312) (lf 3457353) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 31339772698647) (lf 1080956279210246184) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178546321) (lf 9371846811632964010042) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194343) (lf 1044926383753330726) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 35738356211743) (lf 7379409281792660979736) (lf 35738356211743) (lf 35738356211743)) (node (lf 1777817) (lf 116010289201200) (lf 1777817) (lf 1777817)) (node (lf 16980549875) (lf 9002758795676143108132) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1409359877) (lf 69827243663423) (lf 936842186350624810) (lf 1409359877)) (node (lf 31339370061863) (lf 13087752250) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302198343) (lf 9298059819944828796958) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 140752455336016) (lf 1925315) (lf 1925315))) (node (node (lf 1679499) (lf 3522847) (lf 1062953972912341052) (lf 1679499)) (node (lf 16040583345) (lf 954875284275494988) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132676) (lf 131954818023496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 8781587002582412951560) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295408773) (lf 3424599) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 918834389206007862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 9298086860234290741312) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 96767761154096) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10551960982613777399830) (lf 1179715) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 131951596797976) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826971) (lf 1004403882979688484) (lf 1826971) (lf 1826971)) (node (lf 2023655) (lf 7674638258362913259556) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1006706695) (lf 17249067261) (lf 8707908131370195288106) (lf 1006706695)) (node (lf 97318121824421) (lf 15033983072) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 139649252048936) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 6125057697579801018376) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 3309867) (lf 1099008059235991612) (lf 87420906365063)) (node (lf 1071961176328683662) (lf 10201727000) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125265038) (lf 139652204838996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930637) (lf 1062927584633257998) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6715326495144419672198) (lf 3178857) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639145) (lf 927847086018904128) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038938879508502) (lf 8855446071655795523656) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507191877809) (lf 107762877497404) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 106113677910161) (lf 139651064135806) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738222010417) (lf 9298059816646293913624) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101305037) (lf 950360687853895722) (lf 15101305037) (lf 15101305037)) (node (lf 16443580601) (lf 140748494700580) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 9740061028098481635332) (lf 17248821441) (lf 140749300006960) (lf 9740061028098481635332)) (node (lf 101716705222793) (lf 900827140072210486) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443769540) (lf 8265069178910537269288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6912794663) (lf 765686707470549000) (lf 6912794663) (lf 6912794663))) (node (node (lf 11879456911) (lf 3277119) (lf 8781713142954398154832) (lf 11879456911)) (node (lf 1080969475564830864) (lf 900806796556959774) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132505178595533) (lf 9298059833138968330294) (lf 132505178595533) (lf 132505178595533)) (node (lf 1135037413930598604) (lf 765702107344224292) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101715631349897) (lf 3391859) (lf 101715631349897) (lf 101715631349897)) (node (lf 102816351084699) (lf 1144026465202847820) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 1004399483054063624) (lf 1777753) (lf 1777753)) (node (lf 9445818463007429755056) (lf 1071971071261786192) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1351843) (lf 878294296917508126) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119024) (lf 8264898036627138740254) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1826975) (lf 122607358148656) (lf 1826975) (lf 1826975)) (node (lf 8389615675) (lf 1153051257985663012) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1335429) (lf 141304224768245) (lf 7010555475006696325162) (lf 1335429)) (node (lf 15503532199) (lf 11275624488) (lf 15503532199) (lf 15503532199)) (node (lf 125907840344261) (lf 8855274911780210950174) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 127557509644348) (lf 942187) (lf 942187))) (node (node (lf 7379454317793767399558) (lf 3293455) (lf 8707718984583891894322) (lf 7379454317793767399558)) (node (lf 4094042149) (lf 954870336271843392) (lf 4094042149) (lf 4094042149)) (node (lf 12249124504285802504266) (lf 109964048269376) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15638257865) (lf 1044909887320457224) (lf 15638257865) (lf 15638257865))) (node (node (lf 12013707411) (lf 3359055) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 12483428410) (lf 65425170161703) (lf 65425170161703)) (node (lf 8855378520966094717072) (lf 9371873833230728282170) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718443) (lf 801734202898137130) (lf 17114718443) (lf 17114718443))) (node (node (lf 12550660251) (lf 3539327) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 7379454317788934766616) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007699) (lf 14161281084) (lf 1007699) (lf 1007699)) (node (lf 16980549845) (lf 765702100633337892) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630683653) (lf 14093884494345342271550) (lf 1098971775351881770) (lf 4630683653)) (node (lf 57728185999399) (lf 13423108168) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512007) (lf 9372026940224896368670) (lf 13490512007) (lf 13490512007)) (node (lf 1597603) (lf 140753326932051) (lf 1597603) (lf 1597603))) (node (node (lf 112159850840196) (lf 3260709) (lf 936856480001851452) (lf 112159850840196)) (node (lf 16040419495) (lf 1144026468625399884) (lf 16040419495) (lf 16040419495)) (node (lf 61028197556239) (lf 116561923440716) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960491) (lf 738678309348737038) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 3318163) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 1080963975791640630) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8117540287063797563540) (lf 9298167925027583557696) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129454063665) (lf 1044931881311469616) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8191075032088930599054) (lf 102265521307706) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 9297978751853001097240) (lf 12819325087) (lf 12819325087)) (node (lf 2056395) (lf 1004407181514620964) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 1153018272636338212) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9597689991) (lf 17249067249) (lf 7010591507102250238000) (lf 9597689991)) (node (lf 101716705222823) (lf 16107724912) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455614661) (lf 7379535391378320605224) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 7010501413119470108680) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124972175) (lf 3162419) (lf 7674728344649111994430) (lf 113810124972175)) (node (lf 7583834161) (lf 900803498022076440) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412365) (lf 138554572243056) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 1062937482922655764) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10330428896601853558792) (lf 3342697) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416524441) (lf 1135012668878323776) (lf 12416524441) (lf 12416524441)) (node (lf 2023641) (lf 8855365009061525962828) (lf 2023641) (lf 2023641)) (node (lf 141303419347153) (lf 130852622024764) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12953329809) (lf 10939990040) (lf 12953329809) (lf 12953329809)) (node (lf 1441187619047669808) (lf 7822347312344609701912) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353237) (lf 1004407181917274154) (lf 16980353237) (lf 16980353237)) (node (lf 17248755897) (lf 9002866882067200196644) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 92918464454791) (lf 3195139) (lf 7674728336952530599984) (lf 92918464454791)) (node (lf 8560118009301034123428) (lf 1080963977066709046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769480) (lf 109963377180726) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 8560054936911655288840) (lf 15638257831) (lf 15638257831))) (node (node (lf 97317584773263) (lf 3440961) (lf 97317584773263) (lf 97317584773263)) (node (lf 11289920815357025861650) (lf 1080950781652107294) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858284177) (lf 9298167919530025418806) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438324303) (lf 855774099891798052) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6789122479188201341064) (lf 3277173) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998078618) (lf 1135020365459718222) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288969) (lf 950373879711924232) (lf 6510288969) (lf 6510288969)) (node (lf 16846332147) (lf 140753058922600) (lf 16846332147) (lf 16846332147))) (node (node (lf 1351717) (lf 13087522846) (lf 1351717) (lf 1351717)) (node (lf 1153027619828400288) (lf 105563719991326) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944728738600517712) (lf 1044957720908464176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599027) (lf 792724797909237798) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1335431) (lf 141304224653533) (lf 8707655929791062081578) (lf 1335431)) (node (lf 15503515783) (lf 878307491728326696) (lf 15503515783) (lf 15503515783)) (node (lf 125908377247941) (lf 7600923336363444011038) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 17180549180) (lf 1990885) (lf 1990885))) (node (node (lf 1171595) (lf 3408153) (lf 140749836877880) (lf 1171595)) (node (lf 11879669927) (lf 1144021520621748288) (lf 11879669927) (lf 11879669927)) (node (lf 15906480331) (lf 123158187999296) (lf 15906480331) (lf 15906480331)) (node (lf 132506789388457) (lf 7674701293364533772296) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 3293521) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 13825605710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 696403) (lf 9298167921729048674362) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 882798996190953514) (lf 17114718415) (lf 17114718415))) (node (node (lf 1319067) (lf 1335363) (lf 1319067) (lf 1319067)) (node (lf 106115691405495) (lf 100065759117336) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007643) (lf 116012436684880) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 8560054952304818077732) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 141304358887615) (lf 8707718980185845383210) (lf 11074084997)) (node (lf 57727649128485) (lf 13691805772) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 105564391079976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349))) (node (node (lf 1215988393071165446) (lf 3211559) (lf 1044949469739221052) (lf 1215988393071165446)) (node (lf 12819161231) (lf 1144030866671910996) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929465358) (lf 139651667968076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1062937482520002574) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671562903) (lf 3473761) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558553) (lf 900822189719748666) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 9372081002112122585152) (lf 974937) (lf 974937)) (node (lf 141303419363565) (lf 97867272781874) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8191210140077751713934) (lf 109964250185800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 8264979098121896673304) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 1062965521542905892) (lf 1810525) (lf 1810525)) (node (lf 16577896681) (lf 8560118002699601379364) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10134610055) (lf 17249050865) (lf 1153022671488221232) (lf 10134610055)) (node (lf 128105521160359) (lf 17046986878) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 7527172394363048755240) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 8707601867903835865096) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892706443) (lf 3309875) (lf 8781587032269226901566) (lf 13892706443)) (node (lf 11879653521) (lf 1008889889079164952) (lf 11879653521) (lf 11879653521)) (node (lf 62128917192783) (lf 7379535399074901999670) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 7010528441314304147476) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330573028832560971784) (lf 3211631) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638710399019) (lf 954873081829687368) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 9372026965513663807564) (lf 1728663) (lf 1728663)) (node (lf 141303419314353) (lf 1062953976402378814) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 123705863905425) (lf 878307490654584856) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691323553) (lf 9298167903037351002136) (lf 106115691323553) (lf 106115691323553)) (node (lf 2072797) (lf 1044951123436044330) (lf 2072797) (lf 2072797)) (node (lf 1153056760913395896) (lf 8707745998485074772004) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 110512261111943) (lf 3260675) (lf 8560226095687728234544) (lf 110512261111943)) (node (lf 8560118009301034107016) (lf 864793393975787578) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893214411) (lf 131953610063926) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 7674638242969750470664) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940553) (lf 3178821) (lf 14026940553) (lf 14026940553)) (node (lf 1089973376620322978) (lf 819747500822282280) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085556937) (lf 8265006138411358617658) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541573198) (lf 1062939682751217700) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362575931) (lf 1135030261064368224) (lf 4362575931) (lf 4362575931)) (node (lf 14564368585) (lf 950352989393338382) (lf 14564368585) (lf 14564368585)) (node (lf 9224480056519836713138) (lf 140753461575790) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125355601207458) (lf 878304192522305566) (lf 125355601207458) (lf 125355601207458)) (node (lf 1630403) (lf 116558836432926) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 140752455073840) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114816747) (lf 828753594928267302) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 90119) (lf 2072701) (lf 1044926379994873894) (lf 90119)) (node (lf 10846928731713944436742) (lf 918841536971112478) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 55531042054213) (lf 6863008537417445982238) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005191840) (lf 1044957721445335096) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 110511187435657) (lf 3547567) (lf 8781713125362212110384) (lf 110511187435657)) (node (lf 1053944578863022218) (lf 1008908582051905594) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772246155) (lf 112162668904506) (lf 15772246155) (lf 15772246155)) (node (lf 108807456308923179341512744) (lf 828737102253850632) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114909770817673) (lf 3342661) (lf 114909770817673) (lf 114909770817673)) (node (lf 34638441930803) (lf 927833891879370792) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579089) (lf 8265042167208377647162) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194347) (lf 828753601639153702) (lf 16175194347) (lf 16175194347))) (node (node (lf 3959676955) (lf 3506557) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244535) (lf 86871619387416) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272217) (lf 122606553661476) (lf 15101272217) (lf 15101272217)) (node (lf 1675403390463279188) (lf 8560036937906308562980) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1597587) (lf 1139548161054703836) (lf 828755793951522858) (lf 1597587)) (node (lf 31338833174565) (lf 12215148598) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670170696942895236) (lf 7527172388865490616350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 1062965523690389572) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3440927) (lf 1153051259327840312) (lf 13624500363)) (node (lf 11879637135) (lf 1135017070347386952) (lf 11879637135) (lf 11879637135)) (node (lf 14832738501) (lf 113263120072776) (lf 14832738501) (lf 14832738501)) (node (lf 16175145129) (lf 8707745983091911983112) (lf 16175145129) (lf 16175145129))) (node (node (lf 14295408787) (lf 3539285) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 17046831230) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 8855355995265201438784) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 1098971778305130538) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 120957017735316) (lf 107212988088350) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691372703) (lf 113259898847256) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810587) (lf 1004396186398179364) (lf 1810587) (lf 1810587)) (node (lf 7986798647) (lf 792723698397610020) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11074183301) (lf 9445881521099197104318) (lf 8560226092389193351210) (lf 11074183301)) (node (lf 57728186064937) (lf 15033172003) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535120437257) (lf 123156577386536) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 936836692550746120) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365067) (lf 3195179) (lf 1071984262045827132) (lf 87420906365067)) (node (lf 1071953479747289230) (lf 1144052856904466556) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297862) (lf 123159530176596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 765690006005432334) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546503) (lf 3195235) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719513) (lf 1135009370343440442) (lf 106115288719513) (lf 106115288719513)) (node (lf 974919) (lf 8265069196502723313736) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 1044936279357980728) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88521357598865) (lf 138549405024380) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356260921) (lf 9298023787849274884120) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389369941) (lf 950356289807319082) (lf 8389369941) (lf 8389369941)) (node (lf 17248985305) (lf 936838887815741476) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1122313) (lf 141304224555201) (lf 1062946276330930224) (lf 1122313)) (node (lf 101716168319113) (lf 864791194952532022) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013001) (lf 9371846801737359360040) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 8707610875103090622472) (lf 7449944167) (lf 7449944167))) (node (node (lf 7600770206283894702214) (lf 3277113) (lf 8707908152260916215888) (lf 7600770206283894702214)) (node (lf 106114751733905) (lf 819742003264143390) (lf 106114751733905) (lf 106114751733905)) (node (lf 12396716465226540220488) (lf 7527172402059630149686) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1135039063399416036) (lf 1062930883168141332) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 101715094462601) (lf 3457393) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911276715) (lf 1008918476381487180) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 9372081028500401651824) (lf 1630359) (lf 1630359)) (node (lf 8892402629997261095088) (lf 140750643003460) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 319523) (lf 1080971123154092056) (lf 319523) (lf 319523)) (node (lf 141300197695649) (lf 7084306415907579953182) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843423) (lf 140752455024682) (lf 1843423) (lf 1843423)) (node (lf 8523849851) (lf 8781695104366632828964) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1106053) (lf 14020088513050675216444) (lf 8707908129171172032550) (lf 1106053)) (node (lf 10847144912192639614982) (lf 1134996726899245086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115941660810297348) (lf 7379535385880762466334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 116011630624828) (lf 876645) (lf 876645))) (node (node (lf 7379382255801213173892) (lf 3326217) (lf 855781789896507442) (lf 7379382255801213173892)) (node (lf 4093992997) (lf 1144021520219095098) (lf 4093992997) (lf 4093992997)) (node (lf 59928820162629) (lf 131953878499386) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 1153022668803866632) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3539273) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 1134999474738790440) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353681) (lf 8265060181606887161914) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735759) (lf 1062940782262845478) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1532059) (lf 3441023) (lf 1532059) (lf 1532059)) (node (lf 69823350956087) (lf 9297870665461944008728) (lf 69823350956087) (lf 69823350956087)) (node (lf 761931) (lf 122607358967856) (lf 761931) (lf 761931)) (node (lf 16443662549) (lf 1153012775078117412) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483101701) (lf 14093884496544902529118) (lf 1044928579018129450) (lf 2483101701)) (node (lf 26940786663433) (lf 12886237248) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912860231) (lf 9298077834343338311710) (lf 6912860231) (lf 6912860231)) (node (lf 1925283) (lf 1062977069569114216) (lf 1925283) (lf 1925283))) (node (node (lf 1187973) (lf 3178789) (lf 1071961172301299772) (lf 1187973)) (node (lf 16040468623) (lf 1008918479804039244) (lf 16040468623) (lf 16040468623)) (node (lf 1695823) (lf 138551887888456) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 9002947931467330224136) (lf 1925227) (lf 1925227))) (node (node (lf 954846693886673028) (lf 3490135) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 927841588460765238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 9371873836529263165504) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 855780696961564720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960982613777399822) (lf 1597584) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819325111) (lf 138548666662936) (lf 12819325111) (lf 12819325111)) (node (lf 1728715) (lf 116009483075620) (lf 1728715) (lf 1728715)) (node (lf 2023607) (lf 8560081973902582349860) (lf 2023607) (lf 2023607)))) (node (node (node (lf 2617319431) (lf 141304359002353) (lf 9003074050948594499626) (lf 2617319431)) (node (lf 101716168335525) (lf 16107044899) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877828) (lf 7379517376979811090472) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 6272631650169745866760) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956871) (lf 3326251) (lf 140753326932028) (lf 9731956871)) (node (lf 1450033) (lf 819738704729260056) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 131956428636256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 140747018305550) (lf 8389533805) (lf 8389533805))) (node (node (lf 1253401) (lf 3211625) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 954868683783176256) (lf 12416639129) (lf 12416639129)) (node (lf 1777875) (lf 9371954905720602493000) (lf 1777875) (lf 1777875)) (node (lf 141303419347177) (lf 114359947362364) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10805780625) (lf 878288798956634136) (lf 10805780625) (lf 10805780625)) (node (lf 11806208975238779568176) (lf 8265060162915189489688) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980386013) (lf 116009885728810) (lf 16980386013) (lf 16980386013)) (node (lf 16443449529) (lf 7231979450987862016036) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 9740205152082650513412) (lf 141303419248833) (lf 7674701315354766327856) (lf 9740205152082650513412)) (node (lf 128105521225897) (lf 918841538581725238) (lf 128105521225897) (lf 128105521225897)) (node (lf 7969930299079227113608) (lf 9371954888128416448552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 7010528434717234380808) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026940559) (lf 3350935) (lf 1153051260938453072) (lf 14026940559)) (node (lf 1466419) (lf 918821195066474526) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 7600977392753112088630) (lf 114912858316945) (lf 114912858316945)) (node (lf 1135039063399366860) (lf 792723705108496420) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 119307817394313) (lf 3178869) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001260109995) (lf 954876380364570702) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 1004403881100640264) (lf 6510288981) (lf 6510288981)) (node (lf 8255348851) (lf 1098992669026058320) (lf 8255348851) (lf 8255348851))) (node (node (lf 1368227) (lf 10603487262) (lf 1368227) (lf 1368227)) (node (lf 1153027620231119008) (lf 9371702681051725103134) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 1004407182319927344) (lf 1843297) (lf 1843297)) (node (lf 8523833451) (lf 6494019617145101828134) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1597573) (lf 141304224768237) (lf 7231916403891613597738) (lf 1597573)) (node (lf 100616656707719) (lf 13087604776) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 9297996769550045495326) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 129756532932668) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399556) (lf 3195157) (lf 936849882932019256) (lf 7379454317793767399556)) (node (lf 7315267621) (lf 1008913531800387648) (lf 7315267621) (lf 7315267621)) (node (lf 12249124504285601153092) (lf 112163071557696) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638257833) (lf 1062924286098374664) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013723795) (lf 3440975) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 12886081600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609906966672) (lf 8265096210403906191418) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040943823) (lf 828755800662409258) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550627475) (lf 107212584542232) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 7600815246673852039192) (lf 69823216705567) (lf 69823216705567)) (node (lf 679963) (lf 14966587452) (lf 679963) (lf 679963)) (node (lf 16443547861) (lf 7010528450110397169700) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630814725) (lf 115457101795695841518534718) (lf 140748897353770) (lf 4630814725)) (node (lf 57727112241161) (lf 13423370312) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503843527) (lf 9372080983420424912926) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 140753327874156) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3309861) (lf 1044942872669356092) (lf 1171471)) (node (lf 12819193999) (lf 1008922877850550356) (lf 12819193999) (lf 12819193999)) (node (lf 61028197523471) (lf 123158993305676) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 792721504877281294) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563219) (lf 3375457) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 1135007171320184886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406036) (lf 9371954901322555981888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 1062946279820984368) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8191210140627843104918) (lf 107214867136570) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 7084387477402337886232) (lf 17114325179) (lf 17114325179)) (node (lf 1663131) (lf 950373881590972452) (lf 1663131) (lf 1663131)) (node (lf 17114783927) (lf 828752495416639524) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134560903) (lf 17249067233) (lf 7674674293757002055728) (lf 10134560903)) (node (lf 97318121824393) (lf 16912769148) (lf 97318121824393) (lf 97318121824393)) (node (lf 110514274869385) (lf 9371783751342576058408) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 7231862342004387381256) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892722831) (lf 3195187) (lf 8560172060188781084734) (lf 13892722831)) (node (lf 62126769446953) (lf 918817896531591192) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434573) (lf 139654083887216) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 7010501419716539875348) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10330573011789929414664) (lf 3178861) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845495894168) (lf 1144019868133081152) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777815) (lf 8855446073854818779212) (lf 1777815) (lf 1777815)) (node (lf 141303419347121) (lf 134151156957244) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 15100813457) (lf 13087473688) (lf 15100813457) (lf 15100813457)) (node (lf 1441187618913452080) (lf 8855392002071987912728) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1810645) (lf 950367284923760682) (lf 1810645) (lf 1810645)) (node (lf 15638143161) (lf 1153025969217847332) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 8560172052492199690288) (lf 110510650499207)) (node (lf 8560081976655523119240) (lf 1080971125167358006) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443753096) (lf 112162400469046) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 8707628889501600137224) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559503) (lf 3506497) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816619585683) (lf 1134993977180651550) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353743) (lf 9371954895824997842998) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438291535) (lf 882795697656070180) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7969714099905612644488) (lf 3309941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998013082) (lf 1144027564714475598) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288921) (lf 936823495659749384) (lf 6510288921) (lf 6510288921)) (node (lf 16443662515) (lf 1071986464424575084) (lf 16443662515) (lf 16443662515))) (node (node (lf 2751766533) (lf 819744752982736926) (lf 2751766533) (lf 2751766533)) (node (lf 1597507) (lf 109961766567966) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 1062965522348212272) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599019) (lf 8560081975002093977638) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597575) (lf 9445872513900345131228) (lf 8781442906086034505770) (lf 1597575)) (node (lf 127005875298439) (lf 900827139132686376) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 8265006123018195828766) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 17181597756) (lf 1876163) (lf 1876163))) (node (node (lf 1269899) (lf 3424537) (lf 8560226100085774745656) (lf 1269899)) (node (lf 12819243179) (lf 918844288233209928) (lf 12819243179) (lf 12819243179)) (node (lf 130306155323589) (lf 131954281152576) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241481) (lf 8560145008904202862600) (lf 15638241481) (lf 15638241481))) (node (node (lf 46730922074131) (lf 3375445) (lf 46730922074131) (lf 46730922074131)) (node (lf 101717107957927) (lf 14228258900) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 9371954898024021098554) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 936842191719497770) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269909) (lf 107214597963811) (lf 1269909) (lf 1269909)) (node (lf 12953575611) (lf 102264782405656) (lf 12953575611) (lf 12953575611)) (node (lf 104576584825608356753915930) (lf 122609506451536) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800691) (lf 8707628904894762926116) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 13221568645) (lf 140204578824383) (lf 9002866885365735079978) (lf 13221568645)) (node (lf 31338833158153) (lf 13825761358) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 109962437656616) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 738678308946083848) (lf 7047258181) (lf 7047258181))) (node (node (lf 1216014781350232070) (lf 3227943) (lf 1062963868517138492) (lf 1216014781350232070)) (node (lf 16040583335) (lf 1135030264486920288) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929432590) (lf 123159127523406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 6272631653468280750094) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 3490145) (lf 10268893319) (lf 10268893319)) (node (lf 31339772715033) (lf 918836588229263418) (lf 31339772715033) (lf 31339772715033)) (node (lf 729111) (lf 7600977402648716738632) (lf 729111) (lf 729111)) (node (lf 132507192107217) (lf 855781796473192498) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805829785) (lf 112163273441356) (lf 10805829785) (lf 10805829785)) (node (lf 140200551833759) (lf 9371783742546483036184) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510321749) (lf 1062972118612672548) (lf 6510321749) (lf 6510321749)) (node (lf 17249001705) (lf 8707691955289546227748) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13355835527) (lf 17249050849) (lf 855780690384879664) (lf 13355835527)) (node (lf 128104447402121) (lf 17046683715) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 7600959370658021179432) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 1153011673687425032) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480967) (lf 3359031) (lf 1153051259730493502) (lf 10671480967)) (node (lf 16174686377) (lf 1134990678645768216) (lf 16174686377) (lf 16174686377)) (node (lf 53331750395977) (lf 9371783759039157452854) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 792714902304587796) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 84122774184073) (lf 3244399) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487979) (lf 1008916277358231624) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827015) (lf 8855446074954330406990) (lf 1827015) (lf 1827015)) (node (lf 132506789224625) (lf 1071961175657136190) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123708011454617) (lf 900827138058944536) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744817) (lf 9371954879332323426328) (lf 141300197744817) (lf 141300197744817)) (node (lf 794719) (lf 1062965521945559082) (lf 794719) (lf 794719)) (node (lf 1108019664322756792) (lf 8560226089090658467876) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 84122371432581) (lf 3285391) (lf 8707800048277673082928) (lf 84122371432581)) (node (lf 1400875) (lf 878307492936286266) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 138550679928886) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 8560081958509419560968) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879587985) (lf 3195205) (lf 11879587985) (lf 11879587985)) (node (lf 1089971177395601554) (lf 837761899331797032) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579145) (lf 8855301948771138011194) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541540430) (lf 1071946882005975076) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 68723839311931) (lf 1144037460319125600) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777877) (lf 950352989795991572) (lf 1777877) (lf 1777877)) (node (lf 2007157) (lf 6272640672762163413028) (lf 2007157) (lf 2007157))) (node (node (lf 1026913085091496068) (lf 864780749256523806) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663171) (lf 123155906297886) (lf 1663171) (lf 1663171)) (node (lf 141302345441441) (lf 1004407182454145074) (lf 141302345441441) (lf 141302345441441)) (node (lf 17114816699) (lf 8560118003799113007142) (lf 17114816699) (lf 17114816699)))))) (node (node (node (node (node (lf 155655) (lf 68727329366077) (lf 1062940778772791334) (lf 155655)) (node (lf 10847144912192706764834) (lf 954870333990141982) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 55531042086981) (lf 7084369466302363254814) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 1062965522885083192) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 110512261177481) (lf 3178761) (lf 9003074054247129382960) (lf 110512261177481)) (node (lf 3288686629) (lf 1008913531397734458) (lf 3288686629) (lf 3288686629)) (node (lf 8634004080183119200394) (lf 113262180548666) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282128667113555558440) (lf 7010591485112017682440) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114910844559497) (lf 3408201) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772796967) (lf 954855489643642920) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353737) (lf 8855337977568157040698) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 91270203015206) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1302683) (lf 3359103) (lf 1302683) (lf 1302683)) (node (lf 35738356244511) (lf 6862900447727854010392) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777865) (lf 122606687879206) (lf 1777865) (lf 1777865)) (node (lf 13724936101522781798484) (lf 8707610890496253411364) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 7158066364012550996100) (lf 1153060609204256988) (lf 855777391849996330) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 13087719478) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 7822320294045380313118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1062965524495695952) (lf 1892515) (lf 1892515))) (node (node (lf 1187979) (lf 3473695) (lf 882809985133166652) (lf 1187979)) (node (lf 16040468647) (lf 1144024269602144328) (lf 16040468647) (lf 16040468647)) (node (lf 15906480325) (lf 116561655005256) (lf 15906480325) (lf 15906480325)) (node (lf 132506789159081) (lf 8560226073697495678984) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10268876933) (lf 3359063) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322675) (lf 837769595913191478) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135043605) (lf 9298077853035035983936) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 140748898172970) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302559) (lf 107213659177000) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 116558433779736) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 950356289404665892) (lf 1827019) (lf 1827019)) (node (lf 2023667) (lf 7010555471708161441828) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13221666949) (lf 9445881518900173848766) (lf 8707800044979138199594) (lf 13221666949)) (node (lf 57727649128457) (lf 15033720928) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745221) (lf 131952670539816) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 1044923083607834632) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3244331) (lf 140753058463804) (lf 9731956875)) (node (lf 1071961176731369614) (lf 711652313672171544) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8191291231262545068174) (lf 131955623329876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 8707628892800135020558) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282224791) (lf 3228003) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 1144016569598197818) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 8855365006862502707272) (lf 581655) (lf 581655)) (node (lf 141303419363537) (lf 1062950677867495480) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 106113677910169) (lf 138551552508028) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260913) (lf 9371810764144247308312) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389369933) (lf 1004399485335765034) (lf 8389369933) (lf 8389369933)) (node (lf 17248985273) (lf 1044925280483246116) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 40133852209157) (lf 17248952545) (lf 1071953475719888944) (lf 40133852209157)) (node (lf 128105521160357) (lf 878307492667850806) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 8855355982071061905448) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 1153012773199069192) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956873) (lf 3359035) (lf 8781695128555888640080) (lf 9731956873)) (node (lf 132503030800529) (lf 837756401773658142) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912858317001) (lf 7822320307239519846454) (lf 114912858317001) (lf 114912858317001)) (node (lf 1080994218402152652) (lf 140747420958740) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 101715631349909) (lf 3482023) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911211163) (lf 1080976070419546188) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 1004392885984198664) (lf 2023575) (lf 2023575)) (node (lf 9445818464107209818288) (lf 1044949473497514064) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 352291) (lf 1135014318682636312) (lf 352291) (lf 352291)) (node (lf 141300197630113) (lf 7379454321087469649950) (lf 141300197630113) (lf 141300197630113)) (node (lf 1827023) (lf 1004403883784994864) (lf 1827023) (lf 1827023)) (node (lf 8389615731) (lf 8781713118765142343716) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 1138821) (lf 14020088513050138345532) (lf 6789194546121779052586) (lf 1138821)) (node (lf 12282306727) (lf 1135014319085289502) (lf 12282306727) (lf 12282306727)) (node (lf 97926681115943859833552900) (lf 7822257243650597011486) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 116012436029500) (lf 876647) (lf 876647))) (node (node (lf 7379454313395251101828) (lf 3162383) (lf 1062947375842558002) (lf 7379454313395251101828)) (node (lf 7315218469) (lf 900827140743299136) (lf 7315218469) (lf 7315218469)) (node (lf 100344827939109294114947140) (lf 138550948364346) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 882780298319200264) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3422724115) (lf 3375437) (lf 3422724115) (lf 3422724115)) (node (lf 34638307680295) (lf 1144006673993547816) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906966728) (lf 9298077849736501100602) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114734831) (lf 140748629737510) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671579283) (lf 3473791) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 9371657641756916432920) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007709) (lf 122607895838776) (lf 1007709) (lf 1007709)) (node (lf 139104664576213) (lf 6494019616045590200356) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630585349) (lf 14093884496544902398014) (lf 1062942977796046890) (lf 4630585349)) (node (lf 57727649128487) (lf 13087801408) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 9298086841542593069086) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 140753059340392) (lf 1990851) (lf 1990851))) (node (node (lf 1679505) (lf 3195173) (lf 1098982770468175932) (lf 1679505)) (node (lf 12819194023) (lf 1080976073842098252) (lf 12819194023) (lf 12819194023)) (node (lf 44535523106831) (lf 139651399532616) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449976939) (lf 1153035862943596552) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3359067) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 954863186225037366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 9298113881832055013440) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 882802294725836848) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613777367054) (lf 100066498052150) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911309471) (lf 139648178307096) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056403) (lf 122606552842276) (lf 2056403) (lf 2056403)) (node (lf 17114783987) (lf 8707655926492527198244) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617368583) (lf 141304359002337) (lf 1153051258388316202) (lf 2617368583)) (node (lf 92919941079177) (lf 16107462768) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 8264961092519480180776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 6493992579054663139336) (lf 16443580645) (lf 16443580645))) (node (node (lf 113809185431687) (lf 3178801) (lf 140753461166140) (lf 113809185431687)) (node (lf 4362477609) (lf 837753103238774808) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 138553498501216) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 765699907515662356) (lf 7584194637) (lf 7584194637))) (node (node (lf 31337759285257) (lf 3228009) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526441) (lf 1008911879311720512) (lf 12953526441) (lf 12953526441)) (node (lf 1827033) (lf 9298239987019668127816) (lf 1827033) (lf 1827033)) (node (lf 132507057856721) (lf 127554087092284) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12953329817) (lf 878294296514854936) (lf 12953329817) (lf 12953329817)) (node (lf 1441187619047702584) (lf 8855355973274968883224) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843421) (lf 122606955495466) (lf 1843421) (lf 1843421)) (node (lf 17248887001) (lf 8560145024297365651492) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 79791760605869319544422404) (lf 9482770506746634698944) (lf 8707718983484380266544) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 954870335600754742) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 102266795671606) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 7231889363602151653384) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520417992841) (lf 3375425) (lf 1153052360450097232) (lf 88520417992841)) (node (lf 11289920815357227327522) (lf 927828394321231902) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709085573321) (lf 8265060179407863906358) (lf 123709085573321) (lf 123709085573321)) (node (lf 1957999) (lf 828752502127525924) (lf 1957999) (lf 1957999))) (node (node (lf 119309428072601) (lf 3195253) (lf 119309428072601) (lf 119309428072601)) (node (lf 855786745484361882) (lf 1008919575893114958) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 5973385289) (lf 116007604027400) (lf 5973385289) (lf 5973385289)) (node (lf 7852679219) (lf 140751448309840) (lf 7852679219) (lf 7852679219))) (node (node (lf 1400995) (lf 10940039198) (lf 1400995) (lf 1400995)) (node (lf 1153027620231053472) (lf 100066161770526) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332555800657) (lf 950373882396278832) (lf 53332555800657) (lf 53332555800657)) (node (lf 8523833403) (lf 765703200144965670) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1138823) (lf 139105067245805) (lf 7674638261661448142890) (lf 1138823)) (node (lf 12282290311) (lf 878301994170105896) (lf 12282290311) (lf 12282290311)) (node (lf 125908377215173) (lf 9371783745845017919518) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 129757338239036) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3293461) (lf 1044936275599523896) (lf 1138699)) (node (lf 7315365937) (lf 1080971125838446656) (lf 7315365937) (lf 7315365937)) (node (lf 14027432139) (lf 113262583201856) (lf 14027432139) (lf 14027432139)) (node (lf 128108608430249) (lf 140746615652360) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013756563) (lf 3457359) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 13422952520) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855446076609906933904) (lf 9298113878533520130106) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718439) (lf 93469226270762) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627467) (lf 107212987195422) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672799) (lf 7822176175558769311768) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007691) (lf 116011228725310) (lf 1007691) (lf 1007691)) (node (lf 139104664461525) (lf 7231889378995314442276) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1122437) (lf 141304358985975) (lf 7231979454286396899370) (lf 1122437)) (node (lf 31339370061861) (lf 13690830883) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893165191) (lf 100066832859176) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 140753462091886) (lf 1876069) (lf 1876069))) (node (node (lf 43432789794827) (lf 3326245) (lf 1062957271447273532) (lf 43432789794827)) (node (lf 16040583339) (lf 1080980471888609364) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644900102929465414) (lf 131955086458956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 87970460172302) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691241495) (lf 3408225) (lf 3691241495) (lf 3691241495)) (node (lf 1515577) (lf 1144014370574942262) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 9298239982621621616704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510795824) (lf 1071953479075741744) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8191210140627843104910) (lf 107215269789760) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551866527) (lf 7379535382582227583000) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 1004417077119418404) (lf 2056347) (lf 2056347)) (node (lf 16577781943) (lf 7010591500505180471332) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 17249067201) (lf 8560118009296671146032) (lf 11208302727)) (node (lf 128104984289447) (lf 16913031292) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 8855301938875533361192) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 7674584199774221926408) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480971) (lf 3227955) (lf 1153029269497610302) (lf 10671480971)) (node (lf 1369155863667154984) (lf 927825095786348568) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53331750412361) (lf 139654889193596) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 8707601874500905631764) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10330573028832560988180) (lf 3195245) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1531963) (lf 918844284810657864) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 9298167931624653324364) (lf 1728711) (lf 1728711)) (node (lf 132507057660081) (lf 17181179964) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15101075617) (lf 878301993096364056) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389105) (lf 9371900836136794882072) (lf 106115691389105) (lf 106115691389105)) (node (lf 16980353229) (lf 950373881993625642) (lf 16980353229) (lf 16980353229)) (node (lf 1153056760913527000) (lf 7674728330355460833316) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 92919001325703) (lf 3227907) (lf 8707746005082144538672) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 1135014320695902262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 116560447045686) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 792708305234821128) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805715081) (lf 3522881) (lf 10805715081) (lf 10805715081)) (node (lf 133603213631667) (lf 1144001176435408926) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573265) (lf 7527136375461634375738) (lf 123709085573265) (lf 123709085573265)) (node (lf 13503584177088541573222) (lf 936838893184614436) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126002723126591642) (lf 1080980468466057300) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973286937) (lf 1004417075240370184) (lf 5973286937) (lf 5973286937)) (node (lf 16577880243) (lf 1099008062188847212) (lf 16577880243) (lf 16577880243))) (node (node (lf 10773348921001831055364) (lf 878301993499017246) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 112160789856286) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 1062972119417978928) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16980598971) (lf 8707655927592038826022) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1204363) (lf 1153060609606975724) (lf 9002803834970951778346) (lf 1204363)) (node (lf 8486322021408760414342) (lf 918841537642201128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172896167502018) (lf 8855301933377975222302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 17180647484) (lf 1876131) (lf 1876131))) (node (node (lf 1400971) (lf 3522841) (lf 8707800052675719594040) (lf 1400971)) (node (lf 11879669903) (lf 927851487487967304) (lf 11879669903) (lf 11879669903)) (node (lf 14027432133) (lf 138551351017536) (lf 14027432133) (lf 14027432133)) (node (lf 15638241449) (lf 8707718961494147710984) (lf 15638241449) (lf 15638241449))) (node (node (lf 46730922074117) (lf 3391829) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015777091751) (lf 15033565280) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 9372026955618059157562) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 1044928582776586282) (lf 1974385) (lf 1974385))) (node (node (lf 1319061) (lf 139651063988259) (lf 1319061) (lf 1319061)) (node (lf 106115691405471) (lf 105563317338136) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810643) (lf 129756533358700) (lf 1810643) (lf 1810643)) (node (lf 7986896951) (lf 8781415881189735350308) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1220741) (lf 140204310388927) (lf 7674728333653995716650) (lf 1220741)) (node (lf 57728185999397) (lf 13826023502) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453701) (lf 112161460944936) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 765699906710355976) (lf 7047258149) (lf 7047258149))) (node (node (lf 1216014782356905994) (lf 3260711) (lf 1071971067906097212) (lf 1216014782356905994)) (node (lf 16040583311) (lf 1144037463741677664) (lf 16040583311) (lf 16040583311)) (node (lf 131405666967755) (lf 131955220676686) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 738668408241160206) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282175639) (lf 3514795) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 927843787484020794) (lf 35737953443865) (lf 35737953443865)) (node (lf 974931) (lf 8265060189303468556360) (lf 974931) (lf 974931)) (node (lf 132507192107185) (lf 936846589766008882) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805829777) (lf 113260637585486) (lf 10805829777) (lf 10805829777)) (node (lf 17114325151) (lf 7600923333064909127704) (lf 17114325151) (lf 17114325151)) (node (lf 6510321741) (lf 140751649669156) (lf 6510321741) (lf 6510321741)) (node (lf 17249001657) (lf 1153022670682914852) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11208417415) (lf 17249050817) (lf 882802288551755824) (lf 11208417415)) (node (lf 101716705222821) (lf 17047249022) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455598217) (lf 8265042157312772997160) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 6494001586253917896712) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955783) (lf 3424567) (lf 1153052359242137662) (lf 113810124955783)) (node (lf 12953460881) (lf 1143997877900525592) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 8265006136212335362102) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091597) (lf 8707655917696434176020) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576115755) (lf 1080973871396290632) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023647) (lf 9298167932724164952142) (lf 2023647) (lf 2023647)) (node (lf 141303419117745) (lf 140750240350270) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 8265006124671624741008) (lf 918841536568459288) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197744801) (lf 9298239960631389061144) (lf 141300197744801) (lf 141300197744801)) (node (lf 778319) (lf 1071972721200316458) (lf 778319) (lf 778319)) (node (lf 1153056760108089528) (lf 8707800041680603316260) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 92918464454789) (lf 3293443) (lf 8781587024572645507120) (lf 92918464454789)) (node (lf 10994736881380117200906) (lf 900827140340645946) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13758980235) (lf 139650191573046) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 8707655911099364409352) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 3227973) (lf 14027071633) (lf 14027071633)) (node (lf 1089973376418857106) (lf 864783497096069160) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912724066449) (lf 9298023806540972556346) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503584176538450182222) (lf 140748495519780) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 1135039057157390448) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 116008409333780) (lf 14564368537) (lf 14564368537)) (node (lf 68727329415253) (lf 6494001601647080685604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1026913085091496068) (lf 878307491057238046) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1613893) (lf 131951999451166) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 116010825252920) (lf 141302345375905) (lf 141302345375905)) (node (lf 16846315707) (lf 8707691956389057855526) (lf 16846315707) (lf 16846315707)))))) (node (node (node (node (node (lf 548883) (lf 14020088513050675347548) (lf 140748628918310) (lf 548883)) (node (lf 10847144904496058220550) (lf 1008913529518686238) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 46734412128261) (lf 9371765731446508404766) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397715736690848) (lf 116011227922492) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 110512261243017) (lf 3211529) (lf 1153051258790969392) (lf 110512261243017)) (node (lf 4094042155) (lf 1080971125435793466) (lf 4094042155) (lf 4094042155)) (node (lf 1679437) (lf 116560715481146) (lf 1679437) (lf 1679437)) (node (lf 13282160193960348811304) (lf 7674674271766769500168) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 114910844690577) (lf 3424585) (lf 114910844690577) (lf 114910844690577)) (node (lf 34638441930791) (lf 1008898685172187176) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085524113) (lf 9298059835337991585850) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192058063) (lf 936839992696242214) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 69823350956091) (lf 7084261376612771282968) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564270233) (lf 116009886548010) (lf 14564270233) (lf 14564270233)) (node (lf 1675407238955302996) (lf 8781397866791225835556) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 1089541) (lf 2089087) (lf 882798990016872490) (lf 1089541)) (node (lf 57727112241189) (lf 12483584058) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 8855337962174994251806) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 140751650029648) (lf 1990891) (lf 1990891))) (node (node (lf 13758505099) (lf 3490079) (lf 936853181466918972) (lf 13758505099)) (node (lf 12819243151) (lf 927853686511222860) (lf 12819243151) (lf 12819243151)) (node (lf 15906611405) (lf 123158724870216) (lf 15906611405) (lf 15906611405)) (node (lf 15638012073) (lf 8707800026287440527368) (lf 15638012073) (lf 15638012073))) (node (node (lf 14295441557) (lf 3408215) (lf 14295441557) (lf 14295441557)) (node (lf 135801968418983) (lf 864791193677463606) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 9371864829330008408128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 828759099197292592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10551960965571011592206) (lf 1335440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 123155503644696) (lf 17114341567) (lf 17114341567)) (node (lf 2056415) (lf 1004399484933111844) (lf 2056415) (lf 2056415)) (node (lf 2089207) (lf 7231916400593078714404) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13221798021) (lf 9408965512754617893054) (lf 1153035865225297962) (lf 13221798021)) (node (lf 57728185999369) (lf 15033172035) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 138549740404776) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 1062937482117349384) (lf 7852564517) (lf 7852564517))) (node (node (lf 113809185431691) (lf 3260715) (lf 1071986461069115452) (lf 113809185431691)) (node (lf 1071961176731336846) (lf 756688309945958424) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297806) (lf 138552693194836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 792711603769704462) (lf 1941613) (lf 1941613))) (node (node (lf 12282159239) (lf 3309923) (lf 12282159239) (lf 12282159239)) (node (lf 101717107875993) (lf 900825488254632000) (lf 101717107875993) (lf 101717107875993)) (node (lf 974871) (lf 9298113886230101524552) (lf 974871) (lf 974871)) (node (lf 141303419363505) (lf 104464342564924) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 123705863954585) (lf 139648916652158) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356228145) (lf 7822320290746845429784) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 950357389318963242) (lf 15101305045) (lf 15101305045)) (node (lf 16443580633) (lf 1062939679261163556) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 40134926082057) (lf 17248952513) (lf 1098975073886765104) (lf 40134926082057)) (node (lf 128104447385737) (lf 900819991971561526) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 7822347321140702724136) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 6494019600652427411464) (lf 7449927719) (lf 7449927719))) (node (node (lf 10805715087) (lf 3391803) (lf 1153049061915164752) (lf 10805715087)) (node (lf 132504104607889) (lf 864777999537930270) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573325) (lf 8265042165009354391606) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135039063399416012) (lf 747687708834709540) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 101715094446217) (lf 3506545) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001528610987) (lf 1135019265948090444) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 950352988990685192) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464106941382832) (lf 1062963872007028816) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 417827) (lf 1144021517937393688) (lf 417827) (lf 417827)) (node (lf 869299194036617376) (lf 7600815249972386922526) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2089183) (lf 116010288382000) (lf 2089183) (lf 2089183)) (node (lf 8389615723) (lf 9003074047650059616292) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1204357) (lf 14020088509751603462204) (lf 792726996932493354) (lf 1204357)) (node (lf 11342766215) (lf 1144021518340046878) (lf 11342766215) (lf 11342766215)) (node (lf 117111747322053) (lf 8264979101420431556638) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 122609505796156) (lf 942183) (lf 942183))) (node (node (lf 7379454317793297612932) (lf 3244303) (lf 140749434224690) (lf 7379454317793297612932)) (node (lf 7315365931) (lf 918841539252813888) (lf 7315365931) (lf 7315365931)) (node (lf 12249052440094493458500) (lf 139650460008506) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132506789404841) (lf 936823494652952584) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10134659219) (lf 3391821) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 12214992950) (lf 34638307581975) (lf 34638307581975)) (node (lf 8265082710607389065360) (lf 9371864826031473524794) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194319) (lf 792727003643379754) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671579275) (lf 3506559) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148511) (lf 92369177608216) (lf 34638576148511) (lf 34638576148511)) (node (lf 761883) (lf 10738098236) (lf 761883) (lf 761883)) (node (lf 16980549861) (lf 6789167521225479897124) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483200005) (lf 14093884496544365527102) (lf 1071950177185005610) (lf 2483200005)) (node (lf 31338833174537) (lf 13422362659) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503794375) (lf 9371954882630858309662) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1099008065611399276) (lf 1990819) (lf 1990819))) (node (node (lf 1679493) (lf 3227941) (lf 140750239547452) (lf 1679493)) (node (lf 11476983951) (lf 1135019269370642508) (lf 11476983951) (lf 11476983951)) (node (lf 61028331806735) (lf 113263388508236) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742763) (lf 8707908112678497615880) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080579607) (lf 3391835) (lf 2080579607) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 1008906381753581622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406084) (lf 8855446067257749012544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722499121) (lf 936845490254381104) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86441664369572064459407374) (lf 107214598701110) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551866551) (lf 8264961083723387158552) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728667) (lf 950363985986175012) (lf 1728667) (lf 1728667)) (node (lf 16577880247) (lf 8781442902787499622436) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4765048839) (lf 141304359002305) (lf 828759092486406192) (lf 4765048839)) (node (lf 128104447402149) (lf 16107044931) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 7084387486198430908456) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 738665109706276872) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671497359) (lf 3309873) (lf 140753863868476) (lf 10671497359)) (node (lf 7583703081) (lf 864774701003046936) (lf 7583703081) (lf 7583703081)) (node (lf 44535523156041) (lf 139653010145376) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389501005) (lf 87970862825492) (lf 8389501005) (lf 8389501005))) (node (node (lf 48932092846101) (lf 3309929) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526425) (lf 1080969473349779520) (lf 12953526425) (lf 12953526425)) (node (lf 1777863) (lf 8265069198701746569292) (lf 1777863) (lf 1777863)) (node (lf 132507057856689) (lf 129753110380604) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15100813465) (lf 10200834072) (lf 15100813465) (lf 15100813465)) (node (lf 1441187619047702576) (lf 9298077831044803428376) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832804045) (lf 950363986388828202) (lf 14832804045) (lf 14832804045)) (node (lf 17248886969) (lf 8707718976887310499876) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 1153025970023153712) (lf 84122371432583)) (node (lf 6789194545579406164104) (lf 1008913531129298998) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262138234951729288) (lf 105565330604086) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 7674611221371986198536) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 3408193) (lf 8781713156148537688168) (lf 114908697059465)) (node (lf 11289920813158002606098) (lf 1008893187614048286) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178595529) (lf 8265096208204882935862) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574799) (lf 90170691387428) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119309428007049) (lf 3228021) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372998078634) (lf 1080977169931173966) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385241) (lf 936823494854443016) (lf 5973385241) (lf 5973385241)) (node (lf 111830139851395719213236274) (lf 1062977066146562152) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1466531) (lf 10603749406) (lf 1466531) (lf 1466531)) (node (lf 9445602264933327044768) (lf 102265185058846) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12986944728738600517712) (lf 1004417077924724784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 6789194543922755797030) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1204359) (lf 141304224719085) (lf 8560081977201117233194) (lf 1204359)) (node (lf 15503646887) (lf 878304193193394216) (lf 15503646887) (lf 15503646887)) (node (lf 117111478853765) (lf 7379562407478526738462) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 134154579509308) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 3375385) (lf 1062950674377441336) (lf 2885804043)) (node (lf 7315365925) (lf 1135012670153392192) (lf 7315365925) (lf 7315365925)) (node (lf 13758980293) (lf 116561118134336) (lf 13758980293) (lf 13758980293)) (node (lf 16175145189) (lf 7231979435594699227144) (lf 16175145189) (lf 16175145189))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 13691387980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609772716176) (lf 9371900854828492554298) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040911055) (lf 855777398426681386) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805797013) (lf 107213658325027) (lf 10805797013) (lf 10805797013)) (node (lf 11732696719070832541726) (lf 8264898033328603856920) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 614427) (lf 122608298491966) (lf 614427) (lf 614427)) (node (lf 1135041812513980628) (lf 7674611236765148987428) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 10000343173) (lf 141304358985967) (lf 8560145027595900534826) (lf 10000343173)) (node (lf 26940786647049) (lf 13691543628) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777927) (lf 102265856147496) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 7674485120582419595272) (lf 7315726437) (lf 7315726437))) (node (node (lf 43432789794823) (lf 3162407) (lf 140750642249788) (lf 43432789794823)) (node (lf 16040419471) (lf 1135023667417153620) (lf 16040419471) (lf 16040419471)) (node (lf 100948774286038799349235726) (lf 138552156323916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 936836692953399310) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268893331) (lf 3440993) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 864793392700719162) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 9372026958916594040896) (lf 729159) (lf 729159)) (node (lf 132507192107241) (lf 140749300826160) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140627843072142) (lf 109962102702152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292319) (lf 7822257240352062128152) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956932425629850) (lf 1044957720103157796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249001717) (lf 7674674287159932289060) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13355786375) (lf 141304358904033) (lf 8707691961886615994416) (lf 13355786375)) (node (lf 101716168335497) (lf 17046683683) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 9298023796645367906344) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 8560027915313891016712) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124955787) (lf 3277107) (lf 8560226103384309628990) (lf 113810124955787)) (node (lf 12953460905) (lf 954846693550620696) (lf 12953460905) (lf 12953460905)) (node (lf 62127843434569) (lf 7084387493895012302902) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639757) (lf 765693304540315668) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330573028832560988168) (lf 3162479) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638710399027) (lf 927851484065415240) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 9371954907919625748556) (lf 2023635) (lf 2023635)) (node (lf 141303419314385) (lf 936853186835775550) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 106113677861009) (lf 878304192119652376) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691389089) (lf 8855446045267516456984) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810637) (lf 1004417077522071594) (lf 1810637) (lf 1810637)) (node (lf 1153056760913526968) (lf 8560172045895129923620) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 1153029268558086192) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 1144021519950659638) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302231115) (lf 123157516910646) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 7231916385199915925512) (lf 16577781927) (lf 16577781927))) (node (node (lf 11879456905) (lf 3547567) (lf 11879456905) (lf 11879456905)) (node (lf 837769598262853778) (lf 11275468840) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178595473) (lf 7600923351756606799930) (lf 132505178595473) (lf 132505178595473)) (node (lf 13503521126143666995278) (lf 1044925284241702948) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227823600260169882) (lf 1080987065535823968) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 1062965519663857672) (lf 15101272277) (lf 15101272277)) (node (lf 16846315699) (lf 140753327358060) (lf 16846315699) (lf 16846315699))) (node (node (lf 92370051022980) (lf 837759151492251678) (lf 92370051022980) (lf 92370051022980)) (node (lf 1614019) (lf 113260301500446) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 140751649767472) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114816755) (lf 1153018272770555942) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1335435) (lf 1153060609606975708) (lf 1153018273038991402) (lf 1335435)) (node (lf 1384489) (lf 954870334661230632) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 9298023791147809767454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 17181696060) (lf 1925351) (lf 1925351))) (node (node (lf 1663115) (lf 3359007) (lf 1153035866164822072) (lf 1663115)) (node (lf 16040468651) (lf 954873085252239432) (lf 16040468651) (lf 16040468651)) (node (lf 14832771277) (lf 139650862661696) (lf 14832771277) (lf 14832771277)) (node (lf 128108474212521) (lf 1153025967338799112) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1243039678052057092) (lf 3424597) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107859607) (lf 16107307120) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990867) (lf 7822320312737077985344) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 1062942981286101034) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1810593) (lf 107212585435160) (lf 1810593) (lf 1810593)) (node (lf 140200686117051) (lf 109961363914776) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810635) (lf 17181696160) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 1153014974101405732) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1351813) (lf 9445881521099734106334) (lf 8560172049193664806954) (lf 1351813)) (node (lf 57727112224777) (lf 14228414548) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 113260972589096) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 792721504474628104) (lf 7852630117) (lf 7852630117))) (node (node (lf 1216014782356905990) (lf 3309863) (lf 140751447654460) (lf 1216014782356905990)) (node (lf 855780697633505422) (lf 1135039060579942512) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858300559) (lf 138552290541646) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 8560027918612425900046) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546515) (lf 3539297) (lf 10671546515) (lf 10671546515)) (node (lf 1405158271937331240) (lf 1008908580776837178) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 679959) (lf 8855355999663247949896) (lf 679959) (lf 679959)) (node (lf 141303419363561) (lf 101165807665208) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12953329823) (lf 123158389719136) (lf 12953329823) (lf 12953329823)) (node (lf 9371810785588751548574) (lf 7822284261949826400280) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8389402717) (lf 140752454975524) (lf 8389402717) (lf 8389402717)) (node (lf 16577798329) (lf 855774093315112996) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13356032135) (lf 141304224686305) (lf 936845484885508144) (lf 13356032135)) (node (lf 97318121808009) (lf 837769597188259894) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 8855337967672552390696) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 747672308961034248) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13892706439) (lf 3506487) (lf 8707800059272789360708) (lf 13892706439)) (node (lf 16174817457) (lf 756691608480841758) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 9298023804341949300790) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590605) (lf 1153018271562596372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88520954929289) (lf 3342703) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550665754) (lf 1135017066924834888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 9371954912317672259668) (lf 1826967) (lf 1826967)) (node (lf 9445818464107210014928) (lf 936856485370658884) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1335331) (lf 954870333587488792) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 9372026936926361485336) (lf 106115288670369) (lf 106115288670369)) (node (lf 1040479) (lf 1098994318964588586) (lf 1040479) (lf 1040479)) (node (lf 1153055660596461752) (lf 1153035864822644772) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 110511187370117) (lf 3318163) (lf 8707908134668730171440) (lf 110511187370117)) (node (lf 12550758539) (lf 918841538850160698) (lf 12550758539) (lf 12550758539)) (node (lf 15772278987) (lf 105565599039546) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 1153018270757289992) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14027202705) (lf 3260741) (lf 14027202705) (lf 14027202705)) (node (lf 8929061901273685835922) (lf 900812294115098664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353741) (lf 9371810782835944980538) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735787) (lf 765703206855852070) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080595987) (lf 3391869) (lf 2080595987) (lf 2080595987)) (node (lf 8389140541) (lf 1144046256412147824) (lf 8389140541) (lf 8389140541)) (node (lf 15101272265) (lf 1062965520469164052) (lf 15101272265) (lf 15101272265)) (node (lf 68727329300565) (lf 6789149506826970382372) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 125355399856260) (lf 900809546275553310) (lf 125355399856260) (lf 125355399856260)) (node (lf 46734412161093) (lf 138549069316126) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 122607895019576) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 16846250171) (lf 1153022670817132582) (lf 16846250171) (lf 16846250171)))))))
set_option maxRecDepth 524288 in
private def p32247 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa74754830b1c6e199c372804d0c96082c75288b7044e46d64bc88ab03e946860fc91a11ca946ce0fc828b1ca946c6306820a822b07e472a81151d4e46a614b8e8e822b467c08a818b235146be0f7877305f5045608a81ef0eee0bea8d4cd711aea469c8d44901926224028d6d17b115546ae0f7861905f546a608a919103de0bec30c862706161b9208ac01d001e04540888e8f233e46440fc8e551ae235d414582971cde3a9c1b591a7016203ec17081a30bb21b9a8d3c499094e16da8d2c2510439468e24b85b6a33f07e472a81ef233e39bc8d0c28b1d1d467e74781f91caa0a5c753919d813a1ae4141519b886200928ccc3f50a4a102a8cbc7d30acd46561c2838317d9464e0fc8e550c8e3aac0fc8e550c7a14b63e48ea4884b194c0fc8e55004e00cc0178ea11c720fdc2968424a32307e472a8e799cf20a44747518f8c9a1aa28c6c7370d51462e3e48e86a277017c10e47df808a44ea3ebc7d70aa21f7a4a6c975129906560ca8193004921be43788b6a313194421f486f90de238419f51878baa207a8c2c6b11d5121c643880089107195c37141f983f239e4441843ea307078c18382050406199c0268ea9056e38da6b7c7270d0125ce6b782d491a30fdc212c4a5084922761fa86450a4a1032441c6571d4e0a54747487f92f22342412c1570f0b220c44e411f8f0a047c43f897283fb07a432881fc903b20742d08824a30307a40fe405b80b6159a4b8c3f7084923fe47f895d12e145fe32d917d83d200fc0fe515783d2455a8b0c11122c145ee4bc88b6a2f33a943e08eac90ef21dc45d51778dc245d635a8d738d6e16da6b7c8b712f2233210dc633004a086c31980250f6a25b60a3833083ff07a432d877303fe003c17d48c39172224e4bd88c283f307e4440c24903ef07a401f81f690f721ec46b487383160dc237ec1e903fd10fe0f4843e83f307e4755844583d2196c21fc03f03fd0c2e3a98eac861323444bc88e083f339840f4889306123a9413081f88613457c74383071d323a3c0f1866504620c2440188051d4e3ab432b87530dc61aac35c8e6f054e38dc04b9155117221cc461837d04f90c268af8e870462199431c91691c7225b4342843b22ea1e1c4b5886f116e457c743863922d238e4118866512da1a1421d91750f0e25c443d88ff0d020c2c18483070ef635cc6b791770ed63a841fa8031088a10fc206854912522204489898b0dfa1b34753476b87ee011c32e84208dfb255c4a0871d0cca18e40f18d730cae1b9435586b30d72184c7548e6f0ed6455441686fd08ee12da8bbd1691c72121c8bb8ea107ea00c42065177a2d235c41fb80470cba45ec21151758a461494750913787ee011c32e842292db18e48b48e3903d2252c439896d0f0e14947508047226d224e73081e322d238e48bb821f04c23a9431c86651126148c2928ea107ee011c32e842308761a148ba8948912739848bb82611d4a199431c821f0ef645a471c8d7122f23a841fb80470cba224c342843b084610848bdc5cf0af614ca449c1e31292252c4378873116e224c239800122f545e68bb82611d4a199431c821f03c645a471c803122f21c743408949129621bc43988b7112611cc8bdc005023d45e68b48e39006245dc1308ea50cca087c0f1917507ea18e447c894912d610343408787090e1b24401917aa2ef45a471c915f1d0e07ec75083f50c8a00c429291731d4a199411891770f0e200c8bc88b710de23e44a4840d0d02121c38e86c922f71b9c75351799d0e08c4332889583c6081243fc87f112945de118866503c625ac8bac86f116e08128b9c1e903f319440fc51718ba614d28b7c8b922db25ec469516b81f6390a8b4c19d1c85459e2a98330a2cb15e48b1c5d30a6523f64ba88fca2c31dcc17e515f807e457612e915b83d207da0fdc1e9008e19740fd48af92ea22ba8acc6c301460a0a8abc65b0ee60bf400781fe8dd7171c2bb86008dcf1b9c30b86eaa2ab07940268206a2a7261c44f514fa2a6453c26e84cf16dd454e8a78b5d09a62d5a8a8c1ef030e062c17e514f96c22d9426b8b54a29b012c33282068bf7028c2db45f98bc617ec2fc883f0b62130a484c9651211452e2f1857f0a0e1802064c0c9228945262f1858110ca180a8a3c5e309ce11e42625145830a06c288fc5e5223d450e8a187310e5e42828a1d0550e56415a8a0d1350e3544fe3ff87fd0c6544f60c7802488e71994104446d88e6153c236513b87ee14b432c8424a27307a489bc65d03fd44d635e86bb0b6d44ce23f85b70d76132a898c58702ed44be0c38189004944b62c38178a25724d4344c98112391a1e34486090d0d44a64c08934a24f11dc24751258902132a891c1e903d609d22a0c5470a8220b2890c5e5085a11e427284c4a23f10b4264511d8ff6210a88dc5e309f217242ff51198fea208a88bc479095144562f387b30ff6211c889c2b706e5444644f8987112d443e1a5858902f10dbe416817b914e24f44c7417182f6154c0b8436d86de16d41b6510d8cc61ac437b510b827e06340dc51098c3e1854883c0ad0dc9441636b86df0c65440e0c881b2a20315842a8808708dd43fe0dd90f6a1fb0e2487a50fb8e4a1c8486050f98bb615ac2dd85f2a1ef06140d950f5826a06a22f7c5730bdd026e04d809f0b6d43ce3158617008607fa878c11105f5) (ReplayFast.packedGroup 6 0xe549095243905a46fc2f952418a16181291fc8630b96180a919c5e3038248ca8d2d13f2349473e0c291cea47b147c2db51a587560dc41b982f5234948ee33886a8a473026c012523780de48d60529178a46705141db90f6a4631fc440f522f89ee1322916c7ab0fb148ae3f191a889ff172427f85fea4531a5c31992278da61fcc40d51038bd2440a909c7e3242643d2881c39d220514ce2e88532a3bf23b44798987127a227c49d91df0351465e8cb812f127e06a4454c8f7115148963d5922387560cb2910c5c90a02180290fc0830d5148762da881e91bb25dc46e521b926e48664bb889aa42f1ea43d28632a42b17349004e87930e3a1a909c17b235148462ec920e91ab23540d451c5a38a0f324bfc98112fe2032907c7f5103d483647688f3130e24f444f893b0352163c2f95191871646448db48c7918e26124b7c97512dd43fe2f48139076243fa45dc5e9076222ea8e8d1d1113d482e2b985db030644440d452098ff21fdc31952078c961aa28b8c51b22e1229e45391c5079d48162f387fb076a211a901c51b0b9e14ca900c51b0a6547fe207852ea3fb04d475551fb8b7e176c476893312fa0f3c2fa872f101947e632586e2a3ef3d041e48f2aa3eb05148f151f3823205528f8c51b0a5d47be49e893aa3db176440d51eb83a6180a8f4c6b30e6e009a8f3c11105ed44468888154a3cb04bc75551e3837a43da049c5e7077a1c3442240918122002c04951e18b96207a71bc6971c6d4636335864b2319477e29d85f2a3bb1e2c3c991db8e221c5431951d98e1a20fa8eac8510f4e179c3c4878f0fde47528ebc7e906f6202a8eac83f0dff1bfc3828632a3a716240ba51cd8bbe47328e8c98712653a1e2ef8e86a39f17a41d18145036547362f98933130e3a1e44f89851d0d35d62c48d749d4b177c75240c9828603228e5c18f018606c28e4c1cf0b9a068a8e3d0f9079a24ec8e2c93d11e5235e2f181cf11ad470e2c286a10fb924762f18581123947063f190f9235246fe49991bd930e26128ddc6a10ed146e62ea86dd104146de2ef87a1071620b28dac93321f146ce1f687c507cd46c609381a2a353177c3d08395105946961408632a3430eb40a29102923b075448e519f87420cb28cbc5730be5464e4169191930a462e4c388ed079946161c685e11d4b16fc4628ea512fe14e44c089350be545e60928121004945be2f188d6a2d710b4238513b9c72202a894c98112fd3aae2f08385030606a248ec5cd10d2180a482c91d1302241248fc977123d3aa628c856b0a5644ac87c4ea58bbe1f8c462882d12fe26044c44ea1923a260444c4e878352151c4164e818766210273cc7fb0f4e179c42a839f1081235e2c088d69cc304e40ba4e39a25225fa71bc7a70bce1a2c31987f90dfe20fa6bac13d02e935c628d8793226a18ca4a2c7890f1e18ca471c93d114d235e2e5885b0c0523561e688d3913e231e4c388ec918b1f8c40548bb8272440a241c4830b6d1bae2f186ea916f15ec3ec48b18af2174c29846778b9e103c298466180d6184645b8979110914b633c86770acd11ce3fd84258f662102185c1eb0cf244ea003c1f91caa001c73c40278c961b92003c30b1d32009c74088b1004e3a042128eab0eda07e472a864706163a640f08d711aea14b473786111cc207ac15282a308e63aa471b809704fa23144ba88d5128a0bb417883010606001c74386130cc2198c8d28ea500be01743df91968c2314b473780271d021094755876d03f239541858e9903c20c3417688d712ba22f446386111c6e0aac75486b10cce238a308c097009a46c413e452d804e3a042128eab0eda07e472a830b1d32078414e8299053e38dc7308ea9061a013433382ed22de082a212c1f91caa14b4212863d22f114b62968ea9053e4684737452d804e3a041858e99116207e472a81e108e6398430680271d020c2c74c830d0d6239bc14e8e37009a082c45c897b11a61844176447385320a948c28e6e884b0c2c74c80271d021094239830d0606398474382a51d52198c296447386163a640138e8103f239540f084731d520a7c15282ab1cde398471b835d0cca013404b8ea504fa23144ba88bb0406088c8c544738c1e0c2c74c80271d0207e472a81e10cce398414c82a31cde38dc1ae809704fa23144ba88d505d9109621284731d4d22c61ab8e8e88e707e48d48e54884b10944588ea508e63a3a0fac1e103e911ce1858e99004e3a040fc8e5503c20a2c737829d053238dc730804d061a089c23991ad03e922c6212830b1d32009c74081f91caa07843a78e8f051639bc14e82991c6e3984026830d041622dc4bc88ab03ea45ac458821f05d1238e105800304f90c2e747830b236639ba185c1f91caa0a6c73c4027804e464208ac3070cce38e2050c0a10b6d009e8cf81f91caa35c46ba818b1d1e0a5c1458ea71cde0dac8d3916b022a3a1c0fc8e5503c20274058802700823a8432482990616398445b8223236923862c285669163390c1f28eac840b078447088e312f2257445b88b1040a080c304800103e945860f791608bf3153c2a885f8a3071eac8b4c5850d4e1f6a71cc1e104460812185c1f91caa0a6414d8e611d32088c8c141159d1e045418d8e61233e0c048c881f91caa07846b88d7522d238e401791a11cde0da41b59193052e3a9c8d386b9053e)) (q (ReplayFast.packedGroup 6 0x4b76106833092db084c4b652db841a09da96cc6bf05054b0e38592bd8fde20fa955c477096949be2b087daa45f47c4906c045084147ae1068328a3bf1bbc25a514d8c9e107289cc7ab0fb544ce2168468a22b0cec95e4ea9806e00ec2984e3780ae159a6b8c41923e1261e2e385fe82830504012498182b224324bdc803255514be3c58d70834f17740d341c38a3614ba061c1c3018525e60de92c292ef176c90649758bb6477a4b4c8511c6d257e2dd8ea892bb17948994957807e44e24aac3ab222925462f2922e928f216493749438bc647aa49ec233229906ae2f081aa8407078c10145f78bb617da177c1e705dd0bb60f382ec85e3079c178420783c6081a105c1e3041509f60f2827c88130fd4204440b87ea102a206c3f5081912de2ee84b68a57146429545278a32149a2fac5db0be920b62ef882c835f17840d741ad8bc206b2417c5df105d20ae2ef882a9067177c41944bb8bba12ea25ac5dd096912e62ee84b8924f24f4493487592ea21d2495c97b125521c64bd887091f725ec47d48ad92f622b24a0c97b12a915264bb85488edf26043b74929930224a2487c981121d166e4c3859a91cb261c47248eb91d6257a498c8eb12a1240e4758902923324c448c489192622242444c931111123a64ae88e88c2725e4309492f92f2255a446c97911191dbe4b4876e8c272504309492d928e184a495c9430c25166e496859a925324bc2cd454992521522493c92b0a9121e64938548801321e4004487590ea0022931c7ed0306498a96bc6650413078c10452d5826a06a62f081a8a5a715cc2f8c5db0be147fe2bc85cf23fd4a0e0c281bb027206ca418c5df106143f62f090fca443178c910523f8b124a0a6bac34b1ae9479e0f791e69163146c45851838bc648fa44ec031113945161a49182819317a406451258bd2451288ec5e7223939562f29124883b0fdc20e442387ee108a3bcc51f0ef1045e2908116843b07ac10e46058bc61812301c5e30c0518062f186008bff178c2ff45358a3614d2298c51b0a6112161fd8484883f0fdc20f442187ee1082262c5e50989181e2f1860688730fe421c428383da0a0a263c5e5098d130e2f284c28993179426444cb8bca132a423c5e7108d20fe2f3883e9087179c42141f983f2395217ec1ef05f90bfe0f782fe85f707bc17d42f783de0bda17cc1ef05f143c60f790f0a21f04f488741b78bd206da87bc5e921ed06ce2f481b2836b17a40da48418bce2102422c5e7108913e62bf84f8a4c30eb493051cf837e473a936c7ef24d946760f6919ca2b307b48ac511b8afe446a885c5e922154b460e580ab014a4b3e0129179026e05ca920c5cd0bc6074c92052298fb21f5c93887a524514b362c286a10fb54b2e0a283b7037317a40dc52c98af61e443ec51e38bd205141db91e2a58f17a48f152c5885e159a961c5e9019202940728025027e45120d3c1a70b2e12da960c47709194afe00b812aa57b04c42f7c5730bb6055c90d85eea57715cc87c92b9904a24fa905c12f24154ade2c28859256b1a843ea52b3819e06441d885e9037a06d28fac5e7077647d2958c03501111bfe3ca878d0dfd4abe2e981a30252048c95647ad8da61eb2956c0a500494aae41387e310da202c350877b0fb53a062f387a71d01472e2f491caa553051419644f98bc6172427c860089ff178c27f52a78f4e2144952c5e71d031fec7404905920a112a2f9c5db0be54a8e2f0812f03514a8626a844ea53f231c1e8529d91da0f3a94dc7f30fe218ca94cc5a30b6a208a483c977120d4a5e90d8150a52b0d4c84c52938c6625143d287d4a51f1b6494752918aea055a44dc89b12ee23c41e6528f8da618ca946c84b0fde47624b2c7ef077a25924c2c9870bbe261441651d98bce4762945c8590fde179c3d391d8a5130c2c2b352878fda177c1c887a1105947368e692858a7614e41b752838f560d2c3ee44258bd20eec21245298a3214a2297c52f23fe105437252578bc2495a227c429089d4a0608c85338af614ca93fc33705a60f4293ec7dd0cde159a93dc7a70fb149e61ff844a88e7179c424847290fb0024498887ca32f17848cb5277825e055287ac5e1072a43d2488c5e708e505664c3891082a3056429d815092cb179c4b245338a3614ca8ffc51b23fd19de28d867692cb212c386884292c725944b152758aa615943ec52738baa1b7440d52718f521a2c3ea526f8d2e1b643b0526d8bce21243d388408a671e4429948db91b6261c935c8ed07a149a642c91b8a4cf175441048d58bc22352469c385025e0f344698eaaa4cb44a4477526387260dbe2ef836ea327177c8c952618bd205140c881b8a4bf11e42db52438bb616fc3f1924286571bbc7a8432986521594195436f86de06a292ec5a10b460dc28d0c5e92341496e1bd83cca4b3032c0844473875e11ca92bc1a911a60f4292ac8c7079d494e041912ca4a301ec03780248363218417383f0818717a40c281b10192030c077917902e5459628d9164a49f161c0ba48e79302239a926c51907fe149a925c035016149264c388daa363174c8d852478e221eb28e2c429124b261c49285488f5b1eb43d88632913f0e2444f91fca2c7146c8b1518b8b3246a247bc5e30a0a15fc2ff489f913e0dec8c548f591ee23d249dc93b06f64712922c98d122b259448a52138bc2) (ReplayFast.packedGroup 6 0x405c8158fc5050a418280bd017050e0a447cc50179f560a2c80b548b81d203fc2625489844e08b47d154878942144a7d2d0111f4a0a2c82d5485a90a521c7e782951f7d521e1488293215152167d2906d052e416a0d9c1c5036547462b591d0a90708cc7be548184be456aa3fc65722f951f62e385770c05210e2c585f08f63210c42287b1241151ee2de85f0a8f316f426f85f0a8ef0abc13954758086011c29854738ba647c29edd3db0be551c62df85bd196d51be799946d8d961b3465b540da81a24d2a35c7090ecd51a60f781ed06da289aa33c5a10b460dcaa32c2110cf5518e28a86770a25518624080248cef15e433b545f8d6e1212a2ec57908e1516e01e80410a614d261b9934906d94abe3258272a27b44bc95741b7a88206dc0da81432279516606280cb0049202e3f4880aa48f482442092471085515e2b985f292f304240558978a8ab07d434189311169514e0c285d70345514626c8984a8570724a15544f8fda2612a26c5b10951512e0c881b4a893154c2b1846ea7874f0c96a40cd886a033426251b990c246e2a23c7a124854ab605592ac862f1e8418b5445837e510a971c18d25c504fe09f9102a8871764a1f5441827e43daa1fc185034550f60e883eca8771a0ca1cc06b286f22244a744c18982144aa1ac477097150ce3fa8370a86316c442152fd82864bf28efc4dd08ee10a48ef542f819e06d2a16c39b07d950ae1d280cf036d47162ee91c4a8531c343b054278d921fa4406542580c611aaa11c3ff1ec5508631386e4a22304d488892d4a83f1b3c4065413a83e504c63e541fa83e323c1c78c00a83f0e441ca8beea827504c636541d850a0a4c148902ca8370a2c1469062a57f002c95f54198086505e32d86fca82b003400e812aa8270e4c5f65411825e444495144618b1a17ca22ac46108aa159aa07c66f0cda159aa06c90f0921502e9808cb8a8130a2c148901ea80f1e844c2c9850be1501632b86fca80704c40aa540187fe14a29ffd1ef0be14ff63b990f0a7f713cc30249438b9a250a9fcc03d02554fde2bf8602a7eb111c7b153f3871204d44bb83cc9163062c9d44417882e04a445853f18992153c2ff4985930a24ca8e8d1d1278d4fbe2ea86dd09514fb62c286a108d14fae89488a0a7d30bd43cb522d868a48b29f3c39907d14f9623c93e381c2132a9f0c6b911054f7e279870f0ecd4f7687c93dba64624ca9ecc05525614f5e17d93d5803a003c05853d3807625c29e8c3fb0b6d4f3e3868844a23b1c3488e53cd90ce470a9e5c2df27930e6c1f453c78b7617c29e2c70b09854f0e8e890f8a7830e9c93653bf8cd648229dec565037125b6106896d06524eee1798024a7732104422927b0fba1fe43fb866b0c9a18ca9dbd209107d237646f88dd11c64ed64c5918aa767060c1c987ed23994ec632b843e8d3f083413846958d2a1a7c31953af841e09ba9d6c6530d6618ca93dc85524f54eae34f841108d14ea63fd8370a74f1a9c3ee53a585020dca9d1c3a107d14e8611b9058a73f240c45a4edfa0ee149476f539d8d461f5a9cdc65508414ba609a92e893032604248459b8fd2166a915c13524564e663d085491315451e21a80df228d4e5e8f785f2a72b04ec04653938ff6211a9c8c13d02f14e3e21684c2a71b441494d881a8f5b1b643d6538b88ee166a9c4c6dd0a061da29c3c041083d4e1621492aaa707162435183510fb94c062dd856b09b60ffc9805381819a00929bfc6a306a21f5a914c85924514df60dc937b81aa036c01253798bae44bc0d1511789d2445a9bbc3af108d4dd642887a70fb94dce3878950a6e3083c030536f86a202040b851cb8272472c0649178a6db21243f7936b8f4e20fa9b4c5d925c94d9e17a8778a6cb1e8497d53638d3a18ca32ec65d12e14d867b28f07044e3bd29afc56502f14d7648a8938a6b713449555359871e060c96a52cf82764b3a9abc42d0a25030e09c80c28e231c543888944a6ab1acc372535380aa09c29a8c949125e1bd29a7c56109954d3648a898d10614d2e0208420a6931ddc87853478e1e130a9a2c4b5248a20aa06ec0dd22494d0e04c80b09d4306140a283b7036514ae750852aa6830514892533f920e113220ac5790f2610548f8533d8f660eec423533b816606e2998c18b0fea4cc2974c18325d14ce6028808aa66f0ef43fd8840a66b262c0988548a6674a6c2db53319042207c2db86530d6e1b92997c4a101614cb61db92dca657165441553298b3220b2993c27f06e54c9604d80b0a647454c8de918ba31643d24c3c577130d4c86319931f88fe1c04261531d832206e2986c395261a46a298dc035016200540455319885a1312938d2712536207a98bc0a900494c5621484b6a6271a04495894aa623194c371530f88f616da303c58110ca181a0a0c14702814c364c788e303594c2e2c088650bfd4c262c0885b0bfd4c1e06984c6a60b034c084512ba256149a981d1bf0be54bfe06480eb014a02ac97f53018a521a2449a85f0920b17041ff89050a514bfe89292fd827e009297dc7e310594be61de926ca5ef15cc2fb52f58b0a1a9c937d26f08dd4bce32c8420a5e311e426152ef816610a425d52ed8b024bae2e68600a5d31fb41c7836ea5cf11dc25b52e58316068a971c13f022d24b643e892ca5c3193c2104ea19d42054a96fc20d058d))) (q (q (ReplayFast.packedGroup 6 0x18ac38d82c0980f0e0c1c38c06a287072ca495053a286414aa13c5c5284d4bfe07e92fea39706f48e5530d826a4c32482c56d1209555635c86e49b1b04146c64c09871630226a2cd3b1a8934f626c8d3ca8370a14a0d55478bce551aaa9c7e3236d4f6612993d8836704e40d95481807252020e2c1390389452e2e6914a9bf315dc6fc4dc5839e3712984c5cb261103260de80c8aaa31f8c1c691cca8c31324263843528c1440e0c281bb034507160e29102aa9f135421484b4aa9b158c2a986a50e8a11c28a5c1d3229539860dd8e60aa97015c2298438aa9311dca5555478a3a0fe42c487a70acd47de3f694969e4f0deca1343c5a3ee0f0c1e28f26a85f06f40c2942eaa8b0614a5455238a46548aaa1c1d1243d550616e83e6a4f715cc2b78ab285c70744171921f90ba0b741f842e387ee523c316861b0f2e487c0e882e314270b9c43383f085c702b417183f7291e18b430d879724f624741fd83f91482295451c8a1314a2297452494710ad6137c16785f11272258c6e686ed0dde28f406984ca85c70744171953f87360f9aa98d3a9155e1b3455f53ff81021aa290fd53107ee523c5148a4114aa0df43f4921f14aa170c433891d14a22924056946d0ad628e440684df27fe260a90fc34f039a16243eb87d90aca05e490f83f0aa6321740e6881d069e54c41f854738af651ca9d4c6cf0d962ab21cfc18b073e4ea2a47c5d3291d54f62bb85c723e154ee1fd83f909ea034c26244fd89fa547aa9cc8010b6d49ee1a7858924f554de3f687e31511439687190790e464392a9ac25f2301441e314861b220d54cea24912ca43f09b4311861b05ce487aa98c6290c3602b417386e4aa5f0e4ca96c82d2a57151c0d4436586ca16daa94cdf507d9549e2ec83fb0a3a54960c587f50b6d4fbe27493eeaa470fdca518a40954f13349f693ef153b2a9c26884db15392a9e55384d515354fbe1fb83fb27dd523e2be948eaa431fbc2f383fb0a3a17640c285b6a81b16f42688477281a4f1aa8fc3f707f2020c2c3846aaa3b13dc1fd83f927894fb61fb83f927d9546e1309172aa3315eca8bc5d30a6154562bd8530aa27162428e83f90f5604f42b351d1a3a206a2a88cdf506e954065588aa507fe2ae2a58c09d05055296428936aa6c7529437086b5107d44ce27791329bf3171c2984de9841a0eac198480f8d264d8a35dc66b0d7618ca404c8090b1a203a6e6c6cb0e6937162e694b09b5b46fc9434da78b1a16648cb4da39b4e36b46e682911b4536b61438dac9b4f37a46d3828b1b8937d61cd919c8017002c00a80b09b7754046dd8291052e37d26ddcda7052a36ea468c0410caa23426f5cdbf1c3e0a446fc4db19b6238241488dea8e071c243818632aa1f0834197550d9b6a521e6eb828b1c1d378e6f1828b1c3d38ce2f285e3290d38a62f285e31c52521c71954dfa9be364aa85c1ef03da0dd2a84c6c50c65360e6c58d930522360a49ec1e312794f6607b93d8aa0f0154044550592ee0f42a81c1ed050618a40124dad850a36b2a80ce151bd20a4c6d654dfa9be365a700c2590ec537fe6ff8e009bcb37940fa4e019c1237ac1e48e00a9ff0acc1ba54fd83064a8aa7dc6a310d953e6328826700724602a77c25b29dd379644488b29b53187c3724d8d84da1d6c1744d858e9e0ba26b5cd831b0a088c6c64d6988ee1f8ca4b4d659ad635946d3823b1ad1359612082351ac935ae6f28da9046e35aaa7bc465011953ce338821c968b2bd41c28b44a9b3179c2f494d929e63024a7ad4d1184153cea6c85e70bd2301467094f18726335aa77c67129db015410e54eb81ea0772a74c4af2219539e024806aa9cb040c3b352e98f424ba2a71c43b0a1953868d694c69bff37fc6f483c31bc9537e1e18d8ca9bb08441384d1f8ae2347aa6dc5bf276553662f494d918070e341c58387180553662f385e929b2336c1c28c06a9b3179c2f4838307123052a6bcd931b160f246c654d58b764eca604c39507223022a69c04b298153461c78cfea99f0c1c44a54cd809608226ffc3c5078e37faa65c7272993198c34154c7809a5302a62c4d1130921e602682028edf1dbc43c4c53871a314aa61c04d040d53063338206a97f03d413c54bd8132038aa5dc04d2973199410353c78ad64f1aa5bc207296b1a0ca59c9311181380e02880e29b6f36dc7018de5047236a2a58c5830c0537c62c487dc9b6f36dc6f8823d1b4d36de11a82431b6d0c5618a823d04763a6a18acfcd048e3942189c3150a8e0c4aa57c06b1206222aa54c3a5295152b62c181d9244152ae21484d5096d52a60e4942ea94f03849304d5185ba075c1f34d459a8a34fc26a8d509a77137c69d4d3d89a6135c69e4d3b89b2138469d4d4589a2136c6a254a58d661b82a51c57b0ba21e448f854a18e0e10cc26153338baa4ccaa4fc45f0c9e00ec211526f8b0a49baa4ec64b0ca61f52a4dc57109aa17c2a4cc5710bed525e26c86ef292a20ac29c85430be24d7425a5495931a263c48a91ef096a14dc2f8534d8dde477c3d0934ca927049c2e9857d0a62480432c80ab015a02942108083259e05caa48c57109c2261284dc69d0fb5414e84e90530e5a426aa47c1270a6152364b18938a87b0b9ca1e54838caa196440e4e5d888234fa724ce5d047208b41228e489cbb520c11f82271cb9520ea418e4ca02f) (ReplayFast.packedGroup 6 0x565ab43c8f323de5262b42c975079d5a0e9808cc8a823504493b858f2b215a061bc8c8eacff23ac4604c53870a314ab3ec429293224cc0ac935aacf70eac6455679a72e23cab3bc385071a323ab3ac04322b559ce88288229a3702cc68d5671826a0e240d6566f83de07ac1994c07871a301a684c385071a3422b36c22b29a559ae1e183c71e5159a69fc9164accf0f147a3557f80e6051cabf566583de07b41b65663a90625c2ae2c0432b8949ce42587ef24e54dce0699372acc31684420565f8852133c226565d8caa194c8f8565b871e465ab2cc61f0dc5595e1be880ca32f16fc8cb55938b7e564a461c8c304f92ec609781351761495e1c4813524ad25ae309896a8833106429a5655859a0b44584561d81361212453c48d2c3a201a0d4c8a7035117e62fc870b09e6167c2d084c30ac220fa9c2c4cf2709594e10687b307720cc2b28c40f291d593e2aa85b6ac9b160c300564b88522c6299fd33f126d59262c790fcac8f16fc2f955df8a02577a6e6c2d11b9959161c69242ac8714243b4564187563d72b1fc2d307a54b9e26892e6ac7b0e141c48c6ca9e30e54a78555b8316556ab1dc3ff192158e61bd8b108bf717ec2db4cef87fe33bab1bc3ab041a0b6c16352c58f6a4b12b1ac7b3075e4e4a20ec655083958ce09e834702ed58c6a4783f7228558be1668b06a83f17141bf941ea3af17148eb447588ea24a2ac2c2d12b0958b62bf84ed0bfd58ae3638490a7f71ecc1dc93fa8bf71fec2fd83732c531b0c242511d8766447290ac5772429466e1fc919aab570dfcad552f38aee516c97956278caa192c234485f90be4902b12c8f107a1588e3d983b9279d4fee42b93cea29b3d7c8a68f648bf3215c38584f327f617e42ff562192522282b0fc85711ed58761fe877b2a79586e1428fc8ac33215c920561788ee4b72ad9c5c52b6533ce1c6838919e5585616683d2ac2717141bf86cf2c230f3446a897f91de16644bf560f814a02ac0a0560d8196083c16c919d05851eb63f7884b0f5a4a32b05c87d117d582621b867aac0f0eac1634d1b89e2447a67cd60719f20e3468d5607870a0e4c699452d8a5a0872a9cc62d0c520feca9c448187f612048bc560584be45fa681c3ff1a05580e09e83308cbb46f44184047808e1972b00c41f083a1dac01d864f04f157fea41841cabfb075443183f0abf7010c8c0530589e24c12afcc043280957de30b8619100157d608882fcabe7174c29a91652ba24d2aaf8c61d0c561b92af7c0df00c14bce2bb921525e637e2af6c45d1d521082af5c19b0b6d54fe16e81d12a7d508630c9420abd30a447f455e78d720a0aaf2d09720ae0a447dd421b83de0bcc10d55c7ab8e3222970c5510aa60cba22dc45b25c1578e0c587fb06e55786218807908dd577e27a8484abbb014404455db9e8a3b440a68e46abb3085419843258cb201044b84323864a0c8c2b355d78f662112aead359175d574e2a685b6aba3194c32a85348b3717842cd55cf886211c2ae6c0d328c1572e268947a82ab0e540aa55c990c256fa9c0c09d0161031e0639380ab8f0e4c66755c58cb64602ae1c3a12b832184a1e55a58ba64594ad255bf873650f29dac8a3276956f6819901f05223e7aaddc435099556e62e985b6ab6f52047e4530789ee1c3c983555d81be00929a9d35304f113be277955cab671fa4ad951678aa2459a9a9d353011556d61d393ceab670df4a0f4a7385be0fb23d6c7ad1041043e0c290f7036a02640874a7194e229cc012535788de4d5c23655b18fc62612ad7c055011944ae26d83ff225617c2160c36d06360b02ad6c4c7099610b428b55a98b6e44d4ad445fb8bce1fec2fd8372ab571b3c40455a98e321212ad3c041280156963b5853496bb136c5ae555f8afa557aad1c3a12a815686218956cab3f500401f803504f155060e89540ab3b0a0413f821a838715e40e1559b9b4e20b2accc5bd28ad565e87891af0c32189c3728822ab2b0e4ca275593a4ee564690d9456ab1f15442a98de899b70b441e84c15825e498a603c389070a336a601cc03180e30528d4c37b11a5429e7a385fd214d44461c688d50b32464a0aac13102aa444444b8599237a46a2ac6c37911a542468488f44a7f3048c0948024a147432c2fe90baa123428c2fe909ca0334fe40d14fe79f5a506c80c4ec5a09643241458fe69d833b24760828b1d894086810903921220d6c8545021ab1a40b41ab9020ab1b0d741ac908cab170a0cac4c6170df9561e1fc851d0acd56163668734ab070a941508846ab03523c2be92f32abd4b3e2a992ceaaff032c10a9570aafb0a6c14c8330aaf704dc08b4fa7a0ba3e9c14b9074aaf304ec030537188624dc2abbc2e109ee4c12abac1ef03d60cbaab9c5570a3e0bf41974edba0ba419c2928edaaae310c4030556f871a0e1c5f74c07870a301aab6c47108d6193c4b855618ba615f4ab0556b80a255a601a808caacf137c2698b6ca5bb14642e08928a48b1bbc41892452869166e0c1859a9cab0ee43d9813d068e4b724fac0d91ca927ce4f989f5004955961c283891649282e5058a0d0049558e09d807702e55586a47955f0cb2516c210555f824e458aa25c3b128955576387911eaab74da401e9556aab315fc2768600aaaf1fd41b9940184fe02c20a1c5c12801043e0a1810f0049524e31281eb03da)) (q (ReplayFast.packedGroup 6 0x454c0d54d119a220e4c1c28d2a9a2333dc1c68d10a74733fc3778cfaa6e321648e153678b7e17d26b8c7930af635c2603c07926e1300e6038c028327064cb5e534f8ad65ad2998c7af26cd050e2b68142a4570394ab5513d8b0e558a4b6c3ab12d93c9e2ec93309c4316fcaa84dff815644f25bac5df245514ae2b7852a96e717147934b6b8f4e2154ada4b4ba69e211233bc40f082e19dc2bc80a90232048c8cd942502a52cc623d86c4965715ec42e879124592c9e1a293a28e27060c8de91530fda54ba03fc07f29fe01fc7108b4b0316175c59385e52a4e52443fa925f0a3e1794a8593bb0e26593a593c07f1c42072c0e68b4b0fea49a45938dff16552cb61c686ef2a552cae71081cb039a01fc59392230fea49a45988b2d16e62dac9ee8b2a965b2cb4b248b22965b2cd4596838d0dde5bf2598cb7f16624f745ba4b4b83161fd4a8585d70aae15743d487a50b6e549c882847b292d2c9e9118b53136a2d2c2b585bb27b62c9c3d59490a9ff0ecc93647138e2e1c4c4a29672a92f25144114e87826a5b7a6ffc34b027a0eac6f48e8705d237fca93549186963a1a9ddd6e926ef53fc1b84e8783161fd4a858e86a447049c299407f9c42072c03f8b2088371e9cb81407f80fe1fec20d93771c421e9c1d7813d06960cc4890c18b05620dca297c4d91631106e890807f1c42072c29787a70e0a1e9c3fd83b3108e2c7c37685bf0bae062c2f387fb27a21c5491185f521f2136420d8b6aa44724fc49c88f512c6488c1c49688a4475c0459551219c4207340e58b128e0b1c64b81452fa54e01fa20dd55f147614ba03fce210396073403f841b1c42072c591441ba4462c842c485eb10da106c382838d277644848e08b0ea2431f8c2df8b2d16ea2dac3d0930d292202cc8908b58a777557c3bd97088e0b5c1c2df96510e0a17d4499932318dd4c5e99196f6a44717ac4368589262e4eec20dc13d0f560d2c91f87d90c9a106c91153bb96a22df4b248b32a62f4c5c2f5886d247e0d2c2c487ab0fb2193409e970f2445106e09e841aa62f1f8c2df970b262e55442cb9497166247045ba5317ae165c1a911d3e9244501fe71081cb00fe2c82743c3ab277506b61c68e86835706ac0d685990a8101fe7109645039606741a587ab027a55d42c4818b2d7a05dcb8684fb27da01dc03f9316ae1b02bcb86570f86961eac09e85890837523c0939651083605dcb86c3ab1bd20cc410a808cac8b38840e581cd2c8a5c2eaaf877b16262c8cb84c37f23095916b838b232e1259142b58b1aae131e845875707993e31bc8e08c96ae0b1c5c26548439266210c0ac81a6ae070ecc9c9570189b23732b7fc6a30fb95bf687c89332a57454c8de882f10621664a9556fb871a23b44798977237a47bc2308540adbb0d24b6e56f98f521f72b7bc9330be95bd640782788423084413b46918d221f72b79d21b02a557e6a0c95f910455bc632987968833505c20c86fc84370bd410d56ef8fc62032b76c6a304f15bae3fa9268add3148428f82fa88e733442398c78ad130dfcb4456498f420e3437784d91062263c8f788e32c9217d2b73c70d29495b963bd895eadc747bcb2352db8d464b6ab70c57306724fca907c8972432454c49b920ead9f448415596a8ad670dcc2db829d053e155426555bb88f256ea710c0ad1c4217ac0d28e7903b94f9e8f788e3241f515c2c792a29c4302b471051b984de30e2713c573025e0e543d093db1b4e163c1b74e2196465b3c0d285eb03ba1fd48dc818b0bae0e6c1b9885d241e208471083450f564f9cabe85590abe469a710c7f503160dc42eb8821235e148471391a70bca38841ca96b2adbf1e841b756cf815a5b3a4bdd1c30b0a25eab6ec7ab0d46563c3ed52038af6480ab6dc6a108d9564e2b99592ad9f17ac0d281dd2d9e0e64b3289ab068a1eac9ddc0a9015e0504198832d042a4eea88ac06722295b663658806adaf219c1a293caad9f2b245908b232d9e2c3ab6ac6970fad5b4e09781acada315ccb2356cf8b7e15cc9ed56cd8b7632c2b57c3ab2d5e4692b65c0b50de624b2b64c56109915b1e01f9380ab3b0eac16c820d28b209bc1948277057e0bd4328959cad8b0cd419653d18a3a4f42b60c5bf1019197632e89328e0b5b045a346ff8fde212c41f870b0e0a179c28d857d0dfe159c00c8438ad8738341458dd4a0cf4324818828920cd0d1e09e83472a1d389e3638499094238a471385b6ad8313845a756bf868e37a2b5ec2f32af513ae06984eb2d7711e426356b98fd25ade2df96471c7338e440656b58b76149ab27c4792c9e132ab2bc7e90d96595ab59cb3109b22caab58c20f2af1497e2f2925eaabb128424c84c281b30364aae54afa95e1022b57c217058d5ab634184092d5723ec4a556a988f213949c74843914a454c48a8933108612da91ec633227e48f29e2c4f7278950a61709428ad4f10cc4a856a5885a4dcab51c2f3022d4cfe26a933f2935496616c9258a473156409d9238ad43080437682c2ad3f05ec0d7535f8aa24d7a993c195264e00929a2c4dd23be1bbc23b842912264d142c88548ad3b0834137569b8caa25c2b4cc18b2a155346a7894d119c15a5e1468f14ad2b00ac32181f4ac0f0834b03569380c609da9bbc7b326ed5a46a6a8cc4ad1f395463c568da1f23312b45c3792d130b441e755978222) (q (ReplayFast.packedGroup 6 0x13346e285cd027244940599283070221948b78a5314aa334425c8cab018632fc3778429097624544c6882f10621fb43d08c8d234231ea061c1bb25d6160c0618139224a037406b917923a605cc1a89568897313e4aac8cb7197e11dc377924509721e8448a8c7b131a468441787ed191903560dd85cd22925cd46e280d514b24a1451f955f0f8a15f206ac0d5037604e4892858302f2014497580ef1cc202644d5917881ab37142c181390bd21ef4ac380d4a50b06ec9758583027244940599283070229349428a232f1a04640b980ef134d5e3626687a126ca26244c68689122a5e3451d92450dde28dc25d84f9085228c2bc6c4e709da28dc0a18a30af1706ec09c80e1224915f6a4781cf25d612742be543180e64ab25a5d43116955e2635395faaf0f218c30257858f4e214c99b578383b245babc0d3871ebd4ee61d3834f0b124ee2388c71126d935ce2ec818b1ae614da35ec1392eea0494090937a890b1af4242562586a25df2a25c0cf2895036e90c962481ab173409c977501aa036c8bc9102aeff060c8cb577d8b12029405592cf00de49448bc813723a54b3e9678178abf7161423854678cb657ec1b694670ee607eca8a56618f4e5984a48577b83de07ac19454978c76525abbcc1910ff60ed41b957778ab6153c2b18555281e09b422c86a8aeeb06ec892503d840e52cc3404e6fa07a111c7375773888e3f52bb8cf0f1e520a2c775576f876a49b2bb6d73d0ebd53ee1de80e1108e16c42da84cb0ac606e245bc8b729f61f6abb5d6e90b6d037609d80dca52f4a5c2f940a1a2b21ae40508282aed32ffc1bd8beeaecf07bc0f68376aecb2fcc1ff8bf8aec7147c17e5655acaa2bf41678b4eacb304ec71b55a9ac3a16daa0dc6152cb148e622b80570871430e0f581ed058542f609b9238a01f179c41b95a891c31aa43d588e09f473e8c87d90b90e3e42ea7d1d0bd21861cac8634f919f225074a0d900e9f233e8c7e382891f2143c68789368aec342647e48223200d53ce11d822f1f01400680082231f851d063a0973c86830964a79430986820c24b95440b805218e4223852508165d7eb558684aebb05b40b08566aeb705648de92ab0a8620aabacc5cd03a61802babc3450f560cb2087c03d021d5d562b99242aea704f41965751873a06fc1f5551189be17d2878c18b10ba1fd429b92110f1243c4a888370ae9f54241ba574dadc6260aba5c3a514e54ee642a93b8a72f59e41e7496b8a724e5a3c1c96b0f05594e1a49652ac9f24cc8a98183070a3aac096964e92cf1fbc9b5871112cd5d26279930aa54b1e9c42992a4ae8f1f8c8c8530fa61e18caba2c58110b65cfaba1c8652e7d5d062c0973f8b9a0704301573d92d21fdca52525b8b7e15ccb3c925aae774d643f4837b22a647eab9cc4b50e695cde1dc926cae6b214c6e25733877a4a0a975c58325d55bee9958932a65323b4b7d8975237a14e4994566b875a4a0ab33c7f50316599a9cac3b106e144b61db93948cdb207c3eb87d90cda4a6a03bc13b00ee44b2b33d1a70a6d464619c9190aba3231c94354a1a1963f249dec28d206534ae695871312654c7e9de8846a22f0e34a95929c89d313a488b931f29421b6e36d8632a67f15c4214933eaac7192c3eb547b89a251ecab18932878b599c1e2966b1e7d54261cd82829b2f1e9c4224b59aba214d490084a50af24d2a582c51d0a3e16ac2d695088f0f19143c34ad795ae2c140338b588847193c21148ff8916110c20447878a4a466447f878689c71c8425784e2823f1db4086811e863f154c18f805c9b2b365c6ca8566ae633c5c7a3835706ba3c5278bc35706b63c5ab97c67100bb0c2c10e805d0acd5386a7081f4802b0054006808cae5b00540068088abbb5774028928301c55cae3b682eeae53191c01781f4a1bb18f40fa50d9844607d27add0d91eb617f486e525b8672496aa01c33928055c9e1ca934cabdb0d0cad15395828a03840c281b882eb05d49ca81708afb557ca478659024e174c2be81cf02e257b4375524589a64912b92d7172e474d5c28b57219d2a111c85b571f885e11bab8ec021002602c2b8dc01f002202c2b8cc65926955c5e2c285810a2d5c5623f84caa3ef11dc8fb571383f64604328846eae232894511937aae1f0e941f7570d8ee60be2247c3ff091d043e0ce810eae1718dc33284490e561a0ab84c63b127a5c1e20496fd91f622e2b7bc2692dbf05a404456d58c9222b40fa56c59dde0a1478a56bd8ff6179c2fd511383221fec8899204a99f08a4a6756b58d820a0ab39cd991b3616daa88c18b2a214f462f4818527a1593e499893f11ca23d41af83cd05d65b126f4c7ab069237a2995c159237a4caa0bdc38d0fc620bc0bd92a2ac931ea43d28633128a5b52b22c5810b9a17faadac5890fb15456a8a8796aaeb0154126808e9f733e847dc822d1efd55ae0c281b492cf1fbc2e5884d103d25863d083188a6f17643fa8820896b25844b3815923de17d42fb858b0a6e12d2ab1c5dd0b7a4e2aaa8c51b0a3e1e5a09fc185073a04fc97290190252043a995c4bb0972150c995552f8b9a0754301550b838243da41fc7fb107d525e2238408a4b70e0c92d46078a16181aa48c58110a6180aa12c7a710a24e0a9eec38d03554eee09e92858f560d2caba5273a3aa49ca695c1830fda4a142fb41aba37a) (ReplayFast.packedGroup 6 0x496c52457db8f56561a389c37b0e2628ec0c1897d02f61c8cb7757d9837a068abebc18b077d5f561c59446afa7178ca9355878bc61604ac357d19e3e5e52be7c7ab254317a40a2958685c70d3c17146fb8b5a169c2b346f98ae24a82306c6f90c1a1beabe6c3851a3917fe2e485feaa47172c2ff54a9a2ea47e277fc639088e3bfa96cc58110a61f52938c2b307d10b16a9182c48ceb591c29c92fa858b15ec938418f839217a4067944b295250ac16e92d90b5e063c2a9856500ba187c33a828305894b660e480cf289652a416e82bf058e063c96c4ff7846a3fdabe5c5d524bd036e06d8156882711c42368413233541561119054a64f5a6499357c98b6e125499256ff8f560d24b7f57c78f561a8c1a487dc90af0ef4a1745f990ae17e29c8c343272146d6a2191b491bb04d446e8960af8b2144b11526b87164c8c19c926aadff160443296fea53b1c4c94e55a3868a568a8b1c57b22c55f0e26986c90fc65bbc377975b12f95dd609c9774af8317348a45255a4aa20ba8d6d1ad12794cb60a287ab265919662c088f70a0a1a848e185c70fae158432c57bf83d607a413853d38032007c07190c28cb311a4afd865927a54c862b087a526413c26784823d1dcd5ef63d4868b0fb95eee3d487a5275944062b29101010e1f7c89853ad8ed24eb43b357b985ce5ede0e883f0ae1f0b7cb8751878fe2461ca1057b587320faa914c5d10af61e4491441b183ae06c29dfc64d277d525e0169496af67006c01181492b0d3fee2bd87dc9fdf3fec11c8fee9cbf53cc72f53bf8f4e365c9df8840af631e9cb9e8df0a7731e9c9dc529180ce4a42bd7c5210a3616bc80c57ad806e04aa0ecc1d90c0d5eae21797ab26d205a4192846eaf57059c3ef846ea4e3528c3c885d1290649c2bd4c2df28595e9ea3f917f1039486e90d9402af4b192c39b86e2af4701348aa80b9112222fab4bc6b30e7a1b920b1c6c72d2e058cbca57a197421b3c5d5579f8b02180222dc49d08b53b362db87ef2281193e327934a82c73b340b1828f12ae3d22bcdc14d005201b2b88c43b0d0954ce2b383210a59493e332924ea96b198c341971112914bd63328233249f1a0ca599154a34701048d19324a3331d6c8b8c0ff05d145768b88ba49e4703dc02a93d9043a023409e924e9dd308cc7744f13806a03dc04c922b05565e6cb5480b09d9b058c144828f2d2e1b1cbca8f291d9a087c12f8261049239047a68f051dd31994223802d0c825c2449e86cd29693b36363969703ee5e52402c75d05d1058eb4b8ee902c63c4c78a803f052a45747874163900a058cb4b8ee9066a3c8c8ad917d008600e43288ecd1c7a54cc78e8247029a2e3a791d6971dd21114b4b8ee91e2a0a54787880504be058c19a92f49dff00c48cc4805ad2e255c7744163ad2e3ba40b189571e31058eb4b8ee902c65e7cbd0821f04ba098478e863704923bfc3328f151c7a111c016804b1e26111479188050d0a32ac3eb8949129e21748bd888919224b5c19c806caf435a5c0fb8ee882c7058cbcfcf0f052a3c52bcec03922b5058eb4b94811dd10226029816301115e6e15395dcaf331efc2b354b7844e199402694b688bf527c136845f2abe0242975c45d25d6022a81ec665009a40f291dc25524755e5e332804b20795e567748ef9051e3bba8b2c64f008210848b289709e3f3c7cb4bc2972d2d3c7e78f828b1e9d5e4e0a68ba4804f1d3c0135791adaa252abc7c665207954d601c9534af1b1e9417d578b8c4e1e5abb8c685286e01b2bafc8852e2345ec49e56fb8cca5d7ab62c25d0fad5afe7b784471ec11a1eb558686ad0f189c3745569aad25606ac09771050e5b12ac0d5691e1e3ba41488f14aad34ec4a6255598dce1b942ec87f301355316a6295591e3e0a1c7a75559852a0a2478a54c59e1e3ccc1478f28823f1494018811ea957074c8b750a7a14e42baa27c13d2d7d510e1c6952aa5d7560420f453d839e4baa1b7c53f0a7a0dba9d3c98911421fb42a08eaaa68316143d58349274d4a0e01a808aa48b033c9a051a1a5fa159a8c7c7ab0b1248fc8c787d894770e34389837b25391af60c1837b035112e60dd8139224a030c25c8125024213e45248a4526f513e6b9984f90972048409281bb0272449452e8a5926f51656b7d93c689f328ec2ca91a1099a13e492286bd2a3e26aa922c1bb0272449406789a68d7b1af425c51a18972049c0908125037604e489292450972048409281bb0272449494193c7126646f41c08ea107625c448d09287145146862dd856b104e46849bd87ed144d28ee25c8121024a5e2c0dd8139147644922cac4b902420494bc581bb027244942ca8a3b947a28ec9bd52858f42513a2cac4d50972049c0908125037604e48928595278e49165208a3f26f5165694181bb0272449425c812502425ccc059893302b252ac2c5859509aa15c41c08ea123425c44a038a5ca3433a849bd9711280e2962730c5890afb1e9c428973d0fa913e62688ca1015a2c5225dc5bb0b7e331a25cc4b9037604e48929733019e2c8a25cc13903765e2c89280cf163206ec09c9125019e4a0c1d884b91aea0e040c284bb28a651c48d88b0f16222c6c58b87a10fda15aca6244bb8376510a25cc139037616240b980c3224a039458e40d5ad0e0f42061c0c32e6a035466a81bb22dd030e06a81bb25d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa41c281831d561af445088e722520d84144880c896f100c0cb8a3d1396060c2a387e906f616fc71089e70f4e12dc49985b922a643f44ea44b7a93612dc2fa45b98772593a2a3c1970806272c0c1838507ee279429894a31a56277c4f391d124da04d41dc89d48807065c201813913a512de4ed84cd09b24fb44f14403832e0d5451e86290c5a100c40187e90b7e200427c89e7070e06149e885d30bae277c4ee856b09a211dcae59407130a24cc4ea8543076e056425b44038bd2065c1aa86290c5a100c56189e51002544c53a9287131e47bc2a085b927a1150651e949b154617d426684d9084a547c5be4403832e28f41fb83f3294613e44c989e713be1fb41c3856b0b7614c49e39407130a24cc4ea879f0f3646f4be79741105e16144f186f113b621641db90d507fe100c4ee86130dba254c36890da8a6328f426c842513c504e609c9546884b28f426a84cd154e4fb4551436f87ee2ad4a518abe865714149f64197884a28f42a089bb14ba0e1c1bd87e9232228940cb832b0306465c524432b86560cf419a87e906f64644512838707e6265450389e90ae6591c9218ea5126624dc49f85470f3e1e6c3bd91bd120e486447a9145105e5d041e78a010de22824165844d041a1a8cb49432b870e0dec3f491a9079a464c50388f30a725b8a0cbc51d0a82200c1aa84250bc628f42e6953902fa16044dd8a5d06f61fa42ee819708ee1714be1832b141221944a189a286570e1c9d3836f1251065e28e854110060d5421285e3147a1734a9c817d0b0226ec52e837b07ee18a4311871314de280c50284ff0a621c6c5048197065529be8d4817b067a1bbc52896ff09fe2872512c0130046008400d8a2513e61e6460a47138b8629bc50191a90e260cf455696ff143929be2c08a4114de13fe2c0886509fd29be2e189a30e262702520c1d3244126ee316842506aa18a42a0880310020dec51e93d10b7217342e985d713762af455c8ab124b629dcbe785852bae2a94a8091c72602053499f49bb884a18b41aa86290a82200c40093d10ba617342eb837b0fd20fdc1c389bb15662aac8c88a6f2f9e161455083ff076e429250ac50927d926ee1c3862d06aa18a4401880127a2174c2e6927b0bae0decb23925b126a44a44dd95b314d526ee49f88f5079a0cf449f88f5079a0cd41db932d285e26922a0ca3d084a0d54314862d25de29043f683870a822834400818527a216e42e685d30bae49ec55d8ab7155e43e426884771266501c4c2815914ea150c1db84b7896e051499d4541a5de15044f846f986920b6c96d454187ee528c5208387147a5d1493d8541132224fc94397410df226ec5378aa10b0a5f3a4ddc3f7294643e4ac385f68df30fdca51974524f628f437c84d50bed1be6ba297e48a831e141fb94a314822b044dd8541153e43e449991bd250e29a475081bd1371150651e838709aa4e642a0444d885213542264541870e1fb41fb94a32e8a49ec26a85f7126646f4416879b105e1bc437985412e824a1c49b890708520fccbee899b10b22854226c6f902ae113431d833d262528561fb8067142a26bc35181bd27ea3dc29ccd7450296004c00d8ea1076e06f404597e300ce5f7c4d249bb94822b041fb94a3147a5d1493d85dd13762a8428c842927325f965378ea1037a26fabf1ce9f1d32216428a539982624e649434ac18f0a0fdca51974524f61614be78a4907ee528c1c387ed147a2b04bee898f23de43e42fb97e189b22ad2beed2872e8231e2560c58507ee0fe442c8aa70d4217dc237893300c646f441685410f32055c19a91c294834bbc21283f707f2283c5618a41294615bcba28abd21f224dc49f921911ea5f7456088592fc21a842c2846f2f9e018c53b81310672055abf0c3f7139206f405695011ec55f7e1a4932cafbb1094b4595d7870250bc4e452ef947a10941c291e522a622a4499899125524bbcaeb9741157a43e455c57418fda1bbc41755d7a3ca454c49992a925de49ec52490f90bee2adcac3caa71569548619e958ca5df28f42128a5d23ca22a44c883850fda20bc37792ef295626aa977c581157e21944a189c4a5530fdca518a5494830fdc55c94a3158526ee1fb8abb29462aca212c9bb084a0e140c191971492160442989431355109621289f0944b052c00980230042006c0a49587144a27cc92d8a06944b0dec1c2818311a6465c19c8a6e937710943d385e70296008c00d89bb02925eccac3857b144a0e0c5208a0d15762adc950c183278529061c185e707f614743f785d90b6e29240be89f1278629024ddd73714a9109697784252a4229d48fa89c4884b4bbc50f835514924aa41bd8a3d084a170c3f490f9126a44a440686c7127e23d49778a1f0f4e0f341c0942f012626bc95085850a2a575c4e08b731375575e1fb83fb0bae12a2049c7a701254aa619a87a7077a18b401182fd25522892977ca1f2fba4bba049c85101254bbea908a54943f1604429973e884b287cba08a1f2fbe1094a908ab6884b2acc93d87a724b6591c5368933028a4a8421283bb02b216142da95d7153e06e437684d525dd287ebef87a7109221444298ab7156a2acc93d837b24b6591c536893f254223d43e8932d143e58fe19e963eafbf5f8442987a70af64a841fb94a32fbd5f863d3857b254215ec1fb94a32e7e5f7e52a8a252fbb) (ReplayFast.packedGroup 6 0x1940d58a9b14d216f498b41ab942a2a74a4c8933264629ac4ea85bd293224d44878a3d07ee523c53683ff224d01961c686f10de60fcc2b9812f1c4e369c9f3920f0bee29ac4cd8a69131e24cc49a893708ee16f4214959b27ba06b448789070f3602dc0bf844d00ce019206ac83f142a1c7406a8573025e06ac18a84b10bee24cc22793dc80cb1234032844b08025b2a258cab1154a572c214893322a605640d3844f816658da18ac12f062a2ac45528a210b7a019c19e85ee862b04bc2b983f30de61bc41c68da70bee25dc9f3920f126624d449b898f27ba06b448789072b3602dc05a84b30962163c0bf879b062a287450d8997091a1134032892d0802112a18ac33d132506ae09785730296004c30d801b151a2a3c21485bd2b9624cc49b915302b2241c17081a7016658dc50c808f2302019c22785ef048608f472640d5942a004c30d80d5151a2a3c4ec85712a2604f41a595cb1bd224dc1708a19120e46046b28db700c619f422740d5907e2854009861b003628944ed89e729320e3449981ab05c20eac0599607139a023c8c082cd01aa41bc83587570629289641f8a5d071a04f42c487ab07f20eac0e58d9494172dac4338a15141656fc53e4a0b90ce17742148571146629fc54595cb1266454c17189d7025e50f41c083a1254629842c987a11249075e50a8a25107e29cc50582e710ce29bc21485712cfa0e6c0eb89dd1472591cae48aae947304bc1cd893322a6056451c81a694df219c1738a15153616f41cd81d713b64b4c4998159286a28e605989e09417282c54d8aa5151a16f451c85f4941759f45058a6f151d29ce50a8a7286df285454e8139147a1bb4512836f14e7280cb3e8a0086df28541b78a9b0dda2a7409c8a0b14de28cc5474a6fa93228e6a21893286df285454e8a3d06de28ce43395be86df1bb450a836f07ee528ca4785bd147224cc0ac9385146528e6969936713c90dbe3768a150e3a28e453781591266572c9e3857106dd29be3768a150e3a4e141b7870d236a2a9251cca8d15224e149ae93c6944b29fc53e85318ae24e140ac8530907f1e9c428883e941729fc9538ab0905716f423b94952eb620ac49985390be1281e50186c914191236989863b0c6e1232502c58508d1278e2c2846e93c30b1c10ec8670c46006c9e596d7069a08724efc5bd1ad1274e05689aa9397219cba549bb8dde1e84415465d8cfe113a1f7c7a113fa28242c5838b0dde19749e341d783ae0d3c1f749a38f4e214499b4995820e43b23a9c7531ed9264e16683d08753149477141b3875206ca4a9d02f20360a447ce4929a05240541488f96914b06fcba5484187064a82389c7ed070e1bbc92a46bda06641a414490ca8c2737e4a0c953c8b7315ac89544258dde42aa201cf471e2e3cea1b7cab5142a2a7a09cc9ab02720dbc52e885503a20e9c16e83ec827304e4516436f8b72100c09c87ed084a2a4c4ec89b50ae60dbc4fe91e314ca1e841c88a93147a02b454785bd28a22a5450a8a9d0d7914c649995ca86df16e409c842513b2100c1b78a92884b28f400980230042006c21286130a62210438981d12a8a27cc16e83452a860fbc5058867015a16fc50491f7140521064d791cf13451c4e00980230042006c1d283a113e514c621285310c261c4c4d183a5037e21044338a729083109429886130e26268c1d281bf2ad602cc1c887a10ae61fb451e89c109b21bbca2885950b7e4aa458d47138ae628f41c887a10fda02b4aa28a0309a21af62de89848c27109420189bf2a8a281a212c531080629241b7c393030615cc8cb92a322a622a44998991147a5d0487c85f7084a0dba298c5b9133e16e4ad189d50a6255144e54531872216e420189e1030604d490983f713ca14c4a5191d113bd16e64d5813905c628b22c5c3f70026008c010801b140a528c50544b785522102201c139123a28b20cbc853128504e60cb89d30272162c20185e32a26235c53a41398b16100c09c84b7032e16e4b9a88d725d22b0a2dcc3010b02178cbd987a725d2279a2c5c4030b02178c09c84b70306065c51e858b0b722754bd987a72426279a2dcc5810b722774520899e8b730dec40186290c36121c23b85c50b72278c37097c316e61b244f3897d10a638c42cd45b9933e0e140c197db025a0dec009801b10ca0cacb7f850b13b6273404784cf0d7a23541208eac8b17100c51e858b06f6178ca8983f71b8a523cb9a886514da31e453b85c32f8626bca568a6a8b17100c09c84b7147a162c4d594ad1471162e3f481830bba11dc2c592dd114243f22c5c37b07ee37144298865291e171455c97c31569100e2018a488273100c0cb8355027227840e3c5810bd214742e681852e7e5d1442995388273100c524813906aa18a431681c722de20042e693d08a8f15b42a444b7947a100c5038197139612dc504801b0042004c01185e32a2627cc1c183c106aa18a4311853d2e6a1334507871b077e15063778f5a896f21946e24403880612dc4f844fd870e5d0225bca3d080612dc2a383f70b7229743d39547025a3aac4529153122a24cc87c84fd0a8217d4a51928d2fc113f61fb858b0b7a523c55b8b1b15524db427e86ed2a9e2a7a2dcc385147a100c25b85471a564ecc26c84250b760dba2a3c7e90b7e151c4f883850306473452e4547aa8e04b44f885bf06f6)) (q (ReplayFast.packedGroup 6 0x231c41749b3998e0ffc65542ed917245b4176436586ce0d9248bc8ff088623f448b84e2935f21b43e0882288a710bc2299239095126962238ea6933f1d3c373499d8e9213023c3c38d265100c60188786863f159418f499b876a444a4cbc02d2e11265601796d492f70e1469542c590b20b1208fc645023d1966432865892f301d4b5846238c4649ca47fc64111fd040608096f68b7316f42dc44b38a4212ca206c649081921ee3d392d890e31accbd240dd83760372425c8532cc120fe01c9574906b212c961482baa760022051c0a32c511cce2e78d708cfb54740044623a7de0022303c6f12d9517c69e6897a8b2b430cb57458b8bbe4d12160c3ab058115060de89788833173c20c44b58ae65042259c5592ae512c62b99276891f01c492c448d8b8e4bca227c38d29e11036019840c889b1ea43388df08897185431087a90d263fec3cb441b89f6219c8dd4343839a0d0c1f34401830616fc1bd9684842f085c19843f38ffa4cc2036c14d00d90fbe2eb85d312e10e6602088d1094a51749cd432b9dbe422218ac32b062a3ee411482311f550cae1958fef046a08f47f9432b9efe3df41218f82862b0884113905485c73a2c1128fbc843b185cbc5413989a22dba06acf791eda1c847bb408f877a1c640708b4b29f620d498f406589b20872004c00900ca27c2004c08f145a2474004408f801204e404780d51516214c2c089431365035604783ef14b9023e00485e302720b8c0478a2901aa549c55f40d58b0221944a197d31389023e171800901aa178ca898139147a004c00d831513ae2a1c27f832b2dfe29fc53e8a17011e133c03389b30a16001a18ac00901aa0e641c683ab0b020c542c0910703a629049d48f5887330b8c00480d5071a178ca898013003627044cf886506565bfc04589b9134a019c1d58e9e85c726ac31488270c461c7438d8a3d0dde00242c094ab220e074c52082e281ab00242c08139147a004c011802100360354530839914e20fbc53b838d0dde0fcc42d8a750fc620bc4c49129135e2904a0f8a6a87e7250c4d743efa54a00221ccc9af06df160418ac50b2eb103561e0800900ca04e41c480d5062a0efc1b78a89261213341cc850b13650e6609c8a8b147a18a43118a870e3615021b7ca8b0712178c28e88032aa6263c47185cd2a7205f496a43158b02178c3d388531b8a5eca06ac009254a002403280d5062a235c52a43158b02178cbd997d313ca0ce44e281d32eb229044a18607220e54c426687bd2121035652e9553131e238c4c491290fc643d42c789ab100600242c097591482142ca98837f101900260048a4880cb002452481c101aa01948b785812f9e04e451e89b3135e2714bc289c9062a5f044e04315aaa626344b186ef0b9a18042668dcc81ab019406a891d13690b8ea988f72838f1604ba140d5801226fc032c1bd00ca512c0e34065837a04e4004944b150900264d5800900ca03520e4d2192805035695980d4834f0ed4a1740d58272215c5454065947a274c4d5800900ca16f409c83f7034e072406a86ef150e285453e949b126646f40de924514c20e2c9b28a8929462164a118a8081ab13442de8477292a0354418838b14c25f3c2c2967d14f9072651e813909a216f423b83f714f6072417194951056035441895370702528c5408595016655aa171c1c90bd2147431186ed0dde2a1c1d282e710ce033ca15970f058e15941a6831e834f26ac959800881ab13442de85390a8617c49ae92aa80cb04e49598a7e801326ac4e98a3d001203540d38aad09b20b8c5588315151e019449993232b4629aa032c5f70ae6019218ac6ef09b20fdc59691b512662aa49b394a3155d0b8e51e8aad09b204e453f87a71cf253fcb818a8f155e1bb410ec4b51b99069e00481a714a1075e16c9606834f1b3451e84d10b7a17d449a890f08ee124206ac139147a18a43118a0313f2282406a8e790e36283c4ef86ef141a21740d340d58046004c00d802101aa27cc09c89f9140628f40eb821d0836283a10eca0909a2277c1f741d781aa18a43118a09147a280c09c89f90dda1c6c2f387a729fe281c26883f707f259f425a8a010e66161433e97b3010611ba06aca09147a280c268813913f203544fe81d70dda12d4ac241d789a258d450789df0dde162c9e3893912c656120d3ce352a4d03563148623141228f4268813913f20d141cc8e790e36283c4ef86ef141a21741f4899507d500264d589d3027228f400980230042006c50a8a9d06de075c0048a0313f2280423b883f0ae2283c17095cb126624d40ac91bd121e44a4aa480b301aa27cc1d59637058e27a40d3821d13f9069e16681a710b228340d5c7e3283d069e1fb906f20ee20a41ff941f0b15035641f8a0f142a28042de80d513fa554c247858a81ab0b841cd89e080cb2a3c17189dc801328f409c89d31356285454e836f03ae17745058a29107e03540048a8d151e2a6453284290ae204d41ca87a12b9624cc8a989250b264b52004c9d31356285454e8139147a17741f98065156226745528a770b7a10a42b88135071217c4499893722a649240ac9219034e4b5405b80b50b2605fc492879d0356279c88a83392806055c0148871001222e443d94c105e20c4a0d5caa50ae22ac42de85f1126a243c1fb948f2a02449a032c9d31356285454e871d147a) (ReplayFast.packedGroup 6 0x1d9c15d8a6f1e1e18f41458ec71522493c21d844126964172552c2e7044e08fc5378aa5154f39d41458e66954b03d407c83ed05761d9a550c861151e0d345504aa392e652ea550c2e707e20fa413882790576539254fc34d07e12a763fa8374951f21841738a8f03a22a1c1f84a99953a2a64a778a9f20b208847ff4a9f84463fda54ecfbd1f6209041148e5b29de3e2a54dca991f7a3ec41208e5a95332a6474582351cfd2a6611d93a0952724a41438fa8952340a4142905e951f0b9c5168861151b56f4546961b20d12a36a0482871f612a2e1fc83fb09860022544cf9115122a2c14382951f352a2e7d6828f1f192a267c8941d052e3f9a543c26522e52a161fc83fb001213dc9a34a81813a29f68ce96b510411a36384868d0ecd28b643085d92b92074453e8a2d104129fe381876694fb2184173952894f70274a8449b58b8226d253bc0330c92538253aca751f66408c142904e94eb29d480682911f1d29d614582871f4129ce2e887f10f1a207a538cf7b1efa0a1c7c04a6f94de3fb41428ff094df0a441458fea94db25cc44a4a6ba81a3302534d40d17ed1c0e38780090e0529962ee961694c31624bde89452c9256d252ec039280906de9bd81b694ab389c6244a518b9627248c14a49807253e4a0b87d6948300e4126915a947b1eac93a83309473021c3538278946709047dd4a2d813a5ad2514c68b12890cb62ac85570659289693a9756944315741964a1d9ede3d842208f669437062c1b94a1994323c247814a1994323d0c1118ef69433089c1188eec848f3cfc72082471e9927c658484df1601100e02195f50c3246021acc4032e6227c41ac8f10942f173c2bd91f09067130c26286ed01665a7c4194a09a3aa282250ac7ef10922082507c7fb06ed19d68de91ef0ce9283639087291e65282e0c1838512ea0f32504c5850f4e214495a4a078bb24462501d53d241a4852308c0690c22534a500c6151b511de63c4877893fb161423549f98012491c38d49f3809624f422480290cc127c6b988f3886bb42bc847835d2065275eae289d693d31b2469749e78306596a4ecc34513b248b24f2c55313b249d24f0d1952c7a2fba4efc33d186d277631b86ad26a21a024ecc64d0fb9275e0fd865b2a29275632b92ae92d71484bb148ab8fda0e1c1e6919312d623ca43fcd7f1c5e14947114647845a52ea20ec51b0aaa152cb4d841d007611c2205c6630c72090c6b742ef8072098cb6f4209ad561a0a036c5590a9605dc0ce8178800b01b46e18dcb000a36849d882951bb501b60028da105de45fc3238d67000a368417794191af600a410f824904ba09846e08dc91bb2012c332840b1ba6111c036888522f60824180830503fe371a205c00512ae3682177c0051b42155c2a58ddf05de102c12e82610fb5102e00296751b410bbe0028da105de457c6e442ef8c8e359c6bd8029000a368428d85590a960cd40a6817705de087c12482611b82376402586650c72102c6e9913708765dc2177c6471ace05340028da103d216b42d5851b0aaa155c0fd8dd30a4a2e5411782471b82376432882a30ce20a94ac182ef1bba132c5ea8bd30dde2f423a1c65b0fb5191e00294811b410f0e3a886e086af00ecb4d42ff8c7a089c332868285df1d3c3a18b04820322e445690dc800b00146e489d905de09446e0826b1bb204046b383c30c8e00ac1ab91ad03e90bbe6f083570202359c01589d50786191c4ec80051b9207d445588b3116a45ec444893110fe37043e78dd90546275c6bc804905de0ba438e82fe85df03fc177806a90ff24f43e78dd882030d5c6f089d50786191c4ec80051b9209a407b803505d23c4c3a38d791bba040443f94e11b810d5e1ab8dd9044e08fc6e08d67006a04060028dc900aa04044ec49db82ce5eb2080c1011b0d275e33286631b820a946ee4997888e265a4eac9d9000a37241ef8d868787377c0028dc90f8a37821abcde1000a1f3c6e440059b9600144eb42ff8d061d74177c4491ba9001600289d51b0d00166e580051b820a846e783c30b5e16b41b98559054606e46bc85550b560a942658ddd0aae560c28f852105de0bfc106835713b62f8c60c8c21047a1bbc6ec8de10eb230724edcd110726361c2578dd5020e2d4a1abccf727460b8459b42ef9b9e0f0c19a85570ab2371c19683570606335a002c51b000a19243218dd311a2376a002c00505de0a9c4ecc9d71b950bbe6e582ef13af0a446e142ef8446275c1778dd3006635e4a708ddd05520012177c8b5126222cc44482230a3601044ed8dd513b23764a4f84231ace10ec015804b00da0bba4edc0410a36116c24e8dd9083e1994b8849d98a3623446ed86650e561a024ebc9d913ad001600289d98c8e18f46ef8dd90f823782002c005117222b44ebd0d910ff00bc177cd7b033a361a002cdcf060e088c28d800510fe22ac17792d70412376430490d9006600ac6e9949f1acd0bbe111851b0002012c86c90dd1ace19246ec949f1ba500166e78307044622546e783070446183c4eb8dc705de001410149d78aae0cd42ac820106625ba24eac3e51bc1274e4e98db9051e36824e9c2970516376a4e6cd7d029a35b24e4c54b2ba5245e2458916938b199ca63967f0ded2706a6388bf112202ea4dfc75d0a2d26e628d95b8936b15b4926483d8ac220f426148c787a2))) (q (q (ReplayFast.packedGroup 6 0x21447874a9995323d1a7bec6670ded04fe0e2813e93b32a2ca3047838f561e0a48bc02d122d26763d589d881e703cc4ce4f7b8e4a53a27adc59d2f5d0c7e2ac831e9ea708ccb854da187f236821bbc7fb06ed1de63d2877893cb15944f2465989fe196247fc02d11fd116e020845a9e87161cbd54f23899e449a303c0b70c0d259e2f296b289d300d4791447988f213a2426c84d12cd3cee69796f4805f00bcbc84f39846652d278bc7a926413c4642897b09e1f2a2cbb64f0983965df2781c55f217904fe0df813e9dbf025cbd14ecf8c7a52da763d187103935ce3ff8d729d5b0e4c9d34ea9a33611c25c6cbbb070a2e32753c4af138909ce10682d904e537e697e8df88bbb08344b68ea928ea09ba29fd1530bba14fc7554c4d88ee31326d0c61b0c5a3682430c3f907f62aca40dc385035117463c885330ba2216491387f510c2206a109c14704260cba752c3492a1d399e9528b109663426c73346c58d8a2cc42cf922f240131362679314972f31345cb4e8b877e300c8574e7f867a46a2733cbe52e052f464288bd0954b0e2c5524e3591ea58fa718d191165d37e60c883b11bf138be38594a49bf35d9c9be45cf8a361ccc2e7913f261d22de3d5857b069222da6f0c33d2c29377e28d965d22ed377626c8cae9bb713140044dd98d9a5ce2626c339067a31326eac68b0ecd374e14690ca9b9f45d43714dcb801251626e4c2892ddd17762ee938a9b8f0eac7a34dc387fe41726e0c2b3215136de1a5813d244936b61c6929c9b53136c93c44fb8ac21a8c27d910097c72f8c63b4da18e060fec9f180089b2b21643508585256e11c43b387890ce64eb2635c2cd18d5361e3d597529af717549c64d79ae2a14426b8d7df18f135be58792e915c135a61c3968a9acf5d945fa4aad86722ab26b2c7ab289d139e27392f09aa336b487c4d2f83d607a4137489b8ade226a1e5c2cd079534ae85783c72131344632a846c99af442c17d4c639d9e3d242928f5298bb1fbc99e4377876a06441bb4c5b892a127c2db4c4b82d23d525cbcb97175d306689d964697ef00640f5801103d2448c13882e501152e5e19b8b9697cb1c6400491da87970cdc1e54be3866e310a5eac33718892f4e08c96e497a3179c91f93bb2a260ee49df8aba972b595c932968a8cbb135c32e489b8672226ca014b918ec617f43b0490b8fda4952412c82512152df61cd8d50969752749b14b2dab5a144a582c34510ba5ed2561c5b10b660dc2560c59f0b62207a419c1830fda0e4c4194abf8cd61f7254cc3dd153118fe1c3837b0c7d2af60c18393232d2aee1a587ab2b692ae641c8f50956f21649c44ab581064ffa54cc3e520b51b6e54c83148dab1b5436d44fb89f6021cbc447438ca21d0a559c4cb00112ac626c932a908f1e9c4234aafa0d20f8c7944aad871615cc1e691910b1a59e2554c1cd1ea92a9e0dd8f548f0704f41a5957c832f16040cb463f8fc616fc2b98ea52c8e490c49989350f361e7c8de9129105e5bbc31f86ad0f052a968db8339253d2a8e2e59786921b028c1b248a78dde1f8c2e286c908ee5d6c486897d114d2a861c997408cbb15d4033865c827f04fc1ce966495271c1cb534a9189b65262547ce951f9208fc8624a71928a2072537c573252d24a619b8a22836324a40d8828b152106c65498fc2831f063c1a781b0945b02ac041858725a258c4ad048618db21b74a519217008a4adc9cd418f90c2063c01f8973a80a505c40e418f831e29bc0e882e71dd5063e5378a8f05ce28b4430901707821c74553818f01ea03e407283ed0ece3aec15d8a71045a2a8a0c7caa705ce28b4547901714de0f0438e8e4b12e62a3c1738a2d10c2570c5509017154e29bc725824527122a2436c8aa514e20c2c556876707320aec236926d031e2aa47c94aad8d8e570c1738861099a142c28484f70e7603f41f883ed066a0e045574aa785ce28b44308a8f2712570c550901715121b645378aa507821c741438aa71c9e09144b98a71155a03f47774aad86160b9c430876705760e64936818f1f7e11b4554cc631552312a4b9c24512e624f2553c2e7202e0f0438e80f501f203941f687671d7a0aec538948915452a9621d934b154a0a1c7e08441088e3f0c07c8e4e954b3e542208447125203e47254a6f945a0b9c4308a8f15121b6480b9389154a0a441428a6f08764d2c8138441088e24a407c8e6894df2184ae18a8f15422a94142829105ce28b480b8a890e3a2a9c2848767155a29bc18582bb07da03d41cc846c955b08e431e82ff129245eca5d8ec301ca39a40158aaa954f2a3c1738a2d10c2570c5509017154a08e414282910c7a2a2436c93890e3a4d2c8138033154e1d9c5568a6f15560bfc734894901ca45eca5d8ec2955b312c15d926d031e40946318aa9872a2f92553c0fd1e292a9654782e7145a2184ae18aa1202e18f454486d90d8e4e2438e8aa515522a9c0158aad099a142c28484f70e7603f49a583f107da0cd41c08ab1088e2aac5574ab1a0ba0a2c8094aaf98ba316c5c88c59189611dc2de813109222434924831912c21e6495e8c62955b0b9c5168861151e2aa4553802b202e2a9431e8a890db24e2438e8767155a2aac53782bb2b812ab621d8449088e4d2c8384aab80961994a1d4aa990c228b41739017154a2a2436c93890e3a03d407c80e507da) (ReplayFast.packedGroup 6 0x40c049831c901b0adc3b046f596c62db42678b5a8d3f5c84862431d82060c7433ec1c11ea90d1e69e8d4309ba353a18ec31d068e17e4081431d82060c742fcc1bd1ea915f626e8b62863b023c18e80e12eea44b464c83cf974e2cfc66787ed1c61023e0c2808e868f2ddc28990bf2ace2d8a18ec1bf1ea9040e1a38aa90205084619c91a88207040c2e68dc5248223dc1e785f90afa0844b7f80911d2a2bd4857831d0cfa2ce40338afa8cfb234c19e8af6863b2b3456e8ac7063a36b2108c5cd11ee49046e296ff04222b3a2bec5cd11ee49046e296ff01223a542be8ac48bf30f3c9fd81028afb2ba40338ade879f0f3c7458b8d16950f3e08185cd11ee49046e28f550e3a209c2fc870d001243342c08d9726da0e0433e869f079e4f4cb9e857d26ea2e443bd83350d8e0f3447688ef22a644a44048bb11d562d0a34fc67d0e1a365c1c0936d219a209c38e8acf0422087c35190c510f6198c4ee877b166e53f445091291012327233ec70d1b2e0e042c085f915ce2b94004870d13422bac9b6973d0afa4dd43bd8335079a23bc89491d715e508460488f911d29040e7aa8b1d03962fec10889e919f20b848579069063a310c3d582e10d460d24be3939d041a5efc34f855304ee196ca8781030ee629fa18ec7ab063a42648e18241045208d441f42119eaa2c740e58c992c4619f43d38bfb251a476438693cf0fc20e0410883cd0dea23bc5418d0b1a3244a4b9e85c5101a1b1ca14421185c21c3433e87a7066a2e5c8e186a3273a2fdca1487670ca6040c10892088deb060c46a88d3026a2eba1e7c38105960a9c14d82a1079e3b2c819900711da013404b86b10cce454c37a895b12b221dc449820b26b209f24f4ce8b171a306a18ec31d13d2401a55ac50914592aa655a834716e60b7c7aa81d1164e24745544bb99abe0ffc6a54b73923a2fea55acb6b068d27a61168221045643147c68fc889132d6c0338b06868f12241a389e9156a52ac5b98bb9163e2b24588812f05a2206a426d4ab134e26ac4264bb9a9562c4a5d9c1990b6d2e361df94d1215d2dcea558ae09037060c40d4b4b98420efc6028c09215d2ad655a8bfb19f22e9c64c8c89025e060c0d482d119952ad62ec87ef26da285440f86b30f1e1b924f4cff113d22d2c55a4b51a5d231e25a5c3a1215e571c5fd4ab59eaa07445fd8aa9999e32249748b2e88b30a9480343479b8a2d2c55484891c36387c2ec8589156a33e485783bf027a4eeca8987ab157648fc1a585670f121e3ca078945253620848ba818922a20d1c19786a9042a11648bc9130956b162470d8e1f1836303c6178387215e0efc09e8abb247e2bbc3c7940f156a072c8874b4b9b8a12242ec858926da1e9c3f78821103e52743c48a4517c927a69e084898912371469a459b83963d52244cf55091227a40ea81d115dd12264f48bb31eaa07540e88b7903a22ddc0e88b3f03a238645b185c50d92509c865897d0b361e9c9b1949d0caa5c5c85b8489217d27a67aa89e91696074c5fd49e99eaa27a45a58bb303a62e345a88bb917b22f5c1c28b73215e25f48a983b92ba92d466658b511a320e1446990af06720ee46784b518d92432c5a887a726c6194c32a949d216e51cc2c28d031a252e366858bcb070a234c8578339077233b25a8cb7327d647924f4cb4b128634c44f48b8c96972ecc6908b5118222ff46908bf516962ffa608cc11183a0e146454c1d991642bc5d488d306723072608cc1116962c8260ec3b918f130466088385167530468578b3b15a6234c19c83b916512d466908c9316a22d3a5efd14f0a2242fa5a8cb5116971b2486587a70b022d2a5d9cd3517662f360e98f54928716044a14bb39fe634d45d98f54978b0e1c5724bb3971a2ecc60e8c1097672ecc83490af077e2f145788b4f179a35645ef8d631a3a234ca7e8335114216043d587d922521dec8eb4bcd968241a40c187ed1d5a239c1448360978b1c8c86682b5051240ca5d9cbcd171b1b9c8654af5971a2ecc572838715e92ece7c88b86971b2ecc6298d09071a019c5c64bb39f222f141c98bb2979b3fec6158c11215e0a6c8198bcd051a0ba47e4819d263609747728e95029a4262608cc1119f65f3469b4c2b8596348c36686cb1855307660e8aeb0d922bca60ecc1d0d9233f466a4c1d9fee349c1c28d0e982330746188387182133ee1c6839319f530ae65c8d0d1b5a30aa7fdcffb05d133f61c9838d19f93fee9a083bf215e300c6914ff7871a0e4c67a483f9d2a3f2441f90069fe734d47f8c1d51ea934d63738d349fdf07447aa4d61830658826aac2a52ec134d68658d351ac21b346aa4d2183ba3d524f4c9e91a411baea9e849b0dd53fae30c86270dc53f9e62a91eb18f129963f68a6513122a827dec2dd15193eee07d8f549f73446441196b515113e860b18f4e9f3b11ec8ac950915853d7601a93529a6b1b2c3678d529a4b0e4c1d08f5c97bb59746e74b7d869e2df25e7d79d22b6010c0b8444d889a463a3dac6192d0d085e3da8216979b2f3c5ee86cf17992f3e36586cd179d348e69186cb0d9a3492691cd350d9e348a7cdd63b19253a1e1ca8e869f232bf40338b469f1f0f841ef8f54914f134c4534f8da9f23a527c1c28527623bba558c6ef15613e061688b7e9eff19240fa4401870a1002229c42d08a523761ca88dc9e1f)) (q (ReplayFast.packedGroup 6 0xbc112841e805f432c7e4828d20663a54017843b051a40cc14f90cd00560a74765804900d622148bd94c7083f0a64803402fa196190c2f5841f217e03fc9c08517007a010477290b7005e1d2220fc29f219a07b486584cd0e4212fc54587d3216e010420f864f27021d7c07d8c5f091e37fa3e9c4bf219a432c39084cd091623fc62c8d3f12060b943af888b2702235401e8ee4863f3f2474a8e1b1c3e087c547822504761d6c80390990a26145c33887d3063e10b4bcc48eb8e3e532246ac25504d6401c84c804b2f351d2638e875b0e92431486684472991232632b953489831cec26048c38dce3c9c14f89f52bcd229649894cb219922561518eca81df03bc046467d88821022309c2af1d95166e2cd84df16b9041608285168bf70b6c57f459b96ca13845aa44f38caa4d2a25fc4490886431432790b6889703d47aa431d8dca1ae4546424181fa3d520f2c30710f1040e18e8bcd063a1734081844b097e23dc0f290690b3651fc5468dc501223a541209401007a010424690b709e62b5a120c237048209147e49099150e43122cdd0cb20d219f435e41e583ca1d54b2241e59b8a173447b80911d2a0d5486585370b3617ec80382a305420a9414c8ecb219a40cc02480970d5a079413e88c9112a07eca3390b70c26433c1fa802d15ae21f4292810b007e04ac7724895851a3f2241fc48b216d17ee11282331f92546c862459b9d2a166c819828d1f9245cc0fd90c52e4231843678c588b371c7414c829d053e401c76590cd0d5a531c4e288b9095e22b485f875b218a3ba485b81fb0b3513ce58083ff15fd12fe7f882e92caa41a2225c31d0b9a040c0c58e1b1c3e112c16d84bf09e61af454691750bf600fc32b95570dd113ce16d9069091219f48658e1f1c361734279828103da23dc6e2818b26365c7441f86e90fea48442db83710ee6028c947868f27bd20fea0080410d324314b908b468cfb0a4c7e4803f280112fe081831d08960b6c2e6818b1c36387c7aa84bf22ea17ec33e83730fea1ba432b8a8c8cfb0b6c2fd85cd0316386c70f917511ee0674a008ee5091a003c0208b1b216e149486786530dd21fd41b896ff235d17ee2e6818b1c36387c8ba83ab09e62a3432b86e9242207fc54e44f385660ad448684f327e112fe18e810308960b6c83485cd11ee1c7410f90cb0d7a12fc69585fb1f921dac131824b04ca42dc74a9007218a1904bcb45fb85b6432c27dc29320d112fe70d8e1f121a12ac25f444b863a040c22581d505ae50b2225c44b1c36387c79386e71a46432a225c44b20d213ec1d583491a5513ee22590690cfa13ec85782d118f20e2457844fb8896173470d8e1f09f658b44868f270dce1af227dc44b20d2087c70d8e1f17be12ac79386e721961af425fc2b3056a3b2c8668723056a0ab486690070d5a2712225c21f0b9a0d5427d844b17be4d0470f8e1b031612fc5ef90af1e4e1b9c865821f0d4e43142fd90cd053e45041b6862127ad17ee38f866318f20e2c4ee44bf8ff617ea225d6651c36387c79386e7219654c40c584bf041a20fc6f48a3d089627948d2483f841a401c135825d04d243147e48e951dd20a3485b95a7206512fe70d8e1f1e4e1b9c865821f0b9a1604b2284bf04a209ac12e8269200e43147e48e950c6e012cbc7871f219a17e614f93bc897f59948578e1b1c3e3c9c37390cb2a62062c84c85f91d9612fc15182ab12ce401c86687fd0ffe0c1c4078c790e3e43122fcd665031602cc2fc89670ffa1ffc40787dd0ac2132c14f93d706d917e6255821f0b6212f41b990cd05321ab480389c5298e1c7c45c90c5115a09b41308e950b375a547e444fb854e0aa4150829b1d96433480390330d62531c04b88c28913075454f433784be098434f431d866e17e418e83370206062c27d966b075a051493091cf2cca36845a6859b091220fcb179068907f599470d8e1f053a40cc3d586a10b0a1f54962917f234a3f243298dd28b37529c180871d043e0834803859b08761a948628665112a230449882ff0d063f2431d86f592ae42da2cdc50f0dea42fa27dc31d066e040c4528c99076242bc88e8c770716333a1e7c2af15190cde081831d066e13ec88e82e120d232641e783ab215e34ac1a4859b071a31aa2cdc2cd17d10f3e64c833717f6166c41f83cf2132232e5d3833918ed0f3e88e83cf066a0f344768ccf264631da2cdc59b11a920fe0e5808106a24d7c9c144fb82060c747f783378316387c4658d21066e0eacb32834b0b1248fca8997bd0d2e469219bcaef1196348488e883f066e0d449bf938309f65584b0090b711d6247c6768cef19cd247e9da891f19664dfc1a8938309f61dec66189b5194d23ae5dc8d56866f232c577911d165e2dec5a68b07026a1e8419b9110919744741cd90af17f65b5c597839516f520fe0c58e1b1c3e447416f8d2117f6232c8579665079e04f43c187ab0696162491f9513107d232e38e8355054e0aa414d82a11d9643348199007012e1ac4333827d119623ac37b84af16c642fc3aa90cb0a6e1b3c5bc483f86e649f434b913e863b0c7408143cf99e634cc1ca8cdc863b386c70f8f271a69040e081867d020617e4081831d107e0f3c1db90af114a2d34667838719110f3e41f810313420f3c7aa81bf19312686553810291ab2e5c94a448995b202442448e94907f) (q (ReplayFast.packedGroup 6 0x431411c844108125aaca654195894e12648ce83650d7207b404e8035094a192c17782c700a203940ca91a7247a1fd43fe866f23f211e434795dc85df192c0f6805529de0abc01a919d032a1652159c10503ff0c1485f90cb03fe431431b90690e5a1d7c01782b305de401c11686650d7a0adc76582b50c8e23048bd8931119a1a0c16a84411a5642dc13181fa85df0ac435e42b383fe0c143b490bf20d2432c862872d0ebe00bc8668a8b0d5a1af404e8a41200e08b47538ecb01ca014419082b304c60bbc1f696548643426401c81e920d2014493882b3004a42bc695830718f23f9c179958a860b07fc3af802f002a432c862863720d21cb424f83050d7a0ac415b90071d9608b481e431d8cb61c0a182d0cb218a18dc834872d00721d8452086bd060a098c8ad4305a0d2401c862822d007207a4182903d1d950c1684c809d01f241a470d8e1f00a20acc93890af1a562a54183912f004a31e47f397c905e65ad20ffc75f020353e401740ef80a203ba017d069002a3a54080802f020a42fc24384a528fe42dc10f844303fe43143988687292d07fe016821f150e093c84c9007009601ac442888722f623ec20486090c8a53348678301060a07fc847416f8456081a082c4a1002900be86581011d2a41a435e816f217e00bc15890072312431449e94b31ea500be74a816f217e1cbc00a8487219a1ab408281fb043e0c748628637089223ac4a4894f22f62464b3684e3005d0c7610f8a87049e401cb3684fb22f612bc4668ecb05aa0acc695416f9d2a0054243849d216e041486682b1200e265c8c490c4820b42dc3208e95002a121c8c490c5048a040eb9094972d5623aa080ce95002a1d7c8348fc9046e00ac24384a1094a42fc85b86490886102454689031116539c0358ecb0096107a079cf7b112902364208c78805f184c8034015820600bc079816f002a23247e440159c3e386c0b780f3006a03dc0588101218a027c04c8189270240cc04690bf002a1cf4373859b1402176498c8ecc802b18f485f8ecb219a1c9425786b1221a256c4a68015043e08f4b968c4b2131005633189c50d06401c21d8253002904063a7864b2ab102360b780f3006a03dc05880991d96027c9c090330bd6386c70f8755020a023418e86e70a264314a4195ad216e0a9401990070cca04048aa416fa76203cc22580f3006a4e0454640f39c36387c0b780f3007e51fca8d8657043e09248629697219a0c7485f87251f764334803803f270202c481980990d620c7e7538eca863b03fc3aa9559016103ce0b78e951f9200ac07990bf063a431454784490c7a0c7c0748ecb00923794035431f863a431454780f3217e3a540b78e1b1c3e5c74b8d831f08da010432a839907de4c9421786b525361ba218fc4490bf6166a18ec16f1c36387c4cf80270bb20c72079ce951f9205bc16586c70bd6386c70f84cd01fe1d5418f85170a261b9c21d842d118617648198321218a18f41fb86ed01e65a5c7659483216e11bc2b482a5200e4bd44cb8735291a51e21fbce950dce176419090c507ee194ca4190cf103e42dc2d895ad013202c401e8ee52e524e7c77f43f78dce176470d8e1f063a1b92190ce1b1c3e009c18ed17503323d520b7d3b102dd07d6016863b29ce50dca65416fa0d23a5470d8e1f1f9200ac11b81f5015602940b790bf0642431439884490c7a2aac80381eb063a11b41fb88d10caa0e641f78563085e10c48cd912f27f259a48ba81170ee618ca18ec321218a07d474a8fc9005602ac0b790bf089241a411b863d0e622aac80384f3063a0f3c76543218c9607d40528a8d03da1ae4af386e50dd22a14514921082df3a548348fc9046e00ac0758ecb02de431431e831d0caa4e6c21d850929ce4d54452888a863b3f2431e8e9520d208dc015972129ce22144458a8d22f624c432394cb200e0ac486641f59d2a41a47e482370056386c70f81f5217e0c748628731089218f4555900703d60c8423683f70082234432a83990ba610bc218912f22ea18cc53986e88643431474a90bf0892166c5aa876709a21c3c5ab431da0d23f2411b864b063a2a3435c86e50d4a2bda18ed069217e3f2411b859b097e1a8c57f41f59d2a41a47e48237005617ac0b790c50c7a0c7421d81f50c7a08dc01588b3116a222449894e729963b2c26090cc863b3f2431e8e9520d208dc01585170e7643342799721299625244a7917b1112539c546848f1d9505be325874d063900be017848b290200d407b93812941023610f80f7006a386c70f8105218a08f41139099200e02249ec805502de023429684570642159a082c75b08ca0412245c02f006a1d7c3a4848a907f0224046845708c654ca245d0692196235485f872f110253e48628769091602140fd883f18c9122e3b590b709163972440c0351101235601a80f911034e0435e475fa0d2090686582931f9107f601a80f929ed00be017824103f91d2610f915a84833a54865951b218a22048038ee90de907f6017803f1d2a41a4120821f048a07f48624241807e1af49c091890e921d7c12087d392ae11b23afd0cb218a18dc834872d0d7a3a543b590b72e4200b4555900705621d8469f86cf1a991d262ec8537150104e609c8b6489f759b4b3f8f7c805f432c0818fc9005e13ea247d66d083f0abc803402f9f923a54865828d2066) (ReplayFast.packedGroup 6 0x230e0b18f76916b498466b4825867a019c2ba88252cbd22961c68ae0889b1eac09e834b1aca0eac2268330889f300c227489d870e242a44ad28718f122063f68360907f1c5ca32483d8306299240dc5cd0a025e7a3dfce3f1e6208fc775476f8e8610fa227c44f29ea33823adc75b1a711da639a8b528ebf146c5ee47358e6a2b9a3adccfd183d113e227875a836f51040db45478a32151a3adcc09180906a636582d12d1206a42c7897e8e9315848b4473d871a2f1239dc3b3141d1cde097881a8e6b0e4c59b46f79c7e3cb42238f308deb177c3d093352aa51b466e483608cdf54a4546448d891a19ba358cda322e904e609c8b768d5f128428b468f815a1b9a343c54f0ac25272267cd451a92354c2678d5a8d0317640c385b68cfb409c76b852520610bde08982f68cdf42e4747844721610d1e69d834680af0244958858500ae11a2335c1852fad199e1fc83fb1bb5196e2ec95248c870d941634641813a492a316c099265d184e114822d2129130e261883d08664eda304c7891d8d17ee32995628bf302a48bc93788a1f03ec7a7405380a638da25bc7a7096e4daa271c5152b76145a265c5d724bd13064e68dfc832b18b41fd8be5032912fe07b80352b5d127e24f8e5f1ff1127e24f822529e63eca24fce4f04463a0a247c3d92fa1123624690b308923a32246c44108863a42233c4672181122e7278e93051a39a2210c421217511e68128fbf051a42a2233cfc5051a40aa22fcebd051a3b0a22cc4330a1d10f61128ea6884340a41468fc2883f111c018440d839a0d3c1f843f78cca1a021f7c16b02be159a18ec1e906390d760b281dc866f17a48d04321a5fa449218fd4d91c110c4697e81b8861f067cb0e80f2860b51f40ce848c85ff3d7413c405b8072541a02cc0e300b2016a177c54f0995016602c80e28567385c70585251af9082e14990c08413015401a80f9107d07d677782931e9d07863318667200506561fc8ab2820b10ec2104103888e07d2080c43b0886193c85a40f3833e2eca044c1ed227e5ad2017c0fd1e9d005601780f3032a02244648e952a36431400a823308b100560178195011200544648e95090e1294a8d947f216e431412483370c76525cb7d9006811303cc01781950e7a386c70f8fc90202087c6aa81031d2a0a948038227218a192cbbb918d08ce1efc2b3803501ee0222081cfc9044a1162080c19501e600bc00a81031d2a04140f09033054a401c7e4849901ee0aac7658209218a199408096fd22a90826359873d0c9619ac1368d8510e25ddc9e084c50e35040e7e48195002a040c8038105217e012c0158487094a42dc3248443295d0416082819581e600bc00a90cb032a43142fc8fc9007e1d242fc8fc9053e40cc357848704123a5415290070cca097c0fd90b72c0a433c1529007053e40cc78982a91d96025c8aa88b9112623ec13e889d06aa0d742018ee4841317e47e48487054a401c1058209217d082e243849d132e42da104cf53129623eca4b86f4832b03cc0ca802e83c300bc14f80f2832b432ca8d85f91f91040e07982a5005d03ce0178015219a040c07988c91d2a065486281e1200e08cc3318e95090e128425290bf216e5c84392863b0412525a0f0c02f020603cc124947e832b00bca8d80f38206433400a8fc9032a431407990070942129408090bf216e24043928441129e0bfa080c63d090e128425290bf216e00cc33e40f3a19a06548628fc90c7a040c0178015090e040481984a1094a42fc85b80330882102447c892f01e506567e48103219a00bc00a84870e9e192c1059007032a128425290bf216e0acc74a977704da4bc40f097611e263b2c25781f28567192401982250096110cb8394c08417192c3a790cd090e386c70f82a304aa19c491d8ecb08760a6481980970942129485f90b7095e00cc324840911f222341058e952eee53bc9ec813d11c1082e02480ba83e702b458141e181ee0ba478983d50591065601781030e9e005470d8e1f0d7247e4b33919c8207433401780152196040c0ca9033051a56da0cad48121963f24321829d05323b2c803804d032a431438f82272f1d06567e480f70532401c333829d1d96013414d90af0c861ab42438e191c3a0acc0f99761032a42fc39084af0dee256c4ac887711fa250410586d1061e0c4418681e1216e1f2422f41e183c20fd42068409125615b43be843d0fca1dba159c6430d5a07fc85b82ef093a1c8485f41ff80665382081d0cd219600bc00a84871d2a07fc01f951b218a18dc38f82b30e92040a159d51b218a07ec24e8249217e401c2248f3883ff3a547e481ff0566401a177c49d053a0c7c85f42b3a19a0894865828d206600ac32182b329c23b2a159c29d005d07fe8658fc9051a040481941039d2a040c85b419581ee09b42329199069e0242080c299005f0acc85f8101218a06540ff802f002a41a43988487094a51fc85b821f049a18ec2209007000319943418949129645ec47d820700021022080c101032b065415990bf03fe41a400a8fc905de43143988a8d05620adc25290071d9642dc2208ece85df07fc0ca86b30566005470d8e1f0c9619ac39b8a8d10e20adc24c84a7233a07b41b287f513f2207c26283f91289065615990bf03fe00bc00a8a8b14ba433483484871c36387c7e48a8d094a42dc0198649032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326425c8bfb07f2333c1c680cb26d235d49b78c8918ee0f2c621447580123c22065c0092f062914065834b1e11032e0659783193229141fc8c77191211d466743cb86f20f2a23ac00906f212e45fd838d148a3c241a88c43079757441e540cb80125e0c0928121023229140e59223198617642c4818b0fea48dcafc80ad1e124b44781910f19660d44065866918860dc454e82ad053655e4ab88e490212109c4818ca687f700249b687a710921fbc8f387110cb247b4a4e8be487f300249b687a710921fbc2c4871123da1f5405691e8868b00245298f0908ea331c1a28c9d09722ffc1fc8cd106a20d2c6238c7b09763334a56914b07f512ee09a83890ad62a621fdccb703960fe46688351188e11d41fd8cab136619fc26e80ff229911d60048a5322850fee1a28c9d03960fe466883fb06a2311c16980ad0d1e51ba1fdc00914a63c221fcca532c6207646668a5307f224f40e581d9199a0fe40568cab196e26cc26d978087f312ec66384cd0a12140c27b93c7195632dc65f893507fe243c7914345869e57b463d8a532c6212e45ff82dd2a825edca9f8381074e323466a834510d233321a2d287131e262c4c487a10fda04d466385190bc212ec2b589850a9213340d7842708ea32fa0cac56f0b7617cc49f88f5126646f4924851902620ce43d0838b236e258495d83d1106247143f584fa82af002440e85fb0b96160433640238ae604bc1c48339241e055a010ca7f00372a24009c3e52fa100261fd89ab07f20024a458013135624348834013868a26ac056882b121a00242f2801307f6147401186310042006c3149503032a196ca98886d0c363dda314c9ab298a186e07e80e70ccd0d164d582dd0036008c0108013068a540c4d5890d015a18a430d86e50f450d164d5954503a200242f2953f07360d3c1a283ed0fa21ef4bd9482b905626aa486ca85135523762e6974891b3110474d487da25a077243ac2971f611e8e37e8a888d7b2a0c35e901f051e421a2ffc4a10bfd1e760b18f4f1e2a3e0c794431988f645d42544313869224320c9c589027a0d2c0c983ab02ee00d499342f18bae062c3fa8a07094223720f3c93b2c8d078e90d90f882df078c0f383128237012408d80290a3204c443a887d111e22fc024924901760bc44928319085605ba178c8d9117e1e743d182f102de0c4a557c1852fb12aae94084b495531424b6d4419807e111420c95a4954f0c241c683cc94cb062c3fa91a293eb1fd43c894a3104645149cd49278ba62992486c3f32b1e2432471c3ab078920ce19e856b0b7617cc49f88f5126649241c5813112c20f4411592ba895b46d49ee86ed1a3511d63f687a108e906be4718135030606bc256892688eb04d40c1847510650346068854091bb1264b39471786f6363c4fa44e78e2e139a334c7f5235e565c42c921082ab2ae47aa404f8fc615bc28c833911ba1bd40aa9213261a013c334811b023a0604b0594c295470dec39b4a9f8672055254dc72902f52a664bb927e941716fc1bd8a0a952b16fcad84a8b806a104a064c0c91bfd210e21484d50ae204bc421949894bb0b2c52e8a6095071af4143829520990fde11883f694ff528453f8fe9051e3e7a53fc28b052e4132532c1272205256e4ad907920fe1c84840495b92b61cac392908292b7256c83d4a61a1ca1ca439790ee94bb1c9c39890e89473041c2fe89be91530a3c75d41f587c20f8c0fa873d8e7a0a4414b8f328e7b3bac14a8ef883eb07d439e478b8f160fca2cdc0d31b95149e2e188a111521a244c8934f0a4e14e42b792fb17b515f62cd8b5b0afa2dda516d70d24620be23d4c7a9157d14462e58aa327ee14424e6c9cd162116362c68e86944b2c148784875823a046c43a4417882e46c2507cfff1cca08ec7c549f999aa31ec7138bfe93eb17846b094fc93e71cac83046938d265be24f4c0792b9d1a463d485850d2127961118e5a93bb16f4b6649cd9ade2c8a20bc127082e44f489749c59e961cc47a647bf8f7e271471d82451ded038eb7480e300b2005cbc644b1ab2212c24e2c7bf047208dc72249a18ae604bc95c945692ff15cc09796f328ad065600480d3032923fe5f78bed11fe30024b3ccd3264631e20cac61b03290eb61d69664836f0e940db495b8e3e41f24acca811519253e35096429283168c90e473d9f1e2aba39ac73d0e6911f623e8f9c8413095c104403b80764baa49ec0ad12791506333854091d70d4451c44cf868e133a316c0eb0c591a0629086808207091408146378c6e23aa25fc253097d016e126805a8ef30d2c6c344f3894a13ca32cc7f10ef117c632c85f08a7f060c29f46c58c2e1b12430d3ed1b291ee63dc97ba8b2b21842ca423384662aaa49ed51f145924ae42c8a6089d3094c274491f846627ca48cc3451449243640787da92170384004937a8fff1ffc9d249059e7e2a641838f04920713344824309871a0c2247fd303250d0c2e0de80cf015623fa161d577260e4dcc069870f0102456418582c286770cec7429051046e3ed247fc0a506411b6e36d94ed15351e1e33a96ee8ecb0b8428187650ece1a2c36a467592fa19d44c1430991da1e1c8a991bd0b1e1634a96413386be14ec0998309101523f676e90750a4a421247cc56b1a3d23862dd86cb1c7243e246ac5bf1831202e2df974d1015233667184d519d5) (ReplayFast.packedGroup 6 0x4c2c28589a6818b288c02789ed05960724062926b13a2235c5299553132223d4b44404f859612e44e8923314462a943f1974514a5007e52c81ed03de29141c0836d0392007c53c83910726298c91989fa803f07b40f7838106da0e341c5838713ee48cc52f4019948a00640e481ed03d21734544801f04f606740e781c103be013c51541df8c5e18ac30e87972a2a1f1425284f3130e1414370404f866a07240ef8b591332296452989ed147e27448d48a2728d20eac5118353043e013a13dc5cd0b020d8200fd16f03a6269a00cc1ed03d209ec5228a89003e00640f581ef0b9a0f0c1b092e114450f0e0e481cf038227444f68a231456294cbbd91a90756289a00cc01f148a07a40f68a8904f6072400881eb03de00645118a2b0b9a4b841b081cf03a6274419e8a111a5e09c4353808a86c318ac30e86010c0612841e1401f948a07a40f68a8904f618ac008801f03d618740f78a2325c20d84372885f01610d8642d85fe84f709ec18081c903d207ac5228a59145619ac1b083391252274450884b90b0637140e791b1239223ac42d8d2f04e227b41df8a3f1462294c0ad87bb2d3214642b686fb084e2dd21b0c1ed03d229d213dc1c9148a296451583c528d2070497489ec84271fd4b4c41c983da07ac0e489a7042609ec93682dd2926034c15f427b842651a40e480a70c5607b430e81ef14a61b8c36590208427072431581ed03d21874109885d134e07b40f48fbc84271b8c2478a88839307240c789a6839318ac0f681e90c3a269c1738a89015a1ba20d6c78f0359029e0048a4d011a332c0538bfd0382047401e81b7018b00240538bfd149a023466581c1018a032458f40c584262ea4662856f193600240538bfd149a0234665811d021e04641098ba92466031463c81c91315084e05384b917f9029e58f808d1996074c1b08cd104f6326c58f83fb1752023466585cd2922334c3f185810c02084c1c0881b09ea32d465e85c508ee029c38b8c8a814f029c1d5896712f90fee0468ccb0b9a524466985810c02084c5268b1f2296206cb1884f519524e1c65a8cc5197a0ffc2b684290a323d245ba837b2cf631e21b0c08d22de332a109c08d1996084c1b0916f19a10d861098361071a0dfc7a34361811a332c4258cd2842702341098cca84f7023448e8cca8427074c58f411d8b9a0704a1f40c5811a332c1de83b12466334c44a8c8a814f023466581d3103652ac65a941f19a102360048a4d011a334c0628bfd06162c7a046c08d17fa215c58f408d823a326c0468ba9149a029c0978c8b1d560e148a9977f1266334487c926d198a0ee4299857b07f5023608e8c9b149a12e45fe80a719160314669808d19a21004505821318f22f5458f823583961472109c4b917fa322c1c28e55077231143bc8235163e072c6ba84031de1023608e8c9b09722ff40628cd3014e322c911926d198a0ee4046411d823a2c7c109954517f9084e1098cd10b7e2c7c5d480a728ae322c49a91292b6602b465a4213963e55145fe80c52782334a0d6c815234e1b9208ec00909722ff40628cd3149a4ee2062c0a71916031400480a719161fb41c98183149a047464d81ad276625ec44b85bd0b7617b42668cb5198a084c5d4812f27ce19dc4c78ca9294614cc41784d5008a048c3768b1f2b9a32f2109c009149a450c58f411d814e322c5a8811d014e322c5959690823b029c64580c5a9b63342053cb1f014e326c0628ba9015a32d42de9457126639e4ad18966818b029c64d8b7d163d029e06280a71751031658f8355149e292c52680c5198a16ec30d90f918f224d449f87ab225223d408e880306fe378462283ab06920b648f5958f04260bd403f8cb50d9e56acb77877b1662334a08ec0c5198a43e449a890f1266454c5258a4f06aa186c63c8b1f0b7633442398cd3015a0e3465a92a30b2e04743bd827b096a4c0419e8361195109ee3bd8a070d8e1494249411da1f224cc8a9838d254605fc8de959b0f364f748da89350d12293c525895f0b724d3c08e8ca9080a12b43038cbc818b03141c4827b06722aac66840c5801215cc3149647127e23d458f8c790f5615ec2e98a4d06fe0eac6f08c4506920b642ee820d04fe031415f462998f22c7c2e98cd108e6528c2998cd3015a011408c838d13ea12d419e8c448c370ce41c48573025e176c87c802312ee0f4425a93c3126606048a984b3823659c2053c009163e29340e59143198a15ac2dd80a719a20fe49b48cd3246e4f6c8878c78814f00245268b1f228633140e5827b18f204f41a58d75221e494c08c812124a232a4053930119690d868a28c4484f72c7c0048389149a0dfcb708ba90396450c66291c70a3a2f52109c21307020f12109ccd1042609ec7a083b30756334c63c87e306fe464213dc2130672238c63c42139916060c1c291e51142239c1098cd106f61fa41b0827b0f39084e645838522de332c30d833d0672311463c820d0966084c79583b919a60f261bc8dac8427002419c8c790f560cf462285d923ca454c49988a111ce0e140c18a4d0792369c87c959906be0d846628cb505d609ec2998791025215ec8ff865904260cbc3ed880f225e157c36b87f3226a1b1230dd16f1996322c8f2915312660e1490581190a665a3228ec0092c4913ee2d0944c8197072c065834f243d032ebc181cb148a)) (q (ReplayFast.packedGroup 6 0x288ebae81dc94372d3426c8b4894230a7414d956a929f00e43a186fc906b2164be347878b7e0e343c347d58f4e4e4a346c2e10b0a1a84284894f0d1a1b6436987d48903006411a42c385c255dc983806f090235d4161479dac464a3463789e71939188e3d3801926da20d4311879d0dda3254649853119211bfe38686fe941f2c84564925b161d282625c8ac894070cf4bef8af693f715ac2b98ba493f3154c2c292c7162927de623833d17550fe600c83f893eb32745f88b9d157a31fa4f6cb23114a2c4a4f2c7f5143524964f2892520da0a1c81c4925852a24924f2d0a9204a0a2482d49d185e600920c8c28303220c424d9c191076250ca4adc95b14ba1cb4530461f8c3e11ec3094541819e15024d5c6a30ec5269e3288762933318ec22086632d5908ce31d844704650c2e00c830a93235974374498993f22eaa4c3c34b08e925d64ba811c8b8f06fc1ce82ee838743e4658404590b6261c2e385330f22528c8f0881d008a1fcc24d81c3273525f63c894a32906280a063c0c713b125de1a486928da3170c1bd87ed070e060c8f287371142239c89486d092eb0ec4087496d8bb22a0429b92111402508435c86530809236e16b81f6850b0a2414290a927623efa18bc8db07160c5a4b4c3ab0cee259e1d595d892cb068404d46a9a35e0bec30c86210f4a1aa41b045f9815e17e2485c1250242242a4b0c7f30fe2186c4a2c7a30fb5250e60b8379181524ee002893b050e0a146d5493b9bce0a2c6d2492b9f720274544467d823a113a1d4cedb0cfa0a241d490b4925300f40cd91a7264924961479010921b176441149038fea5d3ca1948eb9dba3b8c14881f71da9238e5fd8ccf072a31da44ac1a12bd520c685d8fc30526417a415c1d10e7b1cf47a78eef05263ca240dc6970809064e3d581410661002600481928627002418940c98012032220bc009082d203e0048df881b3002406c41b7801206da3b2c0090ec90c2e004830a8fd7002455a44c38012130a3eac009252517e600485f88f6300243d840898012022219bc009066d0c8600483208623002418845d1801217422e7c0090b9d1f460048a708f73002451446d580121b523d6c00912551e8e00492168f3b0024504477980121ee23a0c009251d1cee0048d7a8e2f0024914471180123c5a37fc0091e211bee00492ce818f002406346e18012477236dc00928611b1600496688d770024730469580125cf233fc0090e8119b6004866c8cef0024993413f801204fa335c009255919a6004959c8ccf002479d4633801248f2318c0090f5918be004960e8437002410d410f8012043a314c00927f1050600481408c3b002435d461b8012203a309c009266517b60048dfe8bbb002434a45b9801225b22b6c00925fd14ee00491ca8a3b0024388451180124de2285c009253514160049178896f00244a24493801225a2247c009225d11ce004913e881f00248824405801218ca012c0090049100e004923487f70d3c00480191e110f1614b83c51d12088c73143c5847608947fe43c38a9615640bc43bb87763f84145904887770a5c1478f98875b438c80482312139082e1d68fc5041641821d6c3ad05220a5c83f43ad9fc20a547d54391a0ae0e4483f4393872608a4309822d052a42821c9c3932016090c7fe4393852a0a247f6439184623fd21bbd10b24c246ba1b0c5890fb50cce2ab855d234d0bbe05480af04f50b8e3988ef684f7002497e90f683bf283c171822f13c9072677e828b1e4904e631395190f2d04b66d98db50b6d023609c9567011a13645b1408daace2d82040d52f03aa0bbc288404f82c63d9a00cc1c9145600640468a27009e296409689ed03064ecc71085bb14a628fc040922313a10206040808d144e013c52c8387003204b44f6830903063884529827b066a4ecc2dd8a3f182a1e6442c92c8825b02345138333009f0234513812d03be27b402784b9144627441c1833904f70de41e641df811a289c040801903d2189413d8a5303be100450589d105960cd4428942527761b6c508427ba5160202096c08d144e09ec4f68385025909ee0468a270102006402784b91446274492d896514a504b6004801911e647bc87c8a3f11da454c0468a270102060c9f38eab23fa25d44e8812d144616f42df955f291e1ecc51b8a53081e1bfa046c18b04f6023452c427b8032084c529827b13da0e3433a87e3283e0e4213dc21314a600640f681ef06ee12e452c89d10fc615ccb238933237a46dc13d408181020dfc1b04081814e0204513836100320e4c4f6801f14b20e3406243938102289c00c81ed03de0ddc25c8a5913a22ab413dc3ad144503162df81a905a214ec9cb408d83da07bc39d4081818a294c04080190972274492d827a8103031400c89ed03be0d842008a0b05960cd404689d105a6269c50880811a5d0d860628a5283bf0e1400c977f14a503160ef8361018a006452c80a713da25ec26f8391934e02b451b436183be0314199ca59066609ee13d8a22866712e44e8801906f22ab213dc1450f560edcb3741df8426289a062c8490fde12dc0f681e91519006600c8a44809f1ecc0f581ef0776051419940198032214c4a189a6803f1fecb4c4019839228ac00c8a45003e296402789ed0596077c06293bb13a209ec9848a531546289c1d5946884f703fc4d341df8b9a) (ReplayFast.packedGroup 6 0xc8618287ed061655bc0e182e5043e024c38e832113de27ac5c1857307962fe42dd90f911fe24cc49a8937237a44a448387ab069220bc41686ed0a861e6c3cf868d2ed22ffc40596b90be21dfc36386ad17e626ac9898503106a2fd2346c1c30d460b94182830b0bb2216455b937112b257fc1bc8bf30c7f1d0434f43cb861627ac4f780190a4618fc1628bfe86430c149d9853f00320b14056947083870c1418580930032070c1e5832117062eb40c183850fda38848e68bab0b7619fe1628ba486430f2c1828093003258c40e583210cfe33244208c7d027a0d2c8878d7524a6100c08c8cad0bae502a33fc38503060064b1887ed239a14fe05689dc87970c140e183cb0616024c00c8ba717f6333c974898718ed0f2e049854703b22eb2190c1c3060a0c2c0498c0117c22e0c00c83cb130e2fb20f3cc010a8e2fea0e1c30506160064190837903ce217c29f91e511a654848a98335188630ec4998717015a2a440e1453f812614fa0f3c3050616024c3468c0117c2151cab781e70cfd1a36185868d01260e14bbf95210cfe151c624468d829627dcac68bfe8cff310c5fd8e7f19990c868a583050616024c190853f97f630045f0956f03cf0cf42b981e717fe00641bc91c7058a2fe2190c0ad23ca454c499838500320c84bbf959928ae32dc16289dc8643452c00c8c43067a46a43468ccc860b0c2c0498bef191e59dc2a38c89060a072c5cd93e71b4e260c0568c830642507c64644ff867a4a42190c3210126323c2a38c8906162fbcb3b830503962e6c6d393e7131e20bc3768859128e124e2ec843f12b10c8618281cb17360c2c5f78093191e151c64483092cee0b2c17289df07a10c1618280ad19050c160498c8f0a8e32241828c8509ee0b849b996a52aee4c1c2a785611902456441284db03610c160498c8f0a8e32242de84d108ee17d41708935121e0294055849102c61b1cac5873c819f006405280ab019e0c82049c4930032024c29f8ccd2c322c82049c4930032024c19a830509fe1a8c6218be3067a2f445d344ff8126006419a830510a21e9c2498df12f8a232a182c8510f4e17342c0930b0cfe1f72049d7c50926024c25c973517f631dc44f92a71911024e401885109260f0400c80930e1a3a04b7386950b421fdc38584ff0b02587c43d937506a60b6c3b083052de11c2e5d38bfb2352322237fc37f06f23232249c093092518c649d93b114bd14760d1803d270106ae33a81aa898717643f788490a3a207a249d28b098618c4be292a7251600643d3885123b21fdc24986ff1622283c50583351be11bfe00c89e110a21e9c8ec87f709261a1c1bf90af10760b8407e87668d0f0dfc7aa4631a516130c428928b00321c34b7392a72f8a1a542d087f717de5da45f68f5524b62e0c37f94250d7605a45f089d7151d14fe2ec863089872ffc29f8cbf00322c8471785b110a21c2c27b93c51e1e1a1c261453f8a7e32dc38680192dce21443fb8765164114fe2de84d116420d145d596e7254e4b4c3f08c8d0a7e24ca008c383002123de2de951091bb53ac9b448c780164ac2451c725133120d62b88da88c3f185c30f48259456253a142c2870509064ebbd81928f6300644a2468d90b21a320abc85b02ad04e630b813887970e0c1e54233805a08ca3bcc14712cd03260de80c88e8328ac524462d807e18b237ac3ab2cca11cc1b887ff05ea1012201c1cb00f601bc24784030345177e0f787730809165e24785b683530dfc0d444c389861ec22c9c7b70ef116463a085498a1620822a3c5970dea21942e688f72482071c2a385df15e62d7c097857511ba5bfc5b88b33085215242c985911d0d177e43285cd11ee490458a88650dea165c2a385cd11ee49040e384ff11ba160441a897d16362b8428c8575025e2c3cb2585498bbe1e842a493b48a8f173447b9241038e37142ef84ff15b62b4456288dd0b0220d44be8ad515962c6c21487a1026a151c9da459790ca49046e28ac910ca165c92081c715c1165e46e882510ca490457b812f071a1bd443285cd11ee490427f833d11465b4c8f292a30b1e165c2cc82cd07a2231c47788f1095e243c90c929116be2d5459c962b0a6d228e19e812f114648649488b14904b21949208b188deb219492081c715c221949208dc5159229842e68865248223dc58a858111ba13fc09786f52f8e2c641828b1b07fe209457b46f5963215d421486f5161d29862e68865248223dc58a858111ba071c6e284ff15d62b4c5b0838d0aea10a45308b290deb484c2c986f494c32b4cbe3809116020cf403391a91d3e0eac59d448388e6120c202401186f6429a006c00d0021297e0028a5f050e0a3c6f94a5f9bce0a2470940118022003c5454a37946e39da52ec061004927461d5977b12ce27441b64a5988821124736828b1ca5294e4e98da5149f36e414a8daa93a7274c14882971be5274e70982931bcd0a364e980051c260a346d54a4da2b203ca525ca4b20f529165268a4f148a3932527c293052a393a526ce7d1cb20a447494a4b852e3ea2522c2971ce928fe1488fd6946f0a447294a3185223f524d3c6fd280a269a330c04b0cc259b2515c2632f3912f61bf8de0890b12f424249c1809a27021b0c35106c10bde0a282f690031ddc40046fb824a1414b2c86fa94531dcca8a433788ae0cda513ca1b169d))) (q (q (ReplayFast.packedGroup 6 0x2d606581c30126046c08c817f015a0f2c05b80b5175a31f419c84b0816b02dc0e1817f015a0f2c08d8119016a1dec4af80cb032a27ec9ed8c74832b05fc05b80b5038602b43bd80cb0616024c00c85d10ac6262205bc1c302fe02b408d8119016a1dec4af80cb0126006405b8bad17422e941c685d103562eaa05bc1c302fe02b41e5811b0232024c258897f067a018c05b86f9189102de0e1817f015a0f2ca2b893302360464258833d016a1dec4af944327ba1bb405980b70512310205bc1c302fe02b41e59457126624dc90c89352252046c05a87df023225fc0318aa9003217442a1877b016d05fe05a877b0236046406581c30616024c00c8c01170615cc2f8895f126a2fe489485d117fe16fc05bc37f118902d62f580cb03860c2c04983c10032065405a85d1016e2e0c5ff96d1126624fc8de88f52aa62fb445b8530816f02d4a39857b032a046c08c80ad071a02dc3d5817f096a0cd4966864f227105fe0e180ad0032174406580930a062eaa05bc1c3015a02d400c85d101960c2c04989890a0606541c6830b019600640e180b50ba2024c4c486750fc602b4713863e816b065408d81190196070c18589fb016a02dc056838d079617cc9ed8933173231cc63a91bd096a4c04acd833518e21e6496640b793f62e0c5f681e317f102d606589fb0236046418587ab016a2e0c5fc85bb21f224d4344852907fa02dc0568d66816f4b34554833500c629ba05ac1c307e61eac06589fb032a046c08c80ad071a0f2c2f98933126a454c8de944327ba1a241b7895f0a520fd41fe864502fe273c5d09301080e2e7c25692b7259a2aa45d18bab13b602dc37986f1016a1df4085892c82ff0fd405986ed0f56006425a897f2546566c19a802d02fe1e6c966842b09ee2a4c4a884c70a9e11fc40d9138885710ac9808a2f0c0e328a215ca350c0e32ba1b7c1950196070c1c6811b02322e9425a833d2dba31020cac11b0232032c0e1830b012630045d680ad079632e4258833506720cf463e8c490d46451489c8cad0af65a0a08dc5db0196070c1aa80930856065405683cb0b36458c4fd867f0be6295c52d8bad18fa3324499893f06720e2401193c306de23d425a83d10302046a33fc1950616032c21580930386120c4c4838d0cea1f8c05683cb13f64f6c31fd41f18e5166e18580cb0856024c0e1848313120654056877b0ac70dfc28196e1230a31f2241c0190bb21fd442c9369090214dc40f80fb0da61ee4a3584b6832b10ac2f580cb03860c2c04983c10e3a00646008b8317da15cc1c5944717fe17643fa82c510b223749b4848117f2207c07d81950b2621845f9442b83860c2c00c842b0906166c5ff85d90fea0b1442c96eb17f214dc40f8bf50d8e158c534459b8616070c21580931802032c5c185730b3517c600c90f92c8e2fe42e88bfe8907032c185842b170615cc0498c010386120c5ff859b86fe1f8cb6888d5127e1dec47a96dd0a6312f45f0442b8196070c04980ad079610ac266850909ee17d449b92190b362eb465c8cad198204bc27f88430a62312405986ed0511166e2158509038602b41e584cd0bea24cc49b92190902150c06580930a0610ac28481c3015a0f2c26685f5126624dc90c84810a864f7405994430dda1f8c49f88f5126a44a42cac1c305c2581c25e941f1879150e0e180cb012633545d58cab28864f7409784ff05c20eac37680b325be311a240c0fd26d110ae0e180ad0796024c00c84810dda10ac2a194571266510c65c8cd50bb21fd41628859199214dc40f85630d8e29aa2b1c7070e0212da2a1c0cb012600645d68bab236a19fa215c4810dda070c05683cb0196062c049871d0e1e1c2437a837f0c6a1a5c2819457126624d449f8159288644a447a8a5714b632e4660941f1bc213449ad87e50fce42e421593128a070dfc40185428903070c05680cb0126120c281837f0902150e5d697a10f0d12061bf81c3015a0f2c0499457090224d449f8cb9225223d4ad58de10ef65b7462445038196024c66a84811755120e170818b128e4da4073859489030c241c682e1038602b41e580cb03164f9ca2b898312664f7405996070b2a251c34b87630d8e12041bf96ee8903311c4fb8992879700644ee85d128e10dbe8a993dd2da62eb21a2c18b12a210d42b18305ad4619aa144c2e52c0d079e185809303cd0766754855b085e120a065c0ad003258c40ec84810512310c0658cc31966333417087eb270e329c166837f1b850a2614484810386072c05680192c62024c3f5938705c211d40fb83350e7a0d141a58304868b072c05680192c624da41a287b506fe5bc45538c6319910c16049848105120b840e581f70e7a006423a80ab2c6202b44ee812102ce166c08484cd0e9a1efc624931718690a260e181cb015a0064b1881d90616024c6008bfb17f22fd414487eb17e50a265489301126604648de8d7526d22fb4aa98bfe838700640e1823501260a24182832186de333a182c3050512024c5d6830b180247948a98933070a0064bbf945719aa0b1429f4289861655bc2a381c3060a024c1e0801906422e9c5fd81831d5a4ba4473912918ee0f2c1628ccd116e0dec551877b11020a2440443cb860a0c2c2a38bfb03864ba463b83490d4604bc931879905ca330c3688ccd0bb2216455b937112b257fc1bc863f194d) (ReplayFast.packedGroup 6 0x120c64e4067806e02d40238c6f02a6326402182e1003231fc0338b9d0ae601ec5f880c9015a150442b942f13ba133464f8381250901ee01b80b500ce2e7463f804718de054c64c89e702863272033c037016a31fc0238c6f02a632640a78043003212e4b1882c317e2325c64a85190ad616ec0338c9f07f21c3435d88512dce1a543b896f12851019e1c785db0f424a1caca81af131d011e01b80b502a632640a7804300325f149228c9f17e2011c63f87ed0306019cb1882c3221e325c64a84030a3215ac2eb947b1925019e0238037016a053c021924517e25f1464f81531932050c4fa4047806e02d40a78043248a2fc43d5815319320b8400c80ad079601ec5ce815900c61be461c8067192255fc3508aa90bda011c3df4159831625fc4d08119066a1de4317830480f70eac8878d75080601ec03781210b4219da0a9d7c1029f02d4021803703a606f40e58c9917e22e740a78c9f10a21e9c740879d18fd053e01b80b50086074c64c81cb173a15cc0de8bf102863274b23893522521a2448785bf13ea389c3f180ad18de324c36788070ef6053c64b819d22c5053e3bd87ab016a00dc02180ad192616fc00c814f023214940a98c9501a61c3c1a2415389a24b020a7c5bf0ae600dcac98529066a4b347cd4143816a010c01b80190c460b1442c8c9f192e16ec9d98c7f09062f4c90840b58086074405a40b7a7621af205ac04305ce219c1f8834d287a0b9c0fb8a8d1bea20aa021c04315c200dc58981bf1395024e1ac8b10808700dc5898867006e2c4c48e8b1d05be2c9c5b58b0f1646389c2068ac8806f0f040498037008602dc59180b51642050c0a7815315c227b403f837f1b8d054e01b80b51642010c25c8ac92da224fc47a80b72fbe12f457b414f8b7e2c449d9837b15c222ac25c8a031591050e01b80931646010c05a8b21162e050c1e089ed0355050e01b8093164602d459087e3008612e456496d1126a44a4a0f40b5816e006405a8859008600dc1e085eb0032053c58b86dd24d202bc054881d0fe625cc3dc8142829f00dc0a78b19008600641628b1b21f224cc0ac85bb016e1eac0bf8145030a17a456484d1076e4b2cbef815301662bdcbd38335189a4b9c58a89f9084e151435085670bde38b411f8dbc829f053c0bfc0370bb2010c0498b23078217ac00c8ae103ba3d6c16288591636367c2dd93b316221fd429b892926d102d61a580b482a721643d58145030a0edc96597df06625e9c15183ce829f44b405b411b87160f4447688f3237a47bc23091b6816f00dc0218093016e046c0a741518ae6486cb68411b8af6146c0a88043012602dc01b801916462c3c590811b2aa616fc2b88573131e2c5456491ef0d42594420b85f5162e13342688b190bca1c4421683ef22d5054605b8043006e024c08d814f0ae215cc2e984150f26557c568414f963615ac08d414394fe52c40c5812903ba0ec4188829d101904a67aa8f77052e3bf208dcb23161e5f5459040cb85622a2205bc01910b202dc30a86170db21f4205bc0b70196216401b8093078212e41df8c03215e0de458840cb90b2176400c80b7145a19642c8868b058a00dc1e080cb218a124c16d97a706a63f2484c810b847a2bda065c09300865a041bc8c6d190e2e6c249883305b630da05bc8590032176402185eb006e0f040c596eb24221e249eb8a9d286614744d988590a6e1b4c3d192110f7212dc3c496eb058a0774381829b055a02d43b3867b1e861162021c03700862c7205ac5890bb221643d697bd0c2e189c2c84043806e024c2a38b22806f024c05a8321015a02d40f380cb0a8e2e9c097838d03860064659811b023200dc66185d1199a1f8c0218063016e2a7c0a98c77112e226490c9153288644a447896d30dda02cc2ca40b780c614e42ba92fb194e262c042921918860cf40a84043816a151c00c8037198632cc08d8129024615ec0658ba7008615d465385090d4202947544043816a151c659811b006e330c09481230af6174c28d811903ce032c5d381c30316006454f8c770f16010c28486a1082a0764afd40438a8e02d46538547016a00dc6618cb3023604640658ba703ce2a7c63b80b7112e010a05bc547016a32cc08d811901962e9c0f38a9f18ee00640e180371986174466687e3071a454ca2196d30dda02cc0218899243244a447885948087070c0948123023202d40f380cb174e04bc00c927709fe0cd43348c42806f02d42a38cb3023604640f380cb174e070c291856f282a2a7c63b8037016e248c3c29277066a0cf462182e52dda1eac00c80430b7102de2e0852902860ff405b40378b8202d40658547174e15bc291811b0232079c0978a4714860e34031803702a614ac09588971132042c8a991bd28861a24b6992a30a52050c2cc83fd0c8a101c653882d0b0a1a84899879b0c0e32ea08dc0b503ce032c2a38ba7025e070c2418ccd0b8a046c19a88cb067a310c17286a3032a330c0bf814f00c65b743bd852a832b062c2e9857b2a2e068c4ab94be829f02d40658547174e046c0a7814d067a310c46581c3090633340f3838d012600640bf8085194e0ffcb6e877b136a149c48d89212da6510c48480b30dda597c1a28cba82ff02d42a380cb174e046c19e8c430df2232a08dc0b50a8e070c2418ccd03ce032c5d3812f071a584a05bcaa9194d)) (q (ReplayFast.packedGroup 6 0x5edcafe83f1037e06641f48df5006e002c9aa86e503860a24a5e93430bca00fc49d85b68513070c596805d217e0a248ba8def050e375a144c005050e37b20c7c139102a205c2ec818f01f60664b8d82df12da4ec40e182890b6e386c002828b1b79063e329818f05be1b920c7c1390bb2063c0d185b30b5e0b2440b83eb1bea194cb4b88150da60b7499282a7007e0204596805d024d063e1648139102e0fac6fa86532d2e20542ec803d033650643ef818f0d6e1b4c8ba8a511392155470d800505160b0c07b80ff291611ac2678db285874d0c02e8b2d1b65063ea0c803d059204e440b83eb1bea20542ec86530dca063c99282c31c350b2609c8817102a176432985a9034657e43ef82c905b700dc37242c98bca156c2f1854d07d637d4369828901ee03fc23584cf024d0a262f285a90b4a178c0468e331c1e04b41458dd68273194c37386e90d721adc35a8139033a00f40cd81a1142627244338289264a0fc42ae899f0fb90a262a585571c3600143ee828705161d3c351947f1b4904e632986e90d6a1b9c3da87972aa204e443385d30af6516c9a593cd0aba5ee499241b180260664ab4401b802655a4009801b051200dc164886905ca405c00c893b1b460f740cc80a7050a217437384a1015202bc8d381b10e621c947d282f1106e254c16d906485e357dc17088e30f5605044e842e180fe2b82142c28522ea0b846e742e5850a24ec6d1864b2ad206648ba94a905c31b9440991a685b70a2c7d741db83b65932164c3e3058b004cab4428980260744ab442859032129c37342479fd60bea118c099015256b2117c0a9004908562898214844702340934175803217e2048c46b04da11a203bceaf1d220a3c738405d899a023488f857c80270b7c053885d10d2004c16e805d0d96091a02ec3e107ca0b7416b805d002621a4048822300ee05d4a3f8a18844708c457f409187c20f9416f82dd05ae0174009886901225b3c1118b0309b22c1a111c3e107ca0b7c16e82d700ba004c4348091099a01dc1118a1903f62324236422385be0b74009805d05ae0f6c1f283e110e247e43dd86b90d6a0b24a3f85852d9e13346b584a71e26129404c89fd0aaa24a4a298058812308bc37380779e8a3c2c03b8091044653e477c424796f2137c26c84e116ce2dc4b678b5e84631384583422f93e22c1a06fc43501be1312102c20509ae138465d4205994e1364651401385ae004ca3f822f0026017416e82df07b60f941f08a19040a08c432a8635053e0a74142919d0942091c37342859ed23adc77a8f0703fe3d7a123c6df2ab5081600982df07ca091c35c9555040a1b8a123c3e500260b7c118422f80260b5c16f83e50c9608bc8be8231824e12840ad422f80260b7c32583e50d7255548fc8205902e0bc48ce417585ae0b7c1429206824f3c6c7a5828b1de9004e46d801280ef01dc7a240919e8a3c2c1178e4680ef3c2c1188f6e802701741ed83e507c20f04009829f053a0b9403b8091024e3bc477d8eb11dce0c1c43794c6824f0f0414b8f5905123c2a048c05d07b60f941f082cb07823c1448282051ddd01de1f083e505ca017416d83e100ba0f9450c832d05ae0b74232809110d2004c14e829f03da017416b82dd05be0f941f082c5016a1e0c2c480a70bae17e403b8175002e138c09382e10d52091c800847d0952108c19883ac85b7127c1e282da867f3f6c14b90e286630a5c7ed432d9dea3d9c14b8f4a86435ad42db43058ab215542908a5c85cf153c2a9806085cb3bb47a282971e7d0b86849909d052e3eda03bc0770bf10b6e773822f1c750b1605a938085130c1c102c205067d091e118823d1f0a1c7c7c34143828611e20bfcec108be0a5c0bf4215811a07ae21081eb051e0a5c7cb41eba08a0a2c7ee41e79c960a3c72c417f91523b0202ec3e500ba0a6446d97d080bb0b5ca3f805d05460a9416e82df07ca0f846c98f3f1ea236447778eb503ce121c25384a1094a3d2cb5d8f49095e07ac7a6885d0ce247e435a892909d205fc61f41eb806608f445141e785be056a02ec2df00ba056e42e86e680bb0f9416b947f00ba0a9414c81eb05be129c25080af0a22068c10a85af0b52029c12381e70f9a1eecb97405d87ca0a6402e82dd05be0f6c01e819b10ba3faca0d815b0dcd091e123828b1df61c9477a42479e421c9478d415b82b6024eafa809282b70db49a486f502221ccc095405d87c20f9414480770b0e07ac16b82dd05be0f6c05a824700ba53b427485f902b50b0e002828b1b01091e3388246851312fc2c483e107ca0b5c16f805d050b2174a0d415b8dce5084aad80b1102604840ad82fd0659056e0ad812112ca0bf45104247940219e425084a508d101761e1817926be4e442af805c83cf3c74145947f1ded078e37397d083b3043c08e41c38dce1adc56086530dc906be1dd846683571ae432b86e8832b172c4e4952282ff3cfc1238e412a3608ec77741598d7254220a9d15b22fa003c8d540b7816e2a320a7c28505223e4a0a1c143051e0a2c7e741439f260a5c81c40c9894e4b9205ac035007a05c203dcc43186a2f8452a8b8e80cf194c2528a28808f07247aa40438fea5daca194037806e02d40a98c99029e010c00c804718de019ca2592a7015a2fc464f8c931c4e0e543d08b9d2c621fac64b8c9111f2136c9808a950232) (q (ReplayFast.packedGroup 6 0x19c5448dbb0152294c0d183670502006425b87c104160dac62d80af014e07cc42a826f92b60b9492f914083e711146dd8a89015a1dcc8a887b70f821f14436826f296206b417987fb2e061c142908c5b05620f0c8298271062a07cc50d84d917c5019e40b806684df179c3fc847b137208720d6c019004a46bc3d5877882f34d5c2be83c2829306fc0e681d503a20b2c0d68a891b760d9c140819900b24ebcb4e826f04f20ac40bc83c306de316c0078517029217743ba845486cf02748ac96b501e505e6397872902f1078e0cc83711499073e05382cf15ed06b64e98a4e82f3431c1488fe482e71c6c4ad41538636092c0a9416782860d840ee415d9e923d447208f4d1e52040c75a4143806e0ba209dc537031624ec6d18d730359047e2c4811e824b11dc37784d313024aaa090c6910b0a1f5c3ec869b0f4a1cea08fc3510d25038e81a8e6b088e40da061cee1211642b408f90a4816b36bc1458e0680bf0b44589405983d207b45444053816a0d2c061973500a60efc22780190b9a073c8a488d70a7a016402f813b02ce123c01f80d90285017e46b80b50b9a073c02c914901c5016605a834b01865cd402983bf089e0d442e681cf229214f48ce81f722e25212029c0c3016a00646e287bd00a60d2c29e85830b9a178c0c5805f23920494090805902ba09fc156828106ce0c14be495df06c9057605a818b239205742e681cf2292235c071c53d06a205cc06c91711511036625086e680bf5cd42c1853d016a0d2c6e287bd0186062c8e481210b9a073c092805902ba0d4400c91490bc6017a02cc0190bc603ac04c80d901c601642d6937680bf4d2413f850500be16b4b74887280bf159c21a805f086e45048b882c682cf47240ae8121024a073c1a880190b9a452446b85f9004a02740b986e7028502d60b381cf003202d42c181e302f201d423a853d00162f3c250873c82cf006423a80b5039e160c0f1817900ea17348a482e8816b073c05a8167024200642e688d70bf200948a486e7013a160cab483cb2fa1078e0e780b502ce00642e6914911ae160c2f185590aca04ec37d85f9013a1dbc0f141678032073c2e681a323a604ec2474053839e160c2e685e302ce00d402981a287971dbca40935e878b0efc33e8142878720c4525829505223f72004c3ab13ca09fc3fa87ab06961de428280088777557ca4784172e310ede4288d96875b0eccaf14395807e4d0a1c7c735168a1da21bac7f52d690c3e0cf9175234e0c3a0f3c48b03ce0a5c1458e7282e71624b3a979d02e50dbe0cf97c886bf17645038823089e0efc3f994b102850d6624e804127010d4e7e990af052e436a17bd43305362a72108c8c7094a015a0e3ca8114fd06e62ec81b58a6e29f20cbcaf907160e245f5417b837222d417b410f869a07da008c91d109a065c0088b130b02214cb9f8dc5032e2c840878e668023214c6e2819712220ee458980111621043e5648ae104222c3a008c10f0022214c590837b215e0e1457040119642043c570801115921fa41bd8183070a479445088e706be0bac85790a723521cdc4328335067a029c8f5872902f62c32008cac9021e0d540088c03036a0dec0e38b3515c6151c0c18dad014e2a6c85341c784222b820dacb3315e64ba45c04011821e214cb2284cd1642214c1bd8011215e0e14571410f821e0704425410fa466178c2e68185038e070408e950b036a029c087855901c218944e189ad138e26f48a0837b070610921a2c3a5037e0bba198c1850bb2043c0d142f187d6004c1f342df80a20092159c2b3114a2b8401b80a706125a22029c5af00a6123a159c4f9159101b6a40915f00da0b7ca8d803f03d2067417882b3051e001414c809d053a0c12159c2df033a546c9d882b322be146c11791371c4638147158d771afe111c0a68bc685e30acc8af851b045e44dc7058d6d098238442238bc685bf00fc8af851b0a420f0c09582de85674ec4159915f0b5a147c29085570ab225ac17d803f12d10ace0f485af0b5a00fc159948106ea0dc414c809d054e0c12159c2b32832155c2a5915f2a361f6a159c2f1000a00fc28d822f226e0acca0b887e85670a3c15942f1807e07a414c809d29620a7430b953506090ace01f851b045e44dca0b82b285cb0b9439687311c490b966f6872b1be508be4ab822e85bf16bc2ce81a2845f15542a5822f2a365204237422f807e15542a5822f08de1a9cb89422f845e15542a594f908d203e4b638630845f07a4290854b007e07dc21f86512bc208ba164c6a708dd0b0e0098014839336f46df85b681a3134c659408181a20b74040418f88da23441cc84310bd902060c7808101a20f8400a803d27020f7c9d881c8831f063c08542899cae0a2c738418f810203441f083df26d2056e8ce93b1008d03460ad80d1033a4ec433740d1810203440f6919d02164da41f1803712d904e66de82911bed042e01b86e681a34ec40684081a76202040c78df501a300dc37385d90032368c49d8a8d1026006c04d9445030a24a42db856d01a2517a040c2dd031e00dc37385d902720f6c00c8a01103e142c32b864b03860f642ec83db1282068c01e934305ae0aa4040805d165a3f7c873810b213d063e09c80370dce17645008019031e004c40f85fb0a15063e1f4815b806e056a09cc6530272176440b8815031e) (ReplayFast.packedGroup 6 0x466a102cfdf217e0a2c823406ba3124ec40358f291e9a3d3c396826e80d700fcab493b122b6087c4ab9189040a3cb47988f3305fa03ac07c8eb31c7e1bdc024802d1dd201ac780888b056224c431b8f3485fb3cbc395826e840b00fcab493b122b6087c4ab9189052a3d847b782051ece0bbe398826e840b0a5407580f91d72391c18a8103040a0ac47b942df807a02c2162c3e3019109a61a783510285070e1b3873c818b0dfc06241b5806a026416f415781ee050a0a7c12f035104ee137852f1639030e34e865e808b1eac18940318062011404e8342808b00c401b80192612216c2e585e31502011425085571e4d02d648e8052808b4c2442d809d008a06d43c786b909421b92018d30910b645bc01b8581123a006407e80310f5601143c78445016a2a241778977028502d600c803700621eac022844502764c248b780fd10b6182448e85e3094220540e193d501e60bf42ac893b1d4a050a022d30910b6160440e91e109425274500850a806304ec01b885b0c1245bc02288030022247417c803102ae4ec44689745033a02d422783bf0186053c7d241579512111440e4031a61245bc07e891d028604ec01b885b0c120be400c804510060044ba2819d089e0efc05a881d058a055c468826b04d2030c1b2828b1db2038c81d803120690d967e58ed31fa23f3420f8e50816b04ec48e80112e8a0efc227916f033a4c2442d80370bc611141e284a1102a070c07980b5000904ee984916f01fa216c2e58037123a178c3fa882123c24ec4250878f0dca4f546b981990276156454e81431bd246ba1a1c85b03690c8632982e2861f032404084a10b9218120dac5cb03690bbe2e5854885c71ae437142c584c25b12123d77303f108ee63f837d1939086e10d8e9921a2111c86b421b84363a5c22490d28437110c46c42059e160a5478041ef806643720bad159064102fe1b28320817b360c44a8d811b120a446c84003817a000c05f407580ea05d20edc78d0f2a10120d8cac322b1065e0cb82371465065e82b823b1f59054e1c98390821f054c087417982f21cbc4f94179a1721cb482f4159a0c6430439390c6821f419c087908482a7419c14a8287209505261d490c8821f0a3c80e40c9802605641f380c9058a043c2d8915910e6019c0a48153150e3ccc4ab8a2b1e023cc47968ee91c7d043e00980c91b160b146c4809d021e06840cd815907ce16dcb5a86c10fea076c39e8eeb0102129425084871e5a3cbc3248033006e09bc8fc8f3108821c942048f3512020ac44598f01044e43720acc10f002603246c48d8b058a0274a8486c10d862252087c2c5013a004c08781592a120f6439e410f80260f9c08781790589032600982c5032e032439e803f013a043c1f395892a11065e0cd81a1058a027400981b103de02040a4919d2762128435c890306e2360c2d6803704de52a40cb41ef813a06c41f3873d03b70d34b3a41b39ede3d8472389971e1506c60ac950921e61cf20cbc9c505220b8c77a41798e7a03268ce80c9010105269d8806682271d2c39c96090da9019e08981b1033e06740a48067010105260d8819d0226004c0cb801314a606c40e8819f033236ec0a4836706d6468c0ea81130c82004c3e088670f865c940bc41b18026044c0a4873d002637d48d94149822607bc0098a89003602042e381bf22c2514a089c1ef0026052404081131b46006c49d8185037e469c17787770365044e0a4808102260dac05496b4822706c40a480a10102175c0ed8013003a148408881132bce056492f81a32d4604fc056830f0bce0d0a0d8c1490142081404085d7036240641f1821b014202a4057919d066600dc0e282468437052404085d7014206c4102901903a206fc1f183dd0d72076c009884f0dbe126405480af233a086c02183439b620b8617088e2840b05240408205142d0c668ce836b234d0816252808083eb081413741c583de0bcc0a0896883670e741d182f88363052404085d7029206c40408013036637d48ce836b038a469c0e68d82838b004c1a196e88367020425084a50362004c6d1801b12760c640e281b3234e204c40041b1836202862da85a90b5e168c05041db829202042e481f50942076a050c369014107d60a4886310d63fac04085c903aa1bac8a881a3022240620a4c1f502910e863fd96b48293004c0a483638bb224aa0a4c0131512294c6dd83a106d60d8c1b483e7037e067caa081d5234609bc59086cb029219041edc2e1163905260ce826f006e067c29a81cd148a0f6c167814915ed0f6e47e8edd2f26415a1d0c013151202745298dbb22b252c4b5a862705f20e8407983e687b3185c21f433783ba5e52091c12322c5003e00b800f0a420cdc04543cfafbe050a1e5c26902850c560258447005a5d7c03542e5a62e163c2c642798eb209ac174426f806e029a0d6c34b0325065e3b991510bae019c2228a531b762a240d1836706d6316c05480af0f8a1f043db87c3035a044c2b381970ce607ce3b1895b014d065e3b991510bae019c2228dbb0f6e1f0c52987c503462a241b380a9015e06b4089856705e6005c3e0836b18b6497c1b19485015a10e40f9841b0ec65b9c15b82b1221609c418a819715f907ce3b991510bae111403387c10416294c6dd8a8903460d9c1b58c5b03e6004413780a683e71dcc8a885d7088a))))) (q (q (q (ReplayFast.packedGroup 6 0x15603190bb00063f1c376802f05961ca411b8a8900aa1d8ca3b8b0880ab000c1658a89045e3f1c015830d02ea032a001cfc70006418c54480551d2600ac11b806920c642ec3948ec9013a1bb47098e1502ae05d484b81e3200a1984753844908861aac86090b50506040425184970c85078e83190bb0e523b2425786ed005e384c70a82010992131cb5d84350b3e16c42d9851d055a078c8d1831b216a0d0408190c084032dbc7008b0282af42ec39484af00920b22034cec90006418c02a8e931f8e08dc0158049151200bc0ab814b00d2221c456835903ff3dfc85a41579d92000c83180551d263f1c11b802b151200bc5648359216a19240ba909702ae08020bac14d1dc606747a741578006418c76480551d2600bc5448359216a040c8608fc7046e09640ab82e91611055e017871d2caa0b148654055806e015205fc209212d015601a800320c63b24376802f00aa42ec257872916de447c26496bb0afa10d429e808a80ab00d400186ed017e055c12d805504ae056484b8a89013a01640178e131c2a02c424785d7055a083462d8175215231e41b583032119055e05f821f00062a247648fc7005e40141ac8a77216902fe01a81571f8e000c831900504423b2402694c1117223ec544809d00b21bb40178e131c2a02c4b2a8359090e175c24a90b5058e00cc32480bf0812123c21d891d09c5055e01a80031512027402c802f1c26385402a95af256200942318457026e14b43d5856680071bb40018e9305da3b247e3815703fe087c129826d1f464014860804d0c7a5e3a0ffc0031d263b247e3802f1b1a055c860821f04a618f48028251001600ec0ff4251843e3b248028fc7093a07fe0ff90b48007018c1768e931f8e00ac764802f219609440a1821f04aa0c54024802f05324014a6388bf111222440348003029606940ee8f4e862b00ac024802f095612bc85d875d06b2145428990b50876121c1a14255843e3f1c0158ec9009200bc8168315090e095425584af21761d7424e8515216a10ec1a1c649295d095604b821f1f8e00ac0248254862b3b248168097043e3f1c0158049062a09564e080bb200a223c12a88af21ba430218ac02f095612bc10a875d217509460178143005e014c5648f4f033a428c771814d212e09ac12890c1123e4012177c14305db004c8654201a9c24012065d0970f9e432a017c50f20c6032c863826f0e5200bc85d40cb8402401406582ed049e45ca176d0c11e9e03f485d82ef20c5032e10080cb200908067a78315040209ba115c19d1dc5080607a8e9320c608ac0e882ed05a2432c10087cf212d0c7e32685de8403080419a91b8862b4624176cf4f21820bb407a8e9285db418c7a782ed1d92191c4608931045a199407e90bb123e1cc42248ee31d9e1a0c7e3863928324322186c22b0097012c30842ed81ce3d3a174c757219508ce860823305ab255c85a42c980d22214444917b111a24bc46794c70006183416a9005071a0ab485442a1860e1994536422f855e4012076c05101da4a0a10cc6550936101437286e912e21d4453942078cca013418682ed040d022632980370112086410786e48433022440a94190932067405e419b94f60fb2089cda3127624a2044c0372832022437393111b4624ec24c86b5112902260f686b90ca60c8437484a10932129c044809d2962066c0ce80ad01921f142c981130c66535c58941138c42044c31496f0811302243848dd48113067404e9419011202f2089c2190225088e0799580841f088c35c95690bb2083c2d785a90d6a1b5c0c39325008200d404680810da60ba401886af0d4e5c920c3c6b90446023407f95810c56083c0c3866b03161accb06947e841f023435c86170bb208bc07f820f22ea10fc6d1420f811a18ac11780eb01f203fc05285d90446068c01e86b90a420c1449d866b041e51fa117c5d90446068c01e86b50d6e023436b80810d661b4c9ea8e33268626e459680532031088e04686d701021adc35986b90da61ad431585d901fa06649ea8e33139245d44dc800511a2088c11782a1165a17f46de828b1c350a8607e893b05d215540da82c8845f03f4018851684471554359862d045e35e20cac5d90c0a06640ca412381d203dc173408da6121b5c35b86b30d721b4c30b85d905424e3c21f808d0446176436986d70d6e1acc150938f0c2e10fc04686b92b021b4c36b86b7054218ac18a818703361b6c05586b5014a0bf435c81230a66598c4fe43158bb21b4c36b86b70d660a849c78617087e0234315893d1eb602ac35a80a505fa1ae44e481a322ea368c07b846b0fbe048c40f408d8d72066418a808d01f624ec35843158d6e1ae435a812d2d86521c8ba42a1a7620c7c36b862b0da61acc35a86b70c2e1ae41508681018e17641028315050a04b41458004863f1b5c31586d30d661ad435b86170d720a8434080c71c1a03cc09340c7818e02ac2be40c7899e031c2be43158332049a150c5e30bca1434267843f2a19048e05686e7102e1adcaf89421010203dc07480ff01f60294055818f0f9e1f3417e846b2ada459428d86c50246066c44a957f0abe0bec03082f705425364a6f831f1bf637441ad8c7e862702b4b4b80ff01d21b9435b84c70dce57c4884850b0bb203dc07d80a50156207c16c917d040a133c0c787910f8e55b417ec55b0d02) (ReplayFast.packedGroup 6 0x55740fa8db280970f7c05780a90032009448e834d04d21f243e580571d52037c01cc1f5024d00be24c893b01e655a2016c019098500a60508318800704e470d4001801a000443290ca800300bc0068011123a00a48548b13014e000402f90632196000c88b8b22805300bc006891d1626029c00090c705520b44831400d801a432c06483dd215206fc1629097005e01d4564801320c60f040148a89033a00fc771814d1d2653e402d90c102a6401415f82a10e624d0c04c93392176139470140298002431c00682b71d92432c06483dd2152004c83183c1058a425c158900504520c1c4378878801b3d3c0178b13005a418c00090c705a2003438680a6801b00b483182d10052432c017800d2c5e029c57781bb159221645bd8b792fbe1f8c718400da196003401b886c801b00b483182d1059a00a402c90cb0002431c0178e131c2a00e456480a70e8a1cfc38790bb03762b7c57685d909aa13445748aeb0b0e021c05489e9001a553423685050826123cb198a65022e255cb86835e807300b4831802f007200dc7c04039805e052c0ee802d20c60b4455680371ae25952014c001218e432c01781a503ba00a48548839005a418c02f80a70e7e43043a290bb057a0aec15a8ec9200a40b404b819d1dc600e4180891f0c8e0efc74988b911820d540b48893126209f484b860b07ed00e600090c7005242a415e8ec9056a40b404b802d20c600bc865883916260aec802804d059a080c45f8891017612ac45c916d034a067477181dd0e8a1cfc85d90c1123e3a4c01c8af9165e0efc04384d100fe233201cc15f02d200048638709056a06747718a89057600bc1d580390ac2552c197948f22ae052458d403982d600048638e131c2a0fbc19187af211a0c74086972b219100a601781a503ba00b483190cb0002431c025803900522c4c1e3838d212e1c341ae816902da2c34b198b34809700bc1c48b128073595458982d1071a5a3c5bf402da1960004863802f0e8e050c15490a9053e000c0d281dd034a2c4c01c802d10d900e672a95e32ac9000e00090c7005e0aac764829f205a025c1529005009a050c10f8edf0172199444790c110ee09e400140298002431c01787470e7e418c8608245045a08e40148e93200a016c7e3402d93ca0e3a014c245048603b4749400383ca425a000c001000600bc014824905dd000600090bb200a00b4831872900061bb4053803f134d00b601782ef000600b474980012176098487d8232805b000c01780688053418c00080cb217500067a780011d26000c0178029212e00b40ce8ee3029a2b242c481770aca1d0c8be402d807200bc58980030096093c8028029212e3d3c0008e9300aa418c22d819d216a3b8c016814d0619012e02a90630052425c1e390a900023a4c00190c104ee0ae4764810305a900a60008e9300aa000c376802904ca092c0ac8233200900a67a784cd2146012c017803915fa0cd47a780011d26015483184cd00061bb48658b070052077456481a5030a15cc2fb8935127e44a447a83cd0702014418092cb017e4014b3688bd11d203bc57d8397105245fcb608a07161503beb5c83871616317458640bf86360abc160902115f5014657e8af907160e0c3de8b0d240a2bea014c04b005e00e457e83351e9e0004749805520c6384c70a814b02c205940b681bb1dc62b7c0148aa7061a2c3480287a706964a2201ccf4f21960b1484b807500023a4c0178ac9029a08aa000c05520c6000c0178039000253e486080511d9201d402d900521960b1408a909680eb073406490ca80a31bb40018001005e00e40f48099072a0144b548e03074a06fc13d4051a4564ce40e680748003000c02a86ed0002099c0ac826e800302fc802815700a20154001803900961bb401780ef03fa10ec22e90c102b242d431d8001090e0e5205fc00303d2015405f8157036a014401c9063009600bc7098e15049a016cad782090b0e04dc22b90970a5a159c15c832721520db481083c7189d055e02a80bf00065a845209004817f000c01c805520c653e48608663017e098c1269097200a045476481572192102c4a4917b299e37020abc0030072505a08ac0030c8e2304498840b282e432205fd79d000501a612f82ee80ab012c001805504be09841248e93218240140f094d3118224c403490b50c76111c342406992ae000a02ac02f05dd012e001821f03ed000e7e38003009601a402a8e9300a2087c7098e1503fa4304113823d017e401202ac237044a0152076c169212d01a670a8e13005e000c0258069151202647a781151d2601640da8035033a19040cc836706de0dac971957b1c061394076411582ae4014001806920c6012c7e3802f00560454b36417581e60dac1b34157800601a41578a8880d33f1c0348e930056012c001802f05464014a698115917222b40ff8101893a01049a14069800601440258069218209b40fe4069800601a484b82ed00963f1c01790cb100a0a9c12990a9200a045404c8035016222e424e88ad03de42d2034c2ed005e0f2a02ad06305464012025c04b1d2600bc02a90c100d2000c85d829d20c6032e394826e80d32a24176826d0285015685d872504dd012e02a906300d23f1c00182a3200a0894015802f009605d484b826b05dd01a67e3802b21761bb48608fa30c7a198c11f844928a9)) (q (ReplayFast.packedGroup 6 0x4d42b983392a09013682f8e7508864172023c75101b1010e0c283108037001464c40178bb22abc00c853a80270e3418483d0801b50e431b4005802e003448e800503a20e6c009401785ba0032009c0c907d9003600680c9058a0754009400d8086006c00680168037011c00d8069144a006e48e80052f5200340948047001a020435c82e3090e47e40cd865501b20a7c14c801a808f003402180471519010e0098043001a29fc0ea80748087004c0ea830e802f0754002818b037e07341ef83d7151a000c6f59665033a1ffc0178081006e126425283190cb60e7c988834d1232480c00b8042805f00bc12080512bd100be8348051210d005e00b826f059e0caa00dcf6d1ee23c347b18f791dfa089c01988a28027004c00d802f000a0e6c00682d707d2019c1b6886705c61a7419080810942024c17f85850e92589a00dc02f0026001473c800d009a015c5298dbb151201641cd828107d2521403388670362497405391eb0126062c2db87e10ffa186c333959f29ba09c417f845308e6173c15885852d5204fc20880c32756005c471877b099a006a026c2d7002500be009800510ba0e6c16b83e880270014009802f10ba4f22021c0050b8e01ea017c005005e0134006806706da025c009818b06e2169c2d6925d2cca022c04e80a10102128425294a9042211b404c80af0436010c5cf8c3b067631c2050c00d005e013400994850116015c0ce80a7012e0264463946d148a23acaf2814d032e2e3a04cc00d005e019c0098057000a01341b6809d24ba04fcb328e79015e0b84021c7ab0282467a017c0052792004e045800d000a004c1cd82f10316028413f87ff01321fd448181b9033e1b1c0408499066602bc01781c51c52010a04cc00501160e6c178800d1cf2004c0c580a104fe0a6414e87ff013202dc1b880b9017602bc0c982e106a502ee98e837724e902e6002809701160e6c178818b016e0dc4009800d1cf202840ce829927025d4402095190176231c05c40bb947a459c4ce93e8816f022c00980050736062c3ff8099001a028414f829d0b62029c05b8b2d00ba51b487540b983be01ea05bc013001a0014045839b05e2062c3ff80991cf202841b5835305320ca4ba882e081431ffc1b987f514fe02662fd86e2812f00141cd81cd05e1024e0e680568117219c9e5800480eb0bc414d8056801b00340fb405ba8fe5312006c00d0736001402682d70911003600682d7069a0fa2006c0c9001a0754002401b80fe01d42dd8933126a46f489496d9166630cc4dd8c2c801b11149d8891d10aa032416281bf033a1064006836d2d8e47ac5038b21002e2c8c5878ae123822c7200bccc300fe2fe2006c037019211149d881cd037e062c21f86190c2e18548c48957123a215401f82c5002607a405380452dd20bec9eb801700361dbc2ae805b06d64ec40064075a5ee01fc9b38b8a80b7067c92f836f02e5006e2c2808b04ee006c27d912112b5006e2a696e9092a05d4006c2e112490016006807500b60014049801b1f922a34834919d05260002049c00d00ea016c002895703ee4ec421f8445069a185c02b94b1033a043c20c83a9198501d603a80050126467402f4075807e21744b9400591b60034002805b0585001600985d9038e020436b80a90506001202dcc8906fa3332006c00d0bb2016c540800d00b601d4007808114fd01d646d805b00ea02da049ca89001e020203ac05b001a01a62ec8a8080b72174006c05b00d203240e8801b276209bc365800d06fa2c4200dc0c9037e004c00d805f2bce02a4040406980b601a41be801480d3016c03481d1162101a613786cb02b63dda02dc05b16420fec5d5405b80b601a4064405b80b606940a58c8d00d201d466a8d25131101d603483a707da0b74590406983a22c8202dc01900b62ffc0df803f036d016e02d8bfe80bf2a245298dbb0385016e02d81bf0e7a2844be8405b810200641a28bfe80af03241f840558d960002028c29510e901361ee80c8808f0f7c023404b8a4206341424039a172410c1458fda80430084820828b1fb1008614b828f1f29003e0188037004202b401c802f0baa003c36f8813094212640938199025a5b0ca438284801f02b40188037000a008401c802f00320a34be881eb033202bc05481430baa125424e800f04f21f043e6804a801f050c02685150b0a003a026c5e52f96187c40880c30a161e8c219883e801f050c2ea95e1004a01341e58087009607743db800e809b5c7c4f1855b05fa184c40880c28097208c0618960807300845448499102624ec6d18222804309bc01b80190baa008440e8ec70dbe103c01c911b151a12842ff82050c0a153c07d84e71632135c58a4039806e2a3418984a1040a00be58e826f09c22c54b67813a8043008400c85d514fe20542508499015a02a40578205005e1a0401280df0275008653f8815094212640ca4005804200143fa88130baa2564002891d007220543f884a10dbe204c00c85d5040a19b409087d70a9e07d430e955c807300142da87f5015a1fc42ea83df07aa024c0d14005807202b400240399512004c93340058baa126400285e9003600be2d48de3039100162508499094a1a0401785d50026207c02580af0152006401286d7123a12dc3488437000a03cc06f891d0071001634884a10a96001470d87a90516) (q (ReplayFast.packedGroup 6 0x1544d880371682023c1de8b3d09b2032c58d80b7108e1bb4b8040b78fc202da065c7a722c6518c37080bb21261f14422407bae660156504805516462c840a2838b0f425d5400c8b1d12ea02ea02ac14516425d1c03d8145138e2dec0ec811d00aa0e0408c889b163501ee0a28b2101962c8a02ac5d3030a17a4590803703825e7c2bb8b7f00aa01ea0a2cb0f028a061496580b31d4207040dd816b1592060e58e826f1646060c58c414581de3a840e08185259625540dd81452ca62b2459080bb163a5b4449f826f1c6a2bda0cad63505620eb20c9c42d002d022e365808a80f7200c6ef807b16d106362bf801681972ab415940a1819602820c1c4d9156224cc97b4177806e55520bac0f71511001600283ca82e7001419b4171800a0f3a0b6c0050475059e002816682d7001443e4169800a289a0b2c0051445058600289ec82bf00143ad415b800a348a0acc005135d055e0028a96828700140a14153800a07720a6c00519bd05260028c92827f001464a4139800a2ef209bc00519ed04ce0028bbe825b00146944121800a34c208dc0051a5904560028c54821f001462b410d800a2f0a085c0051781040e0028c7e81e7001467a40ef800a2c4a076c0051739037e002886c81bb001469c40d9800a307a06bc005170d033600283be8193001464f40c5800a33fa05dd639164102e62eb85d90216001405c85d90ba6173405d821d088a5f4414f94b1006e0a6c3ea886d025102ee00281a10172175c2ec85cd018a00dc05f8f7710da03244ab9481017503262d097d101870a7c06140c58172457c01b80052fa20a7c2ec85cd0b4204a443680c38536211a05fd46d04dd02ee0b8826f28da3dd47b08ed12bb614948ae40b98bae02e4035d5690e7a01acb6340b98bae1764085408b86fe0002034c59f0b622082032c4b7103d0076373837f00d1005e13780170972007200bc065002e0074045976f1901022e04580bb01720ce45cf40b9803a005c03280b9176a069c56440b9803a022c00b8011194e0b4405c837f195502e60458573002e0f4c47991ef2c8e215c5af4065802e00740328a1f194d019600e801725f232ac045801d00ca02ec00b925b2e662b4200ec01d17e5019600e8bf310ae005a00ec017017e0074061801701161e9c05c8ce90142336403297028187022c06185eb0712005c38e87a7019a035c06480ad2e061c1437682d1018a328c2678dd91a810326061808b019a035c06480192c6208d406c88410196351a06cc0c30116314425d8d0081930324061808b1792032c5da40d7805a005a066c017136e03342618b5e819b022c06183890189032e1c4973a8193030c045838905a20142061c017017f004465340bb803a31c205cc01d14ce130c00b401d803a005e00b8cac80f71b24000401d803a004403d87b30602022c65380a1190258d4032c6ed01161c140328ca2814310041c2818306f61fa450582d32efe47ec8a988e502663aaa03dd737195500765f991f51629005e050807b002e45bc6534017962a09bc00e801725ee136465184cd0ae617cc00c80a100f614fc3c894a30bda03342d884f31219005e00b8c81127e23d41378d690115025e26c84fd237e4bda00ec26f003a2e7c25c8bf2803b2e7c00b801d012e022c184838d002e5a2c680401da446028200bc08b0172005c5cf80bb17e6022c05080b9017e1eac653807b26d2046401e80190fea0e3425a8335067a1de461d83ab0cee00742dc40bf817602e46538037017e31c47138c270172329c2b98099011502fe04580b9002e2e7a05dc0a100f600641d883308173028403d916e814309bc05085cd00f61604301979f1956022c365837f008e0002050c005195600dc413886d00f61a1c045409985a2015a02ac4a100a901ee03d808b01270b441374053800a074c0298ac880f701ec0e98b1480f700140458099071a069403d8093014209bc65381dd002601fc05c80d301761bb4a95893311ee328205dc08b173e0cf40eb8c3a817300140498099194e01fc045826f034a02840ee838d00f60eac38e83470a1a03ec835409981322fca05bc37f11c101ee04980a100f62e7a050c0050116014c00b407b8116024c0c58c7124d62a9403d8bf30fc20bac9ca4093812602660de8b148127022c0498bf30132488c6408a3b195502660498bf303962c6c0028053194e025ea6a8c80812700dc002808b0126074c6538097184e250c5c48c0b0e2622742b9838719461bb49cb84eb0b7a308a04bc08b07923202049c005011607740498d0518162ed41c6812f035200c4683409381160f24002808b06f20e1c0ee85810b9a178c4ff8c271ad21c4c4778ca3225200c46148b952b661b2c2e18c23000230940579147091e1d7a045c0051921005e6538017011643e44999153237a43fc0498c71000a005c413803710da1132045cca709f2062c6538ca52ac246c403f8bf2802f084c004808b012e249c00b8b1a812f00dc04580a7194e488c6128ce5163602b417284df1961022e65385d9042600dc05390f912660264bba808b012d026604c82130011026663890f912664c8c5f9409781662ac46514093aaa6462c614408baeea037488180d70a090206a0c873c80f70e2c19c8131062d01d60c580ad2d7901a6367800080cf5dd4485910280b31564529829d180d015e19c811a80a3) (ReplayFast.packedGroup 6 0x165a02ec5a10d6a142c4c840538baa0dd44114047806e00ac07e80ff015a01ac056868f13aa01fa019c0330f4e037a019c813264900ae00680ad008e03d402d81ed00f61cf4029800d008e03d402d802b03da01ec39e8eef1e52019407c89c51e96033c07280631e92015c00b914b010601cc02e85ed0066045203dc0ab22b5016e02d9580808f0034015804700f656045448da3127606640cf91750032023a03dd47f03f63e8407e801e808f003401580ab008e456c03d404783da029405580ad0d7246740478d911b26025c3a880eb008e442432d8219090a057204bc01f031e13ca047c0ad033a03f40cf801f073213cc468854f085e57cc0ed899080f70294056805f0e7a294c0c581d301ce067407e819f003e01d401b80df0a660c941b1402b815a45cc015807b00be1cf4046d173015a01ec52980a503a6066407380fd033e01d401b808c80eb0ecc03a8705201e5b22046c0df0f820d8a03dc74b0c965552015d5811512368c49d81990e96192c142400d81f603fc7a580e91d6a03dc72080ad006e0034a8d8eef00f600047d0829f05323d4478286ad0e4210f2006c0fb01ee39040748eb5009203fc7a5801f1e9a07ec03384492fa23bbc000829f047e00ac0068f5081130f0c14984431f8101fe0c386e480f71a3c046802680cf1954252868f011a1b92032ceef04723d3202ec08300e651fc22580f701ca03e407a8063019e452c16882cd1e963bbcac081ed0bda23447a480a7006700cc3248eb508761ce43a584ef1ea23d34a6584af1146252c5c98be718d2319c2e0899512fd015e7a58f4908823d32029c4f306ae01cc2f6404b804600f605c81a28047062401f818b2b15007e236848d002d004e6c48d91052a3672004c6ff02d9000e009818b003e176400181a3007a1fd4004802302860bdc08893fd075619dc0a38de88047004c0c5801f0012176400181a301120202004c01f0026000c2ec8a07041e062c0d187f50426002401189290aae147c7ad861b06c1008e00f8013140e000c908885900121fd42ec818b034657e4107803d0426156c6c182f7008a0444acb800f0152129414e8025294625e495f4009803e004c3fa85d90316000c0d195f90286044c28e84990179000e00f80130006281c90888590062008c3fa818b0096508400481bb07624e54564817b016603840c14009803e004c001921110b2281ca10803100461fd4109818b02a600249eb8a9d28664ddc15a8b1d161e2b84591805d05c9012e00f80130006281c90888590fea084c05780a90dbe015c2f4804b101d000e222801f00261e240c5800305ee014c9eb800f05360a740bd8057803e00c41ed801280a7007c0188013042605c400481528007007c00980030a6e1f143e087c310b21fd4109818b0bb236ec5448a530416468c14084b729ba073c7d380530c825c7c5228055888e005a029c01f0026000c0188a531b761fd40c585d918b6497c09d83c28007007c3c780130fea062c40b93b1006e083c37280531bd6000c8d340538026062c00f82f70286205c01b93b10f1e1e2401887f5042617643728065001e047c14d829d02f6054a009c013004700b400f401396222c8c01180ef003e1fb4009826f00a62b2458e8b0f0ae646dc03d81310672262c58d921923e614ca029c01300322c8c011801f0bb2488c0338b1b00ae0152009c26f164603bc1c38013003e014c03f8017228a1e4458d90f929aa24cc8de9741163244b4570407f964603bc02984e112f6004cbef8ae080f715ac04c405380462c72009c01300a6273202bd2e91aa22bba02acb2300462b8c59294d5165d014e0098b23004603bc00f85d90032019c5648b0f163a09bc57b857305a6015a009cb23004603bc58e826f16222bdc169801315c212e45648097225a2c62009c01f0026535419e8b1b24462b22011c031003f014c587801f00f601fc02a80ef06722c8400891a9167e02ecb70401f81de01fc02a801f02962c840c5801102a6008c58d85d3034604640a88b1c80472c8402a807f01de01ec00883551352008c58e407f80aa03bc19c8b2307162c843f187a106fe464a02ac0ef16422b2402a80b7011e2b2202ac01f15c2015404780ef164209bc0508b1080ab03bc047807b0ff6062c01b85e7016a2c8402a807f06fe36442658c5b02763d2a02ac0ef16420dfc373801d00021b2c5b2402386720e242b785e1278643e402893e702a2008c0c0893311be454c0b784b280a72c840778055023a00dc0538011003e2b840b0814f00a5047658e801f00aa054c0a580ef16420acc59180ef1642007c02a815306961eac1dc9603032a2c4457080a104dd015608e8ac900aa03bc00f8b2115c22c74137812f002205840d4411d80aa023e05a8b1c80ab03bc2f58055011e02ec7aa80cb806e037a05bc2b31645023e02a85eb003e00dc0b080df2c8101ee00f8ae080ab03bc590801f04de01540508ae080ab2c441d795e30316006405c851d0bae02a40c580af0bce0ebcb1a95e311621c5415882f305ea173c0d69018803f03bc02a8011163a015404789a300aa023cbbc83b50faa1afc590807b15921e9c00f80b7003a2d9205bd7790d7e1e9c00f96d11272258c05b8b16803f007cbbc83b5015e02a44cd8190816f1bb426f8dcc811f01ec564814506722c84b68893912c6054408c925b0bd6)))) (q (q (ReplayFast.packedGroup 6 0x1641ba84451045008e1e18a450892082a010c01f002e003c00280fd01ea02b4006864f23120f0c0678a44803f007c007800523122a2402f802f0d4e023200fc00f03a600142ec80fd01ea066407380ad014a11b44ab892b14a6017c017832500ea00dc039400f800a003ca628005001e176400f81a300461cf200fc5d9001e02741ba8823000a0202007c021001a083c05680370dca195432593b1000a003c00b86f700620a4401a400f80420014056801f014a579c1ba936927624c1400740359c76111c7794021814a007caf3936906ea083c05680370dca195432593b1000a03e405e80a30042005c02b802500621104796803385223bca018cef705223cc2013cfdb052241e2012cef505223cba00fd3b1000a5602007c0a301790016002800b815a000a002c00f01fe1764002809d06ea002c4118053003e03ec196400f8bb2001404e83750016208c0dc800f001a007c05896c7008200943e080b8804b001404e800b037200948ac803102390096002809d001606e414e829b05321d7405880412d8e050c2ec83751046003c0f6828110e603bc3b985fd1472177408e85132e4610b4a2482750b5616942a8931d02c9002e002800f001603fc012400f81ee1902005c005233a05dc329809d06ea0a6c439861905321ae414e829f03da1764005800e804b00140f686b9013a46740bb86190ca60dd414d8873001f050c9ea804505f5002e0c580ab01f60c149b481110cd62764ad4855f0ab60182002c01f000a000c01b80f7015a002c107802700fe019c32b800e8017000c05680f7000a007c0f58047001601e2007c00d007211b4007400b828a005c3b5800a801f001c00b84471cde0a2c7ea400b81760032002c00b0eaa03fc25080890ca61954719808f0286176401897172e4a00d4002909b0bf6155c019400b801e255c07f800f093a0104058809f012a002c01d800d2e36123c080845b00f600dc0a1821f0bb2200c14681af02fe079c02497d1147217f421d8451042a08c425585e52e0a0a948d1850b04ea204431a826900860694060888f129a21dc4b786852972183c3c08ec5052e3e22007c07b004a003c2fe97d0801f03fc012800f00165c6c9ea828d00f600dc0a185d9137e08542f2842d0d4e5c5cb928035000a06d4247932512ba204432f87b0808705cc0a98f1e804b03fc0a185d900da098412f8249007e00942f387ef264a5f24243819900ed009607f814304ba097c130844524de176422288230fe200dc03d94a322324a6407f814304be09241308025016a17f480c93d5090e01da012c017007e1bf407f814304be0034124826103d214544df80a9010e15942b087ab01d6010c06682f9282600940718117051e0674b5f8e9c810f121c0a1825d0492097c13081e90e86153c021816700ed010e9f280e10552010a03dc81d088a29fa03cd04321c60a3c85c407782c606ca023d51b03d5008606984f10275007e001801f099a00dc05680212be2011c35c8077014a0a7c1ba828305320a6c9b48873022219ac06381232eb101de0568037003e005c0e980a709ba13846594047808e008400f801700ee192c32a80f7001a01e403d84431fae0a2c81f407b8512003203cca59001901de0108065806e025a023c2d928fe0086056801f002e011c010876b2a3603dc02c4021802e05d400681e7088611240d7864f00410166006809900ee0284221828f207d011e02385d9014a0dd4411805385b245fa023c0ad003e005c2ec80f701d2027414f800d06ea208cb8c80b30bb20dd4023401f899a034400f8065140a01ec26680d10226003c0f680af0286007c032846d00f2123c02c80a906ea156c21791a70c3e12dc02940658d4e050a02cc54b0aaa024200fc07b099a0344089800f03da02bc0548143094a007c29080590049007e03d84cd01a2044c0078037053a0a6c14c80a9094a06e40298497053e5aa41ba81ed02861f0405480af00860bf4266801f0a9a178c23881690f8a021c0a994de803f02bc054868100ca01e400f411392ae047a068c0ad00f71334001803701ee01ec0c3811280f7133400180f7028a03a407d914b01a201ec88f4145aa361f4a089c6e5004e3442068c14504de044c0684145822632ea09dc42d223e4d542c29626823f050c12f826108d904763ae8513053a0a7cad6405588da015208ac4ed002d044e13784df1bb903be16f936881d710d4af740e59ece3da43918f2e819f110c7d382951f4e0a447ec40b7816e438a05dce6f051e02da05cc46d002e0cfc05b8297048d02de4d290de816702cc22484411ca60a5c75140b381420a5c7eb8fe31cae245c75f40a19d5e110c870409988921104751828f1cd901ee14f97d080e7037c3c88a06809b41c42239078808f1f04410402b81fe000a00ac09d00f50036001801505b2003200fc02505ce104a00ac04d002a129432a8037011100560268003006e025c32b864b002a00ac00f80470d1e204c07e80732b02025c3258657015a1a3c8ce82ad04e61204acb8872812f02b403f868e811f1284325874d01131b9410786e6809b013400140838d9a09ba026c089010602b4026876b2312007a044c037014e020c000801500561a9c0bc404d802e29141e1804d0892193c105408381fa02b4035404d948a0004044804c80f70e841ba80de80e7206400a40658bb2) (ReplayFast.packedGroup 6 0x10c02a8046804f010c017802700aa006a013c02f004e0176413805980fa001400e8037019643aa017c067004f014c013801f000a00bc002882701960122017c8270196000a013c0430aea009c002805901b2055c096812f00fe0194035814d122624543cc8907131a0224040810f0692018402f802e80b3010c01185c5027e010c2148090804f00144138059004e032c01d800280b301640218057000a209c0658049000d013e00e80371eed009e08a80268087010c002804e8087010402e402d805a030c021404980560074024812880e3021c099404580e2007401b90ea804b0094137400b84de002c0224015802a09ba026c00b00990246092826e811f002c1dd408d91ee09ba045c83d04dd00de137800b006d022632e826e810f229c1374081954209ba03fd72704dd00ce019826e80df002c051406b8b1609ba032d1df04dd0176005814880b7134c137405789ba09ba02ac4df04dd013e0058cb68083002c13780410115012e44a804a8093002c0028f551e6e0a1c14a8f2503563dda023c06d021500962f185e70049011638e94e2802b1c7400a40199b6e0062021c3ad0031010638e8040807f1c1400c403d8ffe006201cc35502bd00de38e8044806b3a0400c40338e3a0562018c8bb003100be2dc8018805b1fec00c402983160062012c71d01bd00861d5801880130d54004400d801a0dfc09f400d800a32fa001c003001a007601b800b0081003601b80a701aa0a7c461400380063cda003c007001a049a003c00d000e001402788c92a36007425287530dcd00767b28e4300aa3d7a006c007053a3adc0038299053e3da46cc8d9b1e0e003435c919d006e0a6c1aa8041008e010c0248f5700523d949b08f6b1e7a1db4103400d9ece0cb4a8d8f650e3e09ba003cf2f000700b400680250006560439e86b9094a00740034003800655a4002803727c1000e006802d298a008415b80350005008601081f30072029a012c06b005a00349d895810e7a1ae402082db00721954003c035000d0036016802f004a0034ac0873d0d72010416d869900610036017806b005e009400281ab0cae00fc0828033050e0032019cf190882110c78e94f91c7900960028f4b004a0a541438f6703563c6a017c02f1e96009414a93b11ecd00be017803312ae00f414a800d80ae53e4006403d943a3d84a7c84431c8d00ce9d8802fab021cf435c84a5003a00ba018c655005f00c402b8441006500b60fb800b0e7a00dc02040278b9a0634300402181ca283479a872f1ee5007601b80428033006402e803c803300f40058019043e01cc02d919d00d5006661b8019007a01bc032801d0ba6009c016401d986e00f4032806f00320074010802d891e01740d1401d800a175c0818c83006e00746464021986e00f4037801900420d243d5802d0296505409581410222543a013c05f0c51007e2e68067003d00866368037004e00bc0108102805f06940538301005a1734008941300c6019c00f92ed010200bc0628137269a03ca00fc18d003d00b60168b9a80c7019c02cc5cd0b0201fc300403d80120032016c01900da017c0308009001a0164282848f00790086004802080471b241374021805a00844938b9b00463222010c02d003200846448063170a008e01b802280c73224b708b9a805b014c0318c87067200b464485bb0ad62fbc0438389278616641378c89272e3234b5b8723011201b45cd408982aa3d1a016c02d010f0c040669413191216ec2b58bef27b63d1c0368bba80c732240318053010e32242b593f317dd021e6068d15154e00b468b406380c6014c1808c89010e15ac8e393f30702504c5c280230e1a0eda043cc89176e5b84606406380da014c180806313c2471c64440639912014c2df8c0d154e0e2409a8f3f1e8e3d5468b96110f9e055401b8f4d0e3e029a028c193099100be19c80a7004e0e2401780670b9a014408c81a302fa0b4492b405180ce17340289277243223c466d40518ad215d400fc01f0c0100be0118c88804f014c5f74023814e15cc19c8131000a0b440288023004e0e0c1bc80db00c60032013c0531825005e0178193002d008e0118063004d02160c984c480070424001403b8076000a01ac03500050206280800280ff13d4001407d81fa000a03dc107000501e607d800280ef03a4001407581e2000a039c0f7000501c607c800280df01f4001406d8396000a033c1d300050196038800280c302ac001405f814a000a02ec0f500050166037800280a70c2c001403180623d32012c0251e9501461c48050803b121c00e404d800a02fa024c0050641011e0028882808b00140ad4043800a47e2004c0050011010600286e6802f11c400b403b89e2005a01cc6a5002d00d60428016805f161400b4027ada215cc09883392571008e1bf800c804358c4001401f802e141c001400f8bb22852002c003000a007c3258064800b007c00780fd01ea001427984a511a2010432a8399083a156c216842f003215e42ec805d01363aa4a2f8680800b003c07a80fd003e00149d8800788da005c0068007004e00842218e7b0522395a010ca3f20e5001e2368017001a001c010844914620132010ca370019001e2208447000d007e010801f002e003c00280fd01ea0294006802303e2255c01781f9009a0a5405b402f800a005c01189570bb2)) (q (ReplayFast.packedGroup 4 0xc03b80508007004403b8015003e000c042859f0b621c640194003808600340089645002e015c02a800300ea021400e80691999005e021801d010643aa00ac015002e01cc00840158086015c00380790021004e01080428023002c021800d000a0074049808320f6015c02a801f1999003e01680ca801b0104005c00b003a00dc00480008017002c01380110035002e00e80430016003400785eb00aa001c01d804900565314009873d004a0054037804a8017010c0068055000e003c00680190f4e17ac0054019808617ac00c80cb01ba008c7bb400d808600dc00085eb001e00a4065808d126a243c02a85bd092211dc3d3803f001900a602185eb00aa00d402c400f8032003c064402780320322010c057000d002e01f800a803300f403680050086014c00c80270042011c06b802900c604e404580708053010c0238053004e035c00c80210b8a4ecc08540218086014c41380190fda009c0868157007202d404780cb0242046c2de80550ad6261402287a1221e053200cc02f007a00c4027800501b200f405a8029104e001406580190086013c01e80b5000a048402a8020809f200c01e802f008f209c05a80cb009d00f601380ec805f009c01780b501d90086172814c803304f4010834b00322aec91f803d042e0c7a017c02700ba) (q (ReplayFast.packedGroup 2 0xc7b3807920f5000e03e802b1e650006001804d0016007400f8009000241ec03e800b009a007479980018006007c00480010056001a004c011002a0032000c01f00f6007402680010012003c875400b8126002a00ac05b0085004e02b804280230154021400d801a3572001c03b003a004403c80130022) (ReplayFast.packedGroup 0 0x50002004c026800b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32247 : (runProg 6 (evenMask 217) (s32247,get4 s32247 0) p32247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h70 h78 h87 h90 h94 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3153,(R Z7533 u94 94),(R u1 Z3 1)⟩,⟨Z936,Z4220,Z936,Z936⟩,⟨Z1743,(R (R Z5246 u26 26) u90 90),Z1743,Z1743⟩,⟨Z2483,Z6540,Z2483,Z2483⟩⟩,⟨⟨Z184,Z3333,Z7679,Z184⟩,⟨(R u87 Z1083 87),Z4532,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1931 109),(R (R Z5599 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2650 u60 60),Z6833,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z396,Z3639,Z396,Z396⟩,⟨Z1360,(R Z4791 u8 8),Z1360,Z1360⟩,⟨Z2090,Z5719,Z2090,Z2090⟩,⟨Z2816,(R Z7308 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u45 Z633 45),Z3875,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1572,(R Z4903 u8 8),Z1572,Z1572⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6234 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7402 u94 94),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3208 u94 94),Z7584,(R u65 Z30 65)⟩,⟨Z990,Z4312,Z990,Z990⟩,⟨Z1780,Z5276,Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R Z6628 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3462,Z7759,(R u65 Z237 65)⟩,⟨(R u87 Z1179 87),Z4604,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u70 Z1985 70),(R (R Z5617 u26 26) u90 90),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u124 Z2671 124),Z6863,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u78 Z486 78),Z3712,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1395,(R (R (R Z4836 u8 8) u26 26) u90 90),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5763,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2843,(R Z7329 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z3982 u8 8),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u87 Z1603 87),(R (R Z4983 u26 26) u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2316 109),Z6298,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3018 43),Z7424,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3260,Z7614,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1006,(R (R Z4448 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1849,(R (R Z5346 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R (R Z6770 u16 16) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3506,(R Z7787 u94 94),(R Z326 u23 23)⟩,⟨(R u87 Z1196 87),Z4720,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2032,(R (R Z5637 u26 26) u90 90),Z2032,Z2032⟩,⟨(R u113 Z2725 113),Z7078,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3765,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z4855 u8 8),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u43 Z2221 43),Z5794,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2872,(R Z7354 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z807 78),(R Z4036 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1625,Z5016,Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z6350,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3089 124),(R Z7454 u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨Z139,Z3305,(R Z7655 u94 94),Z139⟩,⟨Z1028,Z4472,Z1028,Z1028⟩,⟨Z1880,Z5388,Z1880,Z1880⟩,⟨Z2575,Z6800,Z2575,Z2575⟩⟩,⟨⟨(R u87 Z346 87),Z3581,Z7823,(R u87 Z346 87)⟩,⟨(R u87 Z1237 87),(R (R (R Z4771 u8 8) u26 26) u90 90),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2066,Z5671,Z2066,Z2066⟩,⟨Z2781,(R Z7257 u94 94),Z2781,Z2781⟩⟩,⟨⟨Z597,Z3826,Z597,Z597⟩,⟨Z1490,(R Z4876 u8 8),Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z5864,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2888,(R Z7379 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4104,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1669,(R (R Z5195 u26 26) u90 90),Z1669,Z1669⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6446 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3105,Z7479,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3180 u64 64),Z7553,(R u1 Z18 1)⟩,⟨Z960,Z4240,Z960,Z960⟩,⟨Z1754,Z5258,Z1754,Z1754⟩,⟨(R u49 Z2490 49),(R Z6572 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z188,Z3357,(R Z7687 u64 64),Z188⟩,⟨(R u22 Z1099 22),Z4548,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1944,(R (R Z5603 u26 26) u90 90),Z1944,Z1944⟩,⟨(R Z2654 u60 60),Z6844,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z404,Z3656,Z404,Z404⟩,⟨Z1368,(R Z4795 u8 8),Z1368,Z1368⟩,⟨Z2094,Z5724,Z2094,Z2094⟩,⟨(R u87 Z2820 87),(R Z7315 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3882,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,Z4928,Z1578,Z1578⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6246 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z2973 124),Z7409,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3226,(R Z7599 u94 94),(R u1 Z37 1)⟩,⟨Z994,(R (R Z4428 u26 26) u90 90),Z994,Z994⟩,⟨(R u43 Z1789 43),Z5283,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),(R Z6672 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3467,(R Z7772 u94 94),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1183 87),Z4628,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1990,(R (R Z5621 u26 26) u90 90),Z1990,Z1990⟩,⟨Z2677,Z6871,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z503 78),Z3719,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1407,(R Z4841 u8 8),Z1407,Z1407⟩,⟨Z2177,Z5772,Z2177,Z2177⟩,⟨Z2850,(R (R Z7334 u16 16) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z3999 u8 8) u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,(R (R Z4987 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u109 Z2321 109),Z6312,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7428,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3291 124),Z7623,(R u1 Z89 1)⟩,⟨Z1016,(R (R Z4452 u26 26) u90 90),Z1016,Z1016⟩,⟨Z1856,(R (R Z5351 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6779,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z331,Z3524,(R Z7792 u94 94),Z331⟩,⟨(R u87 Z1200 87),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2047,(R (R Z5642 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2748,(R Z7141 u94 94),Z2748,Z2748⟩⟩,⟨⟨Z559,Z3793,Z559,Z559⟩,⟨(R u124 Z1448 124),(R Z4861 u8 8),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2225 43),Z5807,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2876,(R (R Z7363 u16 16) u94 94),Z2876,Z2876⟩⟩,⟨⟨Z811,(R Z4048 u8 8),Z811,Z811⟩,⟨Z1636,Z5027,Z1636,Z1636⟩,⟨(R u109 Z2357 109),Z6410,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3093 124),(R (R Z7460 u64 64) u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u124 Z3309 124),(R (R Z7659 u64 64) u94 94),(R Z162 u8 8)⟩,⟨Z1032,Z4480,Z1032,Z1032⟩,⟨Z1884,Z5398,Z1884,Z1884⟩,⟨(R u49 Z2591 49),(R Z6809 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u70 Z382 70),Z3610,Z7837,(R u70 Z382 70)⟩,⟨(R Z1253 u86 86),(R Z4775 u8 8),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2078,Z5678,Z2078,Z2078⟩,⟨(R Z2785 u86 86),(R Z7294 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z608,Z3835,Z608,Z608⟩,⟨Z1509,(R Z4882 u8 8),Z1509,Z1509⟩,⟨Z2242,Z5984,Z2242,Z2242⟩,⟨Z2892,(R Z7385 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4192,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1673 u94 94),Z5203,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6460 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3115 45),(R Z7485 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3185,Z7570,(R u65 Z22 65)⟩,⟨(R u87 Z969 87),(R (R Z4262 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1769,Z5264,Z1769,Z1769⟩,⟨(R u49 Z2499 49),(R Z6582 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z192,Z3388,Z7708,Z192⟩,⟨(R u22 Z1106 22),Z4568,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1967 u6 6),(R (R Z5608 u26 26) u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u124 Z2662 124),(R Z6851 u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3680,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1378,(R (R (R Z4827 u8 8) u26 26) u90 90),Z1378,Z1378⟩,⟨Z2098,Z5737,Z2098,Z2098⟩,⟨(R u87 Z2828 87),(R Z7321 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z660 109),Z3886,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1585,Z4943,Z1585,Z1585⟩,⟨(R u45 Z2307 45),(R (R Z6258 u16 16) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z2984 124),(R Z7414 u94 94),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3236 u64 64),(R Z7603 u94 94),(R u1 Z44 1)⟩,⟨Z998,(R (R Z4434 u26 26) u90 90),Z998,Z998⟩,⟨(R u107 Z1819 107),Z5309,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2520 113),(R Z6697 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3493,(R Z7776 u94 94),(R (R u70 Z296 70) u86 86)⟩,⟨(R u87 Z1187 87),Z4648,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2012,(R (R Z5626 u26 26) u90 90),Z2012,Z2012⟩,⟨(R u49 Z2694 49),(R Z7053 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3756,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1411,(R Z4845 u8 8),Z1411,Z1411⟩,⟨Z2203,Z5781,Z2203,Z2203⟩,⟨Z2859,(R Z7338 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z772,(R Z4006 u8 8),Z772,Z772⟩,⟨(R u87 Z1612 87),Z5000,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2325 109),Z6320,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3042 107),(R Z7433 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3295 124),Z7644,(R u65 Z115 65)⟩,⟨Z1020,(R (R Z4456 u26 26) u90 90),Z1020,Z1020⟩,⟨Z1864,Z5364,Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z6785,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z335,Z3553,Z7797,Z335⟩,⟨(R u22 Z1216 22),(R Z4742 u8 8),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2051,(R (R Z5648 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2755,(R Z7184 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R Z586 u16 16),Z3800,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1459 124),(R Z4866 u8 8),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2229 107),Z5819,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2880,(R (R Z7367 u16 16) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u78 Z817 78),(R (R Z4070 u26 26) u90 90),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5036,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2361 109),Z6420,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3097 124),Z7466,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨Z173,Z3319,Z7667,Z173⟩,⟨Z1037,Z4498,Z1037,Z1037⟩,⟨Z1888,(R (R Z5589 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2605 113),Z6813,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z387,Z3616,Z387,Z387⟩,⟨(R Z1279 u26 26),(R Z4780 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2082,Z5700,Z2082,Z2082⟩,⟨Z2801,(R Z7299 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z612,Z3847,Z612,Z612⟩,⟨(R Z1515 u94 94),(R Z4887 u8 8),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2247 43),Z6006,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2924 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z883,(R (R Z4204 u26 26) u90 90),Z883,Z883⟩,⟨(R Z1677 u94 94),(R (R Z5237 u26 26) u90 90),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R Z2457 u16 16),Z6476,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3137 109),(R Z7503 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3198,Z7574,(R u65 Z26 65)⟩,⟨(R u87 Z981 87),Z4276,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1774,Z5270,Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3433,(R (R Z7740 u64 64) u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1175 87),Z4588,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u70 Z1979 70),(R (R Z5612 u26 26) u90 90),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2667,Z6857,Z2667,Z2667⟩⟩,⟨⟨Z459,Z3694,Z459,Z459⟩,⟨Z1385,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5745,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),(R Z7325 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R Z3923 u26 26) u90 90),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1599,(R (R Z4979 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u45 Z2311 45),(R Z6270 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,Z7418,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3246,Z7608,(R u65 Z64 65)⟩,⟨Z1002,(R (R Z4440 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1833,(R (R Z5342 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z6758,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3500,(R Z7782 u94 94),(R (R Z321 u8 8) u23 23)⟩,⟨(R u87 Z1191 87),Z4692,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2020,(R (R Z5631 u26 26) u90 90),Z2020,Z2020⟩,⟨(R u113 Z2714 113),(R Z7064 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3761,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1419,(R Z4850 u8 8),Z1419,Z1419⟩,⟨(R u43 Z2213 43),Z5788,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2868,(R (R Z7344 u16 16) u94 94),Z2868,Z2868⟩⟩,⟨⟨Z776,(R Z4016 u8 8),Z776,Z776⟩,⟨(R u87 Z1616 87),Z5007,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2329,Z6334,Z2329,Z2329⟩,⟨(R u124 Z3080 124),Z7448,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3301 124),(R Z7651 u64 64),(R u65 Z125 65)⟩,⟨Z1024,(R (R Z4466 u26 26) u90 90),Z1024,Z1024⟩,⟨Z1873,Z5382,Z1873,Z1873⟩,⟨(R u113 Z2556 113),Z6789,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3560,Z7805,(R u87 Z342 87)⟩,⟨(R u87 Z1233 87),(R Z4746 u8 8),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2057,Z5654,Z2057,Z2057⟩,⟨Z2771,Z7219,Z2771,Z2771⟩⟩,⟨⟨(R Z591 u16 16),Z3820,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1468,(R Z4870 u8 8),Z1468,Z1468⟩,⟨(R u107 Z2234 107),Z5834,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2884,(R Z7373 u16 16),Z2884,Z2884⟩⟩,⟨⟨Z821,Z4084,Z821,Z821⟩,⟨Z1659,Z5049,Z1659,Z1659⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6430,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u124 Z3101 124),Z7470,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨Z177,Z3323,Z7673,Z177⟩,⟨Z1041,Z4514,Z1041,Z1041⟩,⟨(R u109 Z1918 109),(R (R Z5594 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),Z6823,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3632,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1302 u90 90),(R Z4787 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2086,Z5712,Z2086,Z2086⟩,⟨(R Z2811 u23 23),(R Z7303 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,⟨(R u22 Z1521 22),(R Z4896 u8 8),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2270 107),Z6118,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2942,(R (R Z7396 u16 16) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z4212,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5241 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,(R Z6492 u64 64),Z2479,Z2479⟩,⟨(R u109 Z3145 109),(R Z7522 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3158,(R Z7534 u94 94),(R u1 Z8 1)⟩,⟨(R Z957 u23 23),Z4224,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1745,Z5247,Z1745,Z1745⟩,⟨Z2484,Z6552,Z2484,Z2484⟩⟩,⟨⟨Z185,Z3339,Z7682,Z185⟩,⟨(R Z1093 u86 86),Z4534,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1936 109),(R (R Z5600 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2651,(R Z6839 u94 94),Z2651,Z2651⟩⟩,⟨⟨Z397,Z3641,Z397,Z397⟩,⟨Z1361,(R Z4792 u8 8),Z1361,Z1361⟩,⟨Z2091,Z5720,Z2091,Z2091⟩,⟨(R u87 Z2817 87),(R Z7310 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z634 45),Z3878,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1573,(R (R Z4924 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u107 Z2275 107),(R Z6236 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z2970 u26 26) u60 60),Z7406,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3209 u94 94),(R Z7588 u94 94),(R u65 Z32 65)⟩,⟨Z991,(R (R Z4422 u26 26) u90 90),Z991,Z991⟩,⟨Z1781,Z5277,Z1781,Z1781⟩,⟨(R u113 Z2513 113),Z6638,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3463,(R Z7765 u64 64),(R u65 Z239 65)⟩,⟨(R u87 Z1180 87),Z4616,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u70 Z1987 70),(R (R Z5618 u26 26) u90 90),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u124 Z2672 124),Z6865,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u78 Z492 78),Z3715,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1398,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1398,Z1398⟩,⟨Z2155,Z5764,Z2155,Z2155⟩,⟨Z2844,(R Z7330 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z3984 u8 8),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1604,(R (R Z4984 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u109 Z2317 109),Z6300,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3019 43),(R Z7425 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3261,Z7618,(R u65 Z69 65)⟩,⟨Z1007,(R (R Z4449 u26 26) u90 90),Z1007,Z1007⟩,⟨Z1850,(R (R Z5347 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z6773 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z328,Z3519,(R Z7788 u94 94),Z328⟩,⟨(R u87 Z1197 87),Z4732,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2043,(R (R Z5638 u26 26) u90 90),Z2043,Z2043⟩,⟨(R u113 Z2726 113),(R Z7098 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3767,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1445,(R Z4857 u8 8),Z1445,Z1445⟩,⟨(R u43 Z2222 43),Z5797,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,(R Z7357 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z808,(R Z4042 u8 8),Z808,Z808⟩,⟨Z1626,Z5019,Z1626,Z1626⟩,⟨(R u45 Z2335 45),Z6402,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3090 124),(R Z7455 u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨Z141,Z3306,(R Z7656 u94 94),Z141⟩,⟨Z1029,Z4474,Z1029,Z1029⟩,⟨Z1881,Z5389,Z1881,Z1881⟩,⟨(R u49 Z2576 49),Z6802,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z348,Z3585,Z7833,Z348⟩,⟨Z1244,(R Z4772 u8 8),Z1244,Z1244⟩,⟨(R Z2072 u8 8),Z5672,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2782 u86 86),(R Z7261 u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z599,Z3829,Z599,Z599⟩,⟨Z1503,(R Z4878 u8 8),Z1503,Z1503⟩,⟨(R u107 Z2239 107),Z5871,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2889,(R (R Z7382 u16 16) u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4108,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1670,Z5198,Z1670,Z1670⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3108 45),Z7480,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3181 u64 64),Z7557,(R u65 Z19 65)⟩,⟨(R Z962 u23 23),Z4246,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1755,Z5259,Z1755,Z1755⟩,⟨(R u49 Z2491 49),(R Z6574 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z189,Z3359,(R Z7697 u94 94),Z189⟩,⟨(R u22 Z1100 22),Z4552,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1955,(R (R Z5604 u26 26) u90 90),Z1955,Z1955⟩,⟨(R u124 Z2659 124),(R Z6847 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z406,Z3660,Z406,Z406⟩,⟨Z1369,(R Z4797 u8 8),Z1369,Z1369⟩,⟨Z2095,Z5727,Z2095,Z2095⟩,⟨Z2821,(R Z7316 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3883,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1579,Z4935,Z1579,Z1579⟩,⟨(R u45 Z2299 45),(R Z6248 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2975 124),(R Z7410 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3232 u64 64),(R Z7600 u94 94),(R u1 Z38 1)⟩,⟨Z995,(R (R Z4430 u26 26) u90 90),Z995,Z995⟩,⟨(R u43 Z1801 43),Z5290,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2517 113),Z6674,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3488,(R Z7773 u94 94),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1184 87),Z4632,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1996,(R (R Z5623 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2681,Z6872,Z2681,Z2681⟩⟩,⟨⟨(R Z509 u90 90),Z3722,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1408,(R Z4842 u8 8),Z1408,Z1408⟩,⟨Z2178,Z5773,Z2178,Z2178⟩,⟨Z2852,(R Z7335 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4000 u8 8) u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1609 87),(R (R Z4989 u26 26) u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2322 109),(R Z6314 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7429,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3292,Z7628,(R u1 Z91 1)⟩,⟨Z1017,(R (R Z4453 u26 26) u90 90),Z1017,Z1017⟩,⟨Z1858,Z5354,Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6780,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3525,(R (R Z7793 u64 64) u94 94),(R u87 Z332 87)⟩,⟨Z1201,(R Z4739 u8 8),Z1201,Z1201⟩,⟨Z2048,(R (R Z5643 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u22 Z2749 22),(R (R Z7144 u64 64) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z565,Z3794,Z565,Z565⟩,⟨(R u124 Z1449 124),(R Z4862 u8 8),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2226 107),Z5810,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2877,(R (R Z7364 u16 16) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z814 78),Z4056,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1646 u16 16),Z5031,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 Z2358 109),(R Z6414 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3094 124),Z7461,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3310,Z7661,(R Z164 u8 8)⟩,⟨Z1033,Z4484,Z1033,Z1033⟩,⟨Z1885,Z5411,Z1885,Z1885⟩,⟨(R u113 Z2602 113),Z6810,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3613,(R Z7839 u64 64),(R u70 Z383 70)⟩,⟨Z1254,(R Z4776 u8 8),Z1254,Z1254⟩,⟨Z2079,Z5680,Z2079,Z2079⟩,⟨(R Z2786 u86 86),(R Z7295 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z609,Z3842,Z609,Z609⟩,⟨Z1510,(R Z4883 u8 8),Z1510,Z1510⟩,⟨(R u43 Z2243 43),Z5992,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u49 Z2898 49),(R Z7386 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4201 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1674 u94 94),Z5207,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2435,Z6464,Z2435,Z2435⟩,⟨(R u45 Z3119 45),Z7489,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3186,Z7571,(R u65 Z23 65)⟩,⟨Z970,(R (R Z4264 u26 26) u90 90),Z970,Z970⟩,⟨Z1770,Z5266,Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R Z6586 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,Z3413,(R Z7735 u94 94),Z193⟩,⟨(R u22 Z1108 22),Z4572,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1968 u6 6),(R (R Z5609 u26 26) u90 90),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u124 Z2663 124),(R Z6852 u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3683,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1381,Z1381⟩,⟨Z2099,Z5738,Z2099,Z2099⟩,⟨(R u87 Z2829 87),(R Z7322 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 Z663 109),Z3898,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1588,Z4945,Z1588,Z1588⟩,⟨(R u45 Z2308 45),(R (R Z6260 u16 16) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z2986 124),Z7415,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3237,(R (R Z7604 u64 64) u94 94),(R u1 Z45 1)⟩,⟨Z999,(R (R Z4436 u26 26) u90 90),Z999,Z999⟩,⟨(R u107 Z1827 107),Z5312,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R Z6700 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3495,(R Z7777 u94 94),Z300⟩,⟨(R u87 Z1188 87),Z4676,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2015,(R (R Z5627 u26 26) u90 90),Z2015,Z2015⟩,⟨(R u113 Z2708 113),(R Z7056 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3758,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1412,(R Z4847 u8 8),Z1412,Z1412⟩,⟨Z2204,Z5782,Z2204,Z2204⟩,⟨(R Z2861 u64 64),(R Z7339 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z773,(R Z4008 u8 8),Z773,Z773⟩,⟨(R u87 Z1613 87),Z5002,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2326 109),Z6326,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3044 107),(R Z7444 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3296 124),Z7646,(R u65 Z116 65)⟩,⟨Z1021,(R (R Z4462 u26 26) u90 90),Z1021,Z1021⟩,⟨Z1867,Z5372,Z1867,Z1867⟩,⟨(R u113 Z2553 113),Z6786,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3555,Z7798,(R u87 Z336 87)⟩,⟨Z1219,(R Z4743 u8 8),Z1219,Z1219⟩,⟨Z2052,(R (R Z5649 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2762,Z7194,Z2762,Z2762⟩⟩,⟨⟨(R Z587 u16 16),Z3810,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1460 u90 90),(R Z4867 u8 8),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2230 107),Z5828,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2881,(R (R Z7368 u16 16) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u78 Z818 78),(R (R Z4072 u26 26) u90 90),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5043,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6422,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3098 124),(R Z7467 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z174,Z3320,Z7668,Z174⟩,⟨Z1038,Z4500,Z1038,Z1038⟩,⟨Z1889,(R (R Z5590 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z6814,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z389,Z3618,Z389,Z389⟩,⟨Z1292,(R Z4782 u8 8),Z1292,Z1292⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨Z2804,(R Z7300 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z613,Z3848,Z613,Z613⟩,⟨(R Z1516 u94 94),(R Z4888 u8 8),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2249 43),Z6007,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2928 113),(R Z7392 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u22 Z895 22),Z4206,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1678,(R (R Z5238 u26 26) u90 90),Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),Z6478,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),Z7507,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3205,Z7575,(R u65 Z27 65)⟩,⟨Z982,Z4280,Z982,Z982⟩,⟨Z1775,Z5272,Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3434,Z7754,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1176 87),Z4592,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1981,(R (R Z5613 u26 26) u90 90),Z1981,Z1981⟩,⟨(R u124 Z2668 124),Z6858,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z463,Z3707,Z463,Z463⟩,⟨Z1388,(R (R (R Z4832 u8 8) u26 26) u90 90),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5746,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2834,(R Z7326 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3926,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u87 Z1600 87),(R (R Z4980 u26 26) u90 90),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2312 45),(R Z6272 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3011 43),Z7419,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3252,Z7610,(R u65 Z65 65)⟩,⟨Z1003,(R (R Z4442 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1837,(R (R Z5343 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z6764 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3501,(R Z7783 u94 94),(R (R Z323 u8 8) u23 23)⟩,⟨(R u87 Z1192 87),Z4704,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2021,(R (R Z5633 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u113 Z2718 113),Z7069,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3762,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1421,(R Z4851 u8 8),Z1421,Z1421⟩,⟨(R u43 Z2214 43),Z5789,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2869,(R Z7345 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z804 78),(R Z4020 u8 8),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1617,Z5011,Z1617,Z1617⟩,⟨(R u45 Z2330 45),Z6336,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3083 124),Z7449,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 Z3302 124),(R Z7652 u94 94),(R u65 Z127 65)⟩,⟨Z1025,(R (R Z4467 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1875,Z5383,Z1875,Z1875⟩,⟨(R u113 Z2557 113),(R Z6792 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3572,(R Z7814 u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1234 87),(R Z4749 u8 8),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2060,Z5662,Z2060,Z2060⟩,⟨Z2772,(R Z7229 u94 94),Z2772,Z2772⟩⟩,⟨⟨Z593,Z3821,Z593,Z593⟩,⟨Z1471,(R Z4871 u8 8),Z1471,Z1471⟩,⟨(R u107 Z2235 107),Z5843,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2885,(R Z7374 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z822,Z4088,Z822,Z822⟩,⟨Z1660,Z5050,Z1660,Z1660⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6434,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3102 124),Z7474,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z178,Z3324,Z7674,Z178⟩,⟨Z1042,Z4516,Z1042,Z1042⟩,⟨(R u109 Z1924 109),(R (R Z5596 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,Z6824,Z2626,Z2626⟩⟩,⟨⟨(R u70 Z393 70),Z3633,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R Z1304 u90 90),(R Z4788 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,Z5713,Z2087,Z2087⟩,⟨(R Z2812 u23 23),(R Z7304 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z617,Z3868,Z617,Z617⟩,⟨Z1523,(R Z4897 u8 8),Z1523,Z1523⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6182,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2946,Z7398,Z2946,Z2946⟩⟩,⟨⟨(R Z932 u86 86),Z4214,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5242 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2480,Z6504,Z2480,Z2480⟩,⟨(R u109 Z3147 109),Z7526,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3176,(R Z7535 u94 94),(R u1 Z9 1)⟩,⟨(R Z958 u23 23),Z4232,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1748,Z5248,Z1748,Z1748⟩,⟨Z2485,Z6554,Z2485,Z2485⟩⟩,⟨⟨Z186,Z3351,Z7683,Z186⟩,⟨(R u22 Z1096 22),Z4536,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1939,(R (R Z5601 u26 26) u90 90),Z1939,Z1939⟩,⟨(R Z2652 u60 60),Z6840,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z398,Z3653,Z398,Z398⟩,⟨Z1362,(R Z4793 u8 8),Z1362,Z1362⟩,⟨Z2092,Z5721,Z2092,Z2092⟩,⟨Z2818,(R (R Z7311 u16 16) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3880,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1575,Z4926,Z1575,Z1575⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6240 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z2971 u26 26),Z7407,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3210 u94 94),(R Z7597 u94 94),(R u65 Z34 65)⟩,⟨Z992,(R (R Z4424 u26 26) u90 90),Z992,Z992⟩,⟨Z1782,Z5279,Z1782,Z1782⟩,⟨(R u113 Z2514 113),Z6658,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3464,(R Z7769 u94 94),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1181 87),Z4620,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u70 Z1988 70),(R (R Z5619 u26 26) u90 90),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2673,Z6869,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z496 78),Z3716,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1399,(R Z4838 u8 8),Z1399,Z1399⟩,⟨Z2175,Z5766,Z2175,Z2175⟩,⟨Z2846,(R (R Z7331 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨Z724,(R Z3988 u8 8),Z724,Z724⟩,⟨(R u87 Z1606 87),(R (R Z4985 u26 26) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2319 109),Z6302,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7426,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3262,Z7619,(R u65 Z70 65)⟩,⟨Z1008,(R (R Z4450 u26 26) u90 90),Z1008,Z1008⟩,⟨Z1851,(R (R Z5348 u26 26) u90 90),Z1851,Z1851⟩,⟨(R u49 Z2530 49),(R Z6774 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3521,(R (R Z7790 u64 64) u94 94),(R u87 Z329 87)⟩,⟨(R u87 Z1198 87),(R Z4734 u8 8),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2044,(R (R Z5639 u26 26) u90 90),Z2044,Z2044⟩,⟨Z2731,Z7103,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z557 107),Z3769,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1446 124),(R Z4858 u8 8),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2223 43),Z5798,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2874,(R Z7358 u16 16),Z2874,Z2874⟩⟩,⟨⟨Z809,(R Z4044 u8 8),Z809,Z809⟩,⟨Z1627,Z5020,Z1627,Z1627⟩,⟨(R u45 Z2337 45),Z6404,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3091 124),(R Z7456 u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨Z156,(R u124 Z3307 124),(R Z7657 u94 94),Z156⟩,⟨Z1030,Z4476,Z1030,Z1030⟩,⟨Z1882,Z5393,Z1882,Z1882⟩,⟨(R u49 Z2579 49),(R Z6805 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 Z380 70),Z3589,Z7834,(R u70 Z380 70)⟩,⟨Z1246,(R Z4773 u8 8),Z1246,Z1246⟩,⟨Z2076,Z5674,Z2076,Z2076⟩,⟨(R Z2783 u86 86),(R (R Z7264 u64 64) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z603,Z3830,Z603,Z603⟩,⟨Z1506,(R Z4879 u8 8),Z1506,Z1506⟩,⟨(R u107 Z2240 107),Z5972,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2890,(R Z7383 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4116,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1671,Z5199,Z1671,Z1671⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6456,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3111 45),Z7483,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3182 u64 64),Z7568,(R u65 Z20 65)⟩,⟨(R u87 Z967 87),Z4248,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1756,Z5262,Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R Z6578 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z190,Z3382,(R Z7701 u94 94),Z190⟩,⟨(R u22 Z1102 22),Z4556,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1964,(R (R Z5606 u26 26) u90 90),Z1964,Z1964⟩,⟨Z2660,(R Z6849 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z414 1),Z3671,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,(R Z4798 u8 8),Z1371,Z1371⟩,⟨Z2096,Z5730,Z2096,Z2096⟩,⟨(R u87 Z2822 87),(R (R Z7319 u16 16) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 Z657 109),Z3884,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,Z4936,Z1582,Z1582⟩,⟨(R u45 Z2300 45),(R Z6256 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2978,Z7411,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3234 u64 64),(R Z7601 u94 94),(R u1 Z39 1)⟩,⟨Z996,(R (R Z4432 u26 26) u90 90),Z996,Z996⟩,⟨(R u107 Z1815 107),Z5296,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),(R Z6686 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3489,(R Z7774 u94 94),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1185 87),Z4636,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2003,(R (R Z5624 u26 26) u90 90),Z2003,Z2003⟩,⟨(R u49 Z2682 49),(R Z6873 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z512,Z3733,Z512,Z512⟩,⟨Z1409,(R Z4843 u8 8),Z1409,Z1409⟩,⟨Z2201,Z5777,Z2201,Z2201⟩,⟨Z2853,(R Z7336 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R Z749 u16 16),(R Z4002 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1610,(R (R Z4990 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u109 Z2323 109),(R Z6316 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3037 107),Z7430,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3293,(R Z7629 u64 64),(R u1 Z100 1)⟩,⟨Z1018,(R (R Z4454 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1859,Z5358,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6781,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z333,Z3545,(R (R Z7795 u64 64) u94 94),Z333⟩,⟨(R u22 Z1212 22),(R Z4740 u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2049,(R (R Z5645 u26 26) u90 90),Z2049,Z2049⟩,⟨(R u22 Z2750 22),(R Z7175 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z579,Z3795,Z579,Z579⟩,⟨(R u124 Z1457 124),(R Z4863 u8 8),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2227 107),Z5812,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2878,(R (R Z7365 u16 16) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z815 78),Z4060,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5032,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6416 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3095 124),Z7463,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨Z165,Z3314,Z7663,Z165⟩,⟨Z1034,Z4492,Z1034,Z1034⟩,⟨Z1886,(R (R Z5587 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u113 Z2603 113),Z6811,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z384,Z3614,(R Z7841 u64 64),Z384⟩,⟨(R Z1276 u26 26),(R Z4777 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2080,Z5682,Z2080,Z2080⟩,⟨Z2787,(R Z7297 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z610,Z3843,Z610,Z610⟩,⟨(R Z1513 u94 94),(R Z4884 u8 8),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2244 43),(R Z5994 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2902 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4202 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1675 u94 94),(R (R Z5235 u26 26) u90 90),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2446,Z6470,Z2446,Z2446⟩,⟨(R u45 Z3121 45),(R Z7492 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3189,Z7572,(R u65 Z24 65)⟩,⟨(R u87 Z979 87),Z4268,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1771,Z5267,Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R Z6588 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3418,(R Z7736 u94 94),Z194⟩,⟨(R u22 Z1110 22),Z4576,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u70 Z1973 70),(R (R Z5610 u26 26) u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2664,(R (R Z6855 u64 64) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z449 65),Z3684,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1382,Z1382⟩,⟨Z2100,Z5741,Z2100,Z2100⟩,⟨(R u87 Z2831 87),(R (R Z7323 u16 16) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 Z664 109),Z3906,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1591,Z4946,Z1591,Z1591⟩,⟨(R u45 Z2309 45),(R Z6262 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2989,Z7416,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3238,Z7605,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,(R (R Z4437 u26 26) u90 90),Z1000,Z1000⟩,⟨(R u107 Z1828 107),(R (R Z5340 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R Z6708 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z315,Z3496,(R Z7778 u94 94),Z315⟩,⟨(R u87 Z1189 87),Z4680,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2017,(R (R Z5628 u26 26) u90 90),Z2017,Z2017⟩,⟨(R u113 Z2712 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3759,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1413,(R Z4848 u8 8),Z1413,Z1413⟩,⟨Z2206,Z5784,Z2206,Z2206⟩,⟨(R Z2864 u64 64),(R Z7340 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z774,(R Z4012 u8 8),Z774,Z774⟩,⟨Z1614,Z5003,Z1614,Z1614⟩,⟨(R u109 Z2327 109),Z6328,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3045 107),Z7445,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3297 124),Z7647,(R u65 Z117 65)⟩,⟨Z1022,(R (R Z4464 u26 26) u90 90),Z1022,Z1022⟩,⟨Z1869,Z5378,Z1869,Z1869⟩,⟨(R u113 Z2554 113),Z6787,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3557,(R Z7802 u64 64),(R u87 Z340 87)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4744 u8 8),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2054,(R (R Z5652 u26 26) u90 90),Z2054,Z2054⟩,⟨Z2763,Z7198,Z2763,Z2763⟩⟩,⟨⟨(R Z588 u16 16),Z3811,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1466,(R Z4868 u8 8),Z1466,Z1466⟩,⟨(R u107 Z2232 107),Z5830,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2882,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z819 78),Z4076,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1656,Z5046,Z1656,Z1656⟩,⟨(R u109 Z2363 109),Z6426,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3099 124),Z7468,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨Z175,Z3321,Z7669,Z175⟩,⟨Z1039,Z4508,Z1039,Z1039⟩,⟨Z1890,(R (R Z5592 u26 26) u90 90),Z1890,Z1890⟩,⟨(R u113 Z2614 113),(R Z6820 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 Z390 70),Z3619,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1293,(R Z4783 u8 8),Z1293,Z1293⟩,⟨Z2084,Z5709,Z2084,Z2084⟩,⟨(R Z2809 u23 23),(R Z7301 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z614,Z3854,Z614,Z614⟩,⟨(R Z1517 u94 94),(R Z4890 u8 8),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2251 43),Z6008,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2934 113),(R Z7393 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z907 u26 26),Z4208,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5239 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6480,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3141 109),Z7508,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3206 u94 94),Z7576,(R u65 Z28 65)⟩,⟨Z986,Z4284,Z986,Z986⟩,⟨Z1778,Z5273,Z1778,Z1778⟩,⟨(R u113 Z2510 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3439,Z7755,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1177 87),Z4596,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u70 Z1982 70),(R (R Z5615 u26 26) u90 90),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u124 Z2669 124),Z6859,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z474,Z3708,Z474,Z474⟩,⟨Z1391,(R (R (R Z4833 u8 8) u26 26) u90 90),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5749,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R Z7327 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z3970,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1601,(R (R Z4981 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u109 Z2314 109),(R Z6278 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3015 43),Z7420,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3255,Z7612,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,(R (R Z4444 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1838,(R (R Z5344 u26 26) u90 90),Z1838,Z1838⟩,⟨(R u49 Z2526 49),(R Z6766 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3503,(R Z7784 u94 94),(R (R Z324 u8 8) u23 23)⟩,⟨(R u87 Z1194 87),Z4708,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2025,(R (R Z5634 u26 26) u90 90),Z2025,Z2025⟩,⟨(R u113 Z2719 113),(R Z7073 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3763,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1430,(R Z4852 u8 8),Z1430,Z1430⟩,⟨(R u43 Z2217 43),Z5791,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2870,(R Z7347 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z805 78),(R Z4022 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1618 87),Z5014,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2331 45),(R Z6346 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3085 124),(R Z7452 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3303 124),(R Z7653 u94 94),(R u65 Z128 65)⟩,⟨Z1026,(R (R Z4468 u26 26) u90 90),Z1026,Z1026⟩,⟨Z1876,Z5385,Z1876,Z1876⟩,⟨(R u113 Z2558 113),Z6794,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z344,Z3575,(R Z7816 u64 64),Z344⟩,⟨(R u87 Z1235 87),(R Z4750 u8 8),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2061,Z5667,Z2061,Z2061⟩,⟨Z2774,Z7234,Z2774,Z2774⟩⟩,⟨⟨Z594,Z3823,Z594,Z594⟩,⟨Z1477,(R Z4872 u8 8),Z1477,Z1477⟩,⟨(R u107 Z2236 107),Z5845,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2886,(R (R Z7376 u16 16) u64 64),Z2886,Z2886⟩⟩,⟨⟨Z828,Z4092,Z828,Z828⟩,⟨Z1661,Z5052,Z1661,Z1661⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6438,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3103 124),Z7475,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨Z179,Z3325,Z7675,Z179⟩,⟨(R Z1068 u23 23),Z4520,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1925 109),(R (R Z5597 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,Z6825,Z2628,Z2628⟩⟩,⟨⟨(R u70 Z394 70),Z3635,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1305 u90 90),(R Z4789 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2088,Z5715,Z2088,Z2088⟩,⟨(R Z2813 u23 23),(R (R Z7306 u16 16) u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨(R u22 Z1528 22),(R Z4899 u8 8),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u107 Z2272 107),(R Z6198 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2952,Z7399,Z2952,Z2952⟩⟩,⟨⟨(R Z933 u90 90),Z4216,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1731,(R (R Z5243 u26 26) u90 90),Z1731,Z1731⟩,⟨Z2481,(R Z6534 u94 94),Z2481,Z2481⟩,⟨(R u109 Z3150 109),Z7527,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3179 u64 64),(R (R Z7538 u64 64) u94 94),(R u1 Z16 1)⟩,⟨(R Z959 u23 23),Z4236,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1749,Z5257,Z1749,Z1749⟩,⟨Z2486,(R Z6570 u94 94),Z2486,Z2486⟩⟩,⟨⟨Z187,Z3352,(R Z7684 u64 64),Z187⟩,⟨(R u22 Z1097 22),Z4540,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1943,(R (R Z5602 u26 26) u90 90),Z1943,Z1943⟩,⟨(R Z2653 u60 60),Z6842,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z399,Z3654,Z399,Z399⟩,⟨Z1365,(R Z4794 u8 8),Z1365,Z1365⟩,⟨Z2093,Z5723,Z2093,Z2093⟩,⟨Z2819,(R Z7314 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3881,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1576,Z4927,Z1576,Z1576⟩,⟨(R u107 Z2277 107),(R Z6242 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z2972 u26 26) u60 60),Z7408,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3211,(R Z7598 u94 94),Z35⟩,⟨Z993,(R (R Z4426 u26 26) u90 90),Z993,Z993⟩,⟨Z1784,Z5281,Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R Z6670 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3465,(R Z7770 u94 94),(R u70 Z277 70)⟩,⟨(R u87 Z1182 87),Z4624,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u70 Z1989 70),(R (R Z5620 u26 26) u90 90),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u124 Z2674 124),Z6870,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u78 Z498 78),Z3718,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1401,(R Z4839 u8 8),Z1401,Z1401⟩,⟨Z2176,Z5767,Z2176,Z2176⟩,⟨Z2847,(R Z7333 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z3998 u8 8) u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1607 87),(R (R Z4986 u26 26) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2320 109),Z6304,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7427,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3263,(R Z7622 u64 64),(R u65 Z71 65)⟩,⟨Z1009,(R (R Z4451 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1853,(R (R Z5350 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R Z6775 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z330,Z3522,(R Z7791 u94 94),Z330⟩,⟨(R u87 Z1199 87),(R Z4735 u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2046,(R (R Z5641 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2734,(R Z7109 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z558 107),Z3773,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1447,(R Z4859 u8 8),Z1447,Z1447⟩,⟨(R u43 Z2224 43),Z5805,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2875,(R (R Z7362 u16 16) u94 94),Z2875,Z2875⟩⟩,⟨⟨Z810,(R Z4046 u8 8),Z810,Z810⟩,⟨Z1630,Z5023,Z1630,Z1630⟩,⟨(R u109 Z2356 109),Z6406,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3092 124),(R Z7457 u94 94),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z161,(R u124 Z3308 124),(R Z7658 u94 94),Z161⟩,⟨Z1031,Z4478,Z1031,Z1031⟩,⟨Z1883,Z5397,Z1883,Z1883⟩,⟨(R u49 Z2588 49),Z6806,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 Z381 70),Z3591,(R Z7836 u64 64),(R u70 Z381 70)⟩,⟨Z1247,(R Z4774 u8 8),Z1247,Z1247⟩,⟨Z2077,Z5675,Z2077,Z2077⟩,⟨(R Z2784 u86 86),(R Z7293 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z605,Z3831,Z605,Z605⟩,⟨Z1507,(R Z4881 u8 8),Z1507,Z1507⟩,⟨(R u107 Z2241 107),Z5978,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2891,(R Z7384 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4120,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1672 u94 94),Z5201,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6458 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3113 45),Z7484,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3184 u64 64),(R Z7569 u94 94),(R u65 Z21 65)⟩,⟨(R u87 Z968 87),Z4252,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1768,Z5263,Z1768,Z1768⟩,⟨(R u49 Z2496 49),(R Z6580 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z191,Z3385,(R (R Z7704 u64 64) u94 94),Z191⟩,⟨(R u22 Z1104 22),Z4560,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z1965 u6 6),(R (R Z5607 u26 26) u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2661,(R Z6850 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z434 65),Z3672,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1377,(R (R (R Z4826 u8 8) u26 26) u90 90),Z1377,Z1377⟩,⟨Z2097,Z5731,Z2097,Z2097⟩,⟨(R u87 Z2823 87),(R Z7320 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 Z659 109),Z3885,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1584,(R (R Z4939 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u45 Z2301 45),(R (R Z6257 u16 16) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2983 124),Z7413,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3235 u64 64),(R Z7602 u94 94),(R u1 Z43 1)⟩,⟨Z997,(R (R Z4433 u26 26) u90 90),Z997,Z997⟩,⟨(R u107 Z1818 107),Z5306,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),Z6694,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3491,(R (R Z7775 u64 64) u94 94),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1186 87),Z4644,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2006,(R (R Z5625 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u49 Z2688 49),Z6874,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3735,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1410,(R Z4844 u8 8),Z1410,Z1410⟩,⟨Z2202,Z5779,Z2202,Z2202⟩,⟨Z2856,(R Z7337 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z750,(R Z4004 u8 8),Z750,Z750⟩,⟨Z1611,Z4997,Z1611,Z1611⟩,⟨(R u109 Z2324 109),Z6318,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3041 107),Z7431,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3294,(R Z7643 u94 94),(R u1 Z104 1)⟩,⟨Z1019,(R (R Z4455 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1862,Z5363,Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z6784 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3550,(R (R Z7796 u64 64) u94 94),(R u87 Z334 87)⟩,⟨(R u22 Z1214 22),(R Z4741 u8 8),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2050,(R (R Z5646 u26 26) u90 90),Z2050,Z2050⟩,⟨(R u22 Z2754 22),(R (R Z7179 u16 16) u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z581,Z3799,Z581,Z581⟩,⟨(R u124 Z1458 124),(R Z4864 u8 8),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2228 107),Z5818,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2879,(R (R Z7366 u16 16) u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4069 u26 26) u90 90),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5034,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z6418,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3096 124),Z7464,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z172,Z3318,(R Z7666 u64 64),Z172⟩,⟨Z1036,Z4496,Z1036,Z1036⟩,⟨Z1887,(R (R Z5588 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z6812,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z3615,Z7843,Z386⟩,⟨(R Z1278 u26 26),(R Z4779 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2081,Z5693,Z2081,Z2081⟩,⟨Z2795,(R (R Z7298 u16 16) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z611,Z3845,Z611,Z611⟩,⟨(R Z1514 u94 94),(R Z4885 u8 8),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2246 43),Z6005,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2916,(R Z7388 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4203 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1676,(R (R Z5236 u26 26) u90 90),Z1676,Z1676⟩,⟨(R Z2456 u64 64),Z6472,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3134 109),Z7502,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3195,Z7573,(R u65 Z25 65)⟩,⟨(R u87 Z980 87),Z4272,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1772,Z5268,Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R Z6594 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3432,(R Z7737 u94 94),(R u1 Z206 1)⟩,⟨(R u22 Z1113 22),Z4582,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u70 Z1976 70),(R (R Z5611 u26 26) u90 90),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u124 Z2665 124),Z6856,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z455,Z3691,Z455,Z455⟩,⟨Z1383,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1383,Z1383⟩,⟨Z2101,Z5742,Z2101,Z2101⟩,⟨(R u87 Z2832 87),(R Z7324 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z698 78),Z3910,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1598 u23 23),Z4947,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 Z2310 45),(R Z6264 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2997 u90 90),Z7417,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3239,Z7607,(R u65 Z63 65)⟩,⟨Z1001,(R (R Z4438 u26 26) u90 90),Z1001,Z1001⟩,⟨(R u107 Z1830 107),(R (R Z5341 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),Z6742,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z318,Z3498,(R (R Z7781 u64 64) u94 94),Z318⟩,⟨(R u87 Z1190 87),Z4688,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2018,(R (R Z5630 u26 26) u90 90),Z2018,Z2018⟩,⟨(R u113 Z2713 113),(R Z7062 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3760,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1418,(R Z4849 u8 8),Z1418,Z1418⟩,⟨(R u43 Z2212 43),Z5785,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2867,(R (R Z7342 u16 16) u64 64),Z2867,Z2867⟩⟩,⟨⟨Z775,(R Z4014 u8 8),Z775,Z775⟩,⟨(R u87 Z1615 87),Z5006,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2328 109),Z6332,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3079 124),Z7447,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3298,Z7648,(R u65 Z118 65)⟩,⟨Z1023,(R (R Z4465 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1870,Z5380,Z1870,Z1870⟩,⟨(R u113 Z2555 113),Z6788,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z341,Z3559,Z7803,Z341⟩,⟨(R u87 Z1232 87),(R Z4745 u8 8),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2055,Z5653,Z2055,Z2055⟩,⟨Z2768,(R Z7218 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z590 u16 16),Z3818,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1467,(R Z4869 u8 8),Z1467,Z1467⟩,⟨(R u107 Z2233 107),Z5831,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2883,(R Z7371 u16 16),Z2883,Z2883⟩⟩,⟨⟨Z820,Z4080,Z820,Z820⟩,⟨Z1657,Z5047,Z1657,Z1657⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6428,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3100 124),Z7469,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z176,Z3322,(R Z7672 u64 64),Z176⟩,⟨Z1040,Z4512,Z1040,Z1040⟩,⟨(R u45 Z1892 45),(R (R Z5593 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),Z6822,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3620,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R Z1301 u90 90),(R (R (R Z4786 u8 8) u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2085,Z5710,Z2085,Z2085⟩,⟨(R Z2810 u23 23),(R Z7302 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z615,Z3861,Z615,Z615⟩,⟨Z1518,(R Z4894 u8 8),Z1518,Z1518⟩,⟨(R u107 Z2269 107),Z6014,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2937 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z4210,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5240 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6490 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),(R Z7511 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3207 u94 94),(R Z7577 u64 64),(R u65 Z29 65)⟩,⟨Z989,Z4292,Z989,Z989⟩,⟨Z1779,Z5275,Z1779,Z1779⟩,⟨(R u113 Z2511 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3460,(R Z7758 u64 64),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1178 87),Z4600,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u70 Z1984 70),(R (R Z5616 u26 26) u90 90),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2670,(R Z6862 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3710,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1394,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5755,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R Z7328 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z3976 u8 8),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1602,(R (R Z4982 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u109 Z2315 109),(R (R Z6292 u16 16) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R Z7422 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3258,Z7613,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1005,(R (R Z4446 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1840,(R (R Z5345 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u49 Z2527 49),(R Z6767 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3505,(R (R Z7786 u64 64) u94 94),(R (R Z325 u8 8) u23 23)⟩,⟨(R u87 Z1195 87),Z4716,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2026,(R (R Z5636 u26 26) u90 90),Z2026,Z2026⟩,⟨(R u113 Z2720 113),Z7077,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3764,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z4854 u8 8),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u43 Z2218 43),Z5792,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2871,(R (R Z7353 u16 16) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z806 78),(R Z4032 u8 8),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1621,Z5015,Z1621,Z1621⟩,⟨(R u45 Z2332 45),(R Z6348 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3087 124),(R Z7453 u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3304,(R Z7654 u94 94),(R u65 Z130 65)⟩,⟨Z1027,Z4470,Z1027,Z1027⟩,⟨Z1879,Z5386,Z1879,Z1879⟩,⟨Z2574,(R Z6797 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u87 Z345 87),Z3578,Z7819,(R u87 Z345 87)⟩,⟨(R u87 Z1236 87),(R Z4768 u8 8),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2063,Z5670,Z2063,Z2063⟩,⟨Z2777,(R Z7237 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z596,Z3825,Z596,Z596⟩,⟨Z1489,(R Z4874 u8 8),Z1489,Z1489⟩,⟨(R u107 Z2237 107),Z5856,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2887,(R Z7377 u16 16),Z2887,Z2887⟩⟩,⟨⟨Z830,Z4100,Z830,Z830⟩,⟨Z1668,Z5053,Z1668,Z1668⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6442,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3104 124),(R Z7478 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨Z182,Z3326,Z7678,Z182⟩,⟨(R u87 Z1082 87),Z4524,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1930 109),(R (R Z5598 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,(R Z6828 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u70 Z395 70),Z3637,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1306,(R Z4790 u8 8),Z1306,Z1306⟩,⟨Z2089,Z5716,Z2089,Z2089⟩,⟨Z2815,(R Z7307 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u45 Z631 45),Z3874,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u22 Z1534 22),(R Z4900 u8 8),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u107 Z2273 107),Z6218,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2963,Z7401,Z2963,Z2963⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z4218,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1742,(R (R Z5245 u26 26) u90 90),Z1742,Z1742⟩,⟨Z2482,(R Z6536 u94 94),Z2482,Z2482⟩,⟨(R u109 Z3151 109),(R Z7530 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32247 ok32247)
