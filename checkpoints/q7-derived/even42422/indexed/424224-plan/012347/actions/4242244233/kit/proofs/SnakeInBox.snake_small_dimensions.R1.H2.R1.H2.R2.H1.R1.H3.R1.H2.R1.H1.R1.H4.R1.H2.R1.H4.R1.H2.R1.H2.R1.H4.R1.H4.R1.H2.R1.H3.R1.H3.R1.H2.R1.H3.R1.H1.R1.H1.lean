import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s34345 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 33355323) (lf 8317003675764778) (lf 3589)) (node (lf 23532490375) (lf 14176633761808) (lf 23532490375) (lf 23532490375)) (node (lf 7664849433) (lf 6768202486936606) (lf 7664849433) (lf 7664849433)) (node (lf 65385161) (lf 8385169370662924) (lf 65385161) (lf 65385161))) (node (node (lf 4758337233296296964) (lf 202005) (lf 14319978842168) (lf 4758337233296296964)) (node (lf 31586604683) (lf 17488603052048) (lf 31586604683) (lf 31586604683)) (node (lf 17062196783) (lf 7472853885685804) (lf 17062196783) (lf 17062196783)) (node (lf 27576869) (lf 6203738553337870) (lf 27576869) (lf 27576869))) (node (node (lf 10876100109) (lf 216393) (lf 10876100109) (lf 10876100109)) (node (lf 14914706983) (lf 26885001246) (lf 14914706983) (lf 14914706983)) (node (lf 11428729413) (lf 14527762571272) (lf 11428729413) (lf 11428729413)) (node (lf 61707947) (lf 19879981076) (lf 61707947) (lf 61707947))) (node (node (lf 20574972553) (lf 210303) (lf 20574972553) (lf 20574972553)) (node (lf 25146254995) (lf 48797754) (lf 25146254995) (lf 25146254995)) (node (lf 14321487285390) (lf 6697143594672136) (lf 14321487285390) (lf 14321487285390)) (node (lf 16271059509) (lf 16377276037156) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 99975) (lf 6849983639570135100) (lf 16241447170096) (lf 99975)) (node (lf 14103629349) (lf 66123792) (lf 14103629349) (lf 14103629349)) (node (lf 5624718383880622104) (lf 8953894180286494) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 128715) (lf 8385581687526412) (lf 128715) (lf 128715))) (node (node (lf 3938827) (lf 200999) (lf 16793889441852) (lf 3938827)) (node (lf 8199099917) (lf 5921852599843864) (lf 8199099917) (lf 8199099917)) (node (lf 34276212399) (lf 6767929756511278) (lf 34276212399) (lf 34276212399)) (node (lf 60132005) (lf 14312731078670) (lf 60132005) (lf 60132005))) (node (node (lf 21258769) (lf 217429) (lf 21258769) (lf 21258769)) (node (lf 25681548967) (lf 28498241576) (lf 25681548967) (lf 25681548967)) (node (lf 14114132549) (lf 5216926054750216) (lf 14114132549) (lf 14114132549)) (node (lf 122479) (lf 16237694343188) (lf 122479) (lf 122479))) (node (node (lf 16530959) (lf 47269428) (lf 16530959) (lf 16530959)) (node (lf 15719492147) (lf 33338486856) (lf 15719492147) (lf 15719492147)) (node (lf 108227) (lf 16236078462984) (lf 108227) (lf 108227)) (node (lf 33484548789) (lf 16239841826852) (lf 33484548789) (lf 33484548789)))) (node (node (node (lf 18106885) (lf 6886012573489609790) (lf 8317829114798128) (lf 18106885)) (node (lf 14107824649) (lf 12392604915728) (lf 14107824649) (lf 14107824649)) (node (lf 17205419664538) (lf 13216708067368) (lf 17205419664538) (lf 17205419664538)) (node (lf 57782480) (lf 14312462643212) (lf 57782480) (lf 57782480))) (node (node (lf 4830535838627795972) (lf 201009) (lf 8176268870715454) (lf 4830535838627795972)) (node (lf 31856089771) (lf 7259820821862424) (lf 31856089771) (lf 31856089771)) (node (lf 8950050333482142) (lf 8738942608244788) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 16267907625) (lf 8177087061991438) (lf 16267907625) (lf 16267907625))) (node (node (lf 24333593235) (lf 202089) (lf 24333593235) (lf 24333593235)) (node (lf 90673) (lf 24204830766) (lf 90673) (lf 90673)) (node (lf 31327621769) (lf 7328125834763272) (lf 31327621769) (lf 31327621769)) (node (lf 62758575) (lf 8174478674646052) (lf 62758575) (lf 62758575))) (node (node (lf 84643) (lf 55658068) (lf 84643) (lf 84643)) (node (lf 32930883221) (lf 34156379256) (lf 32930883221) (lf 32930883221)) (node (lf 45651) (lf 8319473013542920) (lf 45651) (lf 45651)) (node (lf 65400551) (lf 16240104994854) (lf 65400551) (lf 65400551)))) (node (node (node (lf 37556871) (lf 203659) (lf 23924340786) (lf 37556871)) (node (lf 15966585310344) (lf 17341499861008) (lf 15966585310344) (lf 15966585310344)) (node (lf 11126791401141300) (lf 6556823253969964) (lf 11126791401141300) (lf 11126791401141300)) (node (lf 117443) (lf 7331837223405580) (lf 117443) (lf 117443))) (node (node (lf 4866635143709728266) (lf 199997) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 8468586027) (lf 7050088977301528) (lf 8468586027) (lf 8468586027)) (node (lf 17331157553) (lf 8950600208781376) (lf 17331157553) (lf 17331157553)) (node (lf 65393321) (lf 11702191019028) (lf 65393321) (lf 65393321))) (node (node (lf 40185491) (lf 202101) (lf 40185491) (lf 40185491)) (node (lf 25950510761) (lf 27696077876) (lf 25950510761) (lf 25950510761)) (node (lf 5984585725245949964) (lf 8174062599686152) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 16386971771056) (lf 6697284791723044) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 24338844293) (lf 17480968371258) (lf 24338844293) (lf 24338844293)) (node (lf 33199842983) (lf 8948671500015646) (lf 33199842983) (lf 33199842983)) (node (lf 126615) (lf 5991532539160588) (lf 126615) (lf 126615)) (node (lf 16267915833) (lf 12254899627050) (lf 16267915833) (lf 16267915833))))) (node (node (node (node (lf 9735) (lf 66451131) (lf 8319477576945706) (lf 9735)) (node (lf 31052357287) (lf 44060688) (lf 31052357287) (lf 31052357287)) (node (lf 8739121689) (lf 7261196016713758) (lf 8739121689) (lf 8739121689)) (node (lf 42571) (lf 11426239368204) (lf 42571) (lf 42571))) (node (node (lf 27017941639) (lf 213279) (lf 27950882872) (lf 27017941639)) (node (lf 8245948290520738) (lf 23393754136) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17062194719) (lf 17065547175980) (lf 17062194719) (lf 17062194719)) (node (lf 30722629) (lf 11426507803662) (lf 30722629) (lf 30722629))) (node (node (lf 12853775) (lf 216397) (lf 12853775) (lf 12853775)) (node (lf 5444222897855681550) (lf 33327476766) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 14595424355460) (lf 14526153000972) (lf 14595424355460) (lf 14595424355460)) (node (lf 12815647313020972) (lf 19897806868) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 14863981684872) (lf 217471) (lf 14863981684872) (lf 14863981684872)) (node (lf 6556824359486610) (lf 33871689786) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 107089) (lf 8315624722817032) (lf 107089) (lf 107089)) (node (lf 6705586425683814452) (lf 8598065532402724) (lf 6705586425683814452) (lf 6705586425683814452)))) (node (node (node (lf 83603) (lf 34021432029) (lf 14317294483504) (lf 83603)) (node (lf 7661178377) (lf 17063668104208) (lf 7661178377) (lf 7661178377)) (node (lf 8471737899) (lf 6767241756432424) (lf 8471737899) (lf 8471737899)) (node (lf 113245) (lf 12113434140684) (lf 113245) (lf 113245))) (node (node (lf 40704651) (lf 208167) (lf 16795500060732) (lf 40704651)) (node (lf 6588484109) (lf 7258858749180952) (lf 6588484109) (lf 6588484109)) (node (lf 34275686071) (lf 7261198164197422) (lf 34275686071) (lf 34275686071)) (node (lf 27577895) (lf 14312731080718) (lf 27577895) (lf 27577895))) (node (node (lf 47000211) (lf 217431) (lf 47000211) (lf 47000211)) (node (lf 32128196267) (lf 23398997036) (lf 32128196267) (lf 32128196267)) (node (lf 5912387943877872708) (lf 6202088480577544) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12886153764588590) (lf 11429459545124) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 25543128214) (lf 48842298) (lf 25543128214) (lf 25543128214)) (node (lf 8202250789) (lf 55617612) (lf 8202250789) (lf 8202250789)) (node (lf 15725791765) (lf 6909211901459464) (lf 15725791765) (lf 15725791765)) (node (lf 8883537143515348) (lf 8174478943081510) (lf 8883537143515348) (lf 8883537143515348)))) (node (node (node (lf 51712645) (lf 34291182782) (lf 8601228238968880) (lf 51712645)) (node (lf 31317118629) (lf 23105394704) (lf 31317118629) (lf 31317118629)) (node (lf 8740173365) (lf 8739490753450024) (lf 8740173365) (lf 8740173365)) (node (lf 52837) (lf 16786373242892) (lf 52837) (lf 52837))) (node (node (lf 23122482308) (lf 197939) (lf 8390123883911230) (lf 23122482308)) (node (lf 23801973389) (lf 7048852026711064) (lf 23801973389) (lf 23801973389)) (node (lf 17071677) (lf 7050093003833398) (lf 17071677) (lf 17071677)) (node (lf 12674634408824872) (lf 6203739358644244) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 28635900549) (lf 199021) (lf 28635900549) (lf 28635900549)) (node (lf 6589010449) (lf 26889195566) (lf 6589010449) (lf 6589010449)) (node (lf 8177645701663880) (lf 5991532002289672) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62773993) (lf 6274934884556836) (lf 62773993) (lf 62773993))) (node (node (lf 84517) (lf 66160252) (lf 84517) (lf 84517)) (node (lf 32796664980) (lf 6415121812836382) (lf 32796664980) (lf 32796664980)) (node (lf 42519) (lf 16785839548424) (lf 42519) (lf 42519)) (node (lf 66973415) (lf 8177090283216934) (lf 66973415) (lf 66973415)))) (node (node (node (lf 39657095) (lf 200969) (lf 16241720875058) (lf 39657095)) (node (lf 14376787499) (lf 17343110479888) (lf 14376787499) (lf 14376787499)) (node (lf 8740697647) (lf 7260510700989484) (lf 8740697647) (lf 8740697647)) (node (lf 118467) (lf 8317824282959884) (lf 118467) (lf 118467))) (node (node (lf 23529856647) (lf 201023) (lf 23529856647) (lf 23529856647)) (node (lf 6589009423) (lf 8950045084254232) (lf 6589009423) (lf 6589009423)) (node (lf 5769115597764849712) (lf 8739906291539008) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 120427) (lf 12114507882516) (lf 120427) (lf 120427))) (node (node (lf 41758355) (lf 213369) (lf 41758355) (lf 41758355)) (node (lf 50684589) (lf 34138553396) (lf 50684589) (lf 50684589)) (node (lf 14919441935) (lf 11425702497288) (lf 14919441935) (lf 14919441935)) (node (lf 124531) (lf 13078728568868) (lf 124531) (lf 124531))) (node (node (lf 8034429471640226) (lf 17068653080640) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 16930540709030) (lf 8737702704864286) (lf 16930540709030) (lf 16930540709030)) (node (lf 31765077) (lf 7328538688497676) (lf 31765077) (lf 31765077)) (node (lf 6777925770114281528) (lf 15965762908202) (lf 6777925770114281528) (lf 6777925770114281528))))) (node (node (node (node (lf 69253) (lf 65922747) (lf 12255703884848) (lf 69253)) (node (lf 8104935923207842) (lf 47737872) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 16255314457) (lf 8950045889560606) (lf 16255314457) (lf 16255314457)) (node (lf 63003) (lf 6274519346467852) (lf 63003) (lf 63003))) (node (node (lf 27022144137) (lf 220447) (lf 31708993592) (lf 27022144137)) (node (lf 88621) (lf 25809682456) (lf 88621) (lf 88621)) (node (lf 25954186935) (lf 8740315924047916) (lf 25954186935) (lf 25954186935)) (node (lf 64344805) (lf 12113701527566) (lf 64344805) (lf 64344805))) (node (node (lf 6581131785) (lf 215375) (lf 6581131785) (lf 6581131785)) (node (lf 23802500751) (lf 23397948456) (lf 23802500751) (lf 23802500751)) (node (lf 101959) (lf 14523474927652) (lf 101959) (lf 101959)) (node (lf 66444011) (lf 16237689075732) (lf 66444011) (lf 66444011))) (node (node (lf 15482395) (lf 99856) (lf 15482395) (lf 15482395)) (node (lf 8527424342803602) (lf 27699223616) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 10891858449) (lf 12250354050056) (lf 10891858449) (lf 10891858449)) (node (lf 33484564181) (lf 8177090014781476) (lf 33484564181) (lf 33484564181)))) (node (node (node (lf 3412485) (lf 34022742236) (lf 16791205083184) (lf 3412485)) (node (lf 6587435529) (lf 13216704909328) (lf 6587435529) (lf 6587435529)) (node (lf 5660817894048289818) (lf 8948810281147432) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113365) (lf 8174887770284044) (lf 113365) (lf 113365))) (node (node (lf 44899979) (lf 203051) (lf 16798721298492) (lf 44899979)) (node (lf 14642600461) (lf 7470652178059288) (lf 14642600461) (lf 14642600461)) (node (lf 25683648159) (lf 8950597792862254) (lf 25683648159) (lf 25683648159)) (node (lf 61198023) (lf 16786641680398) (lf 61198023) (lf 61198023))) (node (node (lf 76309) (lf 218459) (lf 76309) (lf 76309)) (node (lf 32123997839) (lf 25814925356) (lf 32123997839) (lf 32123997839)) (node (lf 28104298181) (lf 6905775927597064) (lf 28104298181) (lf 28104298181)) (node (lf 66969323) (lf 8314941286140964) (lf 66969323) (lf 66969323))) (node (node (lf 8139281) (lf 50366016) (lf 8139281) (lf 8139281)) (node (lf 15718443557) (lf 28508203086) (lf 15718443557) (lf 15718443557)) (node (lf 32940337861) (lf 7331836686534664) (lf 32940337861) (lf 32940337861)) (node (lf 8883330578753716) (lf 12116941627430) (lf 8883330578753716) (lf 8883330578753716)))) (node (node (node (lf 43330181) (lf 17347443321) (lf 13080607617074) (lf 43330181)) (node (lf 23800924809) (lf 17477865592848) (lf 23800924809) (lf 23800924809)) (node (lf 16793237045) (lf 6415536008748076) (lf 16793237045) (lf 16793237045)) (node (lf 54887) (lf 14312462645260) (lf 54887) (lf 54887))) (node (node (lf 73231) (lf 213303) (lf 16244136794180) (lf 73231)) (node (lf 12117892221068) (lf 12389926856728) (lf 12117892221068) (lf 12117892221068)) (node (lf 17331158585) (lf 8879680366084150) (lf 17331158585) (lf 17331158585)) (node (lf 61197993) (lf 6696320571557908) (lf 61197993) (lf 61197993))) (node (node (lf 7471476828873860) (lf 197999) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8737018385) (lf 33331671086) (lf 8737018385) (lf 8737018385)) (node (lf 54367883) (lf 10188769732616) (lf 54367883) (lf 54367883)) (node (lf 62771889) (lf 7330466055086116) (lf 62771889) (lf 62771889))) (node (node (lf 5263725831013024772) (lf 13426112888876) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8470687283) (lf 6415396690745374) (lf 8470687283) (lf 8470687283)) (node (lf 111315) (lf 6202226456402956) (lf 111315) (lf 111315)) (node (lf 127609) (lf 12117460672554) (lf 127609) (lf 127609)))) (node (node (node (lf 52252295) (lf 198925) (lf 31165806648) (lf 52252295)) (node (lf 5372023466279846922) (lf 17069305270288) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8740695583) (lf 6768204365984812) (lf 8740695583) (lf 8740695583)) (node (lf 120483) (lf 8600948529221644) (lf 120483) (lf 120483))) (node (node (lf 14177456166022) (lf 222127) (lf 14177456166022) (lf 14177456166022)) (node (lf 14911036943) (lf 8883524630278168) (lf 14911036943) (lf 14911036943)) (node (lf 50691248) (lf 8883529998987328) (lf 50691248) (lf 50691248)) (node (lf 62773995) (lf 8597101312237588) (lf 62773995) (lf 62773995))) (node (node (lf 48049799) (lf 199555) (lf 48049799) (lf 48049799)) (node (lf 7933291059) (lf 47749174) (lf 7933291059) (lf 7933291059)) (node (lf 6020685853485732878) (lf 11425720323080) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64349875) (lf 16377276035108) (lf 64349875) (lf 64349875))) (node (node (lf 85543) (lf 34142485580) (lf 85543) (lf 85543)) (node (lf 8668436843023510) (lf 12390732163102) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 31765017) (lf 6274107029604364) (lf 31765017) (lf 31765017)) (node (lf 33484826856) (lf 14316489177130) (lf 33484826856) (lf 33484826856))))) (node (node (node (node (lf 99973) (lf 17346914877) (lf 23638077488) (lf 99973)) (node (lf 86569) (lf 38928) (lf 86569) (lf 86569)) (node (lf 16255308313) (lf 8951007962242078) (lf 16255308313) (lf 16255308313)) (node (lf 128733) (lf 6907838048785420) (lf 128733) (lf 128733))) (node (node (lf 7048439726935172) (lf 204069) (lf 14319978842172) (lf 7048439726935172)) (node (lf 14642600491) (lf 28494047256) (lf 14642600491) (lf 14642600491)) (node (lf 25954184879) (lf 6556686083450926) (lf 25954184879) (lf 25954184879)) (node (lf 62245573) (lf 12251141530638) (lf 62245573) (lf 62245573))) (node (node (lf 10884489741) (lf 203089) (lf 10884489741) (lf 10884489741)) (node (lf 32124526247) (lf 25813876776) (lf 32124526247) (lf 32124526247)) (node (lf 60661447) (lf 31730751548) (lf 60661447) (lf 60661447)) (node (lf 62245549) (lf 8176263233570836) (lf 62245549) (lf 62245549))) (node (node (lf 49100435) (lf 51195928) (lf 49100435) (lf 49100435)) (node (lf 7664330261) (lf 34141699136) (lf 7664330261) (lf 7664330261)) (node (lf 107215) (lf 16236078460936) (lf 107215) (lf 107215)) (node (lf 34022484709) (lf 8600951750447140) (lf 34022484709) (lf 34022484709)))) (node (node (node (lf 9705989) (lf 17347436095) (lf 8176266991667248) (lf 9705989)) (node (lf 14103628297) (lf 14591099686928) (lf 14103628297) (lf 14103628297)) (node (lf 25145726619) (lf 8738253802859560) (lf 25145726619) (lf 25145726619)) (node (lf 65119) (lf 12250873095180) (lf 65119) (lf 65119))) (node (node (lf 72205) (lf 211245) (lf 31708993596) (lf 72205)) (node (lf 14645746189) (lf 6556133374842904) (lf 14645746189) (lf 14645746189)) (node (lf 6768549873409182) (lf 6767930561817652) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 64868007) (lf 13075793083406) (lf 64868007) (lf 64868007))) (node (node (lf 9714463336047620) (lf 202083) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 8385998717799566) (lf 28499290156) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31327621829) (lf 9639013914632) (lf 31327621829) (lf 31327621829)) (node (lf 62770895) (lf 11704337454116) (lf 62770895) (lf 62770895))) (node (node (lf 18979) (lf 83532) (lf 18979) (lf 18979)) (node (lf 15719492117) (lf 33341632596) (lf 15719492117) (lf 15719492117)) (node (lf 7755433910044820) (lf 8317823746088968) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 31780407) (lf 15965226037286) (lf 31780407) (lf 31780407)))) (node (node (node (lf 69127) (lf 197891) (lf 15966836652082) (lf 69127)) (node (lf 12117354301576) (lf 17065815596048) (lf 12117354301576) (lf 12117354301576)) (node (lf 16794286637) (lf 8737704583912492) (lf 16794286637) (lf 16794286637)) (node (lf 6381115388755739682) (lf 16786373244940) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10611335695) (lf 205113) (lf 16795503224912) (lf 10611335695)) (node (lf 16241060825228) (lf 8949220450527256) (lf 16241060825228) (lf 16241060825228)) (node (lf 8740172337) (lf 13769685110848) (lf 8740172337) (lf 8740172337)) (node (lf 61197001) (lf 8596276678510612) (lf 61197001) (lf 61197001))) (node (node (lf 8139287) (lf 209263) (lf 8139287) (lf 8139287)) (node (lf 10700453750265872) (lf 25011713076) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 14651005453) (lf 6274106492733448) (lf 14651005453) (lf 14651005453)) (node (lf 62235313) (lf 8597103459721252) (lf 62235313) (lf 62235313))) (node (node (lf 23264053893) (lf 13218609922102) (lf 23264053893) (lf 23264053893)) (node (lf 5588619561984091158) (lf 7259821627168798) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108231) (lf 8172551308057612) (lf 108231) (lf 108231)) (node (lf 17345866297) (lf 8315629286219818) (lf 17345866297) (lf 17345866297)))) (node (node (node (lf 9808650761) (lf 197903) (lf 33585208) (lf 9808650761)) (node (lf 23533541003) (lf 17344989535248) (lf 23533541003) (lf 23533541003)) (node (lf 17062723103) (lf 8738941534502956) (lf 17062723103) (lf 17062723103)) (node (lf 117349) (lf 16236620601356) (lf 117349) (lf 117349))) (node (node (lf 7259959083209862) (lf 209221) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8468059663) (lf 24200636446) (lf 8468059663) (lf 8468059663)) (node (lf 101059) (lf 17070915889228) (lf 101059) (lf 101059)) (node (lf 65920747) (lf 6697282644239380) (lf 65920747) (lf 65920747))) (node (node (lf 6564361) (lf 213919) (lf 6564361) (lf 6564361)) (node (lf 5516420955041973266) (lf 33870641206) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32132931215) (lf 6907837511914504) (lf 32132931215) (lf 32132931215)) (node (lf 125557) (lf 13491047004196) (lf 125557) (lf 125557))) (node (node (lf 5299825134215644166) (lf 11840162639888) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 16255315509) (lf 8878852511131678) (lf 16255315509) (lf 16255315509)) (node (lf 56994457) (lf 6907425731921932) (lf 56994457) (lf 56994457)) (node (lf 33484296408) (lf 16790399776810) (lf 33484296408) (lf 33484296408)))))) (node (node (node (node (node (lf 5637) (lf 66976507) (lf 13491868043306) (lf 5637)) (node (lf 31050257063) (lf 14588952195088) (lf 31050257063) (lf 31050257063)) (node (lf 16255315497) (lf 8949633572697118) (lf 16255315497) (lf 16255315497)) (node (lf 56988313) (lf 8596275604768780) (lf 56988313) (lf 56988313))) (node (node (lf 4758337233298133510) (lf 205077) (lf 16244131530808) (lf 4758337233298133510)) (node (lf 25144678027) (lf 21246262296) (lf 25144678027) (lf 25144678027)) (node (lf 17062196767) (lf 8739491290320940) (lf 17062196767) (lf 17062196767)) (node (lf 30726757) (lf 6274107298039822) (lf 30726757) (lf 30726757))) (node (node (lf 4464137) (lf 211277) (lf 4464137) (lf 4464137)) (node (lf 14910508559) (lf 41457694) (lf 14910508559) (lf 14910508559)) (node (lf 5840188786643076100) (lf 14521858017292) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8812479994762410) (lf 13076581085204) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 20574709896) (lf 211867) (lf 20574709896) (lf 20574709896)) (node (lf 32664021683) (lf 27697650746) (lf 32664021683) (lf 32664021683)) (node (lf 16383207117966) (lf 6908249828777992) (lf 16383207117966) (lf 16383207117966)) (node (lf 16807938645) (lf 16789594470436) (lf 16807938645) (lf 16807938645)))) (node (node (node (lf 75403) (lf 6849983639568037948) (lf 23655903280) (lf 75403)) (node (lf 7663276583) (lf 66649104) (lf 7663276583) (lf 7663276583)) (node (lf 5624718865319612440) (lf 6133923054114856) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 104091) (lf 8596687921632268) (lf 104091) (lf 104091))) (node (node (lf 11278859) (lf 202023) (lf 26340263996) (lf 11278859)) (node (lf 14645746219) (lf 6062590089247768) (lf 14645746219) (lf 14645746219)) (node (lf 34276212383) (lf 6768204634420270) (lf 34276212383) (lf 34276212383)) (node (lf 8601235784829092) (lf 16236883767310) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 75283) (lf 218453) (lf 75283) (lf 75283)) (node (lf 23533014671) (lf 33330098216) (lf 23533014671) (lf 23533014671)) (node (lf 10890807817) (lf 5779876012365832) (lf 10890807817) (lf 10890807817)) (node (lf 17074804303) (lf 16787450161172) (lf 17074804303) (lf 17074804303))) (node (node (lf 5155429569463331854) (lf 51210292) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 7126927893) (lf 33875359816) (lf 7126927893) (lf 7126927893)) (node (lf 124627) (lf 16373517940744) (lf 124627) (lf 124627)) (node (lf 34021427925) (lf 16377280781348) (lf 34021427925) (lf 34021427925)))) (node (node (node (lf 37032581) (lf 6885977045520137278) (lf 14317307076656) (lf 37032581)) (node (lf 5335924988247821320) (lf 12530044393488) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 17205419660442) (lf 8738940997632040) (lf 17205419660442) (lf 17205419660442)) (node (lf 112856) (lf 15961736376332) (lf 112856) (lf 112856))) (node (node (lf 9434640309031940) (lf 203057) (lf 8317006360119358) (lf 9434640309031940)) (node (lf 23264578189) (lf 7470927055968280) (lf 23264578189) (lf 23264578189)) (node (lf 98881) (lf 8879680097648692) (lf 98881) (lf 98881)) (node (lf 12674634408839208) (lf 14312743673870) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 28635900563) (lf 204137) (lf 28635900563) (lf 28635900563)) (node (lf 8737021485) (lf 24473267246) (lf 8737021485) (lf 8737021485)) (node (lf 8177645701663940) (lf 8313288260590600) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 34288293551) (lf 8315216164049956) (lf 34288293551) (lf 34288293551))) (node (node (lf 85667) (lf 55674452) (lf 85667) (lf 85667)) (node (lf 32930876053) (lf 34157427836) (lf 32930876053) (lf 32930876053)) (node (lf 61017) (lf 15961205821448) (lf 61017) (lf 61017)) (node (lf 65400503) (lf 16377544472614) (lf 65400503) (lf 65400503)))) (node (node (node (lf 39654023) (lf 205711) (lf 8316592432643122) (lf 39654023)) (node (lf 15966585309320) (lf 13769684058128) (lf 15966585309320) (lf 15966585309320)) (node (lf 11126791401138220) (lf 6767929488075820) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 117411) (lf 8316999649232908) (lf 117411) (lf 117411))) (node (node (lf 4866635143709728262) (lf 203069) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 6589011471) (lf 13214560583704) (lf 6589011471) (lf 6589011471)) (node (lf 17068593) (lf 17068231530560) (lf 17068593) (lf 17068593)) (node (lf 61182633) (lf 6907839122527252) (lf 61182633) (lf 61182633))) (node (node (lf 41759383) (lf 205173) (lf 41759383) (lf 41759383)) (node (lf 46489257) (lf 28501387316) (lf 46489257) (lf 46489257)) (node (lf 5984586550283113484) (lf 8314800089090056) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32005791920) (lf 8597240898675748) (lf 32005791920) (lf 32005791920))) (node (node (lf 30783396517) (lf 13770118172736) (lf 30783396517) (lf 30783396517)) (node (lf 25683644055) (lf 6556271619103774) (lf 25683644055) (lf 25683644055)) (node (lf 16934037458070) (lf 6202638773266444) (lf 16934037458070) (lf 16934037458070)) (node (lf 6777925770117435480) (lf 8315766725174314) (lf 6777925770117435480) (lf 6777925770117435480))))) (node (node (node (node (lf 34311) (lf 66975475) (lf 8601227433662506) (lf 34311)) (node (lf 31050256007) (lf 45111312) (lf 31050256007) (lf 31050256007)) (node (lf 16257413685) (lf 7472302250819614) (lf 16257413685) (lf 16257413685)) (node (lf 63059) (lf 8314938064915468) (lf 63059) (lf 63059))) (node (node (lf 22722974341) (lf 215327) (lf 16248963387448) (lf 22722974341)) (node (lf 8245123388097674) (lf 24199063576) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 17062190623) (lf 17477865609260) (lf 17062190623) (lf 17062190623)) (node (lf 30722597) (lf 8385307078052878) (lf 30722597) (lf 30722597))) (node (node (lf 21242383) (lf 218445) (lf 21242383) (lf 21242383)) (node (lf 5444222897855679502) (lf 33864349726) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 15694935983236) (lf 15971275296780) (lf 15694935983236) (lf 15694935983236)) (node (lf 12814616116631596) (lf 13076581087252) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 29031214216) (lf 219519) (lf 29031214216) (lf 29031214216)) (node (lf 8527424343074466) (lf 34140126266) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 10892384841) (lf 12112915095560) (lf 10892384841) (lf 10892384841)) (node (lf 6705727163172169780) (lf 8317002870458404) (lf 6705727163172169780) (lf 6705727163172169780)))) (node (node (node (lf 99987) (lf 17419646130396) (lf 15966568216624) (lf 99987)) (node (lf 14107824679) (lf 17338547059728) (lf 14107824679) (lf 14107824679)) (node (lf 8202774059) (lf 11842318522408) (lf 8202774059) (lf 8202774059)) (node (lf 24422989) (lf 6697144131543052) (lf 24422989) (lf 24422989))) (node (node (lf 44898955) (lf 216361) (lf 27950882876) (lf 44898955)) (node (lf 14642600485) (lf 6133646028722200) (lf 14642600485) (lf 14642600485)) (node (lf 25684696735) (lf 8738941802938414) (lf 25684696735) (lf 25684696735)) (node (lf 29150759) (lf 15962004813838) (lf 29150759) (lf 29150759))) (node (node (lf 47001235) (lf 218455) (lf 47001235) (lf 47001235)) (node (lf 32123999887) (lf 24204306476) (lf 32123999887) (lf 32123999887)) (node (lf 5911824443228325896) (lf 6272457225279496) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12885122300288046) (lf 11429460593700) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 25543128206) (lf 51213370) (lf 25543128206) (lf 25543128206)) (node (lf 8202250773) (lf 65073228) (lf 8202250773) (lf 8202250773)) (node (lf 6128983214411523140) (lf 7331424369671176) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8883537143515316) (lf 12116922753062) (lf 8883537143515316) (lf 8883537143515316)))) (node (node (node (lf 39131781) (lf 34291178686) (lf 16241452439600) (lf 39131781)) (node (lf 23800925833) (lf 14179318126608) (lf 23800925833) (lf 23800925833)) (node (lf 8740173357) (lf 8880228242853928) (lf 8740173357) (lf 8740173357)) (node (lf 54885) (lf 18824065036) (lf 54885) (lf 54885))) (node (node (lf 45161098) (lf 199987) (lf 8317831799152708) (lf 45161098)) (node (lf 31856089765) (lf 7259958260816920) (lf 31856089765) (lf 31856089765)) (node (lf 17331158589) (lf 13218587115574) (lf 17331158589) (lf 17331158589)) (node (lf 12674634408300584) (lf 6274108103346196) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 12389946041476) (lf 200045) (lf 12389946041476) (lf 12389946041476)) (node (lf 8737021457) (lf 45652014) (lf 8737021457) (lf 8737021457)) (node (lf 8177645701662856) (lf 10188751906824) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62773969) (lf 12116654317604) (lf 62773969) (lf 62773969))) (node (node (lf 7125357093) (lf 66684542) (lf 7125357093) (lf 7125357093)) (node (lf 16791892478100) (lf 7259546749259806) (lf 16791892478100) (lf 16791892478100)) (node (lf 60999) (lf 5780013988191244) (lf 60999) (lf 60999)) (node (lf 66973367) (lf 14315964899366) (lf 66973367) (lf 66973367)))) (node (node (node (lf 43851399) (lf 201993) (lf 25517652024) (lf 43851399)) (node (lf 14376785419) (lf 17480549957648) (lf 14376785419) (lf 14376785419)) (node (lf 8740697631) (lf 7471616935095340) (lf 8740697631) (lf 8740697631)) (node (lf 118435) (lf 8388193027661836) (lf 118435) (lf 118435))) (node (node (lf 27824823943) (lf 203071) (lf 27824823943) (lf 27824823943)) (node (lf 14911036967) (lf 7472851201331224) (lf 14911036967) (lf 14911036967)) (node (lf 50691248) (lf 8951012525644864) (lf 50691248) (lf 50691248)) (node (lf 29153899) (lf 6908251439390740) (lf 29153899) (lf 29153899))) (node (node (lf 48049811) (lf 214393) (lf 48049811) (lf 48049811)) (node (lf 50684585) (lf 25012237366) (lf 50684585) (lf 50684585)) (node (lf 14918913551) (lf 7329775102217224) (lf 14918913551) (lf 14918913551)) (node (lf 30729779) (lf 14315683868708) (lf 30729779) (lf 30729779))) (node (node (lf 8033879178167428) (lf 17343530989632) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 16930540709014) (lf 8878440194268190) (lf 16930540709014) (lf 16930540709014)) (node (lf 23374361) (lf 5851894561392652) (lf 23374361) (lf 23374361)) (node (lf 6777925769845846072) (lf 16240641863722) (lf 6777925769845846072) (lf 6777925769845846072))))) (node (node (node (node (lf 71301) (lf 65918651) (lf 12255704933424) (lf 71301)) (node (lf 8104385361822854) (lf 48788496) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8739115545) (lf 8950595645378590) (lf 8739115545) (lf 8739115545)) (node (lf 6237280849675981850) (lf 11701116228620) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 11565309168772) (lf 198949) (lf 16243326221372) (lf 11565309168772)) (node (lf 6588487205) (lf 26883428376) (lf 6588487205) (lf 6588487205)) (node (lf 25954186927) (lf 8883527314632748) (lf 25954186927) (lf 25954186927)) (node (lf 61196997) (lf 12113702576142) (lf 61196997) (lf 61196997))) (node (node (lf 10876099081) (lf 216399) (lf 10876099081) (lf 10876099081)) (node (lf 32124526251) (lf 24203257896) (lf 32124526251) (lf 32124526251)) (node (lf 20746823) (lf 28362962980) (lf 20746823) (lf 20746823)) (node (lf 62248621) (lf 16375128553492) (lf 62248621) (lf 62248621))) (node (node (lf 41760403) (lf 24172840464) (lf 41760403) (lf 41760403)) (node (lf 92725) (lf 28504533056) (lf 92725) (lf 92725)) (node (lf 11827525788405776) (lf 18269368328) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 33484564149) (lf 8317827504185380) (lf 33484564149) (lf 33484564149)))) (node (node (node (lf 9703941) (lf 17419646130396) (lf 23655905328) (lf 9703941)) (node (lf 14105727525) (lf 13766462820368) (lf 14105727525) (lf 14105727525)) (node (lf 25684698795) (lf 6415947788740648) (lf 25684698795) (lf 25684698795)) (node (lf 129757) (lf 8315625259687948) (lf 129757) (lf 129757))) (node (node (lf 53288587) (lf 204075) (lf 31172120636) (lf 53288587)) (node (lf 8199096845) (lf 8737289582694424) (lf 8199096845) (lf 8199096845)) (node (lf 34275684015) (lf 8739903875619886) (lf 34275684015) (lf 34275684015)) (node (lf 61197991) (lf 19092502542) (lf 61197991) (lf 61197991))) (node (node (lf 11415071251) (lf 207763) (lf 11415071251) (lf 11415071251)) (node (lf 32128196239) (lf 26888671276) (lf 32128196239) (lf 32128196239)) (node (lf 27030030985) (lf 7327988395808776) (lf 27030030985) (lf 27030030985)) (node (lf 62772943) (lf 11429478419492) (lf 62772943) (lf 62772943))) (node (node (lf 17055257) (lf 51216448) (lf 17055257) (lf 17055257)) (node (lf 15718443541) (lf 33340059726) (lf 15718443541) (lf 15718443541)) (node (lf 32941386389) (lf 8316999112361992) (lf 32941386389) (lf 32941386389)) (node (lf 8883537139837108) (lf 12254362756134) (lf 8883537139837108) (lf 8883537139837108)))) (node (node (node (lf 51718789) (lf 17347443265) (lf 16791473516594) (lf 51718789)) (node (lf 31319216805) (lf 12392873352208) (lf 31319216805) (lf 31319216805)) (node (lf 16793237037) (lf 6556273498151980) (lf 16793237037) (lf 16793237037)) (node (lf 58983) (lf 15961736378380) (lf 58983) (lf 58983))) (node (node (lf 10607664651) (lf 214327) (lf 16793892612164) (lf 10607664651)) (node (lf 16241464267940) (lf 7471476811786264) (lf 16241464267940) (lf 16241464267940)) (node (lf 17071665) (lf 8950049110786102) (lf 17071665) (lf 17071665)) (node (lf 33481412297) (lf 6907426805663764) (lf 33481412297) (lf 33481412297))) (node (node (lf 14592727393412) (lf 201071) (lf 14592727393412) (lf 14592727393412)) (node (lf 5478632320136138768) (lf 33868544046) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 16108059722890) (lf 5851894024521736) (lf 16108059722890) (lf 16108059722890)) (node (lf 62759601) (lf 8174890991509540) (lf 62759601) (lf 62759601))) (node (node (lf 5263726380768838660) (lf 23128217644) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 7664854567) (lf 6767240414255134) (lf 7664854567) (lf 7664854567)) (node (lf 111303) (lf 9776970865676) (lf 111303) (lf 111303)) (node (lf 17345867369) (lf 6908254392180778) (lf 17345867369) (lf 17345867369)))) (node (node (node (lf 70153) (lf 199949) (lf 31703726136) (lf 70153)) (node (lf 5372024290913567754) (lf 17344184225808) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 17062723127) (lf 7049679344792620) (lf 17062723127) (lf 17062723127)) (node (lf 124611) (lf 15961742692364) (lf 124611) (lf 124611))) (node (node (lf 14179603649670) (lf 198981) (lf 14179603649670) (lf 14179603649670)) (node (lf 8468059687) (lf 22590017566) (lf 8468059687) (lf 8468059687)) (node (lf 50691248) (lf 8953898743689280) (lf 50691248) (lf 50691248)) (node (lf 65919723) (lf 12114525708308) (lf 65919723) (lf 65919723))) (node (node (lf 78361) (lf 201607) (lf 78361) (lf 78361)) (node (lf 5514450355327091730) (lf 27696602166) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6020685853485730830) (lf 6204150064894984) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64874163) (lf 16789594468388) (lf 64874163) (lf 64874163))) (node (node (lf 7394316839) (lf 17488621141116) (lf 7394316839) (lf 7394316839)) (node (lf 8739122741) (lf 7260371382986782) (lf 8739122741) (lf 8739122741)) (node (lf 111317) (lf 11288799365132) (lf 111317) (lf 111317)) (node (lf 33484826840) (lf 15965762910250) (lf 33484826840) (lf 33484826840))))) (node (node (node (node (lf 71303) (lf 17346910781) (lf 13080339181616) (lf 71303)) (node (lf 6587436581) (lf 54041616) (lf 6587436581) (lf 6587436581)) (node (lf 5622748059043647512) (lf 8740314044999710) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 113307) (lf 7330050516997132) (lf 113307) (lf 113307))) (node (node (lf 13766483841670) (lf 207141) (lf 15969252575292) (lf 13766483841670)) (node (lf 8199099941) (lf 33325903896) (lf 8199099941) (lf 8199099941)) (node (lf 25954184863) (lf 6767792317556782) (lf 25954184863) (lf 25954184863)) (node (lf 62245541) (lf 8386131711779854) (lf 62245541) (lf 62245541))) (node (node (lf 12853769) (lf 211285) (lf 12853769) (lf 12853769)) (node (lf 25682075279) (lf 26887622696) (lf 25682075279) (lf 25682075279)) (node (lf 54365831) (lf 31703744060) (lf 54365831) (lf 54365831)) (node (lf 66443949) (lf 8387369467676692) (lf 66443949) (lf 66443949))) (node (node (lf 49100427) (lf 13425302336536) (lf 49100427) (lf 49100427)) (node (lf 15718443571) (lf 52467784) (lf 15718443571) (lf 15718443571)) (node (lf 107209) (lf 13487288907784) (lf 107209) (lf 107209)) (node (lf 34022484693) (lf 15964963917860) (lf 34022484693) (lf 34022484693)))) (node (node (node (lf 18094597) (lf 6886012574028586078) (lf 8317004481071152) (lf 18094597)) (node (lf 7663276553) (lf 17065010286608) (lf 7663276553) (lf 7663276553)) (node (lf 33737762475) (lf 8949360036965416) (lf 33737762475) (lf 33737762475)) (node (lf 48671) (lf 18806239244) (lf 48671) (lf 48671))) (node (node (lf 10346570253) (lf 216367) (lf 31977430076) (lf 10346570253)) (node (lf 5408123594249619468) (lf 6767239608948760) (lf 5408123594249619468) (lf 5408123594249619468)) (node (lf 8950050334534830) (lf 8738255413472308) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 60657319) (lf 7331837491841038) (lf 60657319) (lf 60657319))) (node (node (lf 4974933052512019460) (lf 207203) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8386960926004366) (lf 33331146796) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 28104297097) (lf 6202225919532040) (lf 28104297097) (lf 28104297097)) (node (lf 62770863) (lf 11704338502692) (lf 62770863) (lf 62770863))) (node (node (lf 20003) (lf 99916) (lf 20003) (lf 20003)) (node (lf 15717386773) (lf 33878505556) (lf 15717386773) (lf 15717386773)) (node (lf 8600134121530516) (lf 8388192490790920) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33353271) (lf 16240104992806) (lf 33353271) (lf 33353271)))) (node (node (node (lf 3936775) (lf 199555) (lf 16241715607602) (lf 3936775)) (node (lf 15966585310372) (lf 17340694551568) (lf 15966585310372) (lf 15966585310372)) (node (lf 16793233965) (lf 6556685815015468) (lf 16793233965) (lf 16793233965)) (node (lf 118501) (lf 18824067084) (lf 118501) (lf 118501))) (node (node (lf 10615529999) (lf 212283) (lf 8601235755161704) (lf 10615529999)) (node (lf 16241464264844) (lf 6767926803721240) (lf 16241464264844) (lf 16241464264844)) (node (lf 17070649) (lf 7261750335934528) (lf 17070649) (lf 17070649)) (node (lf 61196969) (lf 11289891981332) (lf 61196969) (lf 61196969))) (node (node (lf 14430743) (lf 218023) (lf 14430743) (lf 14430743)) (node (lf 10700453750263824) (lf 25817022516) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 14649952781) (lf 11288262494216) (lf 14649952781) (lf 14649952781)) (node (lf 61186737) (lf 12116673191972) (lf 61186737) (lf 61186737))) (node (node (lf 30781297317) (lf 13770116599866) (lf 30781297317) (lf 30781297317)) (node (lf 25683650215) (lf 7470927861274654) (lf 25683650215) (lf 25683650215)) (node (lf 126675) (lf 8313288797461516) (lf 126675) (lf 126675)) (node (lf 16271069753) (lf 8385998030921770) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 9808654857) (lf 206095) (lf 16243326221368) (lf 9808654857)) (node (lf 31587130027) (lf 17070915889168) (lf 31587130027) (lf 31587130027)) (node (lf 8471211551) (lf 8950047768608812) (lf 8471211551) (lf 8471211551)) (node (lf 28627557) (lf 16786376419340) (lf 28627557) (lf 28627557))) (node (node (lf 2285640201) (lf 211273) (lf 2285640201) (lf 2285640201)) (node (lf 14914706987) (lf 24469072926) (lf 14914706987) (lf 14914706987)) (node (lf 102083) (lf 8883531878035534) (lf 102083) (lf 102083)) (node (lf 62772939) (lf 6908388878345236) (lf 62772939) (lf 62772939))) (node (node (lf 14955029) (lf 215421) (lf 14955029) (lf 14955029)) (node (lf 25146780339) (lf 34139077686) (lf 25146780339) (lf 25146780339)) (node (lf 32132404879) (lf 7330049980126216) (lf 32132404879) (lf 32132404879)) (node (lf 16807945813) (lf 14315683870756) (lf 16807945813) (lf 16807945813))) (node (node (lf 5299825683971458054) (lf 13214557417488) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8739122729) (lf 6556821374921758) (lf 8739122729) (lf 8739122729)) (node (lf 111305) (lf 7329638200133644) (lf 111305) (lf 111305)) (node (lf 128635) (lf 22850598954) (lf 128635) (lf 128635)))))) (node (node (node (node (node (lf 9733) (lf 66451187) (lf 8317828309491754) (lf 9733)) (node (lf 31052354215) (lf 17062862794768) (lf 31052354215) (lf 31052354215)) (node (lf 16255315481) (lf 7050089782607902) (lf 16255315481) (lf 16255315481)) (node (lf 65385113) (lf 11288818239500) (lf 65385113) (lf 65385113))) (node (node (lf 4758337233298133508) (lf 205079) (lf 26340263992) (lf 4758337233298133508)) (node (lf 31590276779) (lf 22588444696) (lf 31590276779) (lf 31590276779)) (node (lf 8470158879) (lf 8880228779724844) (lf 8470158879) (lf 8470158879)) (node (lf 28625477) (lf 11289068849166) (lf 28625477) (lf 28625477))) (node (node (lf 6581132809) (lf 212301) (lf 6581132809) (lf 6581132809)) (node (lf 14914706959) (lf 27690310686) (lf 14914706959) (lf 14914706959)) (node (lf 5840189336935760900) (lf 14523468636172) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 121453) (lf 16237689073684) (lf 121453) (lf 121453))) (node (node (lf 14863981684872) (lf 213375) (lf 14863981684872) (lf 14863981684872)) (node (lf 32664022707) (lf 28502960186) (lf 32664022707) (lf 32664022707)) (node (lf 16383207115918) (lf 7330462296989704) (lf 16383207115918) (lf 16383207115918)) (node (lf 16807930421) (lf 22045292580) (lf 16807930421) (lf 16807930421)))) (node (node (node (lf 83595) (lf 6849877879488034876) (lf 13080339183664) (lf 83595)) (node (lf 6587436553) (lf 11840967949328) (lf 6587436553) (lf 6587436553)) (node (lf 95803) (lf 6345029288220712) (lf 95803) (lf 95803)) (node (lf 128667) (lf 11701135102988) (lf 128667) (lf 128667))) (node (node (lf 11279883) (lf 204071) (lf 15970863194172) (lf 11279883)) (node (lf 14641550861) (lf 6132958833949720) (lf 14641550861) (lf 14641550861)) (node (lf 25684700847) (lf 8949635720180782) (lf 25684700847) (lf 25684700847)) (node (lf 118375) (lf 16374323245070) (lf 118375) (lf 118375))) (node (node (lf 13380115) (lf 210263) (lf 13380115) (lf 13380115)) (node (lf 32123999911) (lf 33866971176) (lf 32123999911) (lf 32123999911)) (node (lf 14112033289) (lf 5850244757067784) (lf 14112033289) (lf 14112033289)) (node (lf 17074802255) (lf 5992772710976548) (lf 17074802255) (lf 17074802255))) (node (node (lf 25677344399) (lf 47793718) (lf 25677344399) (lf 25677344399)) (node (lf 15717393957) (lf 34143796296) (lf 15717393957) (lf 15717393957)) (node (lf 108179) (lf 16785836374024) (lf 108179) (lf 108179)) (node (lf 34021427893) (lf 16789597644836) (lf 34021427893) (lf 34021427893)))) (node (node (node (lf 39129733) (lf 34291441343) (lf 8319478382252080) (lf 39129733)) (node (lf 23800925861) (lf 13217241782288) (lf 23800925861) (lf 23800925861)) (node (lf 17205014647962) (lf 8879678487035944) (lf 17205014647962) (lf 17205014647962)) (node (lf 112848) (lf 16236615331852) (lf 112848) (lf 112848))) (node (node (lf 23122482308) (lf 207153) (lf 8177093504442430) (lf 23122482308)) (node (lf 31855040165) (lf 8737564460603416) (lf 31855040165) (lf 31855040165)) (node (lf 8740698681) (lf 6768205708162102) (lf 8740698681) (lf 8740698681)) (node (lf 12673603213496360) (lf 8319473818849294) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 24333593221) (lf 207209) (lf 24333593221) (lf 24333593221)) (node (lf 6589012497) (lf 25010140206) (lf 6589012497) (lf 6589012497)) (node (lf 7614145052117128) (lf 8594763239398408) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34288291503) (lf 8385584908751908) (lf 34288291503) (lf 34288291503))) (node (node (lf 87715) (lf 65111672) (lf 87715) (lf 87715)) (node (lf 24340154516) (lf 6133646834028574) (lf 24340154516) (lf 24340154516)) (node (lf 42567) (lf 8601222870259720) (lf 42567) (lf 42567)) (node (lf 66973427) (lf 16789862905894) (lf 66973427) (lf 66973427)))) (node (node (node (lf 43848327) (lf 206083) (lf 8176267260102706) (lf 43848327)) (node (lf 87595) (lf 14182002491408) (lf 87595) (lf 87595)) (node (lf 97855) (lf 7049404466883628) (lf 97855) (lf 97855)) (node (lf 120551) (lf 13487841511436) (lf 120551) (lf 120551))) (node (node (lf 23529856651) (lf 205117) (lf 23529856651) (lf 23529856651)) (node (lf 14911036971) (lf 8738938850148376) (lf 14911036971) (lf 14911036971)) (node (lf 17331155505) (lf 17343110486080) (lf 17331155505) (lf 17331155505)) (node (lf 33481396905) (lf 6274932737073172) (lf 33481396905) (lf 33481396905))) (node (node (lf 40185479) (lf 203659) (lf 40185479) (lf 40185479)) (node (lf 50684591) (lf 33333243956) (lf 50684591) (lf 50684591)) (node (lf 5984586550283110412) (lf 11288281368584) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 32004743344) (lf 12254112146468) (lf 32004743344) (lf 32004743344))) (node (node (lf 30783392389) (lf 26222827584) (lf 30783392389) (lf 30783392389)) (node (lf 33201942183) (lf 6767377853209630) (lf 33201942183) (lf 33201942183)) (node (lf 111193) (lf 10189287729164) (lf 111193) (lf 111193)) (node (lf 6777925770117435448) (lf 22832771114) (lf 6777925770117435448) (lf 6777925770117435448))))) (node (node (node (node (lf 9739) (lf 66975467) (lf 16240647133226) (lf 9739)) (node (lf 31052353159) (lf 45636624) (lf 31052353159) (lf 31052353159)) (node (lf 7664325145) (lf 8738939655454750) (lf 7664325145) (lf 7664325145)) (node (lf 42523) (lf 11426257193996) (lf 42523) (lf 42523))) (node (node (lf 27017941637) (lf 217375) (lf 16386939738168) (lf 27017941637)) (node (lf 8245948021818506) (lf 24467500056) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5730834862954798110) (lf 7473266202549292) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 26511909) (lf 11701385712654) (lf 26511909) (lf 26511909))) (node (node (lf 10884489743) (lf 210255) (lf 10884489743) (lf 10884489743)) (node (lf 23802500775) (lf 34132786206) (lf 23802500775) (lf 23802500775)) (node (lf 8036632260609156) (lf 19092514318) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6561611424266754092) (lf 14313536387092) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 29031213192) (lf 83472) (lf 29031213192) (lf 29031213192)) (node (lf 8527149196461202) (lf 26893914176) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 10892384785) (lf 12250336224264) (lf 10892384785) (lf 10892384785)) (node (lf 6705727369733253172) (lf 8387371615160356) (lf 6705727369733253172) (lf 6705727369733253172)))) (node (node (node (lf 6836920372497540) (lf 34022746348) (lf 16241447172144) (lf 6836920372497540)) (node (lf 14103629321) (lf 11979749609488) (lf 14103629321) (lf 14103629321)) (node (lf 8471209515) (lf 6415535471877160) (lf 8471209515) (lf 8471209515)) (node (lf 32815701) (lf 6908250365648908) (lf 32815701) (lf 32815701))) (node (node (lf 53287563) (lf 197931) (lf 16248963387452) (lf 53287563)) (node (lf 8200149517) (lf 6415121007530008) (lf 8200149517) (lf 8200149517)) (node (lf 34275686063) (lf 8879679292342318) (lf 34275686063) (lf 34275686063)) (node (lf 62771943) (lf 16236883769358) (lf 62771943) (lf 62771943))) (node (node (lf 47003283) (lf 210267) (lf 47003283) (lf 47003283)) (node (lf 25681546895) (lf 24472742956) (lf 25681546895) (lf 25681546895)) (node (lf 5912387943877872648) (lf 9638995040264) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12886153764576302) (lf 7329778860313636) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 25543126158) (lf 50364451) (lf 25543126158) (lf 25543126158)) (node (lf 15719494197) (lf 66123852) (lf 15719494197) (lf 15719494197)) (node (lf 6128138514200037396) (lf 8175849306094600) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8883537143507124) (lf 12116923801638) (lf 8883537143507124) (lf 8883537143507124)))) (node (node (node (lf 43326085) (lf 34290130110) (lf 16791208257584) (lf 43326085)) (node (lf 31319216807) (lf 17065547159568) (lf 31319216807) (lf 31319216807)) (node (lf 16794286651) (lf 8951009304419368) (lf 16794286651) (lf 16794286651)) (node (lf 58981) (lf 13075507345420) (lf 58981) (lf 58981))) (node (node (lf 23122482308) (lf 202035) (lf 14319991431236) (lf 23122482308)) (node (lf 31856089741) (lf 6415945641256984) (lf 31856089741) (lf 31856089741)) (node (lf 8740696625) (lf 7261199237939254) (lf 8740696625) (lf 8740696625)) (node (lf 65393383) (lf 11289873106964) (lf 65393383) (lf 65393383))) (node (node (lf 14588969297028) (lf 203117) (lf 14588969297028) (lf 14588969297028)) (node (lf 6588486161) (lf 27694505006) (lf 6588486161) (lf 6588486161)) (node (lf 20748875) (lf 7328538151626760) (lf 20748875) (lf 20748875)) (node (lf 62773937) (lf 12116655366180) (lf 62773937) (lf 62773937))) (node (node (lf 5262036981152760836) (lf 13424770706476) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 32796657812) (lf 8948396622106654) (lf 32796657812) (lf 32796657812)) (node (lf 60951) (lf 5850382732893196) (lf 60951) (lf 60951)) (node (lf 64868023) (lf 16240110262310) (lf 64868023) (lf 64868023)))) (node (node (node (lf 52240007) (lf 206089) (lf 26324531256) (lf 52240007)) (node (lf 5370334616419582986) (lf 26863505424) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17062723131) (lf 8738254339730476) (lf 17062723131) (lf 17062723131)) (node (lf 124651) (lf 14312475238412) (lf 124651) (lf 124651))) (node (node (lf 27829026447) (lf 209815) (lf 27829026447) (lf 27829026447)) (node (lf 8468585999) (lf 8739488605966360) (lf 8468585999) (lf 8468585999)) (node (lf 50691248) (lf 8740318608402496) (lf 50691248) (lf 50691248)) (node (lf 28628523) (lf 8174888844025876) (lf 28628523) (lf 28628523))) (node (node (lf 41758343) (lf 215971) (lf 41758343) (lf 41758343)) (node (lf 13217941772456) (lf 25817546806) (lf 13217941772456) (lf 13217941772456)) (node (lf 6020685853485732934) (lf 8174200038640648) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31254067) (lf 15964957601828) (lf 31254067) (lf 31254067))) (node (node (lf 8034428933981316) (lf 17480969944128) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 16929599868054) (lf 8948808938970142) (lf 16929599868054) (lf 16929599868054)) (node (lf 31765065) (lf 5992632050796556) (lf 31765065) (lf 31765065)) (node (lf 33485089513) (lf 13079533877290) (lf 33485089513) (lf 33485089513))))) (node (node (node (node (lf 75397) (lf 129661) (lf 6908392636441648) (lf 75397)) (node (lf 8104935117636742) (lf 50364432) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 16257413673) (lf 8739901728136222) (lf 16257413673) (lf 16257413673)) (node (lf 113363) (lf 11701117277196) (lf 113363) (lf 113363))) (node (node (lf 13764332424324) (lf 199973) (lf 16793084132412) (lf 13764332424324)) (node (lf 8200149547) (lf 39884824) (lf 8200149547) (lf 8200149547)) (node (lf 25954186911) (lf 8953896059334700) (lf 25954186911) (lf 25954186911)) (node (lf 61196965) (lf 7330463102296078) (lf 61196965) (lf 61196965))) (node (node (lf 12853773) (lf 221519) (lf 12853773) (lf 12853773)) (node (lf 25682075303) (lf 24471694376) (lf 25682075303) (lf 25682075303)) (node (lf 54366919) (lf 28366108720) (lf 54366919) (lf 54366919)) (node (lf 34019333805) (lf 16787446986772) (lf 34019333805) (lf 34019333805))) (node (node (lf 41760395) (lf 26221245456) (lf 41760395) (lf 41760395)) (node (lf 8202250803) (lf 33336389696) (lf 8202250803) (lf 8202250803)) (node (lf 54894281) (lf 14311925772296) (lf 54894281) (lf 54894281)) (node (lf 34021435093) (lf 8319476771639332) (lf 34021435093) (lf 34021435093)))) (node (node (node (lf 18092549) (lf 34021169372) (lf 7331429738380336) (lf 18092549)) (node (lf 7661177353) (lf 22568521744) (lf 7661177353) (lf 7661177353)) (node (lf 25684694683) (lf 6767928951204904) (lf 25684694683) (lf 25684694683)) (node (lf 66435797) (lf 8597100238495756) (lf 66435797) (lf 66435797))) (node (node (lf 44906123) (lf 207147) (lf 16386939738172) (lf 44906123)) (node (lf 14645746213) (lf 8878027072098328) (lf 14645746213) (lf 14645746213)) (node (lf 34275683999) (lf 8880641365023790) (lf 34275683999) (lf 34275683999)) (node (lf 62770887) (lf 8175850111400974) (lf 62770887) (lf 62770887))) (node (node (lf 11415071237) (lf 220075) (lf 11415071237) (lf 11415071237)) (node (lf 6697148857535630) (lf 45127724) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 28104298121) (lf 8172413332232200) (lf 28104298121) (lf 28104298121)) (node (lf 62772911) (lf 6204153822991396) (lf 62772911) (lf 62772911))) (node (node (lf 17055249) (lf 52512328) (lf 17055249) (lf 17055249)) (node (lf 8201194005) (lf 33876932686) (lf 8201194005) (lf 8201194005)) (node (lf 32939281045) (lf 13487304640520) (lf 32939281045) (lf 32939281045)) (node (lf 126583) (lf 22295900198) (lf 126583) (lf 126583)))) (node (node (node (lf 51726981) (lf 17347441217) (lf 23924338738) (lf 51726981)) (node (lf 31317117577) (lf 13217510218768) (lf 31317117577) (lf 31317117577)) (node (lf 8740170285) (lf 6767379732257836) (lf 8740170285) (lf 8740170285)) (node (lf 58987) (lf 16236615333900) (lf 58987) (lf 58987))) (node (node (lf 10607664647) (lf 198969) (lf 8319482677219408) (lf 10607664647)) (node (lf 8315629705185420) (lf 8738114216421400) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 17331158577) (lf 8879680902955066) (lf 17331158577) (lf 17331158577)) (node (lf 33481412265) (lf 7329639273875476) (lf 33481412265) (lf 33481412265))) (node (node (lf 14592728181380) (lf 203119) (lf 14592728181380) (lf 14592728181380)) (node (lf 10700453750265896) (lf 34136980526) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 14651005509) (lf 5992631513925640) (lf 14651005509) (lf 14651005509)) (node (lf 62247633) (lf 8315628480913444) (lf 62247633) (lf 62247633))) (node (node (lf 5263726381305709572) (lf 13424502794286) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8470687271) (lf 7048715393062942) (lf 8470687271) (lf 8470687271)) (node (lf 126681) (lf 9776971914252) (lf 126681) (lf 126681)) (node (lf 17345867321) (lf 7330466860392490) (lf 17345867321) (lf 17345867321)))) (node (node (node (lf 5509489161) (lf 203021) (lf 31972685880) (lf 5509489161)) (node (lf 5372024291182003210) (lf 27669338128) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8740691487) (lf 12804928074796) (lf 8740691487) (lf 8740691487)) (node (lf 124579) (lf 8390117173024780) (lf 124579) (lf 124579))) (node (node (lf 14179607584394) (lf 200005) (lf 14179607584394) (lf 14179607584394)) (node (lf 6319525391) (lf 23126890526) (lf 6319525391) (lf 6319525391)) (node (lf 98992) (lf 8954173621598272) (lf 98992) (lf 98992)) (node (lf 62248651) (lf 12251945788436) (lf 62248651) (lf 62248651))) (node (node (lf 3361483273) (lf 211325) (lf 3361483273) (lf 3361483273)) (node (lf 5516420955310679586) (lf 28501911606) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 6020685853350202382) (lf 11700579357704) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 65922739) (lf 22045290532) (lf 65922739) (lf 65922739))) (node (node (lf 5298136284355380230) (lf 39858192) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 7664855593) (lf 7471477617092638) (lf 7664855593) (lf 7664855593)) (node (lf 56994505) (lf 11288800413708) (lf 56994505) (lf 56994505)) (node (lf 17144231350488) (lf 16240641865770) (lf 17144231350488) (lf 17144231350488))))) (node (node (node (node (lf 75399) (lf 16807942717) (lf 14317294481456) (lf 75399)) (node (lf 7661178405) (lf 55617552) (lf 7661178405) (lf 7661178405)) (node (lf 5624718865320142888) (lf 8881051534403614) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 128723) (lf 8174475453420556) (lf 128723) (lf 128723))) (node (node (lf 13766483841668) (lf 208165) (lf 16244131530812) (lf 13766483841668)) (node (lf 6051088909) (lf 33862776856) (lf 6051088909) (lf 6051088909)) (node (lf 34276212407) (lf 12392879646766) (lf 34276212407) (lf 34276212407)) (node (lf 64342725) (lf 19074674702) (lf 64342725) (lf 64342725))) (node (node (lf 21242377) (lf 212309) (lf 21242377) (lf 21242377)) (node (lf 32128197295) (lf 44079144) (lf 32128197295) (lf 32128197295)) (node (lf 8106588688450694) (lf 33596988) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 34019330733) (lf 8598475701782548) (lf 34019330733) (lf 34019330733))) (node (node (lf 12803069781130) (lf 51199006) (lf 12803069781130) (lf 12803069781130)) (node (lf 8201201189) (lf 27701320776) (lf 8201201189) (lf 8201201189)) (node (lf 43603) (lf 14311925774344) (lf 43603) (lf 43603)) (node (lf 34022484661) (lf 8390120394250276) (lf 34022484661) (lf 34022484661)))) (node (node (node (lf 9710085) (lf 6886012574028577854) (lf 13492673349680) (lf 9710085)) (node (lf 14107828777) (lf 17477328719888) (lf 14107828777) (lf 14107828777)) (node (lf 13081846043802) (lf 6768203829113896) (lf 13081846043802) (lf 13081846043802)) (node (lf 58045137) (lf 13075507343372) (lf 58045137) (lf 58045137))) (node (node (lf 9432437527680004) (lf 220463) (lf 32782739516) (lf 9432437527680004)) (node (lf 23801976485) (lf 7048714587756568) (lf 23801976485) (lf 23801976485)) (node (lf 8950050334534814) (lf 12806001816628) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 8671741968485542) (lf 8176262428264462) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 9716666117399556) (lf 199017) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8386960926002318) (lf 33868019756) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 29178038921) (lf 9776433994760) (lf 29178038921) (lf 29178038921)) (node (lf 66969295) (lf 6907841270010916) (lf 66969295) (lf 66969295))) (node (node (lf 22051) (lf 54085198) (lf 22051) (lf 22051)) (node (lf 24340417173) (lf 34146942036) (lf 24340417173) (lf 24340417173)) (node (lf 8599858840176788) (lf 8599298724896776) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65400563) (lf 13491315439654) (lf 65400563) (lf 65400563)))) (node (node (node (lf 10228231) (lf 199939) (lf 16379155085362) (lf 10228231)) (node (lf 8174891678910600) (lf 24179140624) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 11122667829094444) (lf 6767792049121324) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 120549) (lf 7331424906542092) (lf 120549) (lf 120549))) (node (node (lf 10615537167) (lf 220475) (lf 16248968632424) (lf 10615537167)) (node (lf 89647) (lf 8738251655375896) (lf 89647) (lf 89647)) (node (lf 17331157561) (lf 8739493974675520) (lf 17331157561) (lf 17331157561)) (node (lf 33481411241) (lf 11427313110036) (lf 33481411241) (lf 33481411241))) (node (node (lf 14433815) (lf 199029) (lf 14433815) (lf 14433815)) (node (lf 23802501801) (lf 26890768436) (lf 23802501801) (lf 23802501801)) (node (lf 5984586550283113540) (lf 11288263542792) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32005804240) (lf 12254093272100) (lf 32005804240) (lf 32005804240))) (node (node (lf 24337795717) (lf 26221254714) (lf 24337795717) (lf 24337795717)) (node (lf 25683650199) (lf 8737565265909790) (lf 25683650199) (lf 25683650199)) (node (lf 126663) (lf 9776989740044) (lf 126663) (lf 126663)) (node (lf 17345860153) (lf 8597104265027626) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 4757210232804084740) (lf 208143) (lf 16793084132408) (lf 4757210232804084740)) (node (lf 25144153739) (lf 17350626701328) (lf 25144153739) (lf 25144153739)) (node (lf 17062196791) (lf 13767000756268) (lf 17062196791) (lf 17062196791)) (node (lf 30724709) (lf 10189557213198) (lf 30724709) (lf 30724709))) (node (node (lf 4464141) (lf 213321) (lf 4464141) (lf 4464141)) (node (lf 14910510607) (lf 25005945886) (lf 14910510607) (lf 14910510607)) (node (lf 104131) (lf 14518635730952) (lf 104131) (lf 104131)) (node (lf 62772907) (lf 8597238751192084) (lf 62772907) (lf 62772907))) (node (node (lf 7656974857) (lf 219517) (lf 7656974857) (lf 7656974857)) (node (lf 24609384083) (lf 25818595386) (lf 24609384083) (lf 24609384083)) (node (lf 32132402831) (lf 12112896221192) (lf 32132402831) (lf 32132402831)) (node (lf 16808995413) (lf 15964957603876) (lf 16808995413) (lf 16808995413))) (node (node (lf 5299825684776764422) (lf 13764315328528) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8739122713) (lf 6767927609027614) (lf 8739122713) (lf 8739122713)) (node (lf 127705) (lf 8174063136557068) (lf 127705) (lf 127705)) (node (lf 33356411) (lf 8175853869497386) (lf 33356411) (lf 33356411)))))) (node (node (node (node (node (lf 5639) (lf 66451179) (lf 14316501770282) (lf 5639)) (node (lf 24607805063) (lf 41434128) (lf 24607805063) (lf 24607805063)) (node (lf 8739121705) (lf 13215365890078) (lf 8739121705) (lf 8739121705)) (node (lf 47691) (lf 11426238319628) (lf 47691) (lf 47691))) (node (node (lf 22722974343) (lf 210207) (lf 16245742149688) (lf 22722974343)) (node (lf 6556273527833738) (lf 23125317656) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 17062194735) (lf 14179318143020) (lf 17062194735) (lf 17062194735)) (node (lf 28625445) (lf 8314800894396430) (lf 28625445) (lf 28625445))) (node (node (lf 10876100105) (lf 215373) (lf 10876100105) (lf 10876100105)) (node (lf 5442533085787212814) (lf 28495620126) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 15696547384002) (lf 28356671500) (lf 15696547384002) (lf 15696547384002)) (node (lf 16805829165) (lf 16787446984724) (lf 16805829165) (lf 16805829165))) (node (node (lf 29031214228) (lf 215423) (lf 29031214228) (lf 29031214228)) (node (lf 32664020627) (lf 33334816826) (lf 32664020627) (lf 32664020627)) (node (lf 16383071587470) (lf 8174887233413128) (lf 16383071587470) (lf 16383071587470)) (node (lf 6705727369736931380) (lf 8316590553594916) (lf 6705727369736931380) (lf 6705727369736931380)))) (node (node (node (lf 99979) (lf 34023009005) (lf 13492657616944) (lf 99979)) (node (lf 14105727527) (lf 13215362726928) (lf 14105727527) (lf 14105727527)) (node (lf 8471737907) (lf 6556135522326568) (lf 8471737907) (lf 8471737907)) (node (lf 17209452237978) (lf 12113433092108) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 37558923) (lf 207143) (lf 16245742149692) (lf 37558923)) (node (lf 8200149541) (lf 6766277536267288) (lf 8200149541) (lf 8200149541)) (node (lf 25684700831) (lf 7050091930091566) (lf 25684700831) (lf 25684700831)) (node (lf 29151847) (lf 13488094214158) (lf 29151847) (lf 29151847))) (node (node (lf 40708755) (lf 214359) (lf 40708755) (lf 40708755)) (node (lf 25681548943) (lf 34135407656) (lf 25681548943) (lf 25681548943)) (node (lf 14114132489) (lf 5990982246471688) (lf 14114132489) (lf 14114132489)) (node (lf 17074789935) (lf 6203878945082404) (lf 17074789935) (lf 17074789935))) (node (node (lf 21381065870) (lf 51211318) (lf 21381065870) (lf 21381065870)) (node (lf 15717393941) (lf 54041676) (lf 15717393941) (lf 15717393941)) (node (lf 109141) (lf 18287196168) (lf 109141) (lf 109141)) (node (lf 34021419701) (lf 11704606938150) (lf 34021419701) (lf 34021419701)))) (node (node (node (lf 43324037) (lf 34291182830) (lf 15966574530608) (lf 43324037)) (node (lf 22726658697) (lf 13766999693328) (lf 22726658697) (lf 22726658697)) (node (lf 8809174868251802) (lf 7472853348814888) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 110800) (lf 16374054809612) (lf 110800) (lf 110800))) (node (node (lf 37033092) (lf 208177) (lf 14319186124862) (lf 37033092)) (node (lf 31855040141) (lf 8878301950007320) (lf 31855040141) (lf 31855040141)) (node (lf 8740698673) (lf 8949636793922614) (lf 8740698673) (lf 8740698673)) (node (lf 6489412817325690920) (lf 8600948797657102) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 28635902613) (lf 209257) (lf 28635902613) (lf 28635902613)) (node (lf 8737021481) (lf 25815449646) (lf 8737021481) (lf 8737021481)) (node (lf 8177095005538440) (lf 9776452869128) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8953285932850350) (lf 11704356328484) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 91811) (lf 66143868) (lf 91811) (lf 91811)) (node (lf 32796664996) (lf 6344753068134430) (lf 32796664996) (lf 32796664996)) (node (lf 61011) (lf 16236083730440) (lf 61011) (lf 61011)) (node (lf 64874167) (lf 22313728038) (lf 64874167) (lf 64874167)))) (node (node (node (lf 52236935) (lf 198921) (lf 8387373494208562) (lf 52236935)) (node (lf 7931189803) (lf 17068231524368) (lf 7931189803) (lf 7931189803)) (node (lf 8740697655) (lf 12530050165804) (lf 8740697655) (lf 8740697655)) (node (lf 124647) (lf 8177086793555980) (lf 124647) (lf 124647))) (node (node (lf 27824823947) (lf 197951) (lf 27824823947) (lf 27824823947)) (node (lf 8468586023) (lf 8879676339552280) (lf 8468586023) (lf 8468586023)) (node (lf 33849913) (lf 17480549963840) (lf 33849913) (lf 33849913)) (node (lf 8741766846058664) (lf 12114506833940) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 48050839) (lf 211321) (lf 48050839) (lf 48050839)) (node (lf 46488233) (lf 33870116916) (lf 46488233) (lf 46488233)) (node (lf 106063) (lf 6203875186985992) (lf 106063) (lf 106063)) (node (lf 31736307888) (lf 22027464740) (lf 31736307888) (lf 31736307888))) (node (node (lf 6345029317903492) (lf 14594751899712) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 13081309170838) (lf 7048852832017438) (lf 13081309170838) (lf 13081309170838)) (node (lf 23374409) (lf 10189288777740) (lf 23374409) (lf 23374409)) (node (lf 6777925770117427256) (lf 14316489175082) (lf 6777925770117427256) (lf 6777925770117427256))))) (node (node (node (node (lf 4650039322884967428) (lf 66975419) (lf 16790402951210) (lf 4650039322884967428)) (node (lf 6415535501558918) (lf 47212560) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 16255314473) (lf 8879677144858654) (lf 16255314473) (lf 16255314473)) (node (lf 38427) (lf 6204150601765900) (lf 38427) (lf 38427))) (node (node (lf 27022135941) (lf 218399) (lf 16799258171448) (lf 27022135941)) (node (lf 8245948290253962) (lf 25004373016) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 5733016363415923758) (lf 8739903607184428) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 62247653) (lf 8174475721856014) (lf 62247653) (lf 62247653))) (node (node (lf 4463113) (lf 213327) (lf 4463113) (lf 4463113)) (node (lf 25682075307) (lf 23129511976) (lf 25682075307) (lf 25682075307)) (node (lf 15696546595972) (lf 28357230606) (lf 15696546595972) (lf 15696546595972)) (node (lf 12815647311435820) (lf 15962810120212) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 79387) (lf 34320) (lf 79387) (lf 79387)) (node (lf 8527424074368146) (lf 50370624) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 10892382737) (lf 7330599735944200) (lf 10892382737) (lf 10892382737)) (node (lf 34022484723) (lf 13491062736932) (lf 34022484723) (lf 34022484723)))) (node (node (node (lf 68101) (lf 34022746332) (lf 16378886649904) (lf 68101)) (node (lf 7663276581) (lf 12529507520528) (lf 7663276581) (lf 7663276581)) (node (lf 5660817894048293914) (lf 7048854174194728) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 32815693) (lf 7330462833860620) (lf 32815693) (lf 32815693))) (node (node (lf 40705675) (lf 199979) (lf 16386402865212) (lf 40705675)) (node (lf 14645748269) (lf 6766964731039768) (lf 14645748269) (lf 14645748269)) (node (lf 34275686047) (lf 8950048037044270) (lf 34275686047) (lf 34275686047)) (node (lf 64869095) (lf 16374323247118) (lf 64869095) (lf 64869095))) (node (node (lf 7400970914441363) (lf 212315) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32128196263) (lf 25009615916) (lf 32128196263) (lf 32128196263)) (node (lf 5912387943877871624) (lf 9638996088840) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 12886153763527726) (lf 8174203796737060) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 13078081645710) (lf 50415168) (lf 13078081645710) (lf 13078081645710)) (node (lf 7664323093) (lf 66649164) (lf 7664323093) (lf 7664323093)) (node (lf 6128983214411523092) (lf 13074987777032) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 8742593090398388) (lf 8174891259944998) (lf 8742593090398388) (lf 8742593090398388)))) (node (node (node (lf 51714693) (lf 17557085609150) (lf 23906512946) (lf 51714693)) (node (lf 31317118601) (lf 17340426115088) (lf 31317118601) (lf 31317118601)) (node (lf 8202775085) (lf 6345167264046124) (lf 8202775085) (lf 8202775085)) (node (lf 51747) (lf 13487825778700) (lf 51747) (lf 51747))) (node (node (lf 45161092) (lf 205107) (lf 8390124689217604) (lf 45161092)) (node (lf 31855037069) (lf 6767789364766744) (lf 31855037069) (lf 31855037069)) (node (lf 17071673) (lf 8738942876680246) (lf 17071673) (lf 17071673)) (node (lf 61198025) (lf 11289874155540) (lf 61198025) (lf 61198025))) (node (node (lf 14592728181394) (lf 204141) (lf 14592728181394) (lf 14592728181394)) (node (lf 8737020433) (lf 28499814446) (lf 8737020433) (lf 8737020433)) (node (lf 61710027) (lf 8313700577454088) (lf 61710027) (lf 61710027)) (node (lf 62771921) (lf 6908253586874404) (lf 62771921) (lf 62771921))) (node (node (lf 5263726381306497570) (lf 13425307579436) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 93751) (lf 6133921711937566) (lf 93751) (lf 93751)) (node (lf 6165082517612825622) (lf 5991120222297100) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 8953906156129462) (lf 12117459623978) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 43855495) (lf 208137) (lf 27938289720) (lf 43855495)) (node (lf 5372024291182269986) (lf 14595394670608) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8740695599) (lf 8878991829134380) (lf 8740695599) (lf 8740695599)) (node (lf 120515) (lf 8319473550413836) (lf 120515) (lf 120515))) (node (node (lf 11978432910470) (lf 211265) (lf 11978432910470) (lf 11978432910470)) (node (lf 14914708015) (lf 8880226095370264) (lf 14914708015) (lf 14914708015)) (node (lf 99006) (lf 8881056097806400) (lf 99006) (lf 99006)) (node (lf 29152811) (lf 8315626333429780) (lf 29152811) (lf 29152811))) (node (node (lf 48053911) (lf 217465) (lf 48053911) (lf 48053911)) (node (lf 91699) (lf 26891292726) (lf 91699) (lf 91699)) (node (lf 6020121941324106766) (lf 8314937528044552) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 64875251) (lf 16239836557348) (lf 64875251) (lf 64875251))) (node (node (lf 8034429470852228) (lf 33337176140) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 16930540702870) (lf 7049265148880926) (lf 16930540702870) (lf 16930540702870)) (node (lf 23368217) (lf 6203738284902412) (lf 23368217) (lf 23368217)) (node (lf 17144231350488) (lf 13491852310570) (lf 17144231350488) (lf 17144231350488))))) (node (node (node (node (lf 83589) (lf 17346914925) (lf 8175030041076784) (lf 83589)) (node (lf 8104935922943110) (lf 52465680) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 16257413657) (lf 8880639217540126) (lf 16257413657) (lf 16257413657)) (node (lf 113355) (lf 6696731814679564) (lf 113355) (lf 113355))) (node (node (lf 13766479907972) (lf 202021) (lf 25534954556) (lf 13766479907972)) (node (lf 6588487181) (lf 27688737816) (lf 6588487181) (lf 6588487181)) (node (lf 34276212411) (lf 6415948594047022) (lf 34276212411) (lf 34276212411)) (node (lf 64346853) (lf 12113720401934) (lf 64346853) (lf 64346853))) (node (node (lf 21242381) (lf 201041) (lf 21242381) (lf 21242381)) (node (lf 23802498703) (lf 25008567336) (lf 23802498703) (lf 23802498703)) (node (lf 60658375) (lf 31703737916) (lf 60658375) (lf 60658375)) (node (lf 66444005) (lf 19897808916) (lf 66444005) (lf 66444005))) (node (node (lf 49102491) (lf 42807320) (lf 49102491) (lf 49102491)) (node (lf 7664330277) (lf 33873262656) (lf 7664330277) (lf 7664330277)) (node (lf 54894281) (lf 15961199505416) (lf 54894281) (lf 54894281)) (node (lf 34021435061) (lf 8389845516341284) (lf 34021435061) (lf 34021435061)))) (node (node (node (lf 5511685) (lf 130687) (lf 13080356486192) (lf 5511685)) (node (lf 14107824677) (lf 14178781253648) (lf 14107824677) (lf 14107824677)) (node (lf 33738815147) (lf 7260510164118568) (lf 33738815147) (lf 33738815147)) (node (lf 48719) (lf 12113451966476) (lf 48719) (lf 48719))) (node (node (lf 53302923) (lf 208171) (lf 16799258171452) (lf 53302923)) (node (lf 14641547789) (lf 6415395885439000) (lf 14641547789) (lf 14641547789)) (node (lf 34275679903) (lf 8951010109725742) (lf 34275679903) (lf 34275679903)) (node (lf 62770855) (lf 8598062579612686) (lf 62770855) (lf 62770855))) (node (node (lf 11422413333) (lf 197987) (lf 11422413333) (lf 11422413333)) (node (lf 8386960926004390) (lf 27693980716) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31325523593) (lf 8313150821636104) (lf 31325523593) (lf 31325523593)) (node (lf 66969319) (lf 6274522567693348) (lf 66969319) (lf 66969319))) (node (node (lf 17052177) (lf 52528712) (lf 17052177) (lf 17052177)) (node (lf 15719492133) (lf 34145369166) (lf 15719492133) (lf 15719492133)) (node (lf 8600134121530564) (lf 8177086256685064) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33354359) (lf 14315952304166) (lf 33354359) (lf 33354359)))) (node (node (node (lf 6907426824589445) (lf 17346916929) (lf 13080607619122) (lf 6907426824589445)) (node (lf 31319216777) (lf 14179586563088) (lf 31319216777) (lf 31319216777)) (node (lf 16794286645) (lf 7259960945171500) (lf 16794286645) (lf 16794286645)) (node (lf 58947) (lf 16374054811660) (lf 58947) (lf 58947))) (node (node (lf 6316368399) (lf 201017) (lf 16245747406928) (lf 6316368399)) (node (lf 16241464267916) (lf 8878851705825304) (lf 16241464267916) (lf 16241464267916)) (node (lf 33849919) (lf 8950049647657018) (lf 33849919) (lf 33849919)) (node (lf 65393381) (lf 8174064210298900) (lf 65393381) (lf 65393381))) (node (node (lf 77335) (lf 205711) (lf 77335) (lf 77335)) (node (lf 10699422554935312) (lf 24474840116) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 10891856397) (lf 6203737748031496) (lf 10891856397) (lf 10891856397)) (node (lf 62247601) (lf 8385997225615396) (lf 62247601) (lf 62247601))) (node (node (lf 24338846373) (lf 13425310200886) (lf 24338846373) (lf 24338846373)) (node (lf 8470160935) (lf 11840976345118) (lf 8470160935) (lf 8470160935)) (node (lf 111255) (lf 7328126371634188) (lf 111255) (lf 111255)) (node (lf 17345866345) (lf 8174891796815914) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 9804456457) (lf 206093) (lf 32779565112) (lf 9804456457)) (node (lf 25144679083) (lf 17070110579728) (lf 25144679083) (lf 25144679083)) (node (lf 17062723119) (lf 8738529217639468) (lf 17062723119) (lf 17062723119)) (node (lf 8530729332999330) (lf 8601223407130636) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 14179607584390) (lf 202053) (lf 14179607584390) (lf 14179607584390)) (node (lf 14910510631) (lf 23395327006) (lf 14910510631) (lf 14910510631)) (node (lf 35395) (lf 17069305272392) (lf 35395) (lf 35395)) (node (lf 62248619) (lf 12251946837012) (lf 62248619) (lf 62248619))) (node (node (lf 7656975893) (lf 212349) (lf 7656975893) (lf 7656975893)) (node (lf 5516420680164066322) (lf 33333768246) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105870991) (lf 11700580406280) (lf 28105870991) (lf 28105870991)) (node (lf 8813030826419378) (lf 13078728570916) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 5299825684777029154) (lf 11565283684368) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 7664855577) (lf 8738115021727774) (lf 7664855577) (lf 7664855577)) (node (lf 65385173) (lf 6696319497816076) (lf 65385173) (lf 65385173)) (node (lf 33484820696) (lf 16378081343530) (lf 33484820696) (lf 33484820696))))) (node (node (node (node (lf 83591) (lf 6849983639570143324) (lf 15966568214576) (lf 83591)) (node (lf 5513169417) (lf 65073168) (lf 5513169417) (lf 5513169417)) (node (lf 5624718865320142872) (lf 8883525435584542) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 108187) (lf 8315212942824460) (lf 108187) (lf 108187))) (node (node (lf 71179) (lf 197927) (lf 16381571008572) (lf 71179)) (node (lf 14641550885) (lf 34131213336) (lf 14641550885) (lf 14641550885)) (node (lf 25954180767) (lf 8878854658615342) (lf 25954180767) (lf 25954180767)) (node (lf 64342693) (lf 13488094212110) (lf 64342693) (lf 64342693))) (node (node (lf 10884489737) (lf 214357) (lf 10884489737) (lf 10884489737)) (node (lf 32124526223) (lf 27692932136) (lf 32124526223) (lf 32124526223)) (node (lf 102985) (lf 5005819820644360) (lf 102985) (lf 102985)) (node (lf 17349179197612) (lf 13488915253268) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 81439) (lf 44123688) (lf 81439) (lf 81439)) (node (lf 8201201173) (lf 28506630216) (lf 8201201173) (lf 8201201173)) (node (lf 109267) (lf 15961199507464) (lf 109267) (lf 109267)) (node (lf 33484556981) (lf 8601226628356132) (lf 33484556981) (lf 33484556981)))) (node (node (node (lf 18098693) (lf 6886012574026480702) (lf 8177091625394224) (lf 18098693)) (node (lf 14105727497) (lf 11980286482448) (lf 14105727497) (lf 14105727497)) (node (lf 17205419664554) (lf 7050091124785192) (lf 17205419664554) (lf 17205419664554)) (node (lf 57782480) (lf 13487825776652) (lf 57782480) (lf 57782480))) (node (node (lf 9434636550935556) (lf 198961) (lf 7331843934292030) (lf 9434636550935556)) (node (lf 23801976461) (lf 11840171038744) (lf 23801976461) (lf 23801976461)) (node (lf 8950050334530718) (lf 7472305203609652) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 119401) (lf 8316999917668366) (lf 119401) (lf 119401))) (node (node (lf 9716666118187524) (lf 201065) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 8386960790473870) (lf 34136456236) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31325522569) (lf 9776435043336) (lf 31325522569) (lf 31325522569)) (node (lf 66969263) (lf 7330053738222628) (lf 66969263) (lf 66969263))) (node (node (lf 26147) (lf 54101582) (lf 26147) (lf 26147)) (node (lf 32930883237) (lf 33887942776) (lf 32930883237) (lf 32930883237)) (node (lf 8600133718083732) (lf 14311938367496) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66974455) (lf 15965226039334) (lf 66974455) (lf 66974455)))) (node (node (node (lf 10231303) (lf 201607) (lf 16791473518642) (lf 10231303)) (node (lf 15965644998792) (lf 17066620905488) (lf 15965644998792) (lf 15965644998792)) (node (lf 5696917197384345644) (lf 12392611211308) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 124645) (lf 8316587332369420) (lf 124645) (lf 124645))) (node (node (lf 4866635141830415366) (lf 198973) (lf 16799261321324) (lf 4866635141830415366)) (node (lf 6589011495) (lf 8738526533284888) (lf 6589011495) (lf 6589011495)) (node (lf 17070641) (lf 8880231464079424) (lf 17070641) (lf 17070641)) (node (lf 65393353) (lf 11702189970452) (lf 65393353) (lf 65393353))) (node (node (lf 5009904806540354566) (lf 200053) (lf 5009904806540354566) (lf 5009904806540354566)) (node (lf 46489261) (lf 47224884) (lf 46489261) (lf 46489261)) (node (lf 5984022775292528652) (lf 7329637663262728) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 32005804208) (lf 12254094320676) (lf 32005804208) (lf 32005804208))) (node (node (lf 30783394469) (lf 14594750326842) (lf 30783394469) (lf 30783394469)) (node (lf 24608853655) (lf 8878302755313694) (lf 24608853655) (lf 24608853655)) (node (lf 102039) (lf 5780426305054732) (lf 102039) (lf 102039)) (node (lf 17345851961) (lf 12117478498346) (lf 17345851961) (lf 17345851961)))) (node (node (node (lf 4758337232222555140) (lf 198933) (lf 25534954552) (lf 4758337232222555140)) (node (lf 31590275755) (lf 17488066179088) (lf 31590275755) (lf 31590275755)) (node (lf 8471207455) (lf 7261747651579948) (lf 8471207455) (lf 8471207455)) (node (lf 27576901) (lf 8384070127462414) (lf 27576901) (lf 27576901))) (node (node (lf 6581132813) (lf 214345) (lf 6581132813) (lf 6581132813)) (node (lf 8468057615) (lf 25811255326) (lf 8468057615) (lf 8468057615)) (node (lf 100933) (lf 14523467587592) (lf 100933) (lf 100933)) (node (lf 65918635) (lf 12251964662804) (lf 65918635) (lf 65918635))) (node (node (lf 14955017) (lf 221565) (lf 14955017) (lf 14955017)) (node (lf 32662973107) (lf 26892341306) (lf 32662973107) (lf 32662973107)) (node (lf 16383207118022) (lf 12112897269768) (lf 16383207118022) (lf 16383207118022)) (node (lf 16808995381) (lf 16239836559396) (lf 16808995381) (lf 16808995381))) (node (node (lf 24607806119) (lf 20421029904) (lf 24607806119) (lf 24607806119)) (node (lf 16257413687) (lf 8949358694788126) (lf 16257413687) (lf 16257413687)) (node (lf 111257) (lf 8314800625960972) (lf 111257) (lf 111257)) (node (lf 32831035) (lf 8316591358901290) (lf 32831035) (lf 32831035)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6dd84568bd9af617ba2fa1b186ca61462fb62a86d661162f73a69b7643f838237b861e145802605883d66a086d618198a98b9dad643f83826cea2e66db84a634aa2ae0f5809a3aba2d98b9db3a8b4a2e58bcc9b655d62e76ca8fb633e8456354a2e636162ef27c80aa3508a158bacb4e2d49b6227c80aa3508a198b9db2a3ed8cfa49b9a9a49f90be4af8f1a2d38b526d8a2e327c80aa3508a1d8b6da668b69b618b7d2e245662db6dca2d72ad857259a62cb3ec9b7d49bd0fe0e080a249b9b7234d83d60f784a61c9877a1e19b6e6ce9b1e6de8cfa8b2a2d340c9b7d8b1d142615d2e6465526f02890fe6ca838249b9a6661587261de87866ce9b1e6de903a0df8ed6341a2ca0f58cb632e8d2a6db8fb63c392ba42d913e464a2c66b5a2d21ba884a2159af605585198b4c79e1e8842218a9b558b1c37e11587a68b162cb3b5837e8b29b29615d26e69980a243f9b2a0e083de0f38cf234a8d3e1229b6e6b598566bd9b7a3ed84320628d520539a828b3e2468add13e42d927a361585743f83820288ce20f3926e69981561b1851549bd85649b85726ce58578ad9af602890fe6ca87261de87866ce9b1e6de857240e837e3b58d06615a2ae8b2c43212284a66b59b6e1e98fb63c392ba42d913e464a2c72a5801300486ed615db7a6c790fe6ca83826d88ab661583d612284a66b59b6e1e98fb663399123e187da2eb8fe9615d0fe6ca838232d8cba34a83be6db98561159ad6186a2c3109a2bb00d85158adc146152926e8ae9b3949bc0a243f9b2a0e083de3508d3e6d89b7a2ad926e6ce62072eb87dd49bc75a62f50ff0e08522165859215e9b726ce9a666bd8dda051a2b649b9b6235090fe0f6843212284a66b59b2a6db8d528819a9a8b082a633d89f22d38b6a6de903a1d68fb63c692be42f927e3638a3e28562c30de82460949b1e21587a613991624b2872a46686e5881db2a27c9b3a09887562858a1e2fa8a922efa206875951543fd26e6d88d421659b726ce8592699857a6bda2b60518dda14887268ae9a9a43f9b1e1df9a028b050ef49990ed8b0c9f22858a1e2faa2bf3188b7543fc06e27c81460de885609284e645690b643f827a2d38a1d8aec726376837a1de87866ca9b1e6de8856341903a3b584e6456916242d90c246f92ba46688be3c387fe1ba526f1649a6615e9af605185966dc8dda0de9b3a1488d0a2ad807649b8a0a6c78856139915a42d90e20614a0b01d89ee1de877e6a69b7a2d48186282a26b43a91ef4b291ed49bc59269980761659b722ad8d0a27b9b3a15e9af68ad8146376837a148838249b83da32f8d3e6de903a38692924a690b6430915a47b84e6282884a2158b526c7a26a6a6526f1649a661659b722ad8d0a15e9af637685220e0848a1299ad66ca9b6e354926e42d9292385526f6dc9a662ad8d0a27b8146376837a6ce915a49b84e632c884a2158ed26c7871e0949a9a1d596bd8adc146376837a148838200a805e02a83c20289b626a689ee3428ab606190e243a90b6430915a47b84e6282884a2158b526c79b7a8accee21c751e7187850d0f2c0a26a6809a699805e00a802627b838232e8cbe33c8d2a34d8d3e0f29b6e6dc9b7a2ad8b5228291e647b90b6430913e49b90ea8ac9af6051854a06162b314585ba18986221869b766a09ad63758d4e02f837632c83fa3b5879e1c69b1d8abc38202a8d420f562ab0519a6604fa2a7164a2a302681898a7c7a66ca629b4a6a2974b2912d8a4cd0e01e83a98a3ce0205b85198a2da9a8a1db2a8a0c7566ce627f34fa27b3b8871e00a83dd89dc3de34fa2736caa26f6de875a6ce626b094871d4e9c1621a08d7e4e983de32e8d36145a2671958ec1898c5d2175a25f6a09b760588dfa145625b385915a4b89291895c7121c5802a32f83dd894cd4e361624f6999a8207f9491892cc622f98c81891c37a02f85ea0fc510f4c1910d07bcb9e44592da49341eb07a803607b62433b8877e3d7623f20a87fe20b955988ec80620c95b553ddb3a6df89ba6ca54bf52f94f63c294f988dc0ba35483f188ccee23488f5188bc16237b851d480d2b6480622b6b59b0a16f9af5889cb3e2f98bc5888cbfa321621f055857e062621b2198722336851d885cdfe1456213222a20f409902233b61e7879835e882c32a0164a9735483f52a3ca962e98a8d554c9f22da8d3a2874df716e81ae5544df337d8df231362073018311554d54a06d9551365d2f248e4d933658c923644abf2a68abd880c3820e184bd87fc4ee22161fb2caa1f728a8b0987cca2a2ca8b0187bd01e425522f37e851d0c6cc0a0c543070c68bae0c1487f47a92e648b487b21f8c4a21e61eb3538dde39561e70b483260d74e3b198842d38ace2a38e8ced878c32e0d461df1b887b1876cbe22028fcd65de1da65d999e1fb9981876d5ca56e87e656a597720487fa65d61d76a682f66ca61d3054815a3134ce33388cba02883dd873c37a17d885213761cb0948719871c3720e861c3025818d) (ReplayFast.packedGroup 6 0x6999b3a8a19af60de841a01fa2c26c262876bd807e6c2a22a171a2860359a818b0ccae26c9b298a1daf601f9b0a0e085ba88a85ca1098d6e6dd628300e82a589fc38289f62570e0a25589dc4923b3441b6cea31a10682528a0441b106a27621287260e0a2c189ce3221aa626f4b8913d106c7260e0837a0df9af66c7a2726caa26e0ed9b3a1d5875a6a69b7a094a2b23b884fa13f886621d8872106626f6ca87260e0a2866a680a20f78d3e89b62838a09a9989de27689c628b0e080aa35083d989ce28a89c624f2ada24d8a2c7260e08d3e0f680a28a2632346183ee8c7d0c245153a70e083de3509b6234d9b7201f9b0a6998ab64e9a24d89de2768c6db1e8c5db2a1ca9b398c4c9f60368afa35a8a398b5cdda13762778a19a9a0e08726028a2d689d4b672d99b398b5db2a8a19a9a1c983828b5a1ca3b8a26d8c3c4da8c2d15a8c1d0b68c0d17e1aa4de73798dea31362d78b59af601fa2f63c4915a42d917e6ce85228bfc43201f9b0a8bec9b21aa4f13148807e3c49b098bddaf66c2a22a17087b66d562eb1b99b558b5e2866a682521c983826cea2d68b0e2b28b062d76ce83b6219887621c84fa13fa2d63b8a2c18b9c6aa8b6d13e4b8917d8b5db3a1c9841a8b0db7a2d9c75a6ca441b0e0a1ca09480a2680841a27e8c4e2d982a5106ccee016841a33b805a3e682e21f762831d59b2962fc04613e871d4afc55a6ce526f0e08d3e3b883de00a871943fc9c21aa4f133c484de6998dda1679b713c4c14614b84d91b9c99a1aa407f6ca926e6a6a28201f43cb45081f34b9915d01fd0fe0e081f2122a27a6bd86e66d5862a01f83d6008841e1ed9b1e0f28a0b2159b390f2d0fe07ca27a6bd848a1b99b5618a838201f83d6008842635b9b76377841e1ed9b1e0269a66051879e0f2926e6a690ba4669b3a430854245884e51b9c1f20f28a0a1b9407f49b9a9a34f9b7a43f81f2122a2ae34a8a8e8ba9b2a6db8fb633c8cb689e9af60f29b6201f89ee0e0842210980b20359a8205298be2309b561ed9b1e0928ed60078f124af90b162fc79e49b9a9a34f9b7a43f81f2122a2ae34a8a8e8ba9b2a6db8fb633c83ca1b99b561ed98bd89ec48a0e0861a89783d632d8cba8b043cb12283ca43f83820de837e6bd9b1e186a25e0f58cb632e84221bd883d897c02200984263328515282c48a43f838221288c26bd861a20f850e32e80260f548c32149b3920fc61a14443cb43fa2ae6d883820f483ca0f346e749b90fe07c848a8ab9b621b99b7a6ca8382230809a0f58d2a34d9b6e6dc8fb6282883e6ce58bf6c78ed642e8f1246492bf4b892b920fda9a2d48d126ca898a40e8f1a4af90be46ba1d620f4a0b34d9b7232d86e66de81f21229b2a0e0879e10a842203585ba1869a826bd9b3a0528546262903a28288bd230d26e6a690fe07c848a8ab9b621b99b7a2d48d126ca9b3a262a2da8b488c247190c24b08f1a3ed91d73ab9b6d1b9c1f2122926e6a690fe6ca838234f83d60f48026026877e6999b1e6ce824a21387a226286e646490b646f88ba15c85426dc9af637b861a14541f307c9b3942ec24a1b9491f3778dda6dd85ff3a69b71179c5e617f9af507cc1f26d5a2e66de8d3e43f8382247884a2139b1e1dfa279247c38243f9ad607c9b5662f9af617f9b2a26287aa0dda2d669990ba89786261889b766a08d5602f83fa45190c2475891e41c9b7d42edad643f9b2a07c9b561eaa2e66de8d3e0dd926e6a6838200981620f583de6a08432129877e02f9b6e6c78a9609290b9897c3826d585fe1458dee6dc857259445ff16e860217fa25d8b5dad643f9b2a07c9b561eaa2e66de8d3e0dd926e6a6838202681560f583de10c84a61df9b6e6c78d5209286e646590be45083ee16e86028aac51637e9b7562fd0fe6ca81f26d5898a6b587aa8b99b7a34f837649b9a9a0e085e62148cae699809a0f583de10c84a61df9b6e6c78d5209283ee42ee2c61b94caf051854222e8a0b136834b8b791bd07cdad60dd926e6a690fe6caa2f66dc9b3a07c9af6151834a017809a02a9a666d881463428ab662f8a0a0619b1e438824a1e9885642d91921b9434b8b99b7a8bd9b3a6dc81f26bd85463768d3e6b5837649b9a9a43f9b2a0e083de1df9b1e09287a621586e646690c2458a2aa13941f38b99b7a8bd9b3a34f9ad60dd926e6a690fe6ca8382187a2d60f583de10c84a61df9b6e6c7824a1e981f204f81620559a8269980be01b8a9645090be42e91960078cae1bb41f36a69b1e0928d520dd9a02145850e3378e0237e884a21a9b761b9919642f91420fb8a9618180b26a0805a0978bbe0d28afe07c62d76dc809a02a9a668b59b618bddb3a8bda2e66de8d3e6b590fe6ca83823ab8e9a6db9b7e53d9b761158fba8be9af637b861e145802605883d66a086d6181968d8bee2e66de8d3e6b5837649b9a9a43f9b2a0e08542699809a0f7877e6c7824a1e988561b9883a46492e246a62f78b99b7a34f9ad643f9b2a53d8eae3a69b6e)) (q (ReplayFast.packedGroup 6 0x4c9827e01f84c2529c64a3b25327431827e01f83828969ad61249b6e4c993a71458dee37e8ec14c9d0c641693a5431c27e01f858a0eb93264318162529a285431c07e162827e431a28789d9ad54eacce6408805a4a7c33222050c74c9807e6c29b2a6ce89b21629b72416841a0e0a28648b884a4ea85ce6d588666c79b7e40d88be46f91ca42d90c6464929e8b08c9a8cbccaa38453ab6ca827e0ed858a0eb9b3a4c9807e0f884c28a18dfa3569b0a26c841a0e093aa64d8cee8cb9b1e1e9992e2488f8e1f4632f219870a6d587aa64b62c30dd87a61ba628701f8ec54c9c07e6c29b2a6ce89b2416827e10c85ba4c986461939ad66d5a2731aaa2da4af532716e807e6c29b2a6ce89b21619a6609f83ae162905a10c841a6a081fe4c986a645f90b644f993a6b584921928ec164ec5ba4af80be6d5993a0fc53a700981564e962633b89b79529e25a1619a66106807e6c29a8207f85d2529625b416841a01f9b0a0e0a262627624f0dd85ba0fb83f21eb80be6d5864e6a0593b35586526dd505b1489b3a01f9b0a14a9af6156905a69952bf16e83761ea83ee0fa8d5602f9b761959a814a4e2da1ad427f01f9b0a0e0827e14892920f5809a4af9a654a4c27e148807e6c28d366dc856214c9a666bd905b0268caf0558199327d2e246446b3263885222e427f09f9b290d2d05a30c906909fdb3a1ac9b7a4a49a6609f8cae3258c9e3449b628aba28a1629af68a18146138915a42d90e201b9a9a1dea2d20d2406f699814601f9b0a01b993932bdb3a1ac9b7a8b48cad64ec22a05e545f2d38b524b0ca1e6d84f1b0368bc532bc27e34d9292699807e6c29b3a26c86b26de841a0e0834a3c68cae0f6858a1de9af68a19a9a0de814623191be47190b6430915a4b084e232a910364e8f153c6c07e6c29b3a26c86b26de841a02a80a26d89a9a2d488c647190c24b0a2ca3c6434b09f8d361ac83826c7834a32b83d2387c0a21e4434b0df827e01f9b0a6ce89b2106858a6bda2860d248330388bc509fce1e8a280aa27c807e6c29b3a26c86b26de9b7240e945e3419292699841a287a2ee2d38bea09f877a6c78ed63c592c243091c6231427f2d39b7a40e8d066809a9a2dd806e31a88c659291c643091024b0827e20c8f19387db3a1ac9b7a6dc903a34192926999b622ada24e431929e387624f6dc86b26de807e6c29b3a26c903a10691ca231597b4ab92c54a4c07e6c29b3a26c86b26de841a0e0809a32b85861679af68a19b720de903a51783da4a49a9a1de9b1e0d2c8563c4834a22f52930268cae16786b26de945e4a4993b2d38b526d894bb27c8a1d4a4c07e6c29b3a26c809a32b859e1ac9b7a6dc903a34185866bd8dda0dea28610694ba38492924a690b6430915a44092c21388f1a001801a20c827552ec6b26de9b3a6dc903a3418dda01f9b0a4a5ce121aaa3224a5545f01f8d2a3b34caf01f83820f58d2a34d8ecd1bccdda0de81462ada2591acdb3a32ba24e162858669986f21ac94ba64e84ee51754bb106807e6c287861df9a9a6ca9b1e01b89b20df824a22e91be47091c642d90be4309192460910242e86aa2008271517da666dc841a8a29b622ad99791acccae8938586699858a6dc8d3e106807e6c2838221286b2517a28a0f69b6200a8ab68ac9b1e2139b561939a8207f94b9517da6601f9b0a1df9b2a6c789b22139b5619386426a09ad607f84461e9945e24c94611acc6f201f8cae893858a1619b0a0e086b2058922e1479b7633290e66b58376355993a1df9b2a6c789b2111a2c289c593b6999b72106a28a6d88ab664e50e703584251acda66106807e6c29a8207f814252987866a69b2a01b89b205e86b2439a3234b991811bcccae01f9b0a0e085ba1bc884a8ca9ad68c8842600d80d648b9a821789b758cac5ba01f9b0a0e085d6174a3276dd9a82058922d8c8c5ba01f9b0a0e08cca35b851e6dd81621789a818b0c79e1e99ad6107842200d8cca14746f316e8cae8938586699807e34f858a1069b0a0e0a2c20f687861df9a9a6ca9b1e01b89b20df824a22e91be47091c642d90be430919249f910242e86f209c879e1e98c9a32988022029ad636184228c6cd666db62c36999b7210680aa0f09b622ad96bd893ccae34f841a01f9b0a0e0a2ae0f483d61e1877e009805e0269a9a6ca9b1e26c837e89388ba8b091be16e90b689791926b587a642e624f6999b6201f9b0a0e0884a213851a1439b5637b864e8939b718b0c37e09288ba46f91c642d90c2464910242e82721e888026d5984661389266144caf34f841a01f9b0a0e09af60dea2868b083d20f5877e0269b2a6c79b3a69989b22158cad8b0e2866bd837a34f841a01f9b0a0e0a2c26ce85ae8c6809a3c483da45691621e1877e42d90c26a69b2a6c7917e46689b242e86aa1e787a611e9ad66db8d66063803610a625b89684e18c6daf634f807e0e0885616b9b1e026877e0f662c36bd8d3e0e09b3a8b0884a2159b1e1dfa2b200a83d98b0c59e) (ReplayFast.packedGroup 6 0x1f9b2a341a22a4ea548b6c280b327186a9004c07e6ca8d0688a9ad66c28ca23559b7600480b21e787a61ea9b1e6d59326470d15a42d917e43191c14c9c27e0eb8d066bd837a416841a0e08f12138884a051814a1c59a666a08ee216786666de9b3a6dc903a0d2993d470c27e341807e88a905a10c86aa6c240b309f9ad601f9b2a341a22a6bd837a41684326c280b200383ea1acd13e42d93266ce40b309f80120eb9ad63559b763289b2a341807e88a9af60de905a10c9b0a138915a45790b642f917e45083ea02c80be6a0a2ea0058d0601fa22a1069b0a199992e271993624d81dd004dad63559b76328827e01f9b2a341a22a6bd837a41684321069b0a004809a0ee9a66520989e05186661389b56456899a8c140136ce86b209f807e6b58d566dd8ca26ca8d0688a9af60de905a10c841a6c289b200484de13888c2003814a6d583ea6a0866644f98aa62890b624d917e46a979e1a991030d88835004c07e6c29b2a26c86b20e0827e1308d2a0f79ad6341a22a6bd837a10c841a456915e42d90be46a914220d83ea00380126c7877a87546b3341807e88a9b2a3289ad63559b766ce9b0a26c87aa6d59af60de905a1ac90b645684e20529a8219989ea62a46b301f9b2a0e0827e1308d2a0f79ad61e99b1e6ce877e6de91be522401700591c20098d0601fa22a6b5905a09f84326c29b2a6ce89b2529915a42d917e46f86a64408d566dd86b26a081fe0679a65522c07e6c289b2416841a8b488c51accd066bd905a106807e6c286661ac9b55440c07e5229b1e0098382005827e1308d2a0f78d064168432529915a42d90e21de9a9a4409ad66bda2466a0814e01b54a744091c204f8d0601fa22a6b59af60de905a09f843213684e22308ca23779b5689192bb6dd86666a051035229b1e005813e0098d0601fa22a6bd837a416841a0e0913e45090b642f92ba45784e23258caa3769b7234d83de1de877e6a69b3a6dea2d2440548b04f8d0601fa22a6bd837a416948a45090be4578a0a136548b04f8012341807e88a9489004cd0601fa22a6b59af60de905a09f84321068ca232984e2457916242f90c26ca91424668011005cd0601fa22a6b59af60de827e10c841a0059b1e49c915e45890be430914246694a63299b2a004c7a600483e9529cd0601fa22a0059b1e49c915e42f9142522dad66bd837a09f84328a783ed49ccd066bd837a2828f11005c13e341807e88a9ad66bd837a416827e10c948a0059b7216b8dda05384e26a08d13458a31e89140175229b3a09f83ae470813e0118d0601fa22a6b59af60de905a10c83821679a6652983ee0fca2461e780166a087121c6815e21290222218ed23b884da1999b7a4589b764308dde49c8cb233e8d126db9b62371a2ed529c27e3419af60de905a10c807e6c2913e45090b642f917e4578f1213888523779b566dd86666ca9a8226ca259522db3a04f8d0601fa22a6bd837a416827e10c9b0a32884e245690b66ca932745fa2f9470db2a09f91c20eb8d0601fa22a6b59af61069b0a4c99b1e1e9992e6ce885626c993264d892221e532709f91c20eb8046341807e88a9ad66bd837a10c9b0a0e0948a6ce89b252987121e783ee44f90b645f932589ccdde6dd54a709f813e341807e88a9af60de905a10c9b0a212a30d522c13e341807e88a9af60de905a32884e24ead15a42d917e4c99b394e9e1d620d5327416a2fe09f51c301f8d0688a91c142cd0b200751c34169651341c07e6c29b2a34190c726c9b39341d0c6416807e6c283824709b563419ad6190932600d81560589a666a081fe51f948a1789b7637e8d6e144892210b53274709b563419ad6190827e12490c601f83824e94d074709b564c990c66ca905a09f843201f9b0a0e093aa1e99b1e219877e6cea32a6de94a61468dd237b9b72341903a4a554a74709b566ca93aa1e99b1e219a32a1e78376431905a09f843201f9b0a0e0804605581621c89a666a08cda07f85121a9a2da64e53ab4709b56431905a01f9b0a4ea81560589a666a081fe174947e522893252153ab0dd91c26d59b2a416827e10c807e6c293aa16e864e6a0a2e664e53ab4709b56431905a01f9b0a0e0850e1458dfa6dd85d662a8922628539b19180d61458cca10b51c389c90b644f90c66ca905a09f843201f9b0a47081560589a666a081fe176947e4af9ad612494a5470e27242d913e8a188ca09f93260ef83ba4319b2a4168432106807e6c28382146851621285ba4af86aa6b5918210083fe10190be470939a1e89b1e1df9b3a6dea2d222f539b4e6805a33b87024ea62876ca827e10c807e6c28dee37e9b763b085de1249ad60dd87aa35583ed89cd0c6416827e10c807e6c2838245fa2721aa85ba177a2a989cd05a09f843201f9b0a05581626999a82176a25b07f86a54c9d0c60e093268968d2a0f7809a520864e89c9b55520da66416841a01f9b0a6a081fe520627309fa25a1249ad64c985ba6ca905a10c807e6c2899a89c625b))) (q (q (ReplayFast.packedGroup 6 0x6d5898a22e593705899358a1c0126af85360dc91921369b76052863e6a0627732883f9896c34224662578b79125873c022077593f0049abe1599b3964dc622145593389b912564bc0126af837216e863a89c84dd62dca2e2a4589f1109ad5554c2520258295522d07267a52970049abe159856a4a59a65520c56614d856a6999af64a5db720558dee4a5539f02f83f94a5c57e146528341b897549cc38e3328cda10b803a1c851c36dd9b56464cdde87350e344aa3221aa48c30e385ba23090c700d804610b8cce1c848c316e838e431842e00e80d61c89a8233685c623050c716e8cca35b851e6dd85ca6bd50c30049abe017808201e9b626a68b6a09482a542fcd2e0049abe017808201e9b626a689f22da8a1d42dc372345876e0e74e2b456913e13784da328800e0fc48c31479af509fc1460049abe6d5837209f88c2136427f45890c2466827e6b5915e42f914244980126af80726d580126af837238aa1c632483ee1ea9b2938ac0126af8b6710e9b29282cbea2f1427f44980126af80726d5838609f9b6e3598a0a6c78e3a38aa1c62d99b621bc9b720049abe3ab905b6c2845e6ca4b671c980126af8b666de9b2a1d79a9a3fcc2523c4c0a62da82a538ac7260049abe33c8d0e3458d1a6dc9b7a6d88ee227c8e2a3d88b6a6ca875e6a64e3b35983860049abe0dc83aa33c8d0e3458d1a6dc9b7a6d88ee227c8d073898ced282d1260049abe01c8372216a3160ea8c9a135c6ea134c7a26ca441b1cb9b2909fd1260049abe01c8d02871846e6ca407f038842901bc0a655440173b8a1c9004c07e6c2827e10c905a3419af60de9b2a01b80166ce89b20049b56214a30a3c4401301f9b0a09f80126ca9b3a26c801601b83ae1249b6e3419af60de905a10c83821069a661679b723768cf64a586aa40e917e6de90b645692723c49b1e21287b63b88715106c07e6c2827e6ca9b3a26c80163419af64168432051a30a005827e01b83ae0048d066bd837a416838249c8f121389b1e2128dde1ed87121c59b7600e8cce197842d005cd066bd807e005a2f66c78a0a134807e34180168bd9b1e6bd879e0de905a10684d632a86ea46490b66ce91be22e44d7134807e34180168bd9b1e1e7827e01b83ae0ed80121249b6e6ca9af60de905a10c841a135859e6ce9a6605184e6456916242d90c246a91be466883a22f86ea3e88fb640a8ed23d59b79135c07e09fa27600444d301f9b0a2719b2901bc0126ca8d066bd905a106807e6c2838201b8dda3779b726dd8d3635b84d60f7802202694821988e3a62784d217098b66d5892243198b9135c06e6ca8d066bd807e6c284d613485c20059b568bd9b3a26c90e1135db3a01f9b0a6ca89b2004806e3288c9609f84926db9b2a416843201f9b0a1aa91866df90c23ee9282361406f09f80121249b6e64b8d4e6dd9b3a01b91c24e7877e6d5948a1ed884a00584d53f8cfe22ea8ff164bdb3a09f80121249b6e6ca905a10c807e6c289b201b91c21df9b7a33e8fb64e79b561ed80161aa8d8662cd186529d2ca4a0548b00487b6005827e6ca84926db9b7a3ed905a0e0865e35b98b210b803a1c88ee63f840170048d066bd807e6c28382005539f3419af601f9b0a17088c213551c301b807e6c29b2a26c8d066bd9b1e21584d617090e26d544d709f807e6c29b2a26c8d066bd837a416843213550e309f83be0ee80121248d066bd905a01f9b0a0e085ba17285c66dd9a8235b80d610b87ca4388ece416939e0048d6e09f83be1249b6e6ca83823788cee6df8fba63b8f263f850e324893a288486b30cd8332016406f01f9b0a0049b2a26c8d066bd905a106838262e806e6c7885662d887a2488926005989d01bc07e6c2827e6ca89b23419af60de905a10c806e6d585c221484d78c284dd01bc0123419af6416841a01f9b0a0e0806e1ed801717285c66dd9a8235b80d638e4013341807e88a9ad66bd837a416827e10c841a6ca80120059b1e1e983ee45090be45791966ce88568b08caa137401709f84326ca9ad60059b561ea807e6c2899a3419af60dea22a00483ee44f90b6416a301005c07e6ca9b0a43184d60048d0601fa22a6b59af6416827e10c841a6ce806e1df9b7a0059b72376903a4ea90b646f88c501bd1c262e401709f807e1308e92135801209f807e6ca8016341a22a6b59af641684321069b7637786b24ea90b6438948a01b98b9522db7601f8d0688a827e135905a10c9af66b5801237793aa42d90e21068016470806f0ee877a6a6818a01b53ab0de913e45683f24c9c00e13851c36278932249a2551acc07e4319b09135c0126ca8d0601fa22a6b59af60de905a09f84326c284d66dd8dde1ac83f200391c213846b3416827e10c807e1ac9b09135c27e004807e6ca8d0688a9ad66bd837a10c84d61e783ee44f90b645f827e341807e88a905a10c9489135c07e341a22a6bd837a4ea8f1252984d64c954a709f8d0601fa22a6bd837a4ea84c241684e23768e926dc53ab) (ReplayFast.packedGroup 6 0x6ca838e8b0850e1448036009804601381623368dfa1c89a826dd879e0b3860a20da1e662988d65e748bf6ca80126af875e1d89a9a1669b7922ec38e1ed8d66126862a108459b0e38d4909fd12e4b291c622e41870619af61489b3a1609b7215f9a666df80126af83726ca875234380720ea912e4b291c626e9036231427b3778e19061c5226ce9b2a0049abe1d4827a6b5843a140912a4b991ae06182e609f85ee6dd9b7e0049abe1d489ba2118fba4a6427f1489b3a6ca80126af875210e850244992e22478e1a4ea9b76354929909edb2a0049abe6ce8752148838e0dc86ce09e846e6db8d664b08a1e6a09b5605285f22628852136915a4b891be09f88be699859a8aa9b7109edb2a0049abe1d481860b98522140912644a92e24b9915a46b827a472862a18c91c1472c38e0049abe0dc92c6108803a0358cce35b87226a09b76212814a37785fa13a4e3b6dd9a821eecdde17e814a138427b6ca80126af87521e787b620d898a6d5401b006842d061c7ba6b5827a035862e0619af61489b3a1b392c5006c0d64b191ca6ca80126af875214091324ab910644992e24568cce334840a35b9b763778e3a0e380126af83721c8884a139813e00681460169a660258e114b1d1ca6ca80126af875214091264b8915a0e384261078d6e1ed91c14b0c62e359849a43951cb6ca838e0049abe10c846e8c6842509ec7ba6b581866bd9a8209e85f217e9b566dd8d6e1b38a1d09ec1866bd814a1489b2a0049abe0dc9b3a1d4827a14091264b8915a24784e13c3ce9a6dd45030049abe0dc8f0d09edb2a0049abe6ce87521ee9ad609e81866bd85220e3837210c846e6db8d662879b562628852136916245692ca4b8912e46f827e14088be69980821669b626dc89f2349903a8988ced42dc0be17a837242d83f23248ca20e7a25643a50b70dc913e45092e24b99126457839e32590e93c3c39e42d839a3439b7a42f9b711eedb2a0049abe10e81866bd8f0e4729b766df85226ca80126af9b3a53d87521ee929b3a89b6d472db2a0049abe10e85220dc8dde17b8d5638683ee4b8914244992e645784e200185023c5c7526ce4f0f6df86d21e79b2a0049abe10e85220e389ce3c587ee202a1d63b4884a6ce8f0e6de8ee21e0a1c93c3d0b640c913222f92ae4724ed3094838e0049abe1c88ed23b89b7a6ce8d1642d903244c997a3c34f176ca89ce0049abe10e86ce557483b6ca838e20e88363eca1d66de8d4b09487828ac47bb0dc8d023ee839e20e912a4b991ad09ec5226ca80126af827a699859a6dc9b3a1ee9ad610e8d4a1e78f1543ac14a17a84e13c5c0126af83723439b2a1d4839e44a92e646b89b620da1d609480968928299352c5221ee9ad609e9a661668d4a6dc4e1b17b8e19352c0126af83726ca9b3a343875210e839e44c92ae4418cda0e38d4a212872238ec2460948e11386cd564ea4e130049abe6a6807a6ca87528758271352c0126af83726ca9b3a343875210e839e44b92ca4719b7e53d903622f47bb6ca80126af827a6999b3a1d4859a6dc8d0e3748cca0619af614883721ee83aa8a4839e01780066a684320948a1e6d5898a21484e645692e246f88be40e9b7a1e08295287c38e18a87b610847bb6ce8dd214880126af837244992e24568a1e139884a1ee4a1f332838e0529a82035862e1b384251eecdd20049abe0dc84e6138885216e87ba6d5427b37481866bd85226ca80126af837201c814609e9b723789b3a6dd875214091264b8915a13984e2464884a16e85ee6d59ad61eec7b649c45031489b2a0049abe0dc83aa0e68d0210e9b6e38e9ad509ec186004817238285b1061c5226ca838e0049abe0dc858215f9b3a6dc9a661d48d0e01c83aa449912e44c92e24b292ae44f929a441a29e8b08e1a6a685020618722011802a0158246147827a32e8dd22d38e162ad92c1140c0126af837234380726ca87520ea91324ab92c60e38cbe3368ce63b48ee21479b7a009903a5178f15061c79e15f9a666ce80126af837214885826dc8d0e01c9b2a1d483aa44b92ca43a91264b8913e0e39a023848026013813e14098be061879a2ad9b6234e8a1e2858cee2d88d4a3e68a2e2a48bc63598d5a1ee9ad66dda2ca6d54e1315f9a666ce9b2a0049abe0dc85221609b7234380721d483aa44992e244fa2c20e3851e3748e128aad0366df4e130049abe0dc8d0e01c9b2a6ce87520ea912e4b2929a3844e1b6ca80126af837214885826dc8d0e15f9a6601c9b3a1d483aa8a7912e4b2929a0e3a2aa1e09b7a40e8e1a40e82520049abe0dc8d0e01c9b2a1d483aa44c92ae4b1912e4b2929a0a68b4e8cb8f158b2c37210e86020fb62c30049abe186861e6b59b5610e92bd386c0126af8d0e00980a66d88ab63868dd2375851e1899b758aac2521489b3a1609b7215f9a668a780126af837234380726ca87520ea91324ab92c60e3871e8ac8ed26de903a8b28f0d8a7c0126af837234380726ca87520ea912e4b291c62128866)) (q (ReplayFast.packedGroup 6 0x680166c2838e17785da8c9401b6ca80126af80166c2884a0069b562669b3a1d4854e09f84e5247c7aa355a2c922ecd66470484714985c220edb3a43884e5140db3a139db2a0049abe0059b0a1178752140401b2129b2a0049abe0059b0a11783722199af66ce85261d4850244992e2456801a6dd85ca37784dd006db2a0049abe0059b0a1179b3a1d49af6149850244992e20dc801a16e865e38a9ad5006db2a0049abe6ce87520059b0a6bd8526117850244a92e649f91264b8915a00681873258ca23769b726ca80126af80166c2845e3a49b7e2119b6d006c0166c280126af9af6149838e0dc84e6137814a88aa2f647240176ca80126af8f160049abe0069a6601c88ba0058372061884a219993e6bd839a05191264b8915a24784e5061c8ba0e39b3a46a850244a92e646b9b7e53d81861e78839061c8ba0e39b3a46a85026df91324ab91066ca81863ec9b7a3b8859a1c8824638441870e39b3a46a88ba140912a4b99b7e46b8ed206148473ee8d851efc16a31344db1878dee144401b0e384da00691aa6ce41876caa1d62738845006c38e0618016136819e6bd801a6ce419f05591e5006c8ba13688be14091264b8915a005801a18ea2721ef401b0679b7222e84da22f850244992e2005838e2688e9a6dd8dde3869ad61ed80d600649a30679b7222e84da22f850244992e245680126af83726a087ba3c3483f0e390c5067c8ba13688be14091264b8915a005838e0049abe0dc8dda1ef819e00d813e05389a213847bf0049abe0dc85ba18d84e20529a81067c18606744db00588666bd80126af9b3a14d884a6ca875222e850244992e2456992e061837220f84da04f814a1ef9a8122ec0166ca80126af843a11b9ad622e9b6d20fc0162199af6061838e16e883e00d814e268da8217e85ea6dd9ad635b87b610b483f0049abe6ce853606747bf6ca81920088096077892a87583068bc419f066809687583065434017061838e0049abe005993e699819e16e9b3a15a85366dc9af637b8156145419f6ce801664f9a666d581866ca838e0049abe1d4898a15a85366dc9af637b8156145861a0669ad6025843a1ea8a1e4e94197065802606740176ca80126af8f1600545e716e861a8a19af5005c7be00586f60619655005c5e61b58015038c0d60388b01005c5e626187be212818620f80161c99b3a09f8501005db2a0e380126af8016612483f6ca838e0049abe10e846e6b59b6e35986ca10845e76d581866ca838e0049abe68085e620f9b3a26298c661488021ea880611b95766b598f26db8c0a359842210a863203880de6dd8bc63df9b7e41c98f5231cc0a0c4483f1ef9b560619b2a1bd85f223198b917cdb2a0048f166af45e71ef884a6d581866ca838e0049abe0dc843220f9af617c9ad61ea85e638a92e244989a21bd89ba1d787626a69b7a43083a2346806e6d849bb0049abe0dc839e0e68d164309b79268db2a26798c517cc43220f9af61ef884a6ca838e0049abe0dc849a6db8d0217c85ba0ff86326dd8dde13791624b2912e0e78726005c75e1d89a9a0059b7917cc0126af9b6e340883e6bd87be6d581866ca85f21bd899e3c598b917cc84a6d59b2a0e380126af837217c842e35b9b7637785f613798aa62891621f992ca44b839d17cdb566ca80d66a085f262a88c72629b3920fc7be6d581866ca838e0049abe21d9b3a1d4898a14098ba44986f64b898c644f87aa8b09ad662a890e63d88366dd909e1828d72471483735b8dfa8ae842d1efdb560619b2a0e3801222f883610c88c612f9b3a26291aa14091264b8913e1b598e24e888526bda2c220f850e62a927200d802605888fe1efa1e65e948c710c88be0619b2a0e380126af849a6b587aa1798a1e6df89a220e483720d9b560619b2a0e380126af8372231843a11b89ba6b59b6e6bd92c26a085f20529b3a26291aa2149572136880245792e6474a259231db56061838e2319af66ce91aa214984d231c38e6d588c64a59b39231c8be0619b2a0e388c68b0913e4b89126352c5026ce48c7611850e14485e600d8cca1099ad520dc8be6d5838e6ce91aa20d88c66bd91be26ec1866ca838e0049abe10e846e6b59b6e35989b9231c38e46a9b2a26281860049abe0dc9a02214984e10e846e6b59b6e35992c26a085f205284da45792e647488c61e7a259231d84e0e398c210a880600e80e203798ee1c88c0a3b98bc520dcd4a0e39b3a46a9b2a6d5898a0b988be06184321b08502449912a4b892e644f915a46b8836231879e1ea9af66b5885246498a66dd85f2472cd6e471da82470c0d610b4d4b0e39b3a46a9b2a6d5898a22f818663888526bd8d4a10c91bf140912644a92e24b9913e46b88c5352db2a26281860e391aa63888526bd80126af9852352843a1449ad633289b946ac0125209abd352c98a0049abe61498e210e88526b5861a6bd4a1f0dc91aa46c92e24ab913e44c83ee0fa8c9200083a526ec61a143803610948c70b988be6d58186) (ReplayFast.packedGroup 6 0x459c96e04ece7e426413704d802204e515f319905d456ce863a28ced451cf263cf8ced44fc6f621e512f3ff889a410511f42391033988e6e33b50e3302830d431c936430c2de0d450bf30286e9416cc0236f8fed268c9a248e4f1737b85153c3d3064c04ee71bd87d53b5cc723dd88e641e4ed331c8f76244907938ec50a33b4e2b2fb8c623214e1b3dd88e61774e134bc92ed376d23e41092da4bd4d4b2978b6748e8a974bc91f9287cc0a20e49bb4b6923d26ac94e0b7a1e1177cc723fe90a6177907a4bb89a34bc9309246d01e3df892e42448c32fe85fd22fcbfa42488bb30c8c8520ec2c60c347af356908d1e8ce6242346eb0b3830d1a9cf1e3cc8ced199d26a44745ff3198c8517cd30647745e70b38f961f545df42985033fe9041139c2c687844d72fb8fe5134c32a0d443a302083a1106c0fe0fed13e4b890cd0facd7635c8bc50ead01e09fcf96424407f33e8fae361401b0e18d7601f400b0049abe0029b0a20e8019061c09606640b313d8ced006c5f206180b20029b0a0069b5616e80166c780126af9b2a1e8845e2668d4a449912a4b892e647391ae440891909ec9aa1aa41870029b0a0069b562699b2a0029b0a16e80166c780126af872e11786a61398d4902cc0166c7801a0fa9b55002c01a6d585ba0059b1e0049abe0dc81866de874a3458ed602c885a6bd862218686266a09ad66dd80be1eb8d560fe913e45092e24b9912646586ee0028b660e940b30059b1e0619b7a3b580126af874a0069b5616e837209e9af602c9ad618b83aa6a0814a13a91624b2919a13540b309e9af60059b1e0619b7a3b580126af874a0069b5616e83721eb86ea46792ae452916609f9a8218f9b763778d5602c427f05280be89d84e909ec0166c781866de8ed60049abe1d2801a6d585ba0dc862218686266a09ad66dd87ae02f8d561baa2c60fe41870049abe09e81863438d024759b7109ecca209e9b7609f85fd09ec0166c7801a6d5827a0fac84e6ce427b16e80126af83720ea9ad632880166c7801a6d587ae3779af61889a8202f83fa45092e64658caa09e43ab186863289c9af5061c01a6d580166c78186134801a6d585ba0059b1e0049abe0dc83aa6dd862618c863e6bd9ad66a0885a02f814a13a91624b291462d983e90eacca60069b5616e80166c780126af83723559ad6186862e6bd9a82216814a13a91624b2919a09ec41a1ba41870619b7209f827a6dd427f0069b5616e80166c780126af8372189863218f9af66b59a820ea87ae02f91628c783f909ec1866dc801a6d585ba0059b1e0049abe0dc827e4b9915e0ea9af6188861a6a09ad602f87ae09e83f90eac372216853e8b5427f0069b5616e92a66df907239441873ab9b6e42f81866ce427b6df914641c92ca4aa8e51061c01a6d580166c780126af83721ce818614d9af6188861a6a09ad602f87ae1108a9664c83a5061c0166c780126af873a0069b5621385ba0dc83aa44992e244f915a13785e66bd9ad618887ae4e79a8102cc3fa00384e9006c01a0049abe416801a0049abe18a8b666b5401b0059b1e0049abe0dc80b26b5862a190865e1969b0a6bd9b766a085261ee91624b2912e00640b36ce80b26bd80166c780126af873a14d80b26bd80126af8d4a42d91266a092e2199827a6dd40b30059b1e0049abe18786526c29b76355a24e44f92e2449883a0059b1e0049abe006c41a35240170049abe0dc9b2a0059b0a1178a1e14091264b8913e0619ad602c827e6d5801a6bd864e64e9a81006c27e6d580b20619ad600688be287850244992e26ca80126af80166c2845e09e90b64ae427f02c85ba0619ad6287850244992e2456913e6ca80126af80166c2845e0dc87aa4af83ee0fa9af6328932502cc18628785026ca80126af80166c2845e09fa22a44a92e646080b109fc5de6a081866b5801a287850244992e24a8913e6ca80126af80166c2845e0e3837209f81626d5851e48b8dd26dd85d635589a20fb8e52261879e4a045df0619ad600688be287850244992e244f9b2a0049abe0059b0a117838e0dc85d242d80be6bd83f23559b7648b81566df9a6627289b9061c01a287850244a92e649f91264b8915a0059b0a0e380126af83721779b561ed88c2376927220f88ba1479a826bd814a1ee84e20619b75376c5de6d58a1e14091264b8915a0049abe0dc8642197865a38e9af522ec0d622e84c61074a1f0059b0a0049abe20ec54e6ce45df6ca80166c2899a00688be0049abe117838e0dc85de16e883a6bd86466a089ba69988466dc8d0e15586aa139839d26edb2a0049abe0059b0a11789b9211cdee055858e146483b17785ba6ca80166c2899a0049abe117852620e45df6ca80166c2899a0049abe117827e2119af509fdb2a0059b0a26680126af845e09f89a26a085de0559a6626ec55207f850213986a5177c01a6ca80126af80166c2845e0e385dd268c01a6ca80126af80166c2845e0e38162177c50e1488839139e32244a427f)))) (q (q (ReplayFast.packedGroup 6 0x3e5896a427639303081298e3c95e8e1638b04a803a0a5638740790918e0d30e0ad924d8dfd226446637b3e386fe3bb63771418885296cb9e4808a598dcccee8dbca9e3998afd8dad2262b863673fe8f6e41d487721d8c4d8d8c08a04a635f01182958d6ca5e2d9cb662d56357021819200d812937ccdf22bd8aa58d4ca262b7634f0248a118d2cbfa31f63474ae8ad98d0ca022d6a33f2aea33b48492418cdc2f26cc63332b992ba41f62773158a0289d8b59309cc264c5632f2f985fd8cac2d201663273dba3233fe90798c6c34e0cb89758c5d25e361630f34e8a153d9cc663224f5b3d98cbe3d6630b2fe8c8d8c1ca9a2b762c7340a1c58a7c2d2097625f492923588ecd6e10b62370688add886d00241e539b3498a154bcd2f23f1530702a8d420f752f32e58a514b9d00642352e38b1908d4b6ca9a2b652d71bd87cd4b2c0a628552b70ff87cd4accd2628352af02280922dc42e30b892a30338bc54a3caba2b6921a48151d70b791d51bcc54a1bc52770d8952149ac38e88652671dca29d0e8cd1a0e851e30e29399067c57e06744db0e284d943ac37643a48370e2883542ec82a88e437f0df90b9281c45a88d46ef0e2a25d138c37e1bb43f30dd83f10fbc3760fb437b0de84e1137c37a13744eb0de84e927bc9ee281439f0dc839d2b7cc6e2b74b5f2ce8b5d2d5cb3a2d5507b31c90790d1cc760d1507f31c907d41dcc7241d508731c90852bacc6e2ba4ae731b8ae52b6cc6e2b64ae331b8ae10e9c3720e9439b0dc839946ed1e246e4c2749a8c25442d26a44250d74b290d547ad2e647a512b4b99129484d2b648451574ad9155493d2da49352634b692d5494d2f2494520b4bc9209495d30649551db47692b1497d1da4a351f347691f143dd26643d50db49990d90afd2ae0af51b34ab91b1441d2ae44150b34b890b1496d2e24a850f34b890f132cd27632c4c274988c25495d25a30952534978c252e7d2522e7524f4938b9d442d2562e742bf44282bd0fdc3760fd471f2198512336850e011871d8c0c2c60d4508331c9081876cf7287662ff3029b7d464c38e46447bb0de87b964dc38a64d50e70e190e588bc38a88b624334fa2418acc38e8ac627f1dfa27d49bc77e49b62170e2a21548bc38a48b43df0e083dd0f6c3820f64a0f27c8a0d286c9f22864eef2d18eed097cb4a09743d30e083d10f5c3820f543cf0e083cd10ac38610a442f0e1842d143c38a14344270e18425108c386108441f0e1841d2dfcb3e2df4b732cf8b712decb3e2de4aa727e8aa5284c9f22844a1727c8a1528ec9f628e451f0e2851d144c38a144451b0e28519145c38a1455abf0049abd1c7c38e1c747230e387211c6c38e1c647130e387111c5c38e1c561cb0e3a1c98bec2ce0c658a325398a1467cf8a46748470e288454b0c3864b0628f0e2a28d89ec57a89e62f70b789620d74a2f28b8bc58bccc0236f8fdd8bac32e25583558b5d3a23f362d302181258b2c96a5e747af3e487ad8b1cf463ca91018b0d0066c762bf38893258aecd5e373506b38b8f4a41a62ab2f0830d8a7c7661dd9ecd8a4cc2e32052fb300a271485d2fa49a9215491d2464be4a972898abe2958a9648262870b3831189dcb6629462732cd8c8d898d2d23f158470a39845479c382479625b098830d17cc5f22746257403900a33b51ff4b691fd893ce2e3888ced88acc664b161e7401930325b98c13f4cfd24b3930631c930241e61df4008c7223e8f7641e61d703983196dfcf863fb5b7b3ce8fe16ddc8063dc8fd16c7c96a09f5b0b05c8ac56bdd21a47d4b5b2ce8b596b5ca262964b772fb8b75680c3821e3593f3df8fe5432c78e64f8791007c01e49990c9179c952179597b404895a630593f02883d564ecbbe0c2524749a924564bc0da079521b4c1921963dd0123ce905d3c5c38a3c558f331998e32ff8c852ddcb3e2dd58c73608bda03c8a262c78a59630ce7e42558bf2eb8bc23f958bb3e08d9a3f745e71bd85e562ac95e1394b773cd8b7545ed1e245e51774ad91754bbcfce1f4c7d24bb58a755d8fcd0a1c2920a18059628c2de614c32e0d7584f1b289d91f4d2f24b447cf1f38bc21f4584b3ff8efe2289041611c2ce2fc830d5e9cb3a3be8b5d0eac9520ea579f30d90c155dcd964b454f73db85dd520cc060c351a321791a246dd2f246d545f2ce8a022d553ab3fe8ed14e9c0860644e873a193254e8cf0e4b3539f289924b4c1924a2e753273e28f9233b52c72cd92bf2fd8c7d4aed312489d2b648952ab3d38c6a41752a73bf8fcd4a6cf721fca1dd4a5cbc20d45283257a1e148fcf863f9523b388900e41551e734a83d1475c93647580c20d651d724d90c6134832601651d3030812d473c92a8784b7731a8b75472cb3e8af51a70ca834d448d1e244847b31ec92da46951c73e08f7a33b51c3404905d17cc5f24c051bf39e8afd46bc9464248c4a0d451ab406901633b519f2d190163bb519b407895e42751972cf8b752dbcb3e2db51930948711) (ReplayFast.packedGroup 6 0x98ac14a926662705381e1988c16248b661f3fb8fe63669145986cd8a985d25e454661303081e1983cd6e439660b01c8399981cc0a3fb66031d5875e7c165ff11984726be626b1e38b6a1e2417f01d89ee89a817d8a6c0668714e1737b858264d4d0f343a5fa8a68e1597ec07287165f729da2ed926cdde17286ae926837997cc65614562db17486ae8b683f177ae5f277a876a7ae65f31cf873a76665ef393907d97acbc2423909235b865e1f1842d1c6cee21c66557021a555979cbee31a8f362db4a3339c8a322bf6327428a325978ca7e3498092286633b2f3a339977c24e0578059976c2de24d8359975dc527a6856e81665d3144851e05585b5973c0923498a7e28562a3161a2a1972c58a95b65c71898515970dada7b69e5e1149ac16b6e5c210e846a6b665c36cb843e7dc657b34c8d3a0d25acf6b38466113847e6a95acf95e84721109acd95ee57a6ab61cf7ad856671b5c6b7ac856671a5fc3873818d79bc02a0635c737089efa72985528155c237089c621539bf9708c5661569ea56f8dbe271c9fc21599c2171cc53614e9c716f8de6e7af85426f865bf96f9ef614e9ca196fc54214d9bf579fdfe270d856679f65bb1e682521c8658b96ea58a70a853e6fa658b152a58996edcaa7bf853a7fa65b796d85421599e8596ddc3e14d9bfd96cc4420e765af152a14d7d4df7e79785367d465ab00980460a665a7008803a0a665a3968a5a67ff854272f65a7151857270b65a38499fda1529c99967cd360f5659b71d8fba72d659734f83d1964d42605d9701963def67288552814658b15b9e75961c09a0f3418b00b8189960c62695fcdfa144657b1169e4d95dc4a20f3657301182a595bcd360f4656b02582a5959cc62958cbe6321655f72c8fae729621b3dba219304cc1249341cf07581ce016655b027a557053818d954c156063654f3b38af23af654b02880aa2dc65471339fe94b8d0624b8905d950d11a489911631d81b2289924e3048add918e462220653f2f98c622db9196029829594ecc3230d888594dc40635e6533008818d2a8caa2016652f2c28b062ef8c460d74deb37a8aa594acbea2a465271458dfa37b8ec5948c90e8d1651f025809e2dc63473938a262a6a34642152e3401a2be4b8620b39d86710b6c2d20d683560b6a209946d32642664c7026a4c5945c14e0794e874248e864256513362a50f49791390c9c32e0d542d30c982d20d4629f0c9a29d468c3222288ffe468650b24a8355941cd8a03f90da4a26503021818d2b8ca9a2b864ff38d906193ec4ee21e632b40488813baceea1c6529b0b6a329468c6e223d91a24a664f73dc8f6e5bd64f393c8c862ea8bae46b64f330d8c3225192962519091876e1da323539f31b939d93bce7e3af4a5b31b8a262964b9f4808b9d89ccbf689c529b0ae9299915e4560d1633b3158a028ce529b23d92998e9cf728e964eb3839045939cbae3215fbb7ee9fbe3eb9fad936e4da93aa4e67e8856670764eb14985521539c29939c53614e9c51936e4da7a69bde1509e69936e4da6f6855a79d64e314985561539fe9937c53614fa059936c52e14a9be9935c0a2934cd3e0f764cf38d85a5357cd623578bc5919cd2291964cb38d8191931cd3616783dd92bd5ae92b97f1930ca022d664bf4918501861ce0e280a18567ccc5a31799f1530cf0253064bb3fea2d641e64b7220a21621e64b3009851592bc36253064ab280a3fd929cb3232264a3249a1fd927c4fe33b63a72f48efa316a3a5876cbae0d453a387693a287747b33dd87b24c3649b07c9181925ca2a2cb8a91924e4422a1648f3d28349922ce423af5d7324281ae75c42ab3e190590a7c2aa00a829d921c80a5e864833be8fcd91fcc0236f8a8591ec70a1bd8f6191dc02604a647324c89d991bcbfa48f63432f3a34191ac16201651e305891e1919cd1e0d26463058a215917ceb231f645b2cc8e823b264578df8ae5914e4460d2644f3b88f5d912c15614564473ab8fe1910c09252e643f34f8f5190ec6d6276643724ba43339fa1ed90bc6ca24989d936ecdba3f8642b280a131909cbc20d7440f1038059908cfee40690163568d2233b641f46a908d3b9cbae2ea89223b9641b02683dd905c3fe12d64131428885779e07a2d49de5903cd32285640b0ca81ce0d34a3b28e8bc5901cbfe0c3640306ca3518cecb568ce8ac98ffcc562afa33a2d555772d595763f152573ff92558fec2ba4ea8f768fdd24e4c352ff34e8a0d46ed1ba4bf63f30b2812d8fbc7f23f363eb407909d8f9cbba2a463e328a8afd8f7c2ce0c562bf38ba2bd8f6ca9a49563d70278a116decdc26de63d328992d98f3cc0a8f2cdc23fb63c73708fe18f0c35e074c1ca07480596ddcd826dd63bf2f08fed8eecf7e42363b71c28eed64ecba664e63233dda32188cc78a88c87998eccbc20c563af0b183158eac96a0d44d4b2808c563528b598e9d8a62d763a30278a158dae36a4c44adb2b692ba41d639f05381918e6c09204a6397)) (q (ReplayFast.packedGroup 5 0x97fc46e97f65b3340a5b1980c76698064df149a4dd49dc36a49d675f42aa75d9b7cd3a9b766db3fea6d997ac0de97a65c737ea5c58a8c1568a86577023a57564fcbfa64f63ab0b7a3a90e8c3720e8419f0e2819d136c582136483719288359d9c2c647366e72f9a6e5935c7869356763319a3499d7d002236a7519d6e2268928b368c467570b3a4059d4cf6e41e4aa32c28b0628d8aa19d3cf923e291aa4409095282cb3e28258a73be98a62d54df3313816637c52ef3db92ee140528f2a6928d9d2c32e0d367472d089f63028f7e2f167438399c762ada0d99cfcf3a0d2611f847a73e1d6876e7b7673f839a16e1d89efd847e11e7cf875285b4ddb3c28dda2d7673b4c28e1240f67372f98c622db673325089e59cbc9f23398cc22fc8b722db828e3d5672b12883d59c9cc4a418672331998e296fd3320d8932179fe5be79f671f6919a5e14d9a4d9c6c392962856a96d486b21a8c4d8cecb228ce671797485a59c4d012418670f09b9e0d9c2c6d627a67071b489e99c0cb4227da6ef3e5a6ed9bfcb1690a51bf27e89f646f647f27c89f691f66fb12990c99bdc4a69aa66f33028b4227d8f869bbc2ce2f15adb0b787dd4f3d3ca28093cd6b3dace6b6a6ee7b684766b066ef6b69ea59bace4235f8ebd9b9cc622dc66e30ff894a1f766df2da8a199b6d0a63b56423256a38562bcbfa3df993e426a422424547f51f98ae06b949551fc1ba06c947d97cc16237ea5f19b5c02200d81919b4c09e9b3cd3252e66cb39d8e6a33b66c72b499999b0cd661228d2a0f5802210959e76798e4e67466bf1438512009a6b160bc1b660b62db3bb8ced281c0be8b643770dd8a059aec0ca04966b73328515967c09a96766b332e83d59abc15614366ab34aa6a702683d59a8cdde137669f35984219a6cd2a12aa69702383d599dc49e99d669349692799a3cad2532665713d84f29a0a65610a668b5ba970a23e97799a1ca8204b66833348416016667f3598429103c4f2103664f9939821662c906662667b32684e11bccd0a1bc6677359a673032842999bc0d610759af24599ad654d95206c94a999acad287a6667022812d998c0ca109665f032841d61dcd66109579b07d80b603e57935e4979a24298755e4c9162439791996d93298d57f723c88e623697f5995c04233b665324488fa600662f02ea62d993c8f666b664b35b8425991c7aa0fb664302e83f598fcdde0de663b3538d8998dc0be181a62d98cc2fe03e662f35583f1) (ReplayFast.packedGroup 4 0x663cbaa2eba6e15ffc8e2235998d5fdd7f65ff9805925c8ae3bf9041831c02200981dd7ffcbf69255fc725292d540fc7d240f59873688db646a597f7aaa4de7ec4857805a16e14d9f3d214c8523bf8efa65f48536618f02677484f2139ffe8318856849484f2149fea2139fc5214c85a214a0b59e5dfd63eda0159e4c9f62d08bc5823e08e3aaa0959e3c61e18687dd097c70209762ab32e8cca373425f0b0825d812cbaa8aa60470e383861f6603780d89b6271a06580de04626fa0f1264c99226d899e271a049264c99280d89be8354993269899280c57ff23597fd4d2ca922a28d2652e4fd74018e7e423485f4c291b62174fcb2cd8c812d9cb3a3159251294d3824e18059042d34e4d28059041cb66294400304180020424b873f28b863f5678b3db8c5e3bf88ae1776787420a7834ae8ae1495c322495677f1e6878a3b887219ddc8da226a7759dec95687864e70d5835a30da4e58b5cefa2f48f6e23ca7768c989b68b567773db8c563be85dd9dccbf62ca8c819dbcc5e28098a5233c8da23396f59dac2de2588359930cc5693057ff23388da5ff4d0f15b8d0d352cbce35262772f3a2759a0c3869a06653239a651))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(2,14317174956040),(4,14315832778760),(5,14317711826952),(6,26757124263),(7,7298155903778819076),(27,64326293),(31,12675254495530024),(44,2236207379967984883362),(56,14321487269511),(65,548755403131451269745732),(66,6413607321012278),(77,26887663753),(78,34290105519),(95,1804118820294498826),(97,23124581002),(98,23128251018),(101,88205),(103,13150431041165),(115,3735817413582200452),(116,3500961729889246852),(122,27694546063),(123,5174290599591316502),(124,201515),(151,6591936515614867),(158,5480920266797766696),(159,34291154103),(161,3843905110712587398),(167,28501422229),(170,65376951),(175,7189647026187674630),(180,49888915),(182,6838846670838916),(184,8670227174593159),(193,40183944),(198,33460399240),(201,25550470798),(209,10066995192540174),(210,66447596),(221,20217631100425),(222,10492233332577802),(223,10770410850248213),(230,10277415978813956),(231,10280715588489253),(232,20075359784997),(233,10280715587439108),(234,66942647),(242,153383),(243,12392635386500),(244,15692245061797),(245,15691170269828),(246,15692244011652),(247,15692245060228),(250,15903245291158),(251,10351222040580135),(252,10351220965264902),(253,10351222039006726),(254,151305),(259,917830133377864613569668),(262,5316783586016496644),(263,12530342776454),(264,15829952975015),(265,15828877659782),(266,15829951401606),(267,15829952974470),(308,25543126155),(309,33484826837),(310,16312200422059),(311,10492234943715371),(312,10774259140945426),(313,25550470809),(314,10492234943714826),(320,6849983777411741756),(323,12805221734026),(324,16105367754923),(325,16103756617354),(326,16105367230090),(327,16105367754378),(358,32932193941),(375,1173624208233972661308),(377,17548613347993),(380,6904022703862214704),(383,129752),(409,219935),(425,4566420599288202402),(428,6838640511356036),(441,5478597685923043368),(442,29039080084),(443,6133923488812677),(444,7499696068109),(452,12806297577106),(453,16655125670067),(454,16860746704530),(455,6732608645453995),(456,16655125669522),(488,34291182827),(491,34291176167),(492,6903987312525075478),(494,20493313791503),(495,8811239545853579),(499,25549431974),(500,195449),(524,8670227170405511),(525,16448427742887),(526,29032788628),(527,6556824223960715),(529,31858448013),(531,8316592448919611),(532,4547100729602796096),(533,4403828452479785005),(535,6903811391202550810),(538,4511354647482300075),(541,3970570296704718490),(542,25550480554),(543,172869),(558,128728),(559,34290920638),(560,129785),(561,17131724417160),(563,17479191789115),(582,34290893499),(583,10351841726713381),(612,49897537),(616,196437),(618,49114783),(622,215893),(635,11406618723912196),(641,1839195711235432463),(642,16933632445590),(643,30657319109),(644,28506688132),(645,30654171780),(646,15696547383940),(647,33461973652),(651,8671258779161238),(652,31058927306),(654,2273100447006618365062),(660,7469138483677268),(662,558200063828146558086152),(675,15970888681608),(677,435270817099997948942344),(680,2198916836179791387780),(681,31461054090),(687,5984022775561750540),(694,605636479971939107771462),(695,11757088458443790),(696,11759150178277902),(697,11759150178274318),(698,11759150042745870),(725,11970670340647492),(726,11969020535539732),(727,11970670340647444),(729,7516303142908367898),(731,16797136956100),(732,15147331848340),(733,34022468244),(734,16796599290004),(735,16797136160916),(737,13238136269230136),(743,5930895336989559830),(772,7588219999860067350),(777,6903813594526815258),(807,199475),(811,23130348164),(812,7281835314229838882),(824,16173281397397),(833,4367838971611929250),(835,3842391033268749),(836,10527142423055887),(850,1876493624525727752),(855,16042699105430),(868,24755145314344),(869,213845),(878,33484294825),(886,605618032311560561519124),(889,16318114931866),(890,31863707274),(892,8812546560177295),(893,3716535675418321423),(900,213885),(901,31856088719),(902,2292234641039718455),(903,16791892478597),(906,127701),(910,2236207379969596020386),(929,4602483407068946082),(948,13449243308617247),(949,13449243308622391),(953,14938079588021),(954,17273063564946),(955,17212950832818),(963,211839),(964,16862759955090),(965,16309915047562),(966,8670227165945479),(982,17350658468020),(985,129744),(1010,57782473),(1012,605636480078045203430456),(1013,34291969199),(1016,65399016),(1020,16862759970453),(1039,6795940444041697372),(1046,65400009),(1050,34017228981),(1053,13449243308649582),(1054,13449243308649534),(1055,13449243308645438),(1056,13449243307596862),(1057,13449173917031486),(1068,7009925527627107332),(1069,938299795181423119),(1070,6767926818665001),(1071,33468265108),(1072,25549422234),(1073,25952075418),(1074,4403547735311077538),(1077,203529),(1078,207625),(1080,33460399252),(1081,15828877659791),(1082,10492233063878159),(1083,207629),(1084,199439),(1085,207631),(1087,5480920129358813224),(1088,8988677133927586),(1089,204565),(1090,7732335187937758230),(1091,211743),(1095,4602484650471949474),(1096,221983),(1098,201509),(1099,6849983638758523451),(1103,13081847360170),(1105,4494221511301360290),(1109,217897),(1110,4602202692570930850),(1111,66450676),(1113,34290097823),(1117,217903),(1118,221999),(1124,12806297577109),(1125,16797136956052),(1126,17556546614943),(1127,34289608370),(1128,4406369501080095),(1129,21380013195),(1130,8989294401258658),(1131,17556534804118),(1132,204601),(1133,213819),(1134,195387),(1135,34280152771),(1136,34021161147),(1137,8777913827689634),(1138,32805857940),(1139,25953123990),(1140,13766481482372),(1141,3501596492101915268),(1142,208751),(1144,12530075127439),(1145,16035842445477),(1146,201541),(1147,203589),(1148,208709),(1151,215881),(1152,217929),(1154,213837),(1156,217933),(1157,195405),(1158,211791),(1161,217935),(1163,16448965138058),(1166,34021168860),(1167,33484288183),(1169,195413),(1170,7444104811786046486),(1171,7588219999861902358),(1172,7516303143849202714),(1173,3811507764698901149215),(1174,199535),(1175,208745),(1176,215929),(1177,22042405397),(1178,3447165995216348298),(1179,16860746438821),(1180,8281133738187943),(1181,25809665553),(1184,34274623126),(1187,1016519721563463126084),(1188,10383794401464336),(1189,33201667738),(1190,6836922120737924),(1191,17205419664531),(1192,8670227165942407),(1193,3470298135244037976117),(1194,34022730421),(1195,15147331818117),(1196,31328407749),(1197,13081309175465),(1198,196431),(1199,57778377),(1200,31319215759),(1201,112841),(1202,30654171797),(1205,13081847360166),(1206,11759150178277958),(1208,4602590475509400738),(1209,34291969262),(1211,605636534121101682309176),(1212,910662335332033865887814212),(1214,127689),(1215,32939020485),(1216,34291146399),(1217,26488166565),(1225,8989020060222626),(1234,3898583485611839620),(1254,31325260420),(1255,7444104398663094806),(1256,2310319755110411801),(1257,23122482313),(1258,13449243309403679),(1267,7472512969771584),(1303,6128983214411520585),(1311,7259960936250895),(1312,27017948308),(1314,2347282890066428198975),(1321,203625),(1326,30657317508),(1327,4548368741387266576),(1328,4545970148851624464),(1341,1173624313787088927804),(1364,12393570708109),(1373,605581067611344493128260),(1508,4582072343223623208),(1510,4757210232670917124),(1511,29712019103),(1513,6129301867162806804),(1533,4582214042785185310),(1535,4582214038490218015),(1547,2328006287038678049295),(1553,28636441241),(1554,6849983639429609013),(1555,50691247),(1556,13081841052814),(1557,201523),(1565,16035036089990),(1575,1921456566119264700936),(1576,25146769038),(1577,605618015212231013468216),(1578,34274623129),(1579,17556937735330),(1580,185137),(1581,8178677569393288),(1582,33484295896),(1583,65398935),(1584,34291154095),(1585,11548799724179985),(1592,112793),(1596,129689),(1597,17419505596085),(1611,14182967221898),(1612,151333),(1613,16104159270543),(1614,26749511816),(1615,66974452),(1620,3717733458185305615),(1629,4474338760936452153),(1630,34291938991),(1631,4257602202076471341),(1633,8989294794986146),(1634,1774244521490580794399),(1635,14937273228969),(1643,2346201810574659575327),(1657,2347211329382389678127),(1660,17070917218397),(1664,32796664995),(1711,14311925762056),(1715,8174891275718697),(1717,5912387943879447048),(1718,16930540702879),(1725,171849),(1730,5985748735685073482),(1735,34291150495),(1757,6777925766079606313),(1758,34022451881),(1759,33481142455),(1784,6274522591290413),(1800,4185544192499415597),(1818,2253679091003568709677),(1820,8174891000975405),(1884,3427740701125525009),(1913,3537024745039243824),(1914,6274108106240053),(1947,38607498),(1951,7330053753970733),(2004,4185333226927053350),(2030,4403688128114876458),(2032,11978432912010),(2033,12875151531686),(2047,31192879752),(2061,46202945),(2065,33065617046),(2066,64828052),(2083,7365645602705456),(2097,23395376773),(2119,16799270754357),(2145,1116289698016074628627501),(2160,39131786),(2161,10280714513697284),(2162,16654588274325),(2163,3176314012614025261),(2164,17209452206731),(2165,33460399113),(2166,27967176346),(2167,26268053304887),(2168,25550470806),(2169,34291932831),(2170,12885122159762475),(2171,34288008379),(2172,27836125838),(2173,16383207117454),(2174,31998186126),(2175,8809174867466906),(2176,31182898824),(2177,16934166425254),(2178,8139708113177742),(2179,8847113526539938),(2180,2125489689979423114394),(2181,17271987721866),(2182,13449243308358715),(2183,23801436804),(2184,127708),(2185,33073499286),(2186,129737),(2187,16311526184591),(2188,4548370188807260308),(2189,11761417921008710),(2190,16448428265094),(2191,6415121025106489),(2192,17075369240229),(2193,10351220562611727),(2194,109264),(2195,8918308121838754),(2196,12674635214932008),(2197,8918925657080994),(2198,29031214101),(2199,6147068119103343638),(2200,7498501710496714840),(2201,4259575139881801359),(2202,14663736976548),(2203,199463),(2204,201),(2205,1876493624525753364),(2206,23801450149),(2207,16861283309733),(2208,14592727387780),(2209,14868009003144),(2210,26488164517),(2211,27295045803),(2212,56729803),(2213,203557),(2214,10280714513697289),(2215,23932512403),(2216,44911245),(2217,23799863946),(2218,17074032578728),(2219,26486067365),(2220,16861283575442),(2221,10387650223065128),(2222,8742729321386152),(2223,8989434124272802),(2224,34291936927),(2225,10281058111080964),(2226,34283548319),(2227,1108699751949751307791),(2228,11565310218886),(2229,1182883855701112029727),(2230,1182864974000693092902050),(2231,199467),(2232,55675557),(2233,10383794401466408),(2234,25144671886),(2235,52529829),(2236,33484826825),(2237,12599194104974),(2238,33468265096),(2239,33481125529),(2240,25543128217),(2241,11757088459230222),(2242,127696),(2243,32935873156),(2244,32130567823),(2245,14328299897014312),(2246,2346201994620342971534),(2247,203559),(2248,13449243309407287),(2249,26267918594622),(2250,17411578094746),(2251,129749),(2252,605636479688402410175502),(2253,8312872172007957),(2254,2093475990794936844),(2255,6146716136868451396),(2256,997784500822728020500),(2257,600867923232154303364143),(2258,65386704),(2259,28506688137),(2260,11757088458445326),(2261,13767020714633),(2262,548755403131451269744648),(2263,12389946037892),(2264,13764335571590),(2265,13449243309437550),(2266,13483184410629134),(2267,31595798214),(2268,2236207380934359090338),(2269,8809174867457163),(2270,17212682104501),(2271,171807),(2272,3534680502528812543513),(2273,34290105531),(2274,7049264363803268),(2275,34290103967),(2276,13764333998724),(2277,17557083483807),(2278,13770376155782),(2279,23123008132),(2280,30654171789),(2281,2310249382204698132),(2282,34273574554),(2283,29032788616),(2284,33208480392),(2285,8813030826407607),(2286,34291184366),(2287,33481142423),(2288,917894696594268122326148),(2289,65398953),(2290,33484812457),(2291,33484788377),(2292,11759150178277961),(2293,28506688141),(2294,3811453721503374023194),(2295,29039080072),(2296,16383207118025),(2297,8706511870202504),(2298,17556546616507),(2299,3470297994300122754613),(2300,7048439864824452),(2301,6903672856501586966),(2302,605636533169198143663647),(2303,1071499419523797518348),(2304,6019629290724015633),(2305,40184980),(2306,27824827531),(2307,31862131332),(2308,8812267649719962),(2309,8175373657133732),(2310,15692245060237),(2311,4602343361617167522),(2312,34290103983),(2313,16999253881998),(2314,3753896878814827068),(2315,50689711),(2316,34275423919),(2317,34276210351),(2318,50691241),(2319,8883537143507109),(2320,30657317513),(2321,33484298929),(2322,16103756617357),(2323,8742591207139507),(2324,34022484145),(2325,520199608483262426000398),(2326,31192866991),(2327,31867383985),(2328,1755815654322231653519),(2329,66441957),(2330,3500820990655270020),(2331,65398967),(2332,25952084143),(2333,13764332950150),(2334,4548264292095192755),(2335,33474843331),(2336,3470298135244037990968),(2337,1681757754704708779033),(2338,31736291439),(2339,34019068597),(2340,2143937209831340215433),(2341,3507191623460580262453),(2342,2001325298223685642),(2343,2236207379969595496098),(2344,8809381025897114),(2345,112847),(2346,1071499419523797520908),(2347,8878852518508596),(2348,16103756617349),(2349,3429327449848099978),(2350,605636534121242342489144),(2351,6147422235541944380),(2352,11968745252885012),(2353,31856872077),(2354,17417874248836),(2355,17409695372452),(2356,16860476164740),(2357,32928516757),(2358,12117487982637),(2359,16241430648357),(2360,16240626391589),(2361,49888910),(2362,3507191623456684013613),(2363,17555202859183),(2364,66945695),(2365,34139075191),(2366,13081846046381),(2367,34022733997),(2368,37033097),(2369,496791068624948602080260),(2370,13287999485070),(2371,185125),(2372,10316250283544616),(2373,14179603651206),(2374,4602061611485199522),(2375,15147331820165),(2376,600867923232154303360559),(2377,7330467421443722),(2378,8177439543233672),(2379,8388202041261710),(2380,37033095),(2381,4439931887864602281),(2382,29712021162),(2383,16796187963538),(2384,1356409126571194286091281),(2385,4257386821264891437),(2386,15147331832453),(2387,16248989376655),(2388,44898948),(2389,37558921),(2390,51715725),(2391,4403685648710793228),(2392,112853),(2393,213),(2394,14592727393421),(2395,16310720352421),(2396,14592727389828),(2397,12393307523721),(2398,66439877),(2399,16448965138603),(2400,16448965925035),(2401,12392635386509),(2402,8315216172447789),(2403,3753198628265556013),(2404,24979724813),(2405,16860476166309),(2406,9636994643980),(2407,16309645560461),(2408,8316591367289901),(2409,28494080647),(2410,28494080651),(2411,4258721903255246349),(2412,10281059185872421),(2413,4257390680305859117),(2414,4404040660656940708),(2415,51195935),(2416,8174203805159465),(2417,16447756654218),(2418,16310720090277),(2419,61180553),(2420,4259643996797228708),(2421,4257601786525802541),(2422,25952075406),(2423,3500503850672786564),(2424,31328406153),(2425,34022468292),(2426,34291142295),(2427,6886012574018337839),(2428,32123213455),(2429,28103232137),(2430,10280714513697293),(2431,12112909062693),(2432,16789579000341),(2433,33484820633),(2434,10277415978813965),(2435,16447352950415),(2436,14177456166025),(2437,185127),(2438,10386619027722280),(2439,4494256693794400930),(2440,16448965138063),(2441,14177456167558),(2442,2001325298223685647),(2443,10351839440555529),(2444,4757809466641222660),(2445,20218434833935),(2446,12674015933009960),(2447,10492576929961482),(2448,10351222039006729),(2449,5299826304730288167),(2450,16447352950406),(2451,2346201817042747686455),(2452,6768202503454263),(2453,300133620768718805191365305476),(2454,20149715357199),(2455,12530342776457),(2456,15828877659785),(2457,13766483055238),(2458,6597182546201040399),(2459,12530342776463),(2460,15829951401609),(2461,31320526473),(2462,10773365787747858),(2463,16036109831814),(2464,8139638313653380),(2465,8212343651896452),(2466,8951424051882047),(2467,3717729131144683535),(2468,188265),(2469,15691170269833),(2470,31317904009),(2471,16036111405223),(2472,10492578541099051),(2473,15691170269837),(2474,16034767653517),(2475,12805221734029),(2476,16172206606980),(2477,15897598187146),(2478,11567326368388),(2479,6556273527836837),(2480,8210145443139237),(2481,1903479815300374883343),(2482,8531072653024930),(2483,31865277060),(2484,31865277069),(2485,45161095),(2486,26267918565943),(2487,16863167064708),(2489,55937172),(2490,31721578089),(2491,8986886527348377),(2492,33471426201),(2493,16035439790733),(2494,1154410581168267973446306),(2495,3753896878680609340),(2496,17552508808857),(2497,98989),(2498,98985),(2499,4400728506265266713),(2500,34019063995),(2501,4259643996797229732),(2502,16240650246693),(2503,3068227622626662408),(2504,66422303),(2505,34019063963),(2506,8034223312409220),(2507,8883533780453017),(2508,34276204719),(2509,64072388),(2510,6904026835098589276),(2511,34022480053),(2512,8316999641102392),(2513,17556937978518),(2514,25140472974),(2515,8989019246001314),(2516,13449243308651070),(2517,48050836),(2518,16937125227663),(2519,26267917517371),(2520,66450128),(2521,25953123993),(2522,24607800974),(2523,605618015211955730813496),(2524,57777865),(2525,2292234983700726331),(2526,25144671894),(2527,6556824489765010),(2528,13483184410630670),(2529,605636407630808374082574),(2530,2292234982623837237),(2531,8667955000596118),(2532,33074284182),(2533,4403828446706324010)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34345,get4 s34345 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34345 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33b86a665c692b2bf8b0628d81dda49cc0a3f96923119a5f9a47c0be17483f1a46de967b6844e79465d7a46a5d6153855272a65d7a469c66159a5d5a46c56a15b85567145bafa469bae6f785729755baf1579bada46deaa6ff855a7bf69170fa8a39a44d006457690f261959a65d631b37f851141ec6be9b28ebd308cb3e2d18f61306c2c68c6a909199cf7e888a30a30c8ea642341ef07b907a4c393164938666305cc1a0d141ef3088c1607b8345a42c2c60d66907407908da40ca4a27b68ff219922d766de02783876e76668fb0db9661a3dce42a234e0338085159fac7d63e6a7e990fe43e1e467eb0c589d6032849610964c30a3a8595ffc2ce3e1a0455fdd7fe5fd58c325098c18edcf8e8ed52732f3a4c120fce029fa47b71ed8642219883e49c851d995c38699565432c7a5418d1cb168d165233dda5218fecc728fe635b2f3a3592a5cb162a568f31dfa3eb3b88f61659c1b206b996574ac95a8fa5baf1589be9623cf823fb547351c80ee623598f02883dd624c4061304da73698fed51ddbae0889d29420d47603b989141fc08e9344b9b41f90823088b9a2e5a4553c1cf86370998e3fa4ef736f8a8d32ccef63c18cb1a3bc04201389f60778b0165ccdae3f8559f65c959e1fc95b5a39cdb2a3968eb88c84c5a39cd9e33b5fbf1509fbd90fe43e1e268e385b9ff214ca06166ac89e66a42e30b8812d9b8c38e9b852a720592a5a37c69e1a8961da36cdc62a154f306e94f1a35c41219e5f933c0a8917c8cf9624e90996dbdb6e7c8843e7e448632189309a34c3224008b658ddc6b28dd80599d3c2c20a083092dfd1962df8bea8bb51b79d39091218d1b621868cf09480a20a966df029a6dda32c7fe20b9519a31d6ea28096e18eccbaa8ec68c347691519f1c94a9f148d723588f25c54fd33db8fd1a2fc0a20f3425f0a0825d238c8e223c96f55ffc8f25ff61d31bda1d1a2ec44a98b68a35b4826e5de68970e3838a21e68672898b16295685f256a1ed9dbc676920c0d610a62d7424908e39f8971657c3ae13b85a5653c8fe6575847245994d472d30e4988fc53f2e326268a8a1376cc5a37645e70d9836aa2585e6a19930e49893ea2ff94328b5943a31898460a391ca3f294223bc942e2f68fcd6ddcbd292045e70da85e650887fe50ca56689ca85d5e9cbda9db512f2f48c5a3be8fce1f4912d491cbda6dd45e70daa896a2e98462ff86ea098944650e85e63168efa5e9924650968bb0d9836a4fa44eb17e84e9a2dc0660e9596b5dd97462809759097c33209754b765a81b252d64fb3be912d491d24644b61d3252a4f92a9e1d22a9685fa179439a2cc0d6077688f280a88e8f468af947818da2ae4a639ea8a72cc8c2e30c8afe2ee908d8f4cb168f468a331697a5a27cbfe3206897959a895a26d6221a89419a25e89ea268fa23d696c62058efea25689f5dda89b0da941e3e88f5a0da94423be8816a25c8ae83b685f2f4942ea179421566c7fe205882e566598b2449989a23e83aa236893280a88d664d992201987da23cbd23158b55a22dc6e6c581f674b4a2f3e68a2d254cf96254a3e9a21cd3228352d32f692d1a20c9be851687f64e8afd93acc5e22ca4e9565c1ae5654f4b3d28f2e33b687b280a109565c1b256568632a681b2a1868774c4922690068732cca24955dcbd255d5b0b3a08b054bcc5a61688e0a6c252d32d5924236592024b492f1a1bce022a9686b2c68abda19c8f28c968632c68add900cb222a6a401a17cf729db6433256a431a16cbe647268572fd8a2a2ca8a8965cc8222029971a14cbe6947a7fd924cb2a28a8bf69249ffd04ecf962598139a13cf96423684b4949111a11cef29cd4ddb09b8dd9a10c8fe46e4fcf3dc87fe3f3683f2a68b659ebcc5e9eb67a70dd80ba1064fd7401a7a63f551bb3ff8c5e46e683b4899241a0dccc633a8f55a0cc09a9f4682f83b876a7b95deb77a9ece8278746780682b0fa8429a09ccd23398f9e9e4682303081dd558c94204e540755880f2501681f37b851da06ca12283a2ee0248d2613168173a5908da04e57a283680f02883d9a02c0a29f565bb96e878da01c14e0776803107842203783e99ffcbe6472a30e9b967fb29d92ae28567eb05b851d303cdee1464acb0e0838a1684ac32b08c0e2b25e0b9fa9e0982ac73e82a602380c873e808539b29c93995e9cbd25e967f734d83d99fcc0c204963373fea33509fc93a09f67ef32e8cda3d467eb0bd82fe6a767e70bd9e219f8c09e52e673b3e590998cde73a8c95e0b8cd9e09495cc7649567df39381b62b867db37b85119f5cd360f767d334f83d99f3cd2e3d45d7307a9d719f2d00641867c713b86759f0c4ee19b67bf24ba1ed276c93a27651bb9eb88a613391b99ebcffe9eb62072eaa2059eec92e27767979e5a01146ed1ba21867b7241a2199ecc93a277440f19e840e19d67af229a4e99eac92e8e167a78af90612b1ce0e05d8ac59e8c41235e63ef3dca3ed9e7c4969e6c0ca04b66e30e08789) (ReplayFast.packedGroup 6 0xaa8c2ce0c5a9ba99842cb0b28315aa7cf823668fed38ece3a19d66fb9be878daa6cf3a914638b022a389aa5c14e8706a932809669a40c06aa405f733988e057d5df721199f554a5dd9a6b4516739f896e45992964256a8f1b2a731aa2cc328886a877d69d2617a9fa12a5ca022a563e30298a114a5cc4a4a54b2f2cba3e1aa0d56e0ae9545a9fcd223d4aa7b3338dcd521c3625216a770d89439a75cc56a756a7395ba5960d26a6f0d89415a9acc3209f6a670d897b9343cab23436a630db94154b8cc6a40192e1a97cb326436a5ba4a81e9568d5a238395ad986cb023a36617349a3a18b3cd52115a2cd18cc63299262473548d8a985a24543ecd562b481be39591da43e51f321287210ddc45a3548a4a342a61a0dd4c9f0928c9d0fdc0ba354845a0fd50df47c90de0406a57040aa53437925e3626a4f3549d759cac08e9ca6a4b2ee8fdd536caae08994d9a91ccda3d86a435d4817650e6a3f50f81765d56a3b3368e3da8dd3ea05d9529a8ce2ae2de6a2f18ba8b1a8acbf62caa2928f86a1ba8692718e5e3aa312a3952b0c1763838ac1a89ca262c78ae58ccce4e8cc4ac72a68ac592ecefa3dba4b920ecbfe20e6a2325584e5a87d00a8de6a1b48d921a8f4487721c887563dcc6663d6a17021812aa84c0360636a0f2c7a351421ce4e4216a0b3dfa38d465c2864656a070c1a04a2a0a60592acbda3bea4a9a80c1160c469ff2408e4e400908564bc2c664b680f34fa80d22fcf7e22f698b0e383861f3690333fa9018adc32e407895e2215e5b3558dde17ba98943ae26e8b7a24632890e9760dd82796845a6db5d830e484726db5d778ad83f153ddd826a08a4a75d511b3168efa53d4c1340a85e52bad11a489911631d8a2606e8c122ba692f1a4a92da7ee4da1689661a73c6f624892d6a738879a7de28e37b87be14659e313184c20ee84028dd4153054818d60dc03e01281e55fcd8365fc488f0e3838a223583f0b1834d0d1c8f62f681b20c8a5420d1583b60d97ed5fcd9e25fc583760e983e3c2983560ecefe3c098394f3ccda1c853c74f393c5a7cc20607e9a51a7bca4a05f59e33be97e9660c2ca4a84aa72a98c4d530c54a79a54bf52f94c250e485321499e26768f0a66068b7345a8b5a7ac3860e28671a79da760879ba1530cefa53042e38be82ce438808a3e18bfe888a3ce4be8c2a0b864df0eaa31a95f908d79dde76938a4de7e85e777a69efe14c9e75a78e0f27c2843a7e369df00a8721a0bc92a24d87217aedeba3ee8fb28585ebb85e8fb68595d9b11a845279552677669266a0b474b1db9eb91d0c74282947371d287361d89ebd1d2dece1d2a09da76c4a647969d72c8a35b280a359923ce2e92363133028f7e0b198e230a8c3230d8bc68eea3120d3636b0b1a749447ce4e06da36a41d506b4018c66a44906241a8f2e8af911da74cf861f568eb045828a0eea8e9a73c78e275e27a27569cb24886f621e92d618689d591ecf8624882ce1f58c0a48fa2fe348a479a71c49a61d69c324f984da6fd006a059061a58e9620d669bb24c984da6dc27ea6ccc3263865df2cca97d217c6e2217a1dd905e2be3a692e541fc6c60ffa41641f84c18b2ce369cf51236c78c4a8ea4c1731d922248a924e4488c1564bcbfe977a9092bbcbfe0b78f9625aa3aa8b2a90a1348c3e3208bc62bb992da6bcc66a6acc8a3ac89e99ffcc624aba7fd575cd1e3f854df14589261464d1334490e951cc64635990e5501d40651c80f603a94dd501d40657569a72aa8a4627b697f2ff8c8d9f8cad22c9665b349a7e128bc2ce3018a2d006c01a10a80de2f160bf29fa97d7b1e65a0e954af0868ad252b4a5b2ce8a59179d0ae1795dfb00d802604b474f1d3a0bea68876e1ce9df91d3e9a67b19f061d39ebd7b1c73e1dc9ec5a69dd96767874276c69a382f9dee1d29e2982fc7761da874682f699f2b494e996dc0360098125962e58a96d85721519bd9a66cd161dd807a0e9699705287ba06f90f645a699334083a5327c7a6327698f454916ea62c3f20038379a61e55a9558a89a60cc4a0d7697f3498dcda5ece823b163f30c3a3f20c167fb0c1a7fa8925f6310f84627d85ecba5ea97e76d873e7b2697f1da873a77f697b7c29e2e1d1a0c1064c04e00c8191062c04a06261cb1e0a1c93d5cd223f68f55a5dc03a01181e5095c71246482560c269730938339a5bc3223ffa94a2a6a849a5ac3820e184b1a59c162147638713184b6032842d329c95e0cba38687b8bc297c835d327e26e327a64232984e1977e5de0d451af0b18f7e46b6963302a5df0c5830e030808a977695f023a95b34a83d9a55c16214369532d28b3e0a9694f3b88715a52c3220ae88f60d1680f1e1a80da51c0b601881f603f694333f837627b91ea45065d7030812a909c0260795baf9759bad37ccdf2909693f03ca93b2c88011991c446991693737f8519829e9367b1a0be1d4a0a5a4de9367c1872e83b69371ca873a7b9693324d89dda4bc3e618559733e08f7a)) (q (ReplayFast.packedGroup 6 0x3fb8bc20d3983627a86d23a98eb25948196a55a71a381a58a9658d3e0f5803245155572feaa9e8888c3624d893e47d8dc21b584c22f0842e035834d296c93e89c8bfa8c28b322c4a56624da3c63f88fe635f8f6a296958655580ee6174a5b54496865a4969e5a682b62f78a59561c0ea03c9591560d6aa55f969d432da02432557f428a4b955ed57a78082fe6a5557b0bd82f26c955732ff831555bc9aa240965d551d312489a3d1523c5fe2eb91cd2bad67a2ba948e2308c6609f98f2ab0966293c85fe55182b29598bae2f291ce929950e59c966e59f965e0ad8b3a31b8a268fda1dd551cf763dc9929523d48e5964aeb59e98f257a8aea50554a310ea03d527cf2ea87549b258992d523d67a31998e252354973aca711523d48e5435493280a079523d48ea9b95e9523ea62a4c9661521cf8647d547f3e1a3c9512c0260f753f33e3870a1f5524f0a38b7947dcbfa8f251173d0a8593efd2fe2838d263f8431b0b181220c64fab528836a5f04b5f076a2e92bac3625434ae72cc8c8d09fc27e0ace272599427f2b98c660ac827e59f90a259e4ae72b9a4a659b4ae728982b22f6827e2ba8b5e5058b1e03b8a5647d921a0d88faa59895eaa70965206d8ae62b78e4e2a699153ead4160db8b5f09f950e59f82b242898f259e4aeb9598ae90acc2b259d88c22fe92faaae8b5e5988c868c2a9c230d8b122cc9652431966a599967a59b965a3fea5213e9cf76243a345352c1369758dc28ef834d2d7d0a659e42b359d95ea59a82b250545dbaad8fe10acc3624be96660aca30a2cc966d0aceaba31c8a262a6a40248792220da966295982b2a3496710aceaba31c950e59788c2959a47a59c965a2ce8bce3dd82ba493427fa6f827e59885da42b967909fc2b2a2a827d0accb5e89c948d09fcb5e93c944a28f8b5e09fa4f20ac98e29598c3250e949217098c228081ea51f9d3d0accd4a31d8a261768bda2d7a9be959949e4fc943a52482b22ce8c563be8106a248fa68974d4b5258b5f176827e93c8b5e89ca8aa3528bda3ef8e7e59481ea4458faa2d7a8aa3ef8e7e93c827e89c8d4a1768bda59481ea445947e3908b1e75083623a5a566561aaca751511739097b25518a262c781b603b8ae67509a7a4888e968d591fe5eb9d466e98ab6a194fbf2d7a8aa35285da93ca9be7c88fbe5ef97b25e8954631b8a263dc82b62f6a5665ed97ae2ce8efa443d24a48da8913efdf229ef85da2d7a8aa3528bda93c8faa06c836255b9572aa08f72950a9493eac3625604d4b93c8b5e89c97aa0d895792d7c27e93c98e2959a97e89c8c322cc85c2630966657a81ea51f9d3e2baea9259c45db41baaba59d45c38f8a34e0c1427f09fa9be1b5961e959a2721708fba3ec88061769f2255f98de63598ca633990263445db09f86d658785c2201a4f241baaba3a9a97e322aa6a52145c389c86ca59486d6587a4f241baaba5ee949a641991203c81ae2c885c23a98e7aa5f81ea04d9a81170d06eaaea5666488b3a93c97ba31da9be64999f2644a7be7c8957e63b98daa5b991d09fc27e170a4f241baaba5eea7be63b8322a6f99263ff8c767c898da959957e9cc992264499f264796522ce8a9a06e9d69170c5da3ec8fba09f9f229efa4f217098e2959a27255f8c32314908e812a3b20988aea63298d663381066344aeb03985baa5f8b123ef8fb23ee96722d79236490910e4808aea6b58d4aa974aeb5ea98e651fa949170cfbe3ea9f229efa4f241baaba89ca48631d957e5218aea0ae880a06e957a55ca94a28991164938b3a1705487521956d55fe8a69294aeb634880a560427f390827e39e8e7e594957e3ef8fb23ea8fba93ca9be95989e689c88ca24b893a2ba98fe643991a6348a022028806560961ea5fa81a3a7a0712bad58a63e97ae63398ea06e82ba2baa949562d58a56397be5ed97aa640cc5e041558f2a68c6e06e82ba563990a64098e63178b3a3ff832275ae84aa52558f2898c168f4558b632a88e635557f93c906eaae97ba64781ba279a272232892e24e990664498ee6368a262c583220aea455176e732594427f93c906eaae8e7a39f81ea09fa566a5fa2723a7819659d85da51f95e9176cfba1769bb24bf822a75e948e50e8a02524427f93c8e7a390a9be41baaba89c827e279893a55fa485176cfba3ec9d8d09fc27e170e566561427f93c906eaae827ea99949909fce7e594a4f239e81ea41baaba3ee880a5218f9609f893a9378c323228e9e17085c61769ff9170dd6a1709d1d521d486921557fab1958e562957a55f95823bea88dab2e9be41baaba563958a55e957e560902ea2369bf17f8baa319a9be3226ac759d880a52164875eea4865516ac363c9416aafc36e54369170e1838212d65eb2cca30920ce5ea20ca915041cbce2808b162898105aaecbfa8c28c8630c967e3dfa3ba3a78fedaade24aa16a7360299399aacc622a556aaf8f38dc21b199723888e6a3af6aab0b387da2488599872cee28726aa730c8e05) (ReplayFast.packedGroup 6 0x18c51ef6428a4647b92329f850fb181814243e54f327aa036a7e54b752d81ae53c59273bea891648ca4a6dc591f17ea99552bc5e252b591b01aa941629cc5a629579b01897992b1cc5e2b141073158105645d01a7dc59132f9a7fd643cf96937590b342a9a5641c552a48559311a9591640d0a28d94f573b78f55194c652a3f58ff319a4a55efc9fa5ef58eb164a6f5639c59e96758db05ba86d380c16e38051bf46f8109103e9ea10358a72f498a54a9d0ae4a958d3428a335633d0ae92558c3315a3415efe8ee04257bb319a4fd5ebcc62a1457ab23c998941dd076528d2baa8953e7021a39d4f8d0228ed463303286314f6c09e9b4a52a9034663198a60d4f0deea7b68fae7b953bf0e59ab67b6845a79453bb779a0994dfd3ba4dfa91a11184567a953bb4ee9f56117846e7d753bb7949e4e11e9e5d4dfc43611094a14d9ccbaa91534f0e2802601381620b653470f483ce32e8026146533ba55850e0ca83552b1cb1a2b1524f301811a0c24b43195a621179d6260f996ad0d6c6ba657410b4ce810a2d0835a4df85e696f93764e48fa200c8ce6015804e33080425ee924e3d48a525ef934e3dc82ba443a2724db510f2f48b3a31b8a26443524f27c8ef23bf8efa4d1924e4e145e74d9933a2d0835a17993914eddbce6f1854e6ef533b9c88b41466cc66404a4fd2d0c10a4ce832e466804e01093662d0a509466d19a63353af3ac8c8d4d5d0a24f6519b4ce835a3e882c604293562ff91994d5d33a62a81094cacc366384b732db87862dc519b26aa825410d04246652838e390432f092810d6c35a4ce932a4e2904230d8c32042a5be00c8cde013a6f290ba706145a30a27a97ae2228eb68728fe14cdcb128c2532b8889389410d8ea4d9410b0429355386cc5a22b8e190d6c35a042935663098cd0d6d38a4d98e2a93c80322fe98d25ea810a4df8ce601580424f893ba4ca93c24eb87224ed93be0d68bce4cd812a41053e301380420a5892a61381e54ccc47a11b9aad334c6be9f1435b9bc8cd20d653233dfa4210a5c32e942410b0a5810a4e24b43a7081e5042cb42959a2724dd93866388c36a5fa56663c937e2a68b1204282964f9933a4db939263999012f8d0a24f84b434cc8b4200c804204a937e2f89376410e56600c804e06389f201580424db8a524c88a022c580ee69881fa2b74503643a4f9042d90a64193660a585022fd89f200c805627d804e0108b420428b3688a97ba3dc8a864e48a5235f889a3168bd23ff90ae3be9041140c5022d0c9f200c89f60108bf66368b3663f45032d089f6301a6ee4e5a22a4e485024dd590f1f49b75642c2964e259074d982964db990663c98cf6339331641d3764c8938a27c80424e4889a42b99029b997ba8d8933203b9b4d640d3924e289f23398cc24e18f522808efa86945039d7930a38490aa27c8032015804e010889a9dd8c5e140a84629458ff0498a8963ecf6e8d158ef9b9a4d69cd50434108e1289858db27c89f62fd8b36a36511325a9b1e0b7a981334d37e337804e3348042296893e06d8e4e3a381e610b9d3675287a6745474b9c6a58919fe0a619f874a1cd467f829875a1cd442b10a867d0d6c04e01082c6a7081e60d64b673028f8642faaa2aaa923d0a5d8da4d993764df82966388c364f998ee63ca6f24ce93920c88a9a31b8032015804e0108ffe2d991124c881b2a52810963be56600c8056013804229453e701380428c082c624f81e60d3429700c805601380420a58a5296f933a4df98da4d9a30a2c48bfa17f93764cc803201589f2013804293c97aa4f9810a4e588fa634932204a936e28080ee9488a5a6d458db636933a63ac36a4c858e73178b3a2808bce49598df48192362ae902e2d558db633937e6369331386cf0a38658db9bc98da0b18032015804e01088c24e5939204298d2888a30a9b693764db8c362c493122a68a260d3922688d53e74008ffe4f958db0b1a745635d202a1958d32cda47d633c36e4c8429727c8032015a6e69cd8f420a557b73e197b5376cbd622b8dd9632d03a2ae58c30b1804e010a77a079a749617cf4249357c32fc8b715efc032015a756a7382a55eecc629cb524f2fc924d5edcbfa9e457b312aa95d5ebcc0a9018bc20c1a30a27a8feea8184ae8fc57ab3e182de9e457a306c996d397cc369c94e5b3968ca2397567b7248fba7384d0738c8d05439c62e4394c7f3198c7d43ecdd643e55931d8a8b5000c23a2938001563cd3ea3c558b6bf95870849a7d560c14e94ca515555d6925a58a025a74d4b008a4252e7c0c277e81e5296e27229682c6638a4062ff8c360c5834e030a70a9994adf2898a022a6a8666bd8add296e56689c893624f894629688c217f8c669298bca50695125a896aa5a196925a5969e93d969a31c82b603b8a022ce8a262e7a865296c93e506a56624d893e25188ca29695125a996a25a18be22029581296e30a2968eb627a4a5b24fa2728888c362fea30a2cc8d4a5558a5aaa78c3230b892a))) (q (q (ReplayFast.packedGroup 6 0x808e022873854e1569c09808dcb67c285528195dcf3a0810a9b2405300b80520a6a6e176fcc6ea0f5c3f76f9c3e7735dbf8089c3f70f87561cca02570fddd21ca9dc967ccc4228ca255155c55676f9c3e14b99f170fddbe7fa855a70f5dbf157856214c9c29066c04606645d31749f4d6a4cd2a34da54d65ccc0aaa786a665ca92542fc03a00882a5166cc0a48f82ce42f859aa7442db07482d9530d4c20bc82f66ba54c36a482fe76f452714994c186bc50ea559c6705a834d707c08e12383cd512c5121438cba5125bdf3e198be1f7425b0968339530dc666f7856e5305bdf6f7853e707419b00a8199357cd5e3735e2b009a57177ccd3e9065da37689e2a77c5da31cb8732768612b02383cd829c9362795d2b1a0823e08294753a2ce8a3e49d2979bca729b74ee73b982ce4b586f69fa579b4369799785c3ea998585b0119e6d5e4e5660a94eeb21e8eea22147638359eee5e487621d7a12a1669e155e4e0d67bb872e82b55434caa3014fbd3ee82995414fbd79282993ed5e4c362542578b5e4978a61660a757983625044eef1c18eed80fe03e11a84767a9603f80f84627b6609b06da3317fec2c6a58a3017eccbfe8eb5f730b18309719c5267aa9fb214e9c657d7c51638085120cd8c4d7d5d62a20a96ed56ed96288f88261fd95b937ccbb637c5f2324a89dd4b2e7364b2a8597b0c6560308af2783c1620795963658955e88f9565658d96261a880a62159631fea23e61c58273a88ea62a457cf60988ee23c97cd609d96223a98250fec0fa0fea62d779cd0211ca1c50decdde17b837975bc45a17b91a3018a7a5194c38a194a2d9456cbaa22e501b405901a456a519440db4a6d3902e6d04fab405901a440a5193bfe39e008a515251cfaa6b4493b959829d23fc0268d747177798c32638871688895351c5dde6407871630c98e2547951693c950625190063e88efe468951a24e813aa2a95124fa81ea37d88fe75ba5663d647171c59de6a6c9521779ea8a77987165ada4f257c83625075de7779a4f2401a5663d682e60a79e0e7b088225835ec3208aa75783d6120d8943d779c9461c590064078c325be88a295882e60a79de63c0c26e5c94823208826e3c09e0d3f6cfda48f5e4f06d96a5251d0062518716277972d251d006a6c953a1c5972e25196160d8944178ac75e7b05de73d6885278a559b00a812d1c5d0061c596cea6c901e1c59de622f9e4e42b959a83c5e4f1c58c3288896c9779cc4a8eaaa8a1c596ca30495f175dccf63758d869a48e516f1c0be35485d275d4fdb3488fed376c73278b47173f688ae6f1901e3f6aa8a3769016312a3aa1c5970e79396ed6f1d0ae205a0f1376ea8a3f68ff630c98e29598dda304836654d4ddb584950658390ae3764fab3ea9f7d62bc0a2a5653237d6860681750e334d8d2e1d04fdb407900633e90165c48fda1c596f21f99de53f6d0063128c328ea96160d998e254e4fab11c9e5533ec8925c448bf22696b1177c5de22f82ce5ff97b65268faa25998ad22fc98633e8f7e4c888be888896e30ca2d533ed67e177ccfa5879bc63bc8aea09f948647d92fa3da965a59a9666239a32231785de4c288ae36596565178f4259c4cfb7c88c0aaa792fa10c9bc62ba827e95998e28c290e20c58c2a30b8c322cca4d6022a666042803a00f998203282a64518fda39a8cfaa7893ae2268e06142965d7c8c27e2f0a6068c28eb680d5bc7505836a0ac8a3e6f1a31257a5bc70daa3c67c89bc6a8895e96f1caea6f1a8de58787f62ba827e59f88e617ca3217c8d65a7b9cc0a48f5e5f0da95e9793c7e62269de71b8a09d76cc9568f05d8f193a955618c646a55578b61889125e243ef17583ed626c1fe61bc5e21ab579761b989a2449795281c1fe2815d7b1759d7974dd65a59f891257a54f31139d35173c5ce99145a3168827e53c4cfb12d937e5874b273538cfa11e8b2575ec4461e983ef35583ed75ac4461e983ed752c47a1aa5d3f172a63d74dcd52a475d17024a6cd724c5d6a2e591b29299196f6cc2a2e8a45d6f1c89a5975b730bf97996d8cc2a2e88c852c9cfb636149ef2e88c4d21fc9ee21f8b2547bc20e47b50fb08090f947bcaaa47b5af7355a6366b5e8c23955a832b49a7b98d914e43d81bd67cc52a72a455715599f2707854671459f315c854a7e845577199fb2150a059149c526154856214b9e85149c5566ff852670f455714c85566f659df148a4d61d24b6f8bba80e2db598b353806611c8a4e944a1c565bcb22226a131657c3c616c545f2f3945d64acc2e2bf590b6429cca8668ab286854db29194d9642d90a86b8aae73c590b2aa8ab673654ff05881dd499cb226d8497353e90a653f486f25ca84e25f4743499886e9809d9e1d89e291cdd9be28099dd19fc67e1cda0a519fc74219f486f499a6021d4875a76c43cb37785ee98b83ca0de486b21b886943ec0be43e523348c8e021b68b062cb80c2058a95604da766077523397c86269718e0287c9df918cc496) (ReplayFast.packedGroup 6 0x3f6cf863f65de7316a371327c732327557f2f4957d408c0667794eef4088eed641cd0264157270d197254e6c09e4e663af39b8e6239e810a33b59e3a5a99e18dde8968dd41ef31c81ed140d0ae140485f23e885d8dcd0ae93e4c9f1148c9d8d8c5fa99a5d830399d818d4cb1692a57f33e897f18b5cc622f985b61698156a2b4f9b3e6a2d538eddcea358e390fac3ea7aa62f32cd8a8d8b5cbba3e3a371880cad26bdc6066bd4c173059239659c1fe6a3582b4c198ed5ffcf8a8b557d325b8e854a6d9665f481b660a488f4a6888d0d7c2de3e5896a6c7a396312a75a0d746d339386d1166ce6613f859948eca9a5ff51bf3908ec5415e4163ac91bd406c9f627ea3613a1d01a3a14c6b3cd8b7631a923a404a2f2415585f89597b93facc0a3d0828e61783068128fe938eddce38e5db313ba2015ffcb168d457b70b197b65ff94996c2cb32076a2926c251972fb8f42465519b3939199223c32e255888e76c4feb9738fe9551ce4e551a5ed8eacb02042466b0e1838a19a637f2a78c812b7cbce2c58add8d1cc323204c6f31ba3d98c1d1c698762833e08f7a34142af0aba77987fc32e255a1fd430c96243062772898b16486a305811cbfe9c082ce3e5a04625a992d880e76e9f061132898b1689d5ffb0a2aa0175cc51600983d56b6cf9625a9ad9719e2da81953234c89d254e1d09a4258bc2a6053838e3895e2f09851475c08677e818d46ed22e2d09c65466c1b6a4b4fa7169a35616b4a3b00e82c228e4ee7169a83216b403f00f802e04aa2012e3cc3e0d34a9f30d834d296c96e55049e790281d6016492f40a919a2ba491b9e099011b4c1b6a8943471b483465838b8e9d9970a4e193827fe893646b977a5ba8f76400892d1b4cb8e24697722e38346583a7665c28ffe1b496ea3dc892f2e38346583a7665d4a4f289c977a9a29542a5f973e2968b328d19761246d8f25dd46d32e38346583938647543472e398f20d1459b2a78e050d1cb8e5d497760d1859a246a47a5de96ea3fea27297aa42e5cf97623e9969d166c59a0d197765dc90a29ee9779166c59a5ba97761b4977a4ea9312489943a2e3975289ca97e8ef973d1b4c59a5ba834650e833e24ba4369ef969e39e9d71166c3462e38ee6279434750e97525c2834616696ea89ca5ea5cf976206ca4028dfa949166d70a0d1859a2e3434750e97765dc86d25ba82ba3dc91ba428977a89ca8aa5cf83465d851bb5dd86d25ba88f60c897528449752aa3a70646e46d35dc97762e386d2428a9b65de46d35d497761b4a1138eb930a384a7ae9c196711b4c3225dd975204e86d25a7a84259c51bb5a791ba59c58fb3e387d5279e2722ff89229d589e68f7948f1b5808a8a0812d494e55216950c79bc9ff92e3d7528eaa4f25dea2725cf8b8e0cb948e0a589aa473977606896ea2eb8ffa3218c8e30c8b122cc943a5d88a9a3e9a3525a7921e928920a2b196712e3e3aa89c973e93c977a5d4970a400a3c25a789022e3977623098fe63e4b8f5d4a3aa89c973e93c977a50e8b2254c8c5e2e397622cca4a697a8c365dc90c642896ea202a1112e3d7528eaa2725cfa4f25de970a400a3c25a7890250e8b2231c8a9a06d8fa68d1a3525ba8b8e48790c60c7925163ed77263e97618f0e9c28eae3aa58363bf9008b325d863bb053a53207863b7008aa118eccb2a3234c473108afd276cb2200246d31b489d9310cc423118881528cfe23de8f6146de9fe39381b65284ee7a7289223b94fab3ea91b5475c936a6291d58eae3aa50e63af5dea7b65dc63ab0d895318ace0f278b8dda1d9a2b285e459b8bf8dc2302aa9e166636725a8faa6c74b671c5a3b9166cb661664e8f34a8d3e3fa4d6b37e8d6a3a363632c381093f1d03a3f160ff0768109407c8de83f4df3407832e257a38e37ca1ed485c2ce9e351d72ffa3de475808a9d54b732b1921693a4b6f2dc8b6d7cadf2a8d89efa15c9bf98d8c56a15b9ca57cadcde7ca8566856633363688692dce2ee2dc4b7f24581ba8cc4b6f9528b6e9f48b7d7dccbfe7dc635f22f96b58d5c09aa564cfb22b8cf922fc8be5b360a31109f693c0cf025485f0772da1721529ff51a9c6a60d245eb7f285ea74e555b7c188121f995597c1d86a1fb955d781de067b487468285eb330d888971adeb271a854e1549cb171adc6a8185eb37c19eb21569c05830dd921dc9eb177fccbea9e4ddb77f872a3765dff830875677f62f338ba5e647180a68bca40d8d0c0ba354a5058cdcba62ea8d797e9e04e71685427e963233ee9fc9898c49289862db8b69ff61569c498b6c52e14a9cb5898cd669205eab773866d7a1d0f64624c933248c963955e7727d89fa2bf810965fde7665f9eaa14a855e7a15eab7aa854679a597f79da4e215a997d4a7d29e8989c4e1579c89898c572156a0414a7e03271d856283947031c0929d211c156211a25fa4d90614e9c1564e9623f055851988de1ce2bf61f32e9aa49873e5f23a08e022c0545f315945d872e7da8c69061)) (q (ReplayFast.packedGroup 6 0x72c675b9d69afe714822681462bf8af92e5575cd2e5755efb7be9ca614e9fe57f6deee7f6853a72667a715b9cb59c6e71a815a0321209afd119c4667a69afe11ca0559bce6f29e99afda2bc4922a0808e9e668a79669ca520dccb632e8836109686fa1ba0e528bc08e032a6ba28b812da26c482839689311ba0e5908d982908688f1818dd690152931759292724686f0be9e21562cc4e21a816a48b55875619589a16c0ba90167a79e9a051561d5860819d25981c8c62f0a60596bdfe296b9ca16dcd0da6dc685308ea14d3bfc63e2bc8efd4a8c0c64a845bf16faa8543ed0fa74e684b53480f266f67279c99afe114a0319c9c44a9c9673b02ea7399ace6b26ea820669768479caa69a9f16843114a0e5a0fdc1271d845269764b30f483ce32ea4b1a0cc4821169f699f8c23a69767c734f8fe19efdaee6d0854a697419f912a7be067a7be9f15d9b10ea0e514fdfca839853e7b3529776692967da5d9b9f8843e7669ecd9f8daba10e9b259f4e7d29f8a0e210e9ef97afc0d69455def77ba1362939b3577bca422919b3d17ac5ea7da47331cb9ebe1cc9d9d1cbc72e1d79ded9f8e7e29f46827a099efa6ae84827b36827a09846a11b9b3da09e0e211c9b259f8c4561109ecd9acc1fa0879a7d97ed936831a6b1107c4221078cb600883d5943cd523408d86943a5f9251e7e2251681b7569baa15b9d099ffc56e72666b7107842200da6b59fed08ea41a3199fae1ee8c690959f8e7e2110845a6ae57d752d97d59f8defa6cf843e7df67d37df9e5611b9f699f1e93642567c38539ef615b9ca1986cbe62db550354090ae4299781540d77e42a978525ce61a25c90ae42a950133dc14207d8cf59ebcd5236164239089c519e9c20e749678f54f80ee5d267830e0a3051a3e78ea2686961a394119d6e7829d6679393aa88d9e3d68e58c869250a678793a972d90ae5663d7451314885118e3cb2290a590f39e810a39b8e624c986523ea483700d851520cd90e20d45d339e810a39b8e628eb932646a8b4620c45c707aa38e2d045bf1719d1a16f9d11171c5c6174678308f8222728661b53594d242894cd20fcb4237e883e9865d337429d321d19cf99bce6f26ce821a69f638712d8d6e8e166bb023a6b99cbd5ee9489419901cd569014f1b078a72e3c6677b2ed8c3a423673b01880fd259c9669ce641f2e98baa35ea41d9bdc1629bd5dbb7e29f7a2d49db929ce2e229ca2499dbdca28538ab684c675b697823200459836609a5e07f9a7d9d2ca46850598308282226ea4c0b04b813630299819d1cbfa3fb6733375a2019cbc0d207867271119b25905dd1a757a41674467238b79e599c6e71a6cf8476838671b11f847a6c9558708d9585119c4666ae847e7be446711984626cf4243090a14d9c0cd4e3559f7d62cd8b21aa4a1728f8a159bdc646a2c66f308f820a7545ad73559ad698b66ef08286ad9b2c3a284e6693019a29a44d90da02ea63308ea631912c62637ea44906fc0b608381bd912c57e912668b12b8d66186a661127c49e51c6687111a0f199ac0ca127a6454aae2e24aa9305999ca728bb6647021a68598fc5be3548d8a497a98d61bc20a61b6623a94a945165cd36165a729987c442983d0ea44983a105fc2262ab817d33dccf62ada9ed8e8cd328e8660350b8a0250e65d7a5f8135973d41254280ee58d65c750c963a03c9735633cb3207858475298d91602d80a61199c11f4c7d263365bf365945d967c21e6d3653394c9531962cb5250165730878add23ec96e93948cf23e88ce5c588e65b548fb5be973223e96d9958c36e54f64fb06d97218f2e4fa8ece3b223488ee5c563b35a288da5aa5953851a3ca72d555f2fda3b12a7c2c62a74dff37fa9654fdd3f657080f255754cb958995206b81ba5326563513981206d97c9953d64655f9649950d75a55f975594cd53654f957e54e652b948943606e9419948c1ae06c9699946d6065808a02583651328096fd942d75e2809749941c53a72d48d723596fa241973193fd44605d975d93ed68e5be89025cc64eb5ca8efa5c964e30d8953549dd27657f940e0db950549dd27650a83664fa64df4d38c0d92ee6e62f98c629fe64ab71d9ece14e9fc9928dc76927dece15ba0e5799c44a799649784a83ce0288305921ccbea8e64837bf872e82d587f7c09cae14e9fed5e8ce0e73c54c706b97a1518d87e51880f6531587f03b80ea61f5913883991191fc902551647b3938b1a06da785431c936a6290c5917c1b648e6457959834590de0321549ecd909c2821bea29d908dafe07d9d25905cdde02e8d5617ba4070fca8c239463f33eda0558f6e40e16d579b5e691358f2cab685c63c30989f7183fc962a62a0fd8efe19a8f59cd98e2e34e8f89f7183fe90a83f992d8dcc4067aa4a9f2a798e1644e49e221583b8e2991123fcbe6318a51e06388fe5eb57f3027818d140cc5a140485f400885d485d7f260e4aa379d8aa133ecf8648548bf33e88bd56ec98656e51ef01a91ed) (ReplayFast.packedGroup 6 0xc69675431ce4e06d827e43182b22c7907609f836257a90c62e58f76826956e59650c73fe8ae90c6d41606d827e7ad96629d991ae431965e59f965a4008e4e3dda1de41d931259991760c6919a5875eb77ad94157d8cb964475eb709f8aea0ac8a3e2c78a268c4967e23b8ffa826488f141888d784e56659c5d970d1966114cc55e14c9fe67fc8fb67f25d83115a7ad750c89e22a96f96dbdb6e07f821a7205b6f75082326e9589f7609b6e6279abd245d68e5cc891657f5d0f7659b9615c9d0d765c56a1599bb56f0dbc22d49c316b6c57282559f35309e0a15195793c2cefa3c296c92dedbae9ab997d1cbc77e2de472b77a872e1d5872a76559139cba52206d96095efcb325ef99f1406e0323eea055376d01a3769911243c90e91e5967a22996608282226ee5a8f0d89515623c67e464874136acdaa623591382a9e11528d4a23fb58d33be98d1628e20e1ac805a220870e64442cb04382c9500cf7a370a9168a0907a3af83b619784b5369c79a094878d300cf823008da5198dada254866262851cb3db8efa472a3254ffccba0eda7151a4db160849a8d121c3e61a484854fee8f658f41074fe940204193fd799c04a00b818e2b25b8b5aa83e65bd5b7740d9b8910dc4366dd9f627995ae309497916b2cbf64d244376dd9aca10d9ae16dddb167d89eb540fe54e59349133db8ffa4288efa40f9b751ecc2ba24487b24ea69cb1e6a9ca1e44b7b1dea2ee2de69cb1deaa31566cc321eb43c7158a05102cc5b616b83c602c403b00e9599166cd06166a9c99bac5220656113a86a6ea8445a030e39a01494d25216d4b8f99b8b8ea0069d369c9c961209ce5a73c38e331838233a8f521e369cb0ed8ced421cf7624390858f6e2ee8f6690f25da12d918c94e9186383257a381918c32e44f98a21bda46163ec6fe63e671738ca71573ddc963ed9cf59aedeba83c6383410a3828ad661b329a9c98d6cc568d6650f110a50d05fca4605f5d773539d754a3cb164a350bb20990b9567e90e56752ef42892ed067c57e0675027318a6191cbc7521cb4833192883129cca728bb459b40985997afc62e7af4f233de8f218acc48e9ae4e3b58786d6598466b19a8e39194cdfa194501b1c9a2b1103d01a1034a3b2d28a398d0c45a8d0519b2439199468c45a4685bc71139bc5074c1da04281d1904d0269045ddf1ff965935bcd6e3b257cb23697c936ecf3e36e5157777a0762d4a091279c2c68a7924e2794487201924636080f24b7915612169cb95fa1ae2f0a7f9067c15606769b70da95f1a6cc36e54b69630db95157d5dc6ea58a0954a3ca02315928d5eadf561fd87fe5914f7f3dfa2225eaa30a30c8e9e423627789d9205a69d52aa65d8f25d6698f8928345a62e95e97380f254969834aca8863b3481320495161f9951978fc26e78f4a972f38a952ddc2622dd8f01a5bcbce03c8a95a5ac17669c64bf317a4bd176cf4217659676599a716dadb6a69c8ab66e357a305d97a1a58cab681e48131fe88125ab695f0b980ea973695b3fe90025c4528f289928d92fca022f38f0a92f8b55a4cc36257a63ff649a35248d921a07e9239889d526280a3fe63f952d5fdc3225be57ab3dfa7454abd7f65ea51b73db91b504acc5aa4c40cf2f992ae04a80c6033a225878c36e54e59972efa1e1620d9962009881a52c36a50569470988839a50cf7607b597706c97f9567d59e65d50bb0b990ba200999d938d43e9389611994d6ce5df87f25bc647f400a47d993e64ea7ca9e5993c236084822a68f57cb24189025f263df088823e72e554f553891256d5afb6be822a08d9a59218d00221857ab5eaa64e6696293607891266857ab5eaa2916bedafa0879c4d8e0e5f20c942db0b482d98a4e6525fe606b8a4943d715cbfe8f75b0323c88e657d4e4b38398d132cc1fa2b74a973158a9531ccc723dda3829b6401f0078e4a32c52a781a9c560899b011f4cffa3db87d24a969333179751a49c21a08c9a3da48c2266e8691b42e9961a42e24a54c68ff23c95ed98cd57e98c62930da9611576d43e0db95352c2d5da2c259e753399ba2c899c5655d72250a8b1a5c755db2c18ba68a455676799955538d4e203a80f257654e353880f6502508342095654bbcc5a3be8bd24bb6633892943987ed0da98c5467519a1fa51b68f328f8dcd972c62e07aaa2e0598afd77bddee97268ef3eeaa3da36ccb6a3668df34d859e38f68db3328e3da2ecdee1628d3675c5d1b746853a7425aef6bb9a5d424daba6a587466c6508b2d1901642290919f8e8ba08ba7e1422d08a56268bb728821e6ce65cb8529b3a292a1316bbdaee14e9ab968ae5ca68aa8b9a35c0ce2a168d314b9ca1a30c5be5064f232fb8f223f763ab27d89fa8ea65cb9729ba9a2edd26080a0517d7cdee7d7a7d9972dc520869ca191dc03691d4eef1628d1e37b838a3708d9a471a5ca0f58cee45180263bb8c0d68ac23207f9d51689da2668a85526835f5f4049f5da2ddb3e114a0e1a2cdbce7278b52)))) (q (q (q (ReplayFast.packedGroup 6 0x556802600a905e0ce8de63d241073d98c6617f8baa3ad8ba69c1aa720418382107a48e3ac8ea64188d7a5564107a6b89de275a7060d2a59634fa6a6935a6960c18f4e0d183d63ce8ef2065893224da6be31992c6831a4a62f2957a9acaa36502a59a0414bcb0c1a7060658bca4b5de0a15194c12f2cf662c485fe2f2902a9c18196a69aa3688947cf1f3a2061de86e9275d802248913e27592d5600e706a9c57d389ba7212dfc1f62df427f0c8827d223cdfa33b403300c888d5f3c03262840b300c80b1500c032500459b00c8599073c03207349e700c89e50b6c0320b64eef00c8eed5f1c0328af567f00ca78159dc032907567300ca3053e6c0323e6566f00c97d131ac03231a466b00c866959ac032617566700ca281465c032465549b00c94991a9c0321a9566300c9971597c0328d951c700c91c5194c0321944fab00c8fa93a1c0323a14d0700c8d05596c03289352e300c92e1595c032aab565300c992d587c0326784f4b00c8f4941ac03241a55eb00ca37541ec03241e55b700ca8e53f5c0323f5556f00c99851acc0321ac555b00ca255451c032451428700c82854c9c0324c951ab00c91a9543c032883541700ca21133bc03233b405b00c80594f7ccea7fd9c4a1599e8d4f5ca9a5178a02383a33d4f4c2fe83953cb5d0957e5d153c731698d14eec52a9e5512f822912e81053a315c9ede79884526b1539715a93966cc843a6b7539711a843e7dd53934e4856a69b846a72253936919bd61149be54e2c4566f5537711b8442703536f4db846e828536f79584567b34cdf337a7c14d5e14a15c9ccd337ccde15a85726fd5353822a05615c9c614d0c6421094b7b8309e99207e7062de81951fac7ea207999d4b4c8b622a972d206c56a15c9be51d8d55a1fa880e20695b51d6d61638396051d4d7ca65398210abc7620ab875a1d49f11466c8b622a9889431cd2e8fa507757594a13ddcf7658c87ea5b64f7720387e658a4f635f3980938ec032aa78d0538dde8a1599c4133accea14da50533adf0a1509c09339cce67c29c0a15c9f41339cce69e9a171339c56a1599cf1337df261599cd1330c2f26f24be30bd82fe6904b7f29291a12b2dfae70e855a7f94aab38d8195294e4ce06549fb3e583860e3896a0b787e1224ceb216c45f342a889220585f29d749f70e2838e232887a2369351243d342243838e0e089f619f490f0e0838e4d0890e19f47331ca873127dccea331a83638a8f6127cc38a0e08aca9368195169c5a665f8195243ccea33188c290a48573dd890d1d2c0320e2a469064e56e0f3809a155410b404a319015c5667a0404f96e90caa7783d5010d6ee5c3a1de5e0403300ca8720424033064810aa2a8e3a4dd92d20428b3279d8e42a2a90c62df8032015804e010938a4db93764e58aaa294419341d88564f5a706065810a00c89fa33789f63308b3288d8e3e06485561d286d60f54857466885627c810a2cc9e763a08ce62df8cc241d8f52337804e4f2a706065851638fa17a807854686f49f3215810aa2a8b7e2f893dd215cce62df8cc241d8f52042803227e8cde27d89f2a2a8b324d5a7060658e3e88d8e0e805885685b852a0f586d682453572df93564f44aab64089a3268992527cd2d20428b323398b7e33090763d489f2337a1a686c8aaa86f8e3e9c193c54b4c10a2cc9e768ea89f2330a856924a5563a4990946bc8ee8c9519b41d8b7e00c805601380424e4938a3be8a5144bcfb682450c741d939116bc5ae719507763f810938ecb7e4e290aa4e549c77d593ba5d449bf38e89be271a0e538ee05a26da0412dfe5ea0424b5f8b281952baca426d645af8b69fbe71b455715585ae06548631c8879116cc5b21d28195177c5de5f1994a23c9945177c5de23a99ad177d80623b98010c6d11a26d957d0accefa4e842af7b4876e83e427f241886288641970ab941606596760ac9e122ba966a3168efa598827e2c88a024b48d8238e89e9065e5ea06542af06582aea2a967d0abcaea505831a59788da2268b5e59d85de0ab9651177c31a59788da2ba889a2d7967641b8986505827e16e8696177a90d2d7caea4469e11177d4861b6a0650c6c196a5295ea97a8aea59d9e120c68b5e594431b2f48c5a1f4965616e88ee9189dde55f4197505831a598819679742af177aabd065d66e0ac8a260c696622ba81965949166959967e59c8b3a2f3966a2df96763db8efa9dd910e0ab965d2dfcaea177a2225438c3631c90c2596431b0659652a708196594966e505aa8e0ac8a2657a81b22ba827e59f831a59d9e122f68b3a8fe86ca91c96590c6d67e0ac95ea261827e38aa9ba765965a74d8bce0aea941065c1965438b7e59f9416a4c941693ca8f9065cb7e59f85ba59b827e2ba81960c6a4f262a8aee59d9662597965a44b9e11065d66e50581b616e95ea07a836a505827e95982b2765819659aa5726ee4b7f59b94162df8b1e0ac4b7f2ba8ffa0ac9416431950e39381b609f8a2641d8b7e3db95ea) (ReplayFast.packedGroup 6 0x6ad84566a94c471888c46897a28237b8e8289f8d1e91662839ba9bad89fcb323b198fe38f625f076a1a62cca97e49d6257851a15672d94da6d352cf58592ce583624f2cc8bfe320a5568708c2ea1f624330ba4a57e5d44250f94464f19439311c6220588e822cc8c463b18c0f3038589311cb323a08622634864e13b850a7e58e3e31fa7624048c66a1c905e2e9a2423115f972cc8e821888ec574adcd21579c5d634cd3663444eb377814a13a5a1f05380d601659fb02e841a72455f31ac88894bbcd5a74a8011446d9fa3134d5b74aa925223cd5a2234503547911a54687fe3dc85029599531446cc1254188d242b92ee234889a54f91ae446931254c92268928b322cd952e54986d24fa52ef25a83aa84b889a54752cf2ff8efa2f48b4e42b882a10c940e4bb95f63dc8fce62985024b395fa3c3a6da586a8aa90c960a07a9912581a51a57b9a1e2c68b360f9a8027e552ef50390ae4bb961aa2a83aa04e81ea64495fa2269d654bbcc5a2f48f6e4bb957e1f4850222c88ee57c95fa6b795ed88fcb168665e0775096b222596b5060c22e0605cbb79f861e72e5da37689e0588dcd3e528413328f813121fca4201d8cfe2ab887d889d326a41509f46a909d6caca4a2909b2981fc45e6c360732a3a07e718a0725369b0d885c21a0809a5187fc20e87f547751d823ea4862131d485dd883c7166c7507f80f907e11c9e9541fc47e80f4e8f3aa94a10face320fa8d050f7c08e3a383dd3c1d07e3c1528f390928d844cdee38f505b39381b61844bd78f4928e487902e96f42f32f58c562b78a0248e82f2a0e8b59302d05a0218c09630ca9a6308e0a8446207545836e50761ff74a947607d9c5d204cd2a76e9d3615547ef20495225ad87ee5b661b337e8515801c32e255a329634cd2a3b04d7b35e8ced379cde65be88a65cb47871e1958e8a74de722c88965c44dcb33f8a4a8d0453b8019cca14e9f1d2fbe97a634472f2fb8f4286c87921e68dca1cb45231488de50cec5220ce61d3148a23d042c522042404f148804d873c5228e04e3b148a485065ce3a06541931488191872c52296157cf5f381954ffd3fe06554035008195799de66065459b1668195494d25206561b3148a9c986bc52292561a79c18195852e3da065612b148a8d983ec52298660c3148a4b120dc52220d60ab148a5f9828c522a116097148a7e97d7c5227d76093148a7f94e9c5224e9608b148a695810c5229a94eff1488efd107c522107601f148a6b520cc52220c52ab14892a97efc522a2f598f148998d7eec522937582b1489829334ccd20655db376c819559ad66a0655faf8b58195599d6660655fa387f81953c5c5223c55d731489d713e9cfa60654ee73b981957d5c52284a418b14881897d0c5229b55f27148a1cd211c5222115f13148a1c97adc52288d58ef14898ed77cc52277c544b148944979dc52286b5c1f1489c1d4f9c5224f9419b14881994cec5224ce5e63148a9f5797c522aac5d8f1489d8d618c522618595f657819548cc52248c4c0f1488c0d4d1c5224d14d073418195479c5224795e13148aa71782c5229ca53071489305777c5229be52f34bc819576ec522a765d97148a59574dc52290654df14894dd41fc52241f4ca71488ca5719c522a4d5c43148a31941ed07a0655bcb148a955380c5223805b5b148a4d16b9c52292d435b0d681956b7e1d206557bb5ee8195693c5229f559e3148a80966bc5229f64caf1488cad103c40e065599f148a6c1661c5229a6597f148a6a965ce656065594f148a6bd652c5229605947148a57d64dc52297c592f148a39d649c52295d5903148a56d634c52294958a3148a4d51c7c5221c750cb14890c9478c522478585f1489935061c5220615823148a2ad602c5228a346ef14886ed601c52289f526f148926d4e7c5228854ce31488ce1167c59e06543b30ec81950f0c3c206543df14883dd161c58606545931648195163c58e065458b162819515ec57a0654583160819515fc57e06544f713d819513fc4fe06544f313c81950ebc3ae06543d314883d10f5c5220f543cf14883cd1b6c5221b6450f148850d389ce2606546cf1b381951afc6be0654e3f1488e3d146c5221464517148851516dc5b606545ab16a81950edc3b60654e3338c81951aec6ba06544ef13b819513ec4fa0654f37319a71126ecf36979a57a4b240b302c81950bacb162808c562ce8a962af9206483939e26e82ea49c5803248913d578c086025a86e6d055bf1489fa29aba7da5129bad2e5cb1a91e8b9682651a70b19ffa0c382ca0a081d2469805955ec55e737540b73b9cde3eb9cf144bd5be22995e1420c73e7a44ba32e8855a14a9a4d379cc0e8974bcb71885427eb4ba369485426b949d7538908124fe0e63eda15924cd12e7ee8546a38a3f280c462ba2d9db90cee4d634fa6960c141070e0a70631985fe3d9aa7227789ea2e88ba62ea8eb6041893e249863a18a8d7a0ce834a418900e3d2433ba9c838234d83d6)) (q (ReplayFast.packedGroup 6 0x46da75e85195124c2930e225920a47f86be2afa866088a079490c82649094ef0db9531490d21289c8b3a2098f1e54a952654e8c66a04901228094ee6425213a6c882542ae2e216c4b3b89ca56642a90a62ce974223097452ced0aa41b8b3a52488c25d54b3b42a906e2ce95023c798f254d4f1f0db88252ced0a62ce88c25dd4c7349089ba6354b5f2fe8c7e3ce8b5e5a1834a9ba8eb227c4b3b20990a60db88c254ea5ea5da836a5858a9e0b181a28758add26ed24248492364868a02315a86a07d9239209d6ea20990a62309441209d9622cd942e4c694325ba8f1e4fa882651089baa04968650e8f3a280941e0a79e3d209d9622cd942e3c793ea2f78b3250d8a2650c96ea2fea56650e8b3a2808c72508947e3ef9412209a1093c7d31a5ba8bfaaa795465108c665a18f1e3cc94b1551d9622cd942e2cc943650c96ea3fe996e5078fea50e8fbe280a10a851898a26c88b2551a07a1af941965bd6ea22ba0f220387e6504948650859638c296e9642ca0288f58bb2809761629cd3634a8eb9622e14626da1095f5de525d456eb5ba9432503943e42a97d64fa882e622944288a942e959943aa04a8793a0ce822c2588b5f593ea20b90aa3db943260be272959942e5e994395f5cbfe63c98e255082c65108c62232860e50e56eb50f83664fa8bfe30485fe51056872fe915e0d298ba556d00a59654ef5ee90621a78eb281e54b35968dbb5569061065cade07f8a9500fcdc236ea3c63c9803e0659079514c6be3ac8ce516ddbae16d529b1af83fe5349eaa34183b616941bb4a694ee51481ba52c55cb30c9eb127dc8ca27d965156ecd825045597793976942ee91a56e90ba658558b93e968d42ed0ba572554b71da0de0899b25534ccce32d86c68dc546351897d551dc556678a4d9518d4b660b4df737d959655253f71d0a6e63d652ef1d0867e0a7825294f526759288ae58c51bba73890d35bcd6635b51776cc85466ba513f51893f514fc53e44f9e7215a9fd544fc5361519edd440c1368369b2683ba58a780503f252913d3f2d1023f29b766e44fcb40c903a6e34f9b6738b22670482363fa5ea20848536728b2266f48231f6a8720778b32a2aa97e0a797263d688525cc96b63c09e465ca90a220895cd356c56a7014af76db9c4e748820280e4aa3318a349268cb32a5f89a1279c0c21d249a349d87db3118b3245da1a51cdce0e50c459b66f99ca1cd94d2622a84a499403b87d803a2a8458351d80124bb903d0f9d71e5c6942aa4f9631077cb32322859a16089e63118b320f9816207780da8dba96614580d29bda0c6a0891baa2a88ea261838a30ba92a3a8925234a8a72a158af63f289822198f9a1f6459b16089e631183e6058a0c6a0891baa2a88ea7ff859a3188a1297a8af63189ffe63fa8aa81a836a5869616581960e58089a28c94af763f8b32a2a944651094324299909166c9e605883e6311a8227ff85822cc81de036a36ea59851663fa0c646ea8aa23a838a8d296864948ec28528e722bd8d5a0ed859a5438b46562a06a3f294424a9cc125034fcb4a986968f79692a4e9695356c8ea26190261a3a0725ba8fca3568d82a4f97555a1cb328d289e605883e6311a8227ff81de036a36e145a6f663fa8aa1b3857a89296865bad64a57996ab30496455a1c8ea6278fca3568b220da9605356d7425cf882a3564fcb540943e20a8fd1160cc4627981622cc83e607780da8db85169bd98fea0885821628fcaa968c2e3224fcb2618b32a2a8e927ff84ba6b3a24aa60868e593964a58e96363f29641524d75e429975945dce0245d9eb5493cd5a5cf51bb2798c460f981627f051af2c091772e98c8d40fe21669d48eb23aa8fe5aa4fcb4299491279c9e62e98ae5386cb322c249e72cca2422c048eb23a88ee586450340f96410f9d8fe97a8c462cca8aa540a1e21408bfe0b1a37e320a24a9028c2e30da30223283e627991ba88b8b2e893a38a386860e51197165d7974a942996d386d43a5c297525cf889a2c8a76d279c8ca07582c62ff838a26a8866279969e5de96ea5d491ae9e2930e5b19262097874a0a29ffa4939642491973d279e4f60b1860e5bd87fe8e998a609889e6942460f8968fc90f9cb322ff8c8230da30223282c68df81d6068a24a311a8aa13296a25e0943e5dc86965a189aa5bba6da38693125b29176097860e1d283e67fe96455a1cb3289297725d5943e2ff8c8230b82c6311970e46e889a2cb97428e2a38d140d5da878a8aa3118b32140941a4fa944620b88ee98c45038788c465a185020db9511140cc46a2aa3b22cca27e897882e140627fa2aa561897d57e0dba9095a1e1e2a2a8c462cc89aaa32a24a5a1a56223b836e94c56875a796aa5a188e655f61e3510a5de87861ff50a971e5c69632276c0f22764fd350b941250f94465108bda3608ffa3f45e53950975d356d3ca5d2400b51d800a8858d5a69d4c472cc8e823118b0951de1fe51d5aa7970936e6a9939611684827945aa74e5a5c2) (ReplayFast.packedGroup 6 0x71087be14341af1869aa5015c05670e4193507835a8698eea232a56606ba70a64091e67d583ce0f49d967ef8106872802632e94de86b8fe20648b32a2aa7e24b58ae1064c35a86981ae9c28eea87283ce00983d232e94de064a1ae1b299027ef80227d5941e079a6b24b5951506bc35a869a6ea0d6a2723ba82aa869941e27a86ca1b596820bd813677ea65e2ffa97e2b993ae3ad85b27ca850e24a962606b81ea743936d0bdceea0d6941e27aa566232a1a613685b24eb8eb23a68baa2fe8bfe3228f6679f829e30c822e08e9a424239a5a0bd8ae1136c35a3ba89ea1b2a1a638084da64d8162763892a39eea5a2cc81e9136c35a869941e3ba89ea13686ca0aa86d6807871e9ac9d0e39e81fa08198666929a561e99a59136c35a1b296823ba86d689ca566232a1a650793ae1368eb23a68e162fe8bfe9ee892a3d9a98e2c2a4ae3d68ae206b8f0aa579a89473cdee537515f743a81906bc1ae06d97e53bac9de0d640d3869a4e64ce91ce0349e0d3a0c56674081f66ab4e7b4e493964e844d30429061064c19216842ab0d682aa0b78936869a9c226aa6ea829a43a976979e4ce84d29298c8a0798eb200883ce16c42ab0d682aa959a756715a27252389e90aac2aa6a3941d372ceb63aa85b50aac35a5078dca5e397e239e82aa3e18bfa91b97de3fb8ef22c880f235fa35a9154e7b89c97de9598dca5e3941e03c97ee36097e22c8835a869817624397ea8d68a963bc92165f9915e0d2a9ba38b97bd372e70a0d6c35a5ad4b6739e97c52b8d5b256b95aa56893c65694847869a71221185b5184ccca184498f7738ebd23fc1623c548df417955a0d24667372950d185c4429eb461333694b1179d8da37a85a5133c68622584ce56f435b507a9b623f96ae261941e0d68b3a5af96d21c59302a2a96825b088de06d85e6873a6ea05d96b27819baa72684ce7639c29179d41e0d68b3a5b487164c09682a2a96c206d96be2c6869623f96ae23789865ee96ce3ba90ae5b2aa0a2d9a35e3908ae248a917aa4b8612185962613283e21b3855656085bd0d6d41e0d68e825a088fe5ab96be17996d221595465b045e75af88fe5ab96822378696263a8aa5b08b1a06d85e622f895e87ba06e3a9a18d179c8fe5a0a06675986ce99b866617997aa7da4eeb1c5890e38c8e263ea9326257908ea05a35e3a6a0513a0d41e5afa6ea05d898e5b388b272d498f63ca9610d6d41e0d68986881aa2278196be9ba817672d435b26396d23ba96b240096be3a0a5660d696c13bac8fe0cb895613b82d23ba498f1c5930123fc8fe88396d123fd4962cea27220996ba5af9542545803e60e88fe03b9b5e69c9b4e23b817626396821af9b15525d49689c96b9525c96a5b4894e5ac89625a08b3a52596c25b4954797a8b32892a97e42a54975b4a47e5af4adb7d0a2d1245c82689c8ada5258a9a2458b1a551835a5559f6249055473fd8ffa5ee9969525cada89c803e20997362c78a2652595564908ffaa655497209803e2ff949617f9759525c36a58195422a7aa2218d9702226a0652b6c03e2ff8ada2b9974d2b6e27200f8bfe2b998ba5ce49179ba817672d9c6e22c889665a8ada3d98c6652540cf31880cd0bacbde0ba42b342882b100cc38a00c48eb23a891554bc72662351cb42891c94ffc6ce4ff4a2f28b8579534e5d21694dcb33594d1316c06a37245f323685f1244cc5a24449fb27e965d223c38668745ab0e2888d014c052243452714985a9537d4de86945a393685a1500da0224353cb9b8890d46dc94aa25950e220a4121c28ced422c38e3b88ced3daccbe59f4f371c0961d113c44e98f4b730e2990d28bc62282a49b33e29089102c40a28b45c719585c5174c386174466b25286691f4da02777435b89c8b3a2098b1a0d687d29ba869e05d9cda71b9cb63ac9452225a2e2732996a3cd8ad91f4c35a89c8b3a1af8abe1f4a88281e47d300f8bfe89c85fe65a435b00fa2722ce88262dc86be2af91b6a20a2722098b3a00f8b721af91b61f4973e1a89636799835a3da96fe236a77684b9742500a3cd0d6d73e40a898e26c88ae22693ca5ae8ada8f396660d651b72afa06681e889a2b68f6ba88836a9464adb94497092afe8868b8a3d616d49f7280920648d98ca51747d328988262ce8b721af9e6604a902a2a68b1a00f86a206596422b697722f687d25b183aea3a925238289f648192ea4bc904613b889a5c249f74868f0e900a32627d960d065cb1a2808196088820a89d8abd2b6cdc28f38f6a599a48a2b6403f89c8b3a20990aa2fe91b63c7953254a952654b8b222308a2654e8ffa2dc9242544803e53bc236065524323ba09900fd52a48486be00fa06622b9515484e98a04d9b161afa6eaa5a51b797a90ab89c8b3a20991b62cc81de3c7953254a95262808b228efa19a05ca88642a4e832cc81da3a051b789c882648491b60db953254a95268ff953546dd21289c8b3a209924253b8f1e54a952654e95365478b1a3158bda280a812))) (q (q (ReplayFast.packedGroup 6 0x227ceaa7eb47db31798dd1cdc0522ce942909bcf4e4b2405309b8052530426f30993e9014cc2609b87368888c3230b8056959a30a2fea1a6064a9c27c8aa9e27a80523ad8ea63f88fee4518bc279d8e051cdc26e227a1a65108192015a6ea4be940e1768fbe50c8e0e980a13a73188a61568566150a59281d9f16800a42e1b587da28ba52a75f426f2278c2686980561c9a56650e829e09b944222d8736788489f015889e9cf94c1227c34a2438c26869941e319a7124189426403889e5308f322fe86a64718fee3008daa359813604192965044c279598c26530c41e50f4c2786998f227aa97e510805650c8e0e97a92fa9c286ca3a9943698093c65068e4e86743230c89002309a7b5043c10e01647f758e971e1fd96e133ac0a2a544b0733a85425304acb2c19a2514bcaca150852e81555ab05da601538dfa614b855a7f754977e9852a70c539770e939672953c3175a85944bdfda70b85366fb4d1f52597592c1da0a1539a050bdc2f638e85664f08b067d28fba7cc4b073ed8fb27cd4923248a436159855a7a549237139c761539be520de0521599ea11e5d626369825219f8191015c05637ba1a6a6b8e3e3478d36406841e27a8e9a1b586ca3858eb238099ae20da30a2c18296a8f81ba6e59bb21e59b9918ac54e6fc4057a6b805627a44237f8a8d281440571088d36015a1a684a901a1b586ca3ab8eb2165982256a95160f58a8e00884268c2841e959a98ea8f9646538889218a9a5a2f8912d108d01a1688eb2a5f85a21b5a1a68c2841e89caa3e59194e204da71d015e1a684a901a59785a21b586ca3ab8eb2015a1a6277892a24884224dba97e4fb565f8698d36597a70a0f5565f59796761df95caa6a5677028808e0c189ea9119f22107a4e1597e1a69c2990138dd87e38d854214d9c011e5c442591474f1e5874e064428f0a397c14ccc4824cc56271e68742064561f015a826587846e14d94c1587d61e1508cea1209a45587d4c21209aa933accea71d54b7700856a72b54637c39cbe159a125515d46252d945556fc7d27ca846e1209a46a0985726b155b3839854a71d517745d9b25437ca4aa40806a437538b2939b2a840462b18aa8324e255af14f95ae189856a83a55af14f86267b8538b6cf9b261159ad10c9c6220c99fb94dbd36e4e2856615094c21159e494e2ccea4dd938956ac5965458305569dcde722845670555a383984567e04cdb1468cba336804d556e0de843856a7b55547856a89a6d0552f734854280250cb74690c9545cd3602883d5537d4de70e857280454df151854273754c77f4a0e2150853672198e67b6515b9ba87d1206d09a45690951f4c81a92840577be805615087d1530de7270985667f2549705d94414e8dbfe10e9c154e4dcea85a85667ce533b7cf9cee159a16d0aacb3e31882a94b5d4c660c81b65f650cb6e79b9614d9ba91f4c5366fe47bf31984d1114ce0221a82a9107c9ea1b286d627788ca89ca56686993c69ba841e1ef93a211487d23ad8eaea5f93911f4e6ea3e882f638e8f0a15c85664eb8eb27e58bfe087822e04d9abd114c7be27aa1a69ba86ca1b5845238293ae3ab859634da8ba0f38bfe38e83d6150aa3602894c1114c9ea1ef93a2107a1a69baa56689c86d61b293c60d189de3e890ca3a88eb677fa2aa6679dba6618d2a3738c8aa5f87d275c83d63588c2e1de8022009802a2bf99f2a0b81e2a8d93ee47ba83e11485466f09c45114da6e1149c15432c9de23289ea3e8a1a60bd948e65388668309f224328a2e32e94de77e8e3a15c9f96485c1fa0879a8538ece3a7389c863ec9ce538edcf63eb96791efc9ea869a6ea1b286d689ca5663e887be6288d3e041833a4859e0aa9f889238e47bf27aa1a69ba86d689ca5663e887bea9f88923c2d33a4b5441f27a86d6107a91204187bd107e7ba27aa1a69ba86ca1b5a2729598fa2107a7eea9f889214499de27b8d3e0ce9e0a38ed9f2a8d8f0aa29441f3e8a56646ea7b29ee89ea869a6ea1b286d689c8e3a653841e52593ae3a68eae34d9675525cfa25239dfe2048d2a013548f0bd8f0a15c85429e54e3b869952e064a5ba3368e3a14489ed4f1e1a66088a0ea218a1232e89ee00985154e8cf663ac8349034e9c21f680d1473cd826c3501b9baa1a527be1a6278e6ea16c489338ea7cd1efe1a63d9a6ea1ef884722485a11efc5fe63f8c661ef98da21189e2473904e05a89ed3bacdee34d8e3d2f2cc6627b8c7d16bc5ae4068eea15685422f28fba7e7501b16b901aa29852e8c89fe53baceea713852a7094eeb3ba8fba4e5c52a71853933e8a2aa16c851696aa2324fd819147bdc8a7239ba671f9a5a47b9c814cecce67ca8fba206c81a72285667b752d73399f2a9668fba927521734f90269fb9d713c2cf0a70985467224f0b3ba85467378fba73c4eeb70e8fba7124ceb70985366f94ae333a9c491efcc661b2a1a6136df129c49bda7d743cf0bd8eae85ca0e63eca16d0bde6ba7aea0e23eba0ed0aace02) (ReplayFast.packedGroup 6 0x930a6ea5ea85025238fd344f94cd238c0ea1af88e23ae4b0734f89e1238cd2a27845379ba89410f9df827fa9d5a8b3a1590b6c0ea1af8d3642aa6ea2c140eb1d883e61af86c60f4838226580ea3ea861e0b641af06b8d1e42baa3d06be55e81a40eb0f986be1b183d6028a08a14d8eb61fa899603a81ae1b298222cd8b3263b9f7247a8502238972e5c797a250a48e35ea8fd22389b024b398413f4d24e5f58fd203c9b69140d5e658c97aa238850147ad34e540897244f91ea03c8d8269a9b3e15c9b8147ad74642899c10f9c5363ad87ea26580ea06b86be1b286c616c8ce62c3861e188861a45d915e2a7876225c8b3254083e655a513fa8f99ba67199d2a5b99d90f9df2a1f48f0a1eaaa3e62193766f542db0b683e5440cbaa2ee8a8a8ae4cdb30b8c321eb909925ec97a336509b46a9916302d3264234adb027a21d265ceb214de97e03ac6be1b186ca06b90ba1d8a6ea2658eb214d86be1b286c62b6a1121fc94c6608a08a2a38c0a4e2913e22c989657780ea5394c0b69685426ba4adb8928e3e2248dee1fc982282295162a39101265c5361af86c616e83e6188861a1fa87d2608a08a0ddc9960dd9f6a838a7426c9991a83649977229f76751a1166cca10607d8c590ddc5726969c0e721837671f453f848857272545371af86ca1b18eae3a88eb60f9838a18786221868faa14fa042556909a2b68536848a11a751899641c8ad231199d514dd5ae15a85367ba4adb8399f6a83a9d3a3758ada4a5a20114fc7d2608a08a47b853e15ca0f2552897114fe1228439b3208989710f9c53e810894106bc3e60e48c0a47a8bfa4ec81ae1af936e22c8f7e1b286c64d3a0f1484c6ca1b186824d3963a48494114ecc6ca1b196322fe83e60e491ea06bc6be4eb87d214f8c8e4e981ad0f9cc0a47a86be1b286c62fe93b24ef92fa5018382810a08a0f580a20f9913e59c9a5a15c85426cc8dee6ba43e72fea60664e8eb60f954071afaa9a1fa87d284487f14f5e0428229a5d4efcf7e7b3a0f24bea6ea8229c766c9a5c65cc81761cd4ef72cd8ef54eccc0a47a86be4db88b24ec8b3a83c53b33dfa6ea511975e05d9c754dbea9a3df9786aa686be2cea6ea3479c954d3d6322ce964d14dd036265948906bceb63ac8b121af81ae14d5337a2c94052d4d4da2ab9b4a6a58b525d4519b004a132786a58a8544c0b47a87624cd8c09308c5ba1898622186a0ea74e9f6a02fa202a938dd68388eae8394c0b1af86c60f481923e886ca16e8536189861e186934e3ac8eb64268c0a83ca0e683aa0e29f4907275d4c0b1b186ca1af81920f4934e4568c223ac87d23ad8536186890e22a94c2466850a4ef91c6302534f8379ed60e5919914dc53e3aca0de7b585367f351eb0b686c61b28f760644e077049cae9cc9ca9336d2ae96847f75eaaa3ea908d1e66487f69e1972231593d50f9d8222a283e50d0cc2eaa942db42a86be1b286c60b6838282283d6028830642e8342888a30a2fe899f30b8c323a98e0659c43431b186be82283d602883061b2861e188a4e649d42db42a87621af86ca1b187ea16c838a1878622186915e45d834226791ea8ba83560b6934e0b4a77e336851a30d8292888a7ed47ad44e579875a07e93a145dd46245d857215a9bed45de7fe7bb515b3ad8fe142ad0aa3aca30942aceb21b286c6a5f90b91fae6ea1af47631af86ca1b187620e38386012802e0e0838a243aa9a1fa818a4cf97aa6f885b24db93b21e98eae7d447eb14fa4ca1fc47631af86c61d887ea9148f3a784915a1fa8eb29d847eb1fa8eb23d94b071fc861e8359c7a1599ed11fccb0692a47eb1afa6ea0d287621fc91ea1b186be34fa08a7658f4e6288306319a22a42a906a1fa94469e3917547ad15a1af509b835a0f615a9ed11fcd8f21d886be1b286c6319a22a04da6ea1fca1fd1e3c78e0644f3300983d51fcceb225087eb1f490620d28d3e0f590120099c651d8c6c61b28762064aa9a63c90b91d8c7621f9c7ea20388161f998711d8c76291496623cc8c6618447eb1fa98861fc98692c3ce7e16c861e20649432508b0e15285727f24b0f709854656c49437f59c8a150a0e5207ca4a49f928a47a90daa4081769ce419f015819d115c1ba457419f9eeaa8e11589422eea4f28698f7e20789ee6029bca067994a2c3915e3e5c41e06e44579eeaa8e1154cc32759a3d115c9422ea8f962ed89ea32386d6869a6ea93c8f7ea00994e107a8aa3adaa3e07a81ba5918cc26e684566e94cc37629d561519d1d250e1a69baa4f2a2a956207a8f7e10781ba015a1a6a8fa1a66ed9baa15785466e889426e74be32f88cc26964df737d93e93edd09a86f8fb686e509b3ee8fb286d49439eaa1a6652909a250a09155ad97666654c322d99a91ccc73277a4cf76bf9c52816a0567498cf6813541f6c49afe40d9b152b2caca689855a1599a2137ed4d237e8de216952cb57780f255a4dab0e2838201589ed309d42622688a68699429228c8a25be4c030308059)) (q (ReplayFast.packedGroup 5 0x89287e689c8b3a3398916a219f1e8518566732453b0c986361af868216c87f23a68eb28929e7e2c2853a1f9d76e5118b1a5d7432718d86be1b286c658c942a5c781762388626187861a31199561f997320c9876272847e71af87e6339917641c94b64e447e71af8eae3ac87e6735907272e48e316c8e9a3ac9e7e2c2995518dc6be1b28636238897b50a81765c748e31af863618885b23aca24a1a087f293f853b89c8b3aa21891614e47f31af86c604e8f7e5ea87f118dc6221af85b23ac9e7e18f8e3618d8ae244b907226b86ca1fda8aa65547f753599ce3e68b1aa8a99d51d8c6be1b287611f9dce670284427064763259a85e1d88de51f4d77e22c9729140cf869d141afa5f82da1af86ca1d8a432379a6ea2968f7e39f80ea1b185ba3ac8eb60c98d3e60898ee6388c32425861e7c1853606ba7850c9ceb22c342db0b683264ca85010c9c6be9ba80ea1b286c60c9982234d8d3e34a86f23f887d242e862225047d316e8fe242e837618689411eacd2a9f1437742e83751bcc08e04d81262cd8bf6a3543271b1832615ae27204d432703a856a34c8eb23ab86be9ba8a8e0c9961e484432715a82da1af861e0c9456b1af82da9ba85b2187862293945030b1834e18da301072c32a072834d10ae29267a42f7064871a1cc42db1afa6ea14086be0b685b242a87f10b6c50210a82da1d880ea33c86be1b286c618986221868c4615a8eae5758d2e42a82f61bc87d21f987aa7b5856672047e767d88b267447d353388b253e47ab2c68b1e89c99ed1bcc61a837a7d2308456b1f48cde45d915e15a86f21ea9c126fa843a38147ab080856e2aca99e7c046f34e49f827bf8ad210e979515ac98a15a8572080a68e4e4456b26286f215a93924e88ad25e546f36f59c021eaa6c518ee0de71da0ea83990fa7da453785ba14272c86f27fc45031af80ea34d842a0b686ca62986269ba8c8a94e897910acb323ad8eb21d880ea3318cba32d86be1b286c610a8d3e2c18622186850245181929ba8eb23dd87d1140c5029ba8f09140c502591a7d222c977d140d886674981a5339aa606c93a6457442b2cc8b363ad8ea63ac8b120b6876203a8cbe32d86be1b286c64568f9e10a87e642e819293097aa9ba85021fd8e3a3f4442b32d85ba10a862218685361f498226d88376023812e04d8bfe4a845372b6a2a2351442b2509f4298984290b6c76203a86be1b286c6232861e18e82da2388eb62cd8b322c1915a14d87e642e8192) (ReplayFast.packedGroup 4 0x34a993e0dd46ff5c9897aa2c45371b2832a188a76a49d432b14d832a39f82da3a88e763a986c61af832660883822b68a8e26b89163199e12527a48e52c45370ca8ea6a5f432b1afa6ea0ca87621b186be0c998221b285ba7c198ee06b813a1bf9e0a661992634fa2fe92385351bfdf062ff982263b87e28bf86fe34f834a14dc536540a7851f8cd2a1bfc3d6028a2850cac7621b186be0c998220e086ca49d89ae9ba8ada4b18b362fd8ef630d83423ae98a62a287f20ca91e656d91022ef896218b86fe1f84adb60899861bc49af04d898a9baa7bd262e98a4fa942e03da5cd245c6be1b289ad1d8c6be1b287620b689163ad898a26bd2d2379903e064498b0c983821af86c6319834a784949e34f94b214e8c85245c7620b686c61af83261b28eba479903e3d98de5238d72e9e1971e5cc972a04a8e491fcd0ba25047eb026992d1ccc7321e2c78a06446374049c650c9c7ea0c9453b2ea8ba69e8452366c8b1a66d432b23ea2f60b6432714e8626187881a0b6832a33e8bfe0c9a97e17f9502514432b1b292761a086be0c9853a3118636189861e20687f20b6861a1b286c60b7a2f66148c3630f8c4a0ca92c6798852204d92123378de63ad89451fccb12))))) (q (ReplayFast.packedGroup 3 0x34d899654598e606b8ef20ca8fe20b6432b2ffa2850b6cef26088a8e89598ee46682da2d4a1366cd8fae27542db60893364f541af1b186be0c9982203a8eb23ab8d3626598e66408e9a382838263b850206b88923888c7e14e8f4906bdcb20f3aa3d03ac32603aa2a20ca40eb03a832a186861e1b186be0c982da4d187ce06b80e90b6c0ea06b832a03a861a33e9fc60ea86be0c986c67d59dba76583d2064832a186862218986ca16e8c460d292d260898ee6298b3647aa1467e39d666d3a1662df9cb503ac5360c9832a8a886c61af8ada186862260886ca16e80ea0b68d3e) (ReplayFast.packedGroup 2 0xf3c2363164377123a6710cac83671742db03a866906bd4e252540eb1b186be0c980ea3ac8eae34d89960e099023a681ae527965a14e8c7d06bc1ae03a832634d89961af8e3e37b891506bc6c61af832603a8eb23ab8596)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,9295900658642953),(2,3753199384464003089),(6,4439649310553493671),(7,41293229585001943242263503282113540),(12,4510191153852523652),(14,2198916834393083941508),(15,28494069313),(16,6890454128575185016),(19,2254870296274994024493),(20,50658832),(21,121537),(22,11152187264132),(44,1144993554347298556287020),(51,16933632159881),(52,25953916575),(58,90799),(65,34007765157),(66,17419761964589),(67,3050143750092821124),(74,55638621),(76,5921438294411337),(78,66940591),(84,40704644),(95,3524012750935049),(96,4830713963269592068),(97,20035474477),(98,42801709),(100,92212),(101,1660320773692482065),(102,38607405),(103,130753),(107,3537026258465487405),(110,8739903885602831),(111,4866742897996469257),(114,23529860235),(115,7294318956584580),(116,6168419049741956),(119,54351425),(123,605636406856062699580430),(144,8317819975393809),(149,3897666902407590536),(150,12805889144458),(151,25146241683),(155,17416685195445),(159,2310319747594212383),(161,7506731262612614),(163,15146924731033),(165,25953123982),(170,14662258742829),(171,8598068497775669),(172,2292234983696002585),(178,29035410055),(182,8530311232970382),(184,65367705),(186,2128695134939001356),(188,2996110820127246),(189,8632702308788370),(198,4477021452534334),(200,605636461111878984693279),(201,46489252),(202,3753198628265549869),(206,16858863710765),(208,16386972564138),(209,55673428),(214,50423860),(215,34281451167),(221,15829951138441),(222,10492576661261834),(235,24337795628),(236,22726117932),(237,30780246572),(240,24336730668),(241,3753194840636021261),(242,2001149307240846345),(243,7224818945545),(244,15692244011565),(245,15690632595501),(247,4494255452004356653),(249,571710146850771587732371513),(250,300155542317056728552325065772),(251,10351840516657191),(253,20217633197577),(254,524607676662008246438916),(258,8142045648341641),(259,1125678966449400232609836),(263,98937),(264,3753199040582416429),(266,2347282893713127276607),(269,6203878968197161),(275,979572471141701277223),(276,7755018630944301),(277,600743588173739353453948973),(281,8174890999904297),(289,2310105342152561169),(295,16034633162377),(307,1718795995002111286829),(308,8917893508585005),(310,8916788225594925),(314,20493317461519),(315,25144677932),(316,23533000236),(317,31587128876),(318,25143612972),(319,31590274604),(320,65392823),(323,12805221454893),(324,16105367754285),(325,16103756338221),(326,16105366950957),(328,3718016172401131537),(329,16241463478412),(331,4185544604816267789),(332,4403687709218202157),(335,8313149735596077),(341,31721608332),(346,44118153),(350,23801449004),(351,23801436716),(352,3753198697269235729),(353,22994557484),(354,31854512684),(355,31854500396),(356,23799863852),(357,31856085641),(358,610301676851314190180218944),(359,31852927532),(360,23666968716),(361,31721608356),(362,16662252603563),(363,8174891806290477),(364,31720032396),(365,31721605260),(367,6204154116077615),(368,28506688153),(369,8988952006055567),(371,10351223251427879),(372,8988469495959719),(374,65383093),(375,4582425426067488314),(377,14183504627850),(378,5992769762914351),(380,4476739051612720),(387,1995009849332578167358),(388,17417628661922),(389,12674634408283685),(394,1810740211072308107788),(396,32124522121),(397,17419761161261),(398,2199421272595597654072),(404,1182864974176614952556170),(408,17548613341343),(409,2319180362015482401442),(415,32795871285),(419,25815502897),(420,6202225940505096),(425,8918789025025186),(428,12872326122628),(430,23802499628),(435,46486060),(436,11760318273576465),(438,13217941770285),(443,6133854366403117),(444,8176265933959305),(447,1154216314279703233984557),(448,17205419666067),(453,66975412),(455,6732608645453357),(458,12254117394997),(459,8776948924098605),(460,46745748),(461,33881616),(464,32792193077),(466,11770663865476),(467,32795871380),(468,4582424599261642299),(470,17338543135262),(481,4548263188417035923),(482,23933823028),(483,32795871284),(485,64047251),(490,65391269),(492,2310320021934203935),(493,25682597543),(495,17417748698669),(500,8883529997908525),(502,1946807060836938436351044),(505,34145369169),(506,22183483949),(507,13218614423609),(509,8953211548901952),(516,8319547654883885),(518,66968766),(519,3331531247967499196937),(520,54356139),(521,33325584),(524,17555589516845),(526,41759380),(527,2347050045330734800043),(529,28096153740),(532,4546678509611024401),(533,2310316863656844817),(535,2310315555570870810),(536,4404040660656924818),(538,7755020111804075),(539,4511986727751605406),(541,7755020110751403),(543,3699935834021901),(547,11495785962116),(548,8883537142196269),(551,8212624042969132),(552,6768198057753141),(559,17342319854141),(563,17480565746751),(565,17480565685791),(567,17418837145762),(568,2347284866104096226349),(570,17480562588735),(574,34271477390),(575,16309914770989),(579,92323),(580,4477021458573880),(582,1173624313373165132302),(584,12116676341805),(587,66418220),(588,2254762349932604317741),(590,47263893),(591,8319471002638396),(592,16240650252333),(593,8174203805136937),(596,34288006839),(601,34288004783),(604,8954181155095056),(606,25786604045),(610,26887663625),(611,4367803924674076322),(615,603161643575663249840231586),(616,54351518),(620,4602237875871374507),(622,6145906002553479689),(623,31721576513),(625,1154437963581626627719216),(629,8739490761863177),(630,3753161511290556945),(632,31720032301),(633,11770663867012),(635,31726064804),(636,46220940),(637,1946769572767743087252029),(638,34285383327),(641,1839195711235431949),(645,30653352009),(651,6239407482158223),(654,4439649310021333651),(660,17409694582828),(662,34271477401),(668,61180581),(677,2996110820120584),(679,41759374),(680,65383120),(681,4511847916963968141),(682,66443820),(687,28506688176),(688,5985183859569875473),(689,11689812091492881),(690,14523474974765),(695,2996110820121608),(697,110799),(698,2143249838917807275016),(699,17548074106521),(701,7330463118028817),(713,12674429056479793),(715,31998186697),(718,33881665),(720,32126883471),(727,66450101),(729,17557485887138),(731,7755433907409061),(732,4602484512630331018),(733,4566416946106493461),(734,4401716975673565220),(739,3897525613549665942),(741,1182883747260700057105),(742,1805126879781321694526990),(743,7261747943644809),(744,3176525119920298504),(754,17419636675738),(757,2328263024805976649),(760,10189308703244),(763,4258730646231127085),(768,5709920551375492),(770,8989226757114018),(771,16311525395082),(772,16808968735),(773,285722791715617888622357518),(774,4582425151189889678),(777,24997296656),(784,27296102066),(785,54353579),(790,7224816312329),(794,17419503761058),(795,7444245411029359130),(796,3146758127747133114385),(804,25166253169710),(807,13690644608068105),(809,17548610190893),(811,22988261421),(812,1534008739903052296),(816,600573232095126584589032460),(820,8386755707083820),(822,2356255615797335250082),(823,8317827512573997),(824,16173279554093),(825,16239844982829),(826,28367211157),(827,16661580728482),(829,1116621849294120916383792),(833,16661983347756),(835,3842391704357389),(836,1913118077396995599),(839,33855396365),(850,27694538373),(854,2253462072146317826572),(855,2291601656901175169174),(858,8953282166611115),(859,31058911399),(862,1163938506494813476048034),(873,32796657811),(874,98979),(878,8917894864943266),(882,31327602828),(886,6556545177944117),(889,17343126731309),(892,34283288223),(893,7259959085510671),(894,8425307736464548),(895,17273598858895),(896,27291899437),(902,62496398),(905,62248492),(908,62245420),(911,17349179197485),(918,25168269057070),(919,66443419),(926,8387785286819466),(928,832651696832963033702925),(929,17554118106786),(930,34286171823),(931,2328783692909536977588),(953,4421843539808833580),(954,17349162650157),(955,17143020476069),(957,33473005704),(959,8423451093965357),(960,7472301440264725),(961,2300805569708489003565),(962,8319476780036653),(965,16309914768429),(966,4439156316484214410),(967,33325593),(968,33484034261),(972,15690632599085),(973,1182734872357617887171208),(978,8918513877609122),(981,17350524261044),(984,4582707313361063999),(986,8777638946630309),(991,130809),(997,8739906439953423),(1001,4259608400107229228),(1002,34285386914),(1005,8601235756472377),(1007,33475891397),(1009,1776792645244950274945085),(1010,16799263422984),(1011,6777925769841639991),(1013,17557481414306),(1014,33480356023),(1018,33476143769),(1030,98957),(1031,6693835528760879),(1032,20080191621641),(1033,28640891045),(1040,34288006815),(1045,17557485871778),(1046,2787748967573303874577),(1050,34291935906),(1053,4548405650750810292),(1054,4367803924673807404),(1055,8174890978923017),(1056,1644936531133855713301),(1057,13449173906779695),(1058,16867739158707),(1060,3212343360462285320),(1062,2356255615591171839138),(1063,4602343361617165474),(1070,8738942889308217),(1071,28501420679),(1072,24607800986),(1073,8883329903454387),(1074,3068227760606435854),(1079,1894190602793259526),(1080,31869708341),(1081,15829280312975),(1082,13689750181400079),(1091,1118157802722487996950),(1092,34273574542),(1093,33476143764),(1094,2309813294730567489544),(1095,605636479969877387927057),(1096,66940575),(1105,8777776389253794),(1109,2254761083292252940848),(1110,33484284593),(1111,8314800902789646),(1113,66936479),(1117,8316590561983533),(1125,4493340452305048710),(1128,1894048284620626441),(1129,3897490498029960857),(1130,17557215627426),(1131,27971654798),(1133,8108098767904410),(1134,33887987875),(1135,31729999983),(1137,17144362944674),(1138,2292234986253756990),(1139,2142997640087448080904),(1141,26887658121),(1144,12529939848749),(1145,16035841395245),(1148,16654587995195),(1149,65399977),(1157,8313288260592141),(1164,1922196603771300155949),(1166,22962928652814),(1168,605636478632801318755857),(1169,13238136257932841),(1172,16241461889068),(1173,7444350964144305695),(1177,8879678470515240),(1179,16860746435117),(1180,23376050819604),(1181,50412696),(1184,66942623),(1187,8416498061974089),(1188,2001853406999486473),(1189,11429480527913),(1190,2235485219424519406636),(1191,16241455558701),(1193,10874486293008),(1194,17419633773101),(1195,8950049662385215),(1202,2327898554425820586505),(1204,17343093959213),(1205,4582917180487115279),(1208,34291952290),(1211,16791754584117),(1212,1569452054015525235495980),(1217,26488162861),(1224,4293630721252155439),(1225,17556679805090),(1228,6203737762984489),(1230,4403828036941699117),(1232,8105553995845254),(1235,17480561001000),(1236,4259572936008032301),(1237,4186668438978076717),(1241,17350253193396),(1247,15966584522793),(1248,34274623118),(1249,17555460275854),(1253,4185544604816267788),(1254,31327619725),(1255,17271987442733),(1257,22988263981),(1259,62238897),(1261,3176314563976243212),(1262,1154438322951018182369837),(1264,2273726968348298761),(1265,7472857269755048),(1266,83604),(1267,16174089332370),(1268,16232307765769),(1270,4277589541349825160),(1271,11704359518253),(1272,32812922551),(1273,19230167597),(1275,22590074920),(1276,16724383329942),(1277,4548367641887189045),(1278,1130548634729678793642536),(1279,15761770369580),(1280,125091),(1282,4403832709867427852),(1285,4151346568494662810),(1287,8315624727273480),(1298,6556686113131053),(1301,8880641373960207),(1303,23380213668425),(1305,4293347588421210128),(1308,16034633436815),(1309,6345304460040237),(1311,33476931241),(1313,65367721),(1316,17488603813953),(1318,12599194893977),(1320,4548405306616555700),(1323,7259952758678031),(1324,8918307181803682),(1327,8883532698020368),(1330,7261198185168911),(1332,8319617181244580),(1334,13754785077769),(1335,4259572523691178541),(1339,2996110820139537),(1340,20217631886863),(1341,2143576213353649967630),(1343,11980181675654),(1344,17488635036225),(1347,17279518602914),(1355,2180468786566197705261),(1360,49888921),(1361,8319473013520425),(1363,1774171621198055636504),(1365,14595418262062),(1367,106185),(1369,2347211329389639818816),(1371,17557216383650),(1372,40184968),(1373,1182775522678407211588),(1374,2180900074119045077516),(1375,4477021452532792),(1376,27694538381),(1377,12113722505233),(1378,7261198160503311),(1379,17350247147173),(1380,20081805642249),(1381,8880641364992527),(1382,34286718685),(1383,8738942892453945),(1384,8314933769173033),(1385,4259572248814309900),(1386,7472841131055629),(1389,16661581501090),(1390,11561139999248),(1391,4259572111382698537),(1394,29711230122),(1397,65395429),(1398,33325903937),(1400,8313219138484249),(1402,4510297532135967876),(1404,4510191359877516420),(1417,64047252),(1428,25543917209),(1429,8918780820669593),(1430,17418570550434),(1433,17144363697196),(1434,17416957543468),(1435,17554114167967),(1436,8777019666033314),(1450,8737285944397855),(1481,55617600),(1506,4582072756907572776),(1508,24198325380),(1510,10311773026261513),(1513,1182847685960446284344),(1514,17066901930553),(1515,28640880781),(1516,31320001161),(1517,17135757508249),(1518,66450476),(1521,17557486164642),(1522,6767377869733435),(1523,1088250649210766782695468),(1524,13694354521346087),(1532,51714698),(1533,13219120823835),(1535,4602484437591616670),(1536,13288005790378),(1537,16861283306029),(1538,27295045165),(1544,26485017133),(1545,8423935365964424),(1546,28635646509),(1547,2310249386639388688),(1549,27694548623),(1551,21381067406),(1553,27297765953576),(1558,75405),(1559,16104158993965),(1560,12804817755693),(1563,5480285985354817033),(1568,3465179624630153753),(1570,26340264001),(1572,8178672192017032),(1574,5480285985354817037),(1575,4186670233074835497),(1576,32926673453),(1579,16035841395349),(1580,12705962959329320),(1584,3173530317477941780),(1587,14383614596230),(1588,16386025939109),(1590,54105771),(1593,31853726349),(1594,31319214733),(1595,28639840813),(1597,34022454965),(1598,16724382280342),(1599,129743),(1600,16310719302189),(1601,20080192932365),(1604,14179607519759),(1607,2002345645007969798),(1608,2180467588098120782405),(1610,16384952213190),(1611,19230165037),(1613,32122936877),(1617,16448965137965),(1619,6556273392831021),(1620,8316999654480444),(1623,8319272911181868),(1625,6202226479530001),(1626,17345814788165),(1628,586198478063833341347039276),(1631,16034229983789),(1632,5005819832721937),(1633,31316054573),(1634,2003299476452690441),(1635,15692243216941),(1637,26759231135),(1657,8739493974680128),(1662,1025093059571812930052),(1674,7330463118030865),(1683,16310718498861),(1694,524902932689793821971462),(1696,524930602805904386298886),(1700,15764589464207),(1714,7473407563731076),(1717,2003333144297623049),(1718,4257599302018292237),(1719,12875151531564),(1720,24206191236),(1721,3429327449843373101),(1723,3068227622630611464),(1725,3912760045882895),(1726,12113454067729),(1730,29045382815),(1750,16860474312749),(1752,211),(1756,14253593078798857),(1762,8949360842265127),(1777,4229353630354959),(1778,12805221457453),(1783,17143948734118),(1799,12391963497005),(1807,12255728003632),(1808,17273598858797),(1818,8597103466047533),(1828,20218437193225),(1861,31865277065),(1866,2180468997668667152908),(1868,3212343361267591694),(1869,15692243212845),(1871,10492577332614666),(1872,13219120048685),(1874,5480075911661640748),(1882,5299825891608910887),(1883,1025688344169342310921),(1886,10351840919839271),(1888,12674634408292903),(1891,13150429453869),(1893,16860475116077),(1894,8310941580283429),(1896,6697284814273589),(1900,1126048027819177154531372),(1903,14680278366460442),(1907,16662251265698),(1913,13378667591008827),(1915,8177094318133820),(1916,16860474317357),(1918,26887657097),(1922,15691840557613),(1923,14179610992262),(1925,3898510775968148617),(1930,28501420683),(1942,5378642594998538279),(1943,12805624110637),(1944,4511953470075000365),(1945,46220844),(1947,16867599420053),(1949,6556273390464045),(1953,156431),(1965,7332601490134573),(1967,14180012596877),(1968,16452051345033),(1969,1025597568283200200196),(1970,12254117429301),(1977,33484271257),(1985,8315212948076589),(1992,50689695),(1993,8423386415453741),(1994,8319476780027949),(2000,37031469),(2007,4565996665600300589),(2012,21380802696),(2020,11971012995617333),(2024,17205013855788),(2027,16246431107116),(2028,41759368),(2031,12392097720877),(2049,17411173080735),(2056,12116676378669),(2063,8174890991505929),(2064,15690632600109),(2065,34273574553),(2074,33327476801),(2079,2142997638917067655688),(2084,8988951863449133),(2085,8988395665184301),(2088,17134949569069),(2095,8741766837915785),(2096,6345167160298029),(2110,17546865360429),(2111,24607800985),(2122,33885113901),(2153,98860),(2155,12392097722925),(2156,16447353721901),(2162,12392097716781),(2163,34274623021),(2164,16105366952493),(2172,33484296391),(2174,7298685252860644356),(2176,3912760448536079),(2179,34273585311),(2180,4582425426067488831),(2185,8988401584928418),(2189,2328783974659391580325),(2193,1895035234288684559),(2200,16036109568655),(2220,22457692297),(2221,34274628767),(2236,31191304328),(2252,7755020648674987),(2253,16386434642598),(2256,1895035233745506820),(2257,65908944),(2260,2256062974486942220),(2261,16035841395341),(2263,8879680917633588),(2264,12885122160547343),(2266,25140474510),(2273,4313616548703589028),(2274,14595424337561),(2277,34288004767),(2280,31862131341),(2283,17556010027170),(2284,17479757234751),(2285,72327),(2286,27690344077),(2287,3826384594500880396),(2288,21380796437),(2290,17480565742655),(2296,28506688149),(2298,8883328695494835),(2299,6777925769841634869),(2304,11757019470249489),(2305,2273726967945645574),(2309,1125494191564241000995849),(2312,6202226479495185),(2313,12599999410835),(2316,66942639),(2319,4548370807282558100),(2322,32124524173),(2327,11757019470257681),(2333,26883462793),(2335,2310316863661569583),(2336,4257672150975017525),(2340,15973575925449),(2350,30657557140),(2351,1182883853226136074293),(2362,8740318609730112),(2367,34124356109),(2371,4229346111539725),(2378,27694480911),(2392,17475181249041),(2407,9363044442637),(2411,4258728098754754605),(2413,22588495497),(2417,26887624713),(2418,4294758824907979919),(2421,27969802377),(2423,106137),(2426,127695),(2432,14595392834064),(2435,1244544569842616847),(2437,31325260429),(2439,1893942594608318991),(2440,970295055908102478345),(2449,8212343652946566),(2451,12113723592721),(2452,8883528671492153),(2454,31328406157),(2457,31327619749),(2458,16039733435017),(2465,8804158951975),(2466,16035439529609),(2468,923798378502990613001),(2476,9776991860753),(2482,2697482936376529801253),(2487,32935873173),(2490,72237),(2491,5478104348126879241),(2492,7330463116982289),(2493,22995090575),(2496,15965227896380),(2502,15966576605225),(2505,12112897266215),(2513,65400040),(2514,4402417355593119753),(2515,14867740567176),(2518,3753198696999712785),(2526,66968787),(2532,307522622139760744876142268992),(2534,13766487773828),(2535,13767695733380),(2543,4257389030488955400),(2545,33481149093),(2546,34291964124),(2551,6021283025603812881),(2552,14312477325329),(2553,8313696806793753),(2555,17350658479828),(2556,11565310743172),(2557,16310719302276),(2560,7614279934628007),(2561,11978432912006),(2563,32927468181),(2564,34012762309),(2567,16311526184586),(2570,3898511325723962502),(2576,8310941580283401),(2579,34291178679),(2580,8317819975377417),(2581,27835861128),(2584,11757019469463057),(2585,5911824375046506504),(2586,5984022706571452940),(2588,109263),(2589,13481053702602257),(2593,31865278661),(2595,2273727173298494982),(2596,8310947625062949),(2599,57778329),(2600,8951423231865365),(2601,15961740834828),(2602,130767),(2603,16039733447305),(2604,4402419562538366988),(2608,3176667923040729104),(2609,14592975866422),(2610,12527377613369),(2611,14592735267477),(2615,17349179165325),(2616,4403828865601927213),(2619,8734603198355981),(2620,8741766846042185),(2628,66976500),(2631,10351221367918095),(2634,4294759446740548746),(2639,3752809667569668625),(2641,41759253),(2643,16861284100275),(2646,33871691387),(2651,1534008739909345804),(2652,12803069782666),(2653,27694540431),(2655,106649),(2657,7614145052089997),(2658,13766483780105),(2660,10281059184822788),(2662,20081801185813),(2664,8597238736513573),(2671,130813),(2673,16035440316038),(2676,8172413338538508),(2677,2093335253306581512),(2691,11757019067589134),(2693,26883463817),(2696,25144671897),(2698,62496457),(2703,33317476877),(2709,496791068624949675822084),(2710,4294759099380866698),(2719,4548371016267698344),(2725,39132813),(2727,65392344)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2289f26288f2e0a28b5e0ef82da42e8921093d8a29ba85a237b8d2e4148aca7d789f24139e620a98e761418c4637a8c4e093a6823228dca8cd85fd0a9cf4a33b88a63b782a60a7a22a3118bfe28e42ab53282aa51545ab14d8ebe169850b34a90990a6c29a90f43df8d788be0f7445703984329c6901a19a43579ba80d10aad0ae06e42a338089a26659eb5034c34a16d80ea03481c633982aa0a884563a98b323ada1ee540897a0d587d25599cad115c2a20aa8ce60d280d216d866a03a85b20718cde892850a7ca8eba115a1b2550a5aa589450b3a88dc687b8972540885267990a21fd44d7380816264d8e790a8c2aa0a885b1115c34a16d80ea16c81c626882f607a8fae457933a10ae52a1d643577ca8ce69578fae35694090aac5b603a85b203499461439bca71082aa00980460d5886e2a7829a589435716d80ea16c851232e850e00982aa52e9bca4578046339834a0e280d207191763ea89720d585de1d497ca07792d50d5ca9e8ec8de60a686fd0a8c8660a84327143851201193cd034d62640685b603a85b207180d21439bca10782aa0bd8a9e96a40d340681c616c841e0bd892a03442f716d80ea16c89a207a84550a8c67e1e341c73f8a6ea8c281c636b8dc23ad8dca15583d647980a21e4886601341c70a889de07142a336b8dc23e182f616d85b258983261e598be6f79ee613587d61bba9c60a886f600d850d0bdc3d647980a21e486f601341c736b8dc20bd83d647981c638742f7370866a16d41c736b94023ea8dbe3668dc266183d647998220088026028872e204842a01388721c18cee16a850a0d298be0bd86261c09e0e0d581c510acdc219a41c70d281c65e2842a3d841c72289632071953257095ce86195c5071c80207199a66669942393a191228dc7a835857283d442b0d2842a3f280f655395d1204c81216c4547151a01a15c9c49204cd2a155804e20487921c18382366915a3a88cee0d0a349013cd2a37091e62fe804d151c5421519cf1013d23e3f98f7a013441b41f841920ec0ea93b46db6e3a1a286e9cf27e68fb61b647df120a1b91d0c0860538c011cac0caa7146c35c7972a7e49725145ddce471a53633b43df228972d0f4cbaa8f943970278cad0bdcb322fb42cb38a83960b2819243882f50b2c3960b28bfa78a81864eb94750e5c3960b289e10e5c2ca2308bfa60a8396204a2363f8439760a8d360bdc8c22fe8e8e8c242cb23083960f482f60a5a2a24a782ca0f792761fb82de9da89623e189aa61887dd0f7c3d22fea1ae0f798a28f143df0c1a04a0f742cb0f48bfa0a5944a1b087ee0f4982a0bd8bfa3df82960b28c1a20e816233885150b2e0c20b2944a8a8890e26094fe264942a99383de023a04a1aca8ce78a9ae51b0cf8626a83de8be92750f4c2f6230a6ea16d839737b95d638f42f703a829619a88c22fea2228c2a3c63ad947e3189366528851634f804678a82f50a5e1a60a5a5660e58bfa230a30a9ba83d237294a10e5c192869839622d86c263c841e5df46c30f4839695982960a792ee91387290f4e1a60a583d10e5c29686983960f4e70a0f443970e580562c34397015874227aa1a616c83961b0867e1c789dd0e5e1a61d0841e5918396a8f9be91d0c0562c3a1a60a59d3619f87420259ae12c3e5660a5890e3d68f5e33387a9275cf5a2fe94a11eacc6636e42971ea829634f8d360d2a1a660a841e064a1a64c1a70a7efa1ca0d1aa3ea2c88b65df47ab1ea8297015829636b841e869a6eaa8fa272372819236da97e2758136591839669142978698296351a6ea95985b689c80ea1b593c50a5e56632ea1a640685b616c985e457841e20880ea14485160a5804678a81ba0bd8bfa3f64b0b3aca2490efc4c210184c60ef950e3cd47a384a8e3e46a87a12c1e5ae54b85721519c35201d63220196d92bacaea6d5a17e292a1892bacaea6d48a4e8604aeb2918ae9071d8822008e0e66841c3070800e0714933818856272c48a73ca8f4633b4837310980914cc5a6155a04265f8d3e14c455f20da1a514cc93215785324ee893d20dc8a620d455fa38855e14aa0152b8dfaa1509c5d14bc52e4e54adb24a887929cc0d6a0149c71dea8cd231dafa23149af0bf93e9265c08e693498f6bc854a69846db33f86d9088c2226a68232690422308f82226f4498702184b9245cbb22d18d79231cf5a4fa94be9c39439106db2e97f9ab50fdc0ba10683f520dc8365c1a1a69649702509a2725bfa5669c28346a5b962d20de5ea107970d207d7f657f47f301880f905fcd0a05f47e31f88562156a1711f8dcf21579cb51c0ceee1c08dc236f902629c81de27187621f3c82651147631a8963a5929636590963e31781951c0cdc236f898635f90262ce8a724d39492511974a5e1977a03c86a2a75902e45540330cb89561c08032221435b4b483591b6ca4a354881e3634527058814e14946c777c85551afc0ea263466b03a86d9189c8c6661879914ece9e55ba84d14dc3820e285a5) (ReplayFast.packedGroup 6 0x9cc2c20c342470009b420dc9efe788807a177a14e44c91069f982461d09caa16d822e12b9411091de22091827109dc0fa7bf808a788807a0dc80026d0a0e617780c2853a15a3408d4ea64819244c913a1e691064978d8a28f8a4284e809234e8a1a8e6874a2d382e6091827503edefe0229e2201e93ca0dc80026d0a0e6177a14e16c80861d0824603ea15a3408d4ea64819244c913a1e691064978d8a28f8a428e4a13a0b98d3a2868b4e09d40fb16985061a084ae449866a03e408b83983720009b420309efe022839a8568496449839e169850612b812e19a8a7e9b2439f0009b42022837217780c2127874a7e08246094a0b61e9871e81683ee450839e615a6791c7c0c2022874a12b81260a08191125c39a85680026d0808a0dca0e617780c289b8682127874a7e08192022a0e60dc84961e0a0b60a09d7a9fc84ae81646838b7a26e0dc9fea16985064b084ae7e0866a7964497030940236984950e6c3720009b4283985de8539efe35f8d02353839e44e925e3618d8a24f839a85b439f7bf839e0e980724f99ca9177c0c27bf8726920875e2439e220228252125c74a1d085b10e6ca3e290a6de84e40fb8399efe0e8a2c60e6a13a856a11e1d78a7e177400385383727bf80e60198496816800203e92c27e0a0e64a5a6923468d1684ea16e1a0839a1c9a4821d78ff2788468302e9efe019a1fa44d40fb853a15a3409989000c496816a14e0dc8e4200080fa0588622380aa5a1a09caa089a0e60399fb226b46838538496816800203e837218892c27e080ba7bf843e019a55a84e8d1a291a0e60bf810243390d289b912a24783a684987261c7a48103edefe0dc92c27e0843e0199fea4f485ee98b914e4368dde02e810203e8b1e6b540037bfa14e8568d0235384722938d8a4a290da000449712583721a085a61e39f829bd986226a91e11e3c4960dc868216d9efe118a14e08f806667e8a4684e872b027992d125e1a6853823e11ac6820e5c9be50a43737bf9d5a0dc846a81685a617884966d0806611883968538ad2070986e461917e8a5925a324a299070e05a75681564f4a14e2b4820a02d85e239083fa03e9f8243390da43c925a46281c239686b60cf88f2849864252b8e02a4a4397756846a81684966d0820a7bf846201980b60dc85a6055872a0b980fa434912a1268396061e13a8398d1a0e9875e0619e211cadd5a11aa05a1259b4208293d24fa449b40883a2856939a84e44970dc846a1698156940446b0dc9d5a7bf846a6d08086125857e7fa87ba458a2968c7872a853849a7e0a66a9e7a15a29da0e6340a13a11b8082871472b1259d5a0dc857e7fa87ba45b91da17e8dde11a9b422b4a36285680ea395872a3559f81126dd9a98d44979ba837111ac3727569efe9ba857e7fa814a17e87ba458916a8a590f6408a15a11a83a284e939a8538ad206f43737569efe16d85b21268eb67bfa15aa24837284ea15a3539efe3409caa1259b42292a621125e15a3539efe72a807216d878e12585068398d0219aa2c685c913a3eea3151e3defe8569caa01c9f8298d9142454912a497a2c68399efe8568d023c29d810dcdefe8568d0272a807205085b6839846e1e39b4207d80b64c787d2788837203f8a3e1e4a6de85b43737bfa0e611b9caa01c837243390d242c912a091a9921c98f1284747d311b80721d782fa5e6a9911e4e15a839846e5649b7244d478f8399efe0248a769e79f827b1875e84785df9b79e21126c38a7569caa0508e4285382022b4849a6d085de856887e84e8092839846e1d69f82125803b00e946d177c49a6d09d5a72aa14e08081429a2878e7e0449b756a14e2b49caa0808142390879285687d21268a3e17747d37569caa853820284e94da2aba1f653a449b853846a7568ad2390875a7e0849a51947933408d4e11c8a4e988446b11aa0e51e3dd9a1d6460702f860669e475b02f86066a046ef1bba1391d4d5a2856472fa109f811c0d97e16143fb11280ba17583f91bfc86682d46ef8bba2e20f48a091a2c476839467f11ea0e5189e24a8b8460b111a0e5177e24a4ac45db269a125000d3d2000447f112847e7e09472856437702383761238cb60f54507869819e85c85060a5841e9ba9caaa8f8b5e89c8d1e071a42e1768fbe3bc8f3e04aa13a93f95aa55587363fe97361a2904a81692ea1b5921a97186d26d0974e7828b3248c85b1141c19e869a1720a5841e36aa6ea72aaa3e964a27207185da3ef8f3e3c9a13a93f8736141984e03a86be155a05a16d99867639981141e1a6555a54665185121439bca85a8cca00d9d5a1828606178a1267e0a05a1b593410efce7e651432b24ca16d0b6d3ea1fe882650c94463df943e3dc82da60b94410b6c82651194324fa87fa4c6a22a4b8a812980a1090a9c2a6963424f628a6ea1688dee34b824e38f42a70ca854e1569bf5093d8a29ba85a234b80564148aca7d7904e798850609380223118dea8cc8c4e0cb8c8a0788dca0a998e224e42a7)) (q (ReplayFast.packedGroup 6 0x1dc0826d0807681682360e5807627a4083141800201da05a01980827fa855617280ca05381467e08d5605284aa856a0e65fca13a33f817a5f483ae45f927a0649d4a2058d8505ec00201d808215580ca023992d052c1467e080ca030807681680827fa8dde155800202391d29918a3e29da15a84e8cfe1fa844d051c0020e0807602085560328742030808e816806668c848e8aca79a30182c229aa0e6a0a9e162f1865a1f0a12621e884e2669879032c0760209fea000808e8168066756814a0329f82123a2b29e6a8ae0b98a3e29da15a839a13a33fa63a49e92868b791b274f837670785321e7872621040cb756a05a7fa85ca37780660008e4268b9a360f88d56a4780be19c8d12450914a454998661581f249791da85684ea87aa0e6394884a2b58b2641ba16e62886c66019e221c9a0b621387a6092885a25f84e20cf8c9a3b6817a89183e62f68fba8fda219020c14602081827e04083000858672a808e01da05a0199a3212380ca8aca79aa2b8c0628f8a76856a13a33fa63a497918e6269d5a1d282c2020418300081461619caa01da05a0198d560608a06756418301d8002051858672a818689b917e81685d6839806606086e68494183060a059061e05a1758d568398066173a6368499d5a060c64e26f822a52a41471328002023807681699868568d4e051848e8399f820609d5a061a16e2c9927a89b85ce75ea12682d88667634187000808e1329986856a0e61239f820609d5a05880c21d285d635398a26d69e221c9877e82da29e75a87a653fa61245091521938ace61591da84992b6396837e26689065fe41831758d4e01980020e49a2e68d94f202f9142452915289b985649791da45f8b2685b98a26d69e221c9877e82d87a6092837e1388c9a32a8eda6f1a63a6bd8e523ee8fc2289827e05e924a44291724c585769d781fe1ad417b0bb82bd051c076816814608a821272a93e67564147019941102cc4a203e4077141800201d857a839a1728a889ce25e9ca901dc0767fa407f019800216483ca0519ca901dc0766d08066000807e129848a839a7027e082fe02e85ee0fc914e43680b2081821e7569caa053a2a502cc7f25069caa9ba86b901fc506019800219a859272a821e5044077000808e128850601f866a72a80b201d9d5902ccb36474407705180021ee81fa45a90ee05e807697da139019c43202c85060199d5a000807e72a81fa19a857a7fa85fa03a941903ec50619a40b3839800202c809a816806610c8e4268c847a11d84468569b427e087028aca676359a79a998867630182ce29b87ca2f140b38168432000838215580fa6d0a0e611e84468569f825ec9986032a2b299d8d664d0a6620b398fa02c40fb1a2a059019c43200080666d080fa060a05a11f8555060c0666d081824b0872d060c06655140fb1a2a05a63a8456164406710c8002030808e04b806601fa05a19fa15a2a0800210c806601fa05a19fa15a022c002023a7f2030812e3018a6ea61407f141866a164406710c800268c808a01f9caa00080660228432141866a15e9fea051a14e02380c204b9f820de916a43b95a28568a7e84e80762ab8181022c432023a7f2030812e3019a3281685561d282c2020860a7e040831919e15019c432000808e030812e2a0a15a019867e816406710c800268c806601fc62e439840a99b40670008432030808e04b8a821d440037bf8372000806601f9b42030808216d824616c408310ca646a24a15901fc472118843e03e406701985b6169a05a14d8372020807e7e08a7202287422239b4202595e208d9f724fa408b29c82d21edaa968a7407f01f81860229b41061c06616da05a0009efe7249932126408b019837216d8526940408301f8066169a05a0dc85ba191864e7e0a126269a2e68168d56173a0e501fc37201985b6169a05a01f86461939f8284989a64f99b4208d929101fdefe0dc85b61caa13a02085a68169bca7d0a80626a91e264b93a67e095e26d082360fe40670dc82766d080660619caa16c808a01f821e7979caa85c84d61cda1ce93f408b3558d4e022407f0619caa00083727bf807e85692c27e0a0e60c1914244aa60a0e8a11e1d7a13a79b9e210c1e0e60dc818616c816272a806609d9b427bfa642247879e1e9a12682d926a094821e0bf83064fa407f09d9b427bf902244e925e340837206185b205880660008b322cd8d8a85c81e6292807e008a13a8c3a16d061c06609d9b4200083727bf8186126857e4499fea5f49f824b09ebe29ca15a0c3a0e66d08b2a7ec82fe549430f292a55a84e4187141866a3ad84be2cc9ebd019defe09d9b4201980020dc85ba18b86227e085b298b814e450912a126872a061427703a827616c837203080022cca51509dc3720308002091c6222cc9e0d000c3727bfa0e6000845e11b843a03ee05a022e15a4b09f81000c3720009b4283985de0309efe0229e224f2807a03e8276091a99a0e9a16e346a13a29fa5e2024a39a2d8874a) (ReplayFast.packedGroup 6 0x83a820a2729429022c5d6901407307a82aa7579d264f09d11019c07e0188076a2a8f7e0008e7e20e80ea04e808a3688db614d8e8659b91aa019908e01c8f8a4c984f69ba8dca999929e63b8f520ca902e3ec977d01fc06201d8f7e06780ca01f883a03a813a0228b3602ca7260319ad27d6898a1188bfe7958d2a02f8dcd031cd6699f8dce8ed8d2a37240bf22e87ad02cc08a2cd856a4758bfe02f407f0678f7ea2a8076018807e03281ea0aa80b269f80c630b8c320359d12112845a10f9d267559d0a19a8ea21eb838215e8509035c0c630c807ea2a81ea0678f7e01d80620aa80b269f80ca0359d569a798760eaa84e00da3b648b8ea215540c701fa8aa07a819e3df807601882aa02c9a7e03280c675580d71209d39032d63259190ae59240c7067807ea2a81ea3df807601882aa3228eb61a39d2502fcf7e39f883a9de8dca0238d2a04b80c635740b301fa8aa89c9dfa984819e15a807600091d66ea9d3a95985c22739d4e2ad971d022ce7e03a8ec501fcf7e067916601f8a9e4e0911242e9d3a0229b2696d8136997a5022cd9c7618ea0de48b820217a9419022e272262407f459a8aa3df819e0009582022866a02f80ca03e802203680d603f807e3a9814227ea20e02c995d050d0ba71d9f6a6c9a0e2837845a0898ab251a407f022916602fa8aa03280fa00880da03f8f7e067a3963ae90ba2cd807d03fcf7e0678ea23ada39689290ba6c99aca26240fba2a916602280be032819e19a9582a5d98360799e0e059815e16c9b6203f8c3203e87ae3a8850903fc5b28ad8f7e9f292c631390261c5901696a995e27e8f5221840fb3df819e30c8c626c7a2e242e9b268bc8989032c0c296d81e502fe8aa89c8b9e7ec408ba2a91665608f7e067855678380c202c9fb202240b30ea8b428e5408b42e868e80c407f2629b2501de8aa3df819e01d807e02c883a03a813a4c08a5a14d956e02240b35609cb602c80be0329e0e030a59d032c5567c186cd02fd58272d821e6d380c2079a27277e40b372d800250c943e6548ab28558b3650ba2ee16d8ce637286ce56ea16501fc0763df819e7598a9e444808a01f942a020c2da508407f01f8082819408b42ea0f1020c6ce9ba9cb633981f61289b4d01fc20a07f821a6d39cb68558b36a854077a2a807607a9d6694a99125034077a2a883a03a853601d80663ea8d2a8ee85b501dc0ea39f800285d8dd604e883a759807201d9f8e190881901dc0ea8198e7e85d85ba41b80be9a1a40501cc5a615586728ed849299f4067193a3ba1554003000850650a800220994463dfa17250f90ae5108063319a7c900ec7ce50a400f01ca2c5000c00e8168062000803a9559d5900ec00e084a059000c03a003a05a000a16a72a855607f9ec2756406308d9b4100ec00e090a059003c00285a8ea60039caa08ba14d003c00285a800e756821600e400f003800285a8efe853823a4f99b41003c00e7e0800285a80626d0806685382167568ea28568d521649efe01da0e6177a5b244e925e01fa13a85382169569d5901fcd022908d8901dc00285a84423a8a159019c5927bf800285aa44a7fa8066756807601f9dfa5fca13a766a60d01fca8229da15a987a13901ddefe10c90ea42da0e6449a11e1d783a2788a13a29da6dd019c0c218f8af29454063000a16a08e803b3a9a14d003c00285a8ea6000a16a18ca8526d0400300e800e000806212280f9018c07646f403b0199f8200ea05a018807e6d0929217680827e0803a8168062175800e000808a1fa8555022c64e506408301f9b427e0803a0188076853800e0199d5a880875a37780060509fea0709ca901fdf8200e8076003800239099863b040638168076090403b00380fa01f803a6d08076853806600084a68568a4e0189d5a880875a32580068d0406301da14e00e9b4200084a68568a4e839807e00380660209caa01891a275b83f616e86027fa87a66f286fe8494083003800201f803a6d084a68568c5a84e80aa64b407f00e9b4201da85100ec00e02c8001003c076853800e72a822e00e800268c807e6d0808e0229f82020848e8aca79a81690e6301862e102a801022c00201f9b42019808a1289411022c00e72aa1a6019a05a15585d61ab91868c7818501fc00e72a8076853806600080e6018808a7e0807e81699fa28f8a468bba13901fc00215e807e7fa408b00e800e72a807601980023908082816857a12292c218b90e67fa945a99b8d7617da5ca84982de022896a3939479022c076853a15a000887e1bb4083869846900ec00e72a807685380660008e4275681422b482021819f8200e9b4202d991e7fa857a81685e29bb9e8606f403b0e0808e1238039003c07685380660008592161a05a7fa800e756821a98a400f000859201d8e420039b423b0800201d84aa022400f000859281685867fa85ca3778076853809a019823e506a49a1ab8006003918645f90d68b797d203f84de7e08a4e196888e856884e124a3561bea261))) (q (q (ReplayFast.packedGroup 6 0x3edf4a7c2877276d40d725584ee1999fa1032c0d6032800102ec04e0d6408302e8081015c17216d404f015804e27b8056013a1a69ba85b603e89de1b2810624a82c679d4107013a1a69ba805616d80fa1b28bfe00e8ae6135991245740fb015a1a69ba841e03ea566277805601385b686986d689c8136041892a24d850e0c9a5aa1cc410701385b61b5a1a64fb82f656f8103372a30903ec04e869a6ea1b285b501acfe23fb8f82451404f015829601a901a0e0a1a615580fa040a2228c28bfa0138d3e267410303ea1a69c28106107977e1578002383975503ec06a406a1a603185569c2982263b83460a58106600810249b877a10780faa8f977ea2c903240d9ced040e1a621e8ada5728926638a22232292c62cc813610781ea3e5aa3e330406b9c28102406810686989de27a861e653841e7c88a2e268806aa8f81ba5df9bb66ee90366ea406b869a70a406810227a89de187a27a6539f2228b89a200ea27260881068c2a0a203e8eb69ac98a20ce806a4fb810e5698be240d8df64b29a3d043c57248541030418eea86940ff1f89c6d03ecfe23ab81c5036c55a1588001035c0d60f19ca1035c57274a40cb820855a734404f0138fe1031c5467c140bf803854273640b70db942d02cdaee08390c9022e3b2884408311690dd01fc82659340779baa02101ae1a614f806aa7485721f79b8d01ae1a601d807e15c9b8e868a1ba7e686da01a8a4a02e9d96a0381021df9e424338c9e834407f7329cf27399a727068d0a292806a02e8d52a954077869807615c82fe69c40776e386da0be98a2790405340597fd00ec05200ea8aa01da22a018942e38294324c694364b897c64a3943901dc07601f80530678052511407f00e8f7e50f4077107803a01d944242b807e30983aa50882da62a92a501fd0aea2a807e509a4320ea94220b698aa50381ea94a9d6501fc05e38290ae68e9432317a8aa50d8a9a3ff90464ba92f64959262503807e50e8c620d798e2020407f42b8bd23be8fce85e942234b89f901dc41e50a40736d19b3a6978dd63434067097810d017c19e3dfa8aa01d806201f8066017808a01c85b616c80be1b34073022805e01c806601f806201da8aa3df819e9ba95821b3925237e80864e082aa69f408b0178e6e398806601f806201da8aa3df819e0e0808a1b383b60eb83b28eb8faa4c991aa0648b4602d8556560985a0548aa63188f5a95a919e02c82aa257896a1c440b7064a8aa3df819e63689b21718c623d68b72467804613e9e2a1c491120aa80b37589cfa1d99d39022c05e01c806601f806201da8aa3df819e000a6ea022855664d83be32982aa6ea8562749408b9ba8ea21289b3e6c9a8ee697405f01c806601f806201d819e017808a9ba80b612880b29ef40b70678076018807e0198072017808a9ba8ebe15584aa02c408b1b383ae3af87165ec84924239b466bf9b266b48f5617589ca3f29959017c072019807e10c806201da8aa3df800202286ce4949fae14d8ec63af85b61698022009802a017809e025956e3688db614e9582021842e6cd9096423932669f9b466ae9ad2342926a9fba9a27b1408b9ba808a16d4073019807e0188f7e01ca24a02d8eba3b18db61b384a69ba80d246e85b29fba22614440b701ca24a039806601f806201da8aa3df819e39880c603285b29ba80b5032e2e203286ce3a8a6ea2c19dee2a3942e5d1974242b8521032cece155849256085be9bc9419031c07289280e6019807e0188076a2a8f7e0678002031a2a28b880ca1b383ae3b3a75a3d694be371942e9d2a151032d93686c83be04f8ca60aa9d4e6ea817e75440c739880660188076a2a8f7e06780b69ba80bf64d83be4578ca60aa40b701c80e6019807e0188076a2a8f7e06786ce4948ece16d94d20278dc656093829bc82aa50b9d4e2919d5101cc0e6019807e02d8ea614d80be01c883203193fe0ed83aa16da3b688e40c7a2a98da2cda3ae1748c7a26c407303980b602f8ea614d80722cd806601f806206784ba8bba2a20319936908941a50a868633d40c703984baa2a98da3988f7e0ed83ae8eb932626c85c6318a64e3d694be7e2a14281883ce85840bf3a9853639b8b36019807ea2a8556169a6ea560985a8ed809a0ed805a054a3ae46a815a2d18c4e31e9586174a8c102dc0722cd80e6019807e10c8076a2a819e41b80023af86ce9ba808a122a2ee02c894202f80b690581ea7ec89ce0bf952102fdc121529f4d02dc0b6a23a13e8579fee3428a4a89140b3067a0922ea8bc283e831649d408b9de8062a2a8f7e06785b2034a0961148c629fba0fa61782aa457407301f80623df8db63a78eb614d956e14e908e3e2932601c85b6169a6ea616815613f9fae1c8a1c23d4874d01cc07e36d853655b908e4c98dd2039806610c806201da8aa3df819e41b849201c90427ec808a560a5661559e0e6f2a5a60eb819256788c5022c08a7e19f5a74485e20829419022c0ba022a05e4c8a405022c0ba0229d5e) (ReplayFast.packedGroup 6 0x5929632033964e58a97aa23980b9033c04e59296323df964642b80ce579895e62a866258a90ba90c901e58840cf01396325928f7e5aa40bb55fa56659040a3579836a504407b013962e58c889a592402b021808e16d400f16da1d21694007003802a040800e001802a03a80ba028804e3df964e58e8dbe58d8d9a36b819224382ca59a934e01f807a5928b2292fa1562279641028c0ba0038d9a00a80ea3df819224382ca02880fa03394925d6975e22b80d503ec19236f8f7e04f97465d290a6035e0661a88825033c90e00a800e36680ba0b280a236fa61600191d603a803a03c89da1a88eaa6c1941e7eb996902ec2ca013800e36f971a001963202e80f250a40bb013800e5c78dbe5c6800658c80ce3aa91d601380b9033c04e243802a0038d9a028972e001963236f80ea16984ee0f791d66ae941e1179b2502ec9da50a40a303a8aaa29484f61a9400f0b2890e00396669d1407b0139265003c00600a80ea3df8fa216d85a604184f2028a5021198151001c02a37082ca003802a03a80ba01e80067a682ca2fe8dc2064890e2aa96663f780d68928f222cd8d0610180ce12e40d70a790c67748746809407b0b28bfa370802a2438e2a5959076003400703e80ba0b28bfa370843200a81922438fa205180061d1807a0038aaa5998fde035a56643140d716ea0b2340a2c644e912a4979182185a25209e9f6682e865e82b40070518dc202e94860b28bfa00a890e3e8803a050800e5998fde24e8006787400f03a85b61698ebe494864a261400710c81922438e32035a94e0019e263a59e1a08c823e0869bce424a55674c400734080068949dc249f858e44a800e6f3414737080ea03e80ba916802a0519bea08a8039051c04e3df819224e9d9e0528f02051a249052dd9e2ce87e654f9ef6a2881472cd97ad050c04e49d40bb0138dc200a80ea064890e0509d4202e88aa31a8f065958b760a78146153855a9ba9bbd051dd921ce876e1599dca77893b60668719050c04e370810603e843200a80ea16e81922438fa22aa96663898e320f7a3ce21284ee16881423b2816605291628b7a29645f90fe051873a1da83a205e414b168814a1ce876a057817a43f9186529817e5549e3678c8006771417f832a0ce340a25105eddd6554a029057cd1a0e8913a44a925e46090fe0578d863288d4e1379fb5057ddda554a02d052c14605289c262c815d059cdc28e8a6d22988f22145415f0579f2e7a28cfe1378ca2361415f9a89e8233fa251052de7a9a89f19051c5a27a99e6a7ab8dde35384de45894a63648d8628f8cfe8e89e9d050c04e00a80ea37081062aa83de13b85a224396668f38e3203e843216e81923e88e967738f220a7a6d205081462de9d924319081051c04e2708f021aa9da676b9daa4618a4261141431ce876a1db814227086aa461a2960e89df68fa9e39050dde24319dc9041c04e00a80ea243810503ec04e370802a03a890e05080fa041c5a63af8e7639a86a602e84ee0f740fb0138142370843200a80ea16e890e3e880762aa96663898e320f7a3ce21284ee16880fa0419f367a39f463778d4e13791625298d923618a3e33fa3a27c74107064876a1dba5660a79eca8fa9e4503ec02a064890e39d9dce3c8829e7b2908a04180f9050cdc210c802a03a81922438fa27c2a06685980a201d96663898e328f381427fd800685d8e767738f220a79eca78b908a1dda179001cd02894927a49fa2de44a9d3e001a2c5050cd021639cb6641a50e44e9f8e497864a894a175028e1667c28d0203aa0661698ebe19286567e39bc6759402b00a82ca2438bfa0288c624b18b6e37083b63c89079028cbfa00a80ea24380a25ec8ebe39d8e6a1a9a7c605140a38b88bfa00a82ca03a890e3bd814233a829e78a90be028818e01685560b084f613b8c460528bc60578d6228e414300a82ca243814237083b641e8f7a47d414300a82ca03a81420528ee63e98fe1054c04e4d3414b00a82ca24384f613b85864718dae0574143013a2e23bd8bfa00a82ca03a8192243814213d84ee13c85860578dae36687aa33b83de2d1803a90881521939542052415f01380ea2438ebe39d865600e86a60f7a421050cee63e98fdd00ac2ca24396663898e32162a5662aa8bfa05181422fe819247daa9e3fb8fe69fd908a3aa98ae00a8dda572a349051d7b2528414305082ca16780ea051a7f60088026028815e7dc803a9d698ce908415f05081469fd80a200982ca8b88ef62fe859e24396662aa80ea064814a3218c2a0548039055c04e6ce9b366a59a5e3c08aae52441539d6a4222cc8f19052c04e2fe80ea6c2803a2629a966bf87623c041470b2890e59991f5050c04e2fe82ca162890e5998aaa0f781423708fde9598c8656395c9050c2ca2aaa28a3bd902601381923bd813e3df81464d3814200e41472ce88ae5e1414301380f203a971e5c98c562768a022cc9b06065972104fc04e5c688ae5d1410f6c89aa21cf9b4d041c76e1da9e45)) (q (ReplayFast.packedGroup 6 0xc9c04e207431701388050c3c04e25e430701395890bfc04e21442fb01385990bdc04e37942ef01388e90b7c04e4ab42db01388cd0b4c04e23542cb013a3c90b0c04e0f742bf013935d0aac04e19a429f013980d0a5c04e5c8427f013981109ec04e571427701396d9097c04e5c7424b0139521091c04e5cb4243013973108fc04e4d8423b013935908cc04e25d422f013968d085c04e57f41ff0139819071c04e605408b013981d01dc0763a48b3202240e3422873101dcb3201d8e9a022cc8e3228ba664a407708580762cc8eca9298c2e02281f203884c6992408b013a4a63198c3630c8c2a01d821608b808a2cc8eca39c8de27ff80b6892a88677ba8aa34d81c6a378cee38f81fe25f89760f7a37a0f0878600e81ce16041ff0138b32892a8aa07f9416a5f894e1c189c606487ee97a88c508bc3860e081f1022c04e01d9ffe2cca24aa2180b62ba8216a2aa4a608b808a268a53908bcc362cca1d9086cbae323421703aa45907fc04e22288861c2898107cdace12e807906fc70657c41af2e88a4a06b407701d81be028e6ea38c40772cc807638ca24a92481f2977a47604d86ce27ca45a3b285a239c922e54385a22cc8eca916882226880a28e141f301d8e322cca24a9249d162aa83821658eca39c8d06a5f804e023a24a00e86f28e483ae68a8af627583de4f887ed01dcb3297a98fe89288923238c8a2e98c2e8db8afe38f8d363a685a201d9c7271a9f263eba1f201041c71628e3e2aa8c667d741bf2cca97e2cca24a924aa1506ecb328928ece06e8d4692481bd070c5b29ba86ce47541bf2cc83561b3a5d506ecb32892955e8d3419f16b8041066cc6624b861214741972119e7d061c04e19a8579054c12202d404301097660518b32a2a8151010c146010833e81a418389c80cd010c146584804289c8102054d782892a97e00f4043584815201096a22cd80ce50f80b61b49781054cb12051961201096a248a917a2cd80ce50f80b65e097561a58a2623b8b3a91f8856490905a5c396ee3fd84ca0cb894e22140a30cb894e1bd8881010c04e5ca95da0108a5a81a40430138042319972a0289781010c042051c04e5ca40435e080420549611010d77e051970e226943e5e088da540a12e25880424c4922689c975602d81820db8a9e54d418306881da48e976505fc04e2aa8e7e04e92e68798fd620e80523e48c2e9198cee13d909905ecf4a23741674df8079057ce8a256895276c4147013972a051961290c9782054c36a2094147a8895d904fc22a81940cf013a8aa0408f7e03380b65cb971e5c8813e5b6a566013972a3dca4ea5c9945e44392360ad921a548923a0688a9d04fc04e040a8aa5c8971e3df972a033972e02da3960d78e429e49725040c0ce040813e42b816504fc13e057817a226814681180b6959a38aa31a145051c13e05e889a0578152546896a04e814684b4153040882e04f815205ec15e03391225bc415f033815e059e5665dd80b6a2a91665d6803a5da95962b7836e0399fb254e415f04087fe04f8153226a0f1051c8d254440cf401813e02da2c200e97ba63c80ce05188961a7a8ca054836e4cb4153018905680c41470138062382a9123bc90065ee803a8cb897a5c9a33a5c740cf0138f7e40a80ce5ca413f4a0815204f97125098c666388145054c13e052804e37c8c665cb414b01396f904fc04e4a096fa4a0942604f814a0db8a5a547414b2bb81470db951d04fd2823df970e42b80b65b58f721ff970295997a65c2410703c8079040cf7e040a8aa5d9410303380b6040970e2268ffe289943e2c7805e5d58e0a2a6810648792da917923a39096a2068896e4e14107317920a3848aba41289fe2808ef29cd9771040d8aa57640cf3df977e63c95d902dc1063df8146040974203380b65d140cf0519602040813e5bf936a0419006879969241a97ba0338061051c1460404107041974902ec8b202e413f04f8106040974a8739602051c36a50b413f04181025d2892e3df813e5d1410704081063c79525041d8f25d18102041813f5d08c1202d41070418102959803ea5f8b325ce973620982e25b788565a480ea80d41072ce8103013971903ecb5e00140cf41584cd02dd0ae95996025cf8bd23be80b654980fa62a96fe77992f64988fce03340fb0b18bfe5d2860e035c8ca55040cf44896dd02ece0e000407f0b18bfe18388ca594407b01e964e3df807e591407b013963201e8c66028d8e2959803d01fd63a01ea22a58d933ea4480624b897c62d98ef24fe964101ec04e58c964a01f8f7e59190ae02e807a83c97aa20b950a81180a101fc04e02e807a58b964a58c964e42980ce58f807e89c963a58da47e58880ea81987620db8c626389509033c04e592963259390a602e807a504a2722cc963a8558b2258d40bb013963203380ba0da807d02ec04e033964e592963257980ba59189aa58aa6da4c4922601395e658c807e89c963a58d836e542a36a97a81a248e963d02ec9aa0138fa2) (ReplayFast.packedGroup 6 0x17cb3602d400301c80b2017808200080d23729f2a2cd80b62929c9e15b9ef1034c07202085b2000817603a80b2017815600581d689287bea5f80f5020c05e020817501cc05e05d8072020ceb2087407301780d205582a202c81762cd803a02d80f203b818601ca742838808283640d3034817503dc0f60b9e27202d40f703d952a54c8e0e9bf97690a8c17612282a9087ceae05540b302c9aee9ef805e05d82aa129821d02cc17602c8eae05d80b2017821f3ac8155034c4a60aa40b305d82aa0008176697856e6aea27a10c80d1017c17602c80020aa84329ba805e697856e6ae848a034c0726c9405f9ba81760aa843202c805e16c848a01c8941017c21e9ba81760aa843200e80b20a8805e00581d61ef80d22fd8b362a48d6a3ae40d30058e026838002080a2ee00880260349e0e4e7850e4bf9baa3188c4e0cb84290a8c6229ac421f0878039089cc664af40b30a88d3205d80ea3ac8eae02c83862c2a8869b382268b883d200893de2fda22a62d87a210b9b7e010821aa2942a39b48b0a05de6ea05d427b1f8a06505dc03a0839afe697869e05d825d083c2360879c5102cc0b2055862625140b302c8079080e2ee903a30e0d540b305586ce00e80b21caa7e102cc1561b3803a03aa24a9baa2e202c8226337915e083820269742279b380263c540b302c8195077cb0aa21407300e807201e86ce12fa6ea077821e729a59a01092fa02da2ee2929c9d086c30e2cea4fd077e6ea6d39b3e6978fba0c380422ce8f7e93f407303a8eae3ad8ea200080160759ad26d19b3a375a20269f807a56084a601c9ab9075ceae00e8eb6892807a1b384a6371835602d92fe9ba8cde0898a4672741c319181bb9938039061dad27de8a4a7df41572a39dee02d414f29280b5051c5a22b29f5d04dd7b262b8311047c8c201040c32fd80b501dd2be02d401700e8b32a5f813602d80160308076a1c811e96da50216d81463a8aa29051c0760308016a1c813602d8bf628a8b322a1a49234e81b9047c13602d8bf628a801603080762cc8dc60478a869248d3a0d5815504dcb3228f814607781368c28041051c016030807607085a504dca3e05182e600581360308076053aa161b385b5051c01603080762cca97e05141571b39251053c01603080769ba85b60aa84ae3c2414728faa1604d827a16d8b22075401708680b60518e72a1c814e31181dea2a8b322b98ba62fe9f2620f892e0058d7e5c98042090815609140172cc8ae62e9801601d8ecd055c12a3be8f6e4288155005c0160518b320539f26311a8aa39c883e24b821a399a872077838a01d86ce20881060be8fca4518185005c1462cc814e7c98c46a2a8e7220f892e086a87207780c201d8abe4bfa3e21b3874e00ea97ea6280163f282fd086c146a1c80c201d8b3228a8bf6a15934a609809e16d4147051821a9dc80b5086c14e051832aa1c8b328d281de26897260108c4601da8aa0908f6e091812a0868efa42888ca055a52e35f8d823b0807a1b382a26f2432b31180764188e1a4048dfd051c14e268a8720778076a2a8b3230b8c363198afe2cb8bbe02da5ea05183522328246086cbda5c98242472832a35f8d823b086ce01e41d733786cd055d576280825d053cb3289280c201d85b22cc814e8f5809e28a9ac9041c03a04180b5053c15663f814d055c0c201d85b29ba8156a1580b6030807616980ea16c8b321b3803a8ed807a03c81868d28c2e28c84260758ea23488e1a0d0908aaa58731075ddee3ae989e3998b224dc914606488ae097418701e902a02d8042a9f8d8277b81736e090366e14157a1580b60308076169834a0538fca05586ce0418039055c0c201d8355053e856030807616c81721698b32053a6ea1b382f9053e8aa5e180b62cc88262ce975a65a8b228ef40c301d8b329298c66318a2e2053955e02d80c200e81d6061821a1b3807aa4f80f20558fca5d641579298c6255780b62cc803a03081d601da2e2053818608686ce01ea93e5d480ea30b8a323198c3630c8382a2a958e222815677b8eba0b08e6645182ca09797565d7831a5d641570758b3201da4a6318a2e2053955e02d80c2061821a1b3a80e30d8c32319958e2228d3e00e807a03c8c2e28c8382a2a8ea23738afe0d08bfa4518bbe06482c20c48156043421b0aa84a60ce418707580c255780b69298c628b88c6630b8076a2a8b32077857a06189a27ad84a62e98bbe2ee9dee3ae8fee0bd8afa61488ca0ca41d700e80c2557814e2cca4a630b8a323188c6630c8c2a0e0807616085563b38ec66a4816220889a22d08e6664d83c2075821a07397ce0cf87862ea8651030e4a630b8b320308b0228d8345030c0c20d1c08e55780762cc812e12a84a23b3414f2cca4a630b814e95591ad0cfc38234a834633b414f929809a30b8b32063814e2c08bbe55c833d0d1cf6a0eb8d5d0cfcb329298c2e2c08bbe30d834e050433b77b8b065378a42293898e6d9404f01386c10cac04e23840530138051)))) (q (q (q (ReplayFast.packedGroup 6 0x2a480b503fca8602d40db2a280b5031ca6602d40bf36f80b502ccd9e02d40af36c80b5028ca7a02d408f04480b501cc11a02d40672fa80b5015cb16630404f00480364ae9085004cff63fe801203340372c6a7dd00cce0a015401300097b9003caaa000e6ea00c8002004802a0d28c66418900e404800e6d6a73e66180da4a780423ee80fe1f89ada09e4033319800200c803637b851a3218bf62ffa47500de6ea00485a234d800202383d6265804e6de819d00cc04e004a6ea27c8002319901201c808e028803200d806657c81d647040670cd8d3602383d612389f237b816e3138bb63a5891500cc00201c89960239012004a6ea27c8d360f5806600c800201c899601380129ba98f606740a3004a6ea028814e02040a340480a205a816e2f240a301c8d36000808e0f5899640480129ba89f201980333c5803205040831088ae2156852a70d40739ba801231981460139c7280880fa0108fba248404f3aaa6ea0048002661814e0a940039ba80020048c6615584d2000801215585b614d8c66418834a402863634f94b200983d636886bd000e6ea88a8e2e013826ea2180b601c800200e801231985a205180b2020905e18d81620028eaa7088a4a02f8e82694408300489f2319804e047965a005807216898da0518aca88a8e2e09ba88602d824e41380ae3139e62073816a0cc82a69a08eaa07c404f000819222aa22a00588c2959804d01cc00201c819222aa22a00588c260a804f02d803a0a5825e013830e5c989ba2a540739ba80a2000801203183ba88a80b6080807206b852d01cc0c60ee80a20e08c66047965a88a820202d906a005803a00498da040816205a996604184067d7810a01c821a020410700484c1040c0126248f15031e22a38b83d600980a200e801202d81223ce807a010869a03c91cd028c3823888e2e00e80123198eaa04080c663983d61608022009811e59695b602d81221df810623f864e028a00620d8a32078410700081062e84123000803a0048c66417863601e80f22e8411f3338f2e23741033aa83823888e2e000803a0048c66931990206493066638dc636880b633b88de3b89c3e088855a1d59c8271f8a4669640c73888da205e40bf000854e1569a4502cc0b206f862a71640b37279ef2154a04d004e6ea0aa819612880021298382053801202c8b0641580be086a22a077810102cc0120aa819612880021298eb225094de0318fba047401303a8c6604280123ac9061004c0ea04281960538c66004906634f80b24c180aa3d394b902cc2aa12981da1288002048810202d857202c401305382aa06584a200480ea04284a638592aa07d419703a814e31984da9ba819507dc03a048810202d81f653d41db4d5a1a9075c77e6d6414f05380b6073c03a2c78b22005974d053cb1208940db4d480da55e9ca5048c2aa12884a62a341037309a667338a8e05340cf09180ce54e836e0758246033953a0d981fe58540cf091803a0da96160b180ce04881ce5c482c208297860408f7e2bba65207696f1082c0ce5a982460739712234803aa568b3a005976a2e59759048c122073c1ce0059769073c24600e836a58589aa5bc98aa5e18b3a03396a62159759048c0ce5a9824600e836a5858bfe5c488d20488aee90986ea5e1828aa5682465e18b3a03396a600e836a585938e5d68a9e2e581ce5da4123091803a0da961604881ff89c8101048c0ce091803a0da961608c9541033c24600e836a585938ea889712048807a89c80b603397862ce81fe52696f2877930a4c38d9649892460108fea287977609892725d641ff091803a0da961689c80ce5e18b3aa889712236a95a048807a1a881920b0880e17c89d201091de5ed8f0e3b596f1076c79e06486e252091928274123091803a0da9616a8897120b181ca2ff938e83f91a65bc81920b086e2076812252082560009b1a1aea1c208341db091803a0da9616a88938e2ff91a60b0819283f96f25c480b603397862cea1de21793120c78c1e489983e06881daa839769075c8265e1415713d8155038cda236d80e21e541c703aa266155408b03b83620db81fe0a7808a09f81c632ca35101bdda201b82ad06fc55a1599e9d062c2360819d2d05dc76a1cf9e926ac820a741416730180b504bca26305411737b851e3c58e3288940a33038f321624097168985a06185a60258192028818a0458086a5f8b368e897924fd40a30258192168985a06185a63aaa24a9b4a56a4fd4097168a3b6005818616980a205d815604b8eaa3a4a24a0598d6688c809606f416719b8672255a62504bc5a28ed8016062aa2298985a28ed85a602881760558116034808606f84060598b3604b41bf33b950e06f418b168811689caa15061c5a20558006169818638c81762fe9671061e6ea16841770629e65059cd6e882415716985a29ba8e25045c4c601e80f7106933280fa07e6b040d312d816502cd92286540670458065020da162929a1101cc00267f855a44640039ba8001) (ReplayFast.packedGroup 6 0x9082be09780160a5803a04281ba07880be05b822e013850209d410b00580620a5825e2a6803a074810748e810a03fe5665c9406303f804242b80ce00e8b3a003806263ca56103fcb3a005803a3df976e03f953e04181a206c8a9e58641070418f7e2ce975e00e80165db8b1a2a6923a042a5665de410b4878d964868a022f3945e1f68ef204680cd041cf7e2ce80fe06b953d029cf42445a7360a480a503fc36e00e40cb26da039014c13a0144083a32824a2028275000c00202082a604780c903dc24a304950503cc0c203f40272128025035c1d603540532128051038c84a09640df2128325036d1b603540d37e880d5031c84a04440b74fc80d502ac84a0b240a333480d5027ea220354097212a971024e43203540870ea80d501de2ea035406f1ac80d501ac4e6035406722180d5016c94a035403304f9cb500bc02e74b81fa71b402f08a82126ee401b03080d9002c0ea00880aa016800a006809201b9acd006c0220028ec201680aa006802e35d80664f68031019c05a002801a00b841610c8022025806602881c204c4067008800a025805a10c801a333802e104806635c841635d8bc601a81260c0a4b901ac0220029d163b0406702a8b4a2cf997201a402f02a937d006c00a01680aa4df802202580aa055838633b800a016843252e8a16019801a2ee8f8e99c80b5006c022002801a02594ba285806602a81560e18cee2d1805a2f180c603d401b008809652e8a1601980aa055838633b8b46002805a10c8bbe2f080de00680b61f180860b585a2279840d002c02202580aa00b800a05b8aa2042400b0028022025a24a04280b1002c0aa008805a10c802e002809682f812289294ba01b81e210d402f0e3838a243a26a01a400b016843200880963df800a335802ea3c809e01d400b008809602a815600281068d18c09027cc6252e400b02780920028fa9016c0aa055805a03c866e19e807a03484b2024a5e227987962da80e1034c05a02a80d103cc05a008809603ca44202a81f2996800b00880aa16d85a2163864e00240f3008a249016c02202a806e0168642045406f02780921688646002405b03c8386008809602a815601e8406100811613c84ee043805a09494ba01b828606441178928069043d6264229da21e2400b002803903cc386008809602a8156232810e01e83fe10180f20b6950e7e8410f043840601e410f2328386008809602a815633b80f201e83fe10082de13b887a543870e05e85a103cd326427409734c8d263b04023008805d01ac5a69b485a100cc14216840270b48215008c02231980aa003806a95e80ea285810a009802e2f9819a06f402302a801600e8032025806a38c8eaa2858022009809e024884607ca42219181e5025c03200e801603a80a600880260278092079a6b100cc03a00580aa00c86ce3ac8eb601e80f2029809e21198da02540a79598101025c38a033802200980920298fca34e810a2cf8c6202591960108d8205c409703381920b081de21d9036043403300c803a00580ce02a806a38c8e96285810a008802602780920298b3e31881e61798846a079966045887621a81e20259116064409705d88ae0909da20c1907273f406b16d85a6027a55100cc03a00580ce2c480aa27f80ea012815e01a80422f6803222680d613b809500cc0ce09782963178a2600c9206483921a47fa4020858a5603980ee7ec824901ac0ea05580062fe8dc201a415f03a803a00580ce2c480aa27f807a03c815e06184ee035889a09782963178032481920e48691fe900923aa1982160688bde2a7824900cca9aa1a80322ae415f00e807a03c80ea00580ce2c480422f68d8229791fa480920a4b7815e07881f620a86a22e1903a82341f709782960908c5e2a68f6e3f18ab9078c04203390a25408241057c07a03a801604e8e7e05780d6226825e0a582763178a9a49190362ae41df6b1876a6a741db0d8821502acd4202a8a160178625075c6b2505418b0628691074c25e2c68295073c25e2c681cb0058295041c0c22f98105070c1662fc810506fe54a94785b106ecc6601d41af017a97d012c04a00b818e27c419f13b80d5065c9aa035414b0b181ca059814a9d3830a0a2818e07481b9052c2c6072816601c808e0528059051c0ea65e800e14d814505fdade035416f00180ea2fe805e02f8ece3b28de239d91463f7a1f205b91c505ec09e57a416f34c80fd052c28209c408702182ce04940770178075035c03a035836e05240d7547803a05b80ce03597163df8042959970a052836a42b95fa05e8aee5b587fea51a3a505ed51e035971600e814a0da8a5a57e40d7035a5665c240d7052951e05e804205b80ce00e836a0c680d657e417b54780165c1970200e82e25b5804e5a2814a03a8b3a80d416f63c951d045c38a045416b31d8321058cc5e27d414f2f38c71051c00205f414318681c1048c00259a411f3ba8589046c00e0d2411300082f5042ca3e283410728f8a19040ca3e28440b7)) (q (ReplayFast.packedGroup 5 0x2ffa97e17f8b1201780ce01197624de960a01f802a959803ea5f805e00580320048b1201197625d38a022ff85fe033800600e80420b896e69b6930a4828ac20088a026224047001803a289924100ac03a0da801600c800e5db961a06d802a010a30a38a805e011977900ac00e5d7803a0db953e2ff85fe0338c5e00c80165db81b60da961a001804a00a804e017802291780462f6921e488977a3849262318828e9cd81923bc984a8fb81965bd404f012800e00e975e005976e2c680321a580ca814404b003803a0db953e2ff85fe033836a58682c600c80165db975e2c685ba00193ae02e86ce01e882a012889a0659b8a5bd8b8e121805e7db404ba5f80060178eb6360a165011d75e3158ade2f38a0203980ee26e8b5a8f0953d00cc0325a5803a005969a2c68a9a001836e0daa56654495ee5a7a97e63c8a9e01780ce0688d4a48e8a02040921a058a14500cc0ea001a03500bcc3a30f806500ac00600e869e22ca065007c19e01682ce02d9299003c182007800e001803a0058f7ea6f808664481ea01080ce759a56600a825e08581ce08b829609d9726761890a0ae8f722f4812e017402b959800600e8c120db89b658195f658380f63dc97a606b401f003a9be033a56600e8016644800607a9d666868ffe226812a09780de5c981ce0a59d862a68c6e058805d003d166959809201480ea0128e7e00a800e0078d06322959a3b2402b001803a031a6ea00c401f0178f7e010801639f8146033803a03a804a0038e2638c8c0a30c98e202280f5003ce7e206801e3df8016024805225980ea012814620e85a61558d2a0268cda06398e200380461c591f20a6401f03a800600e84f2193802e062858e00a818d003c09201480ea0128e7e4238f92341800e16985aa155809a056818d003c0920148e7e4238f9203a804a341883a9de98da13d84f23138c0a03880963488d2a1d340070b9801601882960978a9a00e81d2001830604140070018f7e0108bda018825e005829600e809204e82763dc800e0928a5a08581b20ae88f604b400f001806200e8362042821606888f9001c06208f823a09780160a5803a090804e068830606c81a606a80ea0858a9e09280be2f7800e03e80060338c5e029972628080562f5814e2d5826a0998e46007400f02f806201381a2005829600e81b20858a9e0928306090825e01081e23db800e0468e5e3bca2f609d82b644380fd02fc03a018801601383060af81ba05b81e1013c062) (ReplayFast.packedGroup 4 0xaf800e001805e900921e488920a47f8ac600a824a0b8804200998c6006402b00e8022076401f008821600e85fe0d88bfe092401b0078079002c0220738039000c02200a80020058296008822e097800e090803a00d92264c48006004a5ee232890201a82ed000c022072803200e80ea000802a003802209082be09780062a6803e08581ba05b81b203380422468c5e390800a009819e00ba862288801a03c8072054808e02b80b201b80d603686de09d83161ec402f00e80ea000800600380220978a9a00f821606c82be00c816e01081ba0338c5e009819e090891a390801200a8166487922648293124bc93aa9d498d209d88ca0b3817e00780a200b83da02d813602683ea07140270908f6e085802605a8b922e08b8a07b403f00c802a00f930a38480ea00882be00181ba05ba89e02780ce010814a314984a064403f00a800e0088242001a89e0278c3687790c209d403303a80220058296097800600ea24a82194ee5c940039ba800100ac022097803a00582962a6800e09080120928006892a30a0d8972601082163db911e08b802a03081ba32080ce30c8c36430827602082b22448e0e034402b0bc81fa0ba402300c803a005836a00a8012959803e))) (q (ReplayFast.packedGroup 3 0xa5801a09d8012017801e085a8763b4401f0028002017803a008825e003824200180160a5801a09d885608b801e027824a03b80760688ade03f401f002800201780220058296097800e090801a09d80068779312489923a00e81fa0818a9603f401b008825e0058296002800e090800600e801a08b830600d92264c4801e00980aa0654027003802209080160a5825e001803a0048b95007c24208b8e4e08582ee2e6401b00880160a5800a000800e090825e00681969da90c240081a20c7805e48e921e76f80fd006c022097801e0338c5e005829600e821606c8a9a0028002) (ReplayFast.packedGroup 1 0x600e800e008825e090800a0008016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z533:=zl 10 0 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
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
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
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
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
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
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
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
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h14 h16 h72 h78 h92 h94 h102 h112 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34345 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,bk45.2.2.2.2.1.2,(zp false [20,33,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z968,(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),Z968,Z968⟩,⟨Z1421,(zp true [14,28,31] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z165,(zb 9 2 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Z165⟩,⟨Z1078,(R (zp true [7,61,62] [] 0 0 (by decide)) u72 72),Z1078,Z1078⟩,⟨Z1587,(zp true [21,35,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.2.1.2.1,(zp false [6,17,23] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z357,(zb 35 3 (by decide)),Z357,Z357⟩,⟨Z1166,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),Z1166,Z1166⟩,⟨Z1742,(zp false [3,39] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z593,(zb 62 0 (by decide)),Z593,Z593⟩,⟨Z1286,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1286,Z1286⟩,⟨(R Z2044 u111 111),(zp false [3,23,30] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2962,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2962,Z2962⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zl 61 0 [60,63,57,45,29] (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨Z993,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z993,Z993⟩,⟨Z1437,(zp true [14,59,62] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk109.1.2.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 18 1 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.1.2⟩,⟨Z1103,(zp true [11,14,19] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1607,(zp true [22,26,31] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.1.2.1.2.1,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 41 3 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1185,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78),Z1185,Z1185⟩,⟨Z1849,(zp false [3,5,9] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2787,(R (zp false [9,53,63] [] 0 0 (by decide)) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1314,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78),Z1314,Z1314⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2988,(R (zp false [17,53,63] [] 0 0 (by decide)) u128 128),Z2988,Z2988⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zl 62 0 [63,58,54,46,30] (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1009,(R (zp true [7,21,25] [] 0 0 (by decide)) u72 72),Z1009,Z1009⟩,⟨(R Z1515 u94 94),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z270,(zb 23 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z270⟩,⟨Z1125,(zp true [11,21,38] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1623,(zp true [25,31,59] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨Z2648,(zp false [6,39,51] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z488,(zb 51 2 (by decide)),Z488,Z488⟩,⟨Z1201,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),Z1201,Z1201⟩,⟨Z1882,(zp false [3,6,39] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u120 Z2823 120),(zp false [17,20,51] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1343,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78),Z1343,Z1343⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 2 (by decide)),(R (R (zp false [24,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk65.2.1.2.1.2.2⟩,⟨(R Z1040 u92 92),(R (zp true [7,25,61] [] 0 0 (by decide)) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1542 u14 14),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,33,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z324,(zb 29 1 (by decide)),Z324,Z324⟩,⟨Z1150,(zp true [11,31,35] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1640,(zp true [31,35,62] [] 0 0 (by decide)),Z1640,Z1640⟩,⟨(R u120 Z2672 120),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 57 2 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1232,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1232,Z1232⟩,⟨Z1966,(zp false [3,17,51] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u120 Z2889 120),(zp false [17,24,30] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z926,(zp true [28,62] [32] 0 1 (by decide)),Z926,Z926⟩,⟨Z1401,(zp true [14,21,62] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,9,20] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3072,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,bk109.2.2.1.2.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z980,(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z980,Z980⟩,⟨Z1425,(zp true [14,31,38] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z176,(zb 14 1 (by decide)),(R (R (zp false [27,39,63] [] 0 0 (by decide)) u92 92) u128 128),Z176⟩,⟨Z1090,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z1090,Z1090⟩,⟨Z1591,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1591,Z1591⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z361 16),(zb 37 3 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1172,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78),Z1172,Z1172⟩,⟨(R Z1779 u102 102),(zp false [5,33] [40] 1 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2756 u56 56),(R (R (zp false [9,27,63] [] 0 0 (by decide)) u92 92) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z615 u92 92),(zb 62 3 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1301,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78),Z1301,Z1301⟩,⟨Z2049,(zp false [3,23,53] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2970,(zp false [17,30,57] [] 0 0 (by decide)),Z2970,Z2970⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zu 61 1 [57,53,45] (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨Z997,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z997,Z997⟩,⟨Z1468,(zp true [19,21,31] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2329,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z2329,Z2329⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 18 5 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.2.1⟩,⟨Z1107,(zp true [11,14,38] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1611,(zp true [22,31,38] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 42 3 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1189,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u78 78),Z1189,Z1189⟩,⟨Z1858,(zp false [3,5,23] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2809 u56 56),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1318,(R (R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1318,Z1318⟩,⟨Z2175,(zp false [3,30,33] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2993,(zp false [18,20,51] [] 0 0 (by decide)),Z2993,Z2993⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u128 128),(zp false [23,53,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1019,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u72 72) u102 102),Z1019,Z1019⟩,⟨Z1520,(zp true [19,35,59] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(zb 24 0 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),(R (R Z296 u72 72) u102 102)⟩,⟨Z1133,(zp true [11,22,35] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨(R u16 Z1628 16),(zp true [26,31,35] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2653 u56 56),(zp false [9,17,23] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z505,(zb 53 0 (by decide)),Z505,Z505⟩,⟨Z1207,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z1207,Z1207⟩,⟨Z1888,(zp false [3,9,20] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u120 Z2867 120),(zp false [17,23,24] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z883,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),Z883,Z883⟩,⟨(R (R Z1356 u92 92) u94 94),(zp true [14,19,26] [] 0 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk43.1.2.2.1.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u128 128),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 3 1 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u128 128),bk65.2.1.1.2.1.1⟩,⟨Z1057,(R (zp true [7,31,61] [] 0 0 (by decide)) u72 72),Z1057,Z1057⟩,⟨Z1574,(zp true [21,26,38] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z343,(zb 30 1 (by decide)),Z343,Z343⟩,⟨Z1154,(zp true [11,31,62] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1647,(zp true [31,38,59] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨Z2681,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 59 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u120 Z1242 120),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2006,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨Z2893,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z931,(zp true [31,59] [32] 0 1 (by decide)),Z931,Z931⟩,⟨(R Z1408 u92 92),(zp true [14,22,59] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,9,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3077,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3077,Z3077⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,bk109.2.2.1.2.2.1,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨Z984,(R (R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z984,Z984⟩,⟨Z1429,(zp true [14,31,62] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z187,(zb 14 5 (by decide)),(R (R (zp false [27,53,63] [] 0 0 (by decide)) u92 92) u128 128),Z187⟩,⟨Z1095,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),Z1095,Z1095⟩,⟨Z1599,(zp true [21,41,59] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z365,(zb 38 2 (by decide)),Z365,Z365⟩,⟨Z1177,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78),Z1177,Z1177⟩,⟨Z1784,(zp false [17,23] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R u120 Z2762 120),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u72 72) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1306,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),Z1306,Z1306⟩,⟨Z2062,(R (zp false [3,24,63] [] 0 0 (by decide)) u128 128),Z2062,Z2062⟩,⟨Z2975,(zp false [17,39,51] [] 0 0 (by decide)),Z2975,Z2975⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u128 128),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.2⟩,⟨Z1001,(R (zp true [7,19,31] [] 0 0 (by decide)) u72 72),Z1001,Z1001⟩,⟨Z1490,(zp true [19,22,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [5,23,51] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 20 2 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.2⟩,⟨Z1111,(zp true [11,19,41] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1615,(zp true [22,35,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z459,(zb 44 4 (by decide)),Z459,Z459⟩,⟨Z1193,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u78 78),Z1193,Z1193⟩,⟨Z1864,(zp false [3,5,33] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R u120 Z2815 120),(zp false [17,18,53] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1322,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1322,Z1322⟩,⟨Z2195,(zp false [3,33,39] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨Z2997,(R (zp false [18,23,63] [] 0 0 (by decide)) u128 128),Z2997,Z2997⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zu 63 0 [62,61,59] (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk65.1.2.2.1.2.2⟩,⟨Z1027,(R (zp true [7,21,62] [] 0 0 (by decide)) u72 72),Z1027,Z1027⟩,⟨Z1526,(zp true [21,22,26] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 26 1 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u128 128),Z300⟩,⟨(R Z1142 u94 94),(R (zp true [11,25,37] [] 0 0 (by decide)) u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1632,(zp true [26,31,61] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨(R u120 Z2661 120),(zp false [9,17,30] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z509,(zb 54 0 (by decide)),Z509,Z509⟩,⟨Z1218,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78),Z1218,Z1218⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,9,63] [] 0 0 (by decide)) u128 128),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2873 120),(zp false [17,23,39] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z906,(zp true [21,31] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1361,(zp true [14,21,26] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3052,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 5 0 (by decide)),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.1.1.1.2.2⟩,⟨Z1065,(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),Z1065,Z1065⟩,⟨Z1578,(zp true [21,28,31] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z348 u72 72),(m.conC 11 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1158,(zp true [11,59,61] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(zp true [31,59,61] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨bk113.2.2.1.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(m.conC 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1255,(R (R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1255,Z1255⟩,⟨Z2020,(R (zp false [3,18,63] [] 0 0 (by decide)) u128 128),Z2020,Z2020⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z936,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z936,Z936⟩,⟨Z1412,(R (zp true [14,25,37] [] 0 0 (by decide)) u102 102),Z1412,Z1412⟩,⟨bk43.2.2.1.1.1,(zp false [5,17,24] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 61 0 [63,57,29] (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.1.1.1.2.2⟩,⟨Z989,(R (R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u72 72) u78 78) u102 102),Z989,Z989⟩,⟨Z1433,(zp true [14,38,62] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.2.1.1.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z191,(zb 17 3 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z191⟩,⟨Z1099,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z1099,Z1099⟩,⟨Z1603,(zp true [22,25,28] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z369,(zb 39 2 (by decide)),Z369,Z369⟩,⟨Z1181,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78),Z1181,Z1181⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2773 120),(zp false [9,33,51] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1310,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1310,Z1310⟩,⟨(R u120 (R u112 Z2083 112) 120),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,⟨Z2983,(zp false [17,51,57] [] 0 0 (by decide)),Z2983,Z2983⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zu 62 0 [63,54,30] (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1005,(R (zp true [7,19,41] [] 0 0 (by decide)) u72 72),Z1005,Z1005⟩,⟨Z1509,(zp true [19,26,59] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z247,(zb 21 0 (by decide)),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u94 94) u128 128),Z247⟩,⟨Z1115,(zp true [11,21,28] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1619,(zp true [25,26,31] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,30,63] [] 0 0 (by decide)) u128 128),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z480 u14 14),(zb 48 2 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1197,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u78 78),Z1197,Z1197⟩,⟨Z1875,(R (zp false [3,5,63] [] 0 0 (by decide)) u128 128),Z1875,Z1875⟩,⟨(R u120 Z2819 120),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78) u102 102),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1326,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78),Z1326,Z1326⟩,⟨Z2203,(zp false [3,39,53] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z88,(zb 0 0 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z88⟩,⟨(R Z1036 u92 92),(R (zp true [7,22,59] [] 0 0 (by decide)) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1534,(zp true [21,22,59] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R u49 Z2505 49),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z309,(zb 27 3 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u128 128),Z309⟩,⟨(R Z1146 u94 94),(zp true [11,25,62] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1636,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z1636,Z1636⟩,⟨(R u120 Z2666 120),(zp false [9,17,57] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 54 5 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1225 u56 56),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1959,(zp false [3,17,24] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u120 Z2882 120),(zp false [17,23,57] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z921,(zp true [26,31] [16] 1 0 (by decide)),Z921,Z921⟩,⟨Z1383,(zp true [14,21,38] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,6,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3065,(zp false [20,23,53] [] 0 0 (by decide)),Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z160,(zb 6 0 (by decide)),(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94) u128 128),Z160⟩,⟨Z1071,(R (zp true [7,38,61] [] 0 0 (by decide)) u72 72),Z1071,Z1071⟩,⟨Z1582,(zp true [21,31,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨Z2522,(R (zp false [5,53,63] [] 0 0 (by decide)) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z352,(zb 33 5 (by decide)),Z352,Z352⟩,⟨Z1162,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),Z1162,Z1162⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.2.2.1.1,(zp false [9,24,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z576 16),(m.conC 7 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1279,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1279,Z1279⟩,⟨Z2032,(zp false [3,20,33] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2946,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z959,(R (zp true [7,11,21] [] 0 0 (by decide)) u72 72),Z959,Z959⟩,⟨Z1417,(zp true [14,25,61] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk107.2.1.2.1.1,(zp false [5,17,33] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,bk109.2.2.2.1.2.2,(R (zp false [20,33,63] [] 0 0 (by decide)) u128 128),bk1.1.1.1.2.1⟩,⟨Z969,(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),Z969,Z969⟩,⟨Z1422,(zp true [14,28,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z166,(zb 9 3 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z166⟩,⟨Z1082,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),Z1082,Z1082⟩,⟨Z1588,(zp true [21,35,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.2.2.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 37 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1167,(R (R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1167,Z1167⟩,⟨Z1754,(zp false [5,17] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨Z2731,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(m.conC 6 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1287,(R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78),Z1287,Z1287⟩,⟨(R Z2046 u111 111),(zp false [3,23,33] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2963,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2963,Z2963⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zl 61 0 [60,63,53,45,29] (by decide)),(R (R (zp false [23,27,63] [] 0 0 (by decide)) u92 92) u128 128),bk65.1.1.2.2.2.1⟩,⟨Z994,(R (R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z994,Z994⟩,⟨Z1439,(zp true [19,21,22] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk109.1.2.1.1.2,(zp false [5,20,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 18 2 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u94 94) u128 128),bk1.2.2.1.1.2.2⟩,⟨Z1104,(zp true [11,14,21] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1608,(zp true [22,28,31] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨Z2574,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z2574,Z2574⟩⟩,⟨⟨Z406,(zb 41 4 (by decide)),Z406,Z406⟩,⟨Z1186,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨Z1850,(zp false [3,5,17] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2801,(R (zp false [9,57,63] [] 0 0 (by decide)) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z750,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z750,Z750⟩,⟨Z1315,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2989,(R (zp false [17,54,63] [] 0 0 (by decide)) u128 128),Z2989,Z2989⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zl 62 0 [60,58,54,46,30] (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.2.1.2⟩,⟨Z1014,(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),Z1014,Z1014⟩,⟨(R Z1516 u94 94),(zp true [19,31,59] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z272 u14 14),(zb 23 2 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1127,(zp true [11,21,41] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1625,(zp true [25,31,61] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2650 u56 56),(R (zp false [6,39,63] [] 0 0 (by decide)) u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z495,(zb 51 3 (by decide)),Z495,Z495⟩,⟨Z1203,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),Z1203,Z1203⟩,⟨Z1884,(zp false [3,6,53] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2828,(zp false [17,20,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1353,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z1353,Z1353⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,51,63] [] 0 0 (by decide)) u128 128),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 3 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R Z1041 u92 92),(R (zp true [7,31,35] [] 0 0 (by decide)) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1545 u14 14),(zp true [21,26,31] [] 0 0 (by decide)),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z325,(zb 29 2 (by decide)),Z325,Z325⟩,⟨Z1151,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1151,Z1151⟩,⟨(R u16 Z1642 16),(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u120 Z2673 120),(zp false [9,20,33] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 57 3 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u120 Z1234 120),(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1967,(zp false [3,17,53] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [17,24,57] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z927,(zp true [31,35] [32] 0 1 (by decide)),Z927,Z927⟩,⟨Z1403,(zp true [14,22,28] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,9,23] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3073,(zp false [20,24,53] [] 0 0 (by decide)),Z3073,Z3073⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,bk109.2.2.2.2.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z981,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z981,Z981⟩,⟨Z1426,(zp true [14,31,41] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,18,53] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z181,(zb 14 2 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z181⟩,⟨Z1091,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),Z1091,Z1091⟩,⟨Z1592,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1592,Z1592⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,18,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z362 16),(zb 37 4 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1173,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z1173,Z1173⟩,⟨(R Z1780 u102 102),(zp false [5,51] [40] 1 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2757 u56 56),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zb 62 4 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1302,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78),Z1302,Z1302⟩,⟨Z2050,(R (zp false [3,23,63] [] 0 0 (by decide)) u128 128),Z2050,Z2050⟩,⟨Z2971,(zp false [17,33,53] [] 0 0 (by decide)),Z2971,Z2971⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zl 61 1 [60,63,57,53,45] (by decide)) u128 128),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨Z998,(R (zp true [7,14,61] [] 0 0 (by decide)) u72 72),Z998,Z998⟩,⟨Z1471,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z1471,Z1471⟩,⟨bk45.2.1.2.2.1,(zp false [5,23,30] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 19 3 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u94 94) u128 128),bk65.2.2.1.1.2.2⟩,⟨Z1108,(zp true [11,19,22] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1612,(zp true [22,31,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 42 4 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1190,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z1859,(zp false [3,5,24] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R Z2810 u56 56),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1319,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1319,Z1319⟩,⟨Z2176,(zp false [3,30,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2994,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z2994,Z2994⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u128 128),(R (zp false [23,53,63] [] 0 0 (by decide)) u128 128),bk65.1.2.2.1.2.1⟩,⟨Z1021,(R (zp true [7,21,38] [] 0 0 (by decide)) u72 72),Z1021,Z1021⟩,⟨Z1521,(zp true [19,35,61] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u92 92) u128 128),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(zb 24 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1134,(zp true [11,22,38] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1629,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1629,Z1629⟩,⟨(R Z2654 u56 56),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),(zb 53 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1209,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1209,Z1209⟩,⟨Z1889,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z1889,Z1889⟩,⟨(R u120 Z2869 120),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z894,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),Z894,Z894⟩,⟨(R Z1358 u94 94),(zp true [14,19,38] [] 0 0 (by decide)),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,39,63] [] 0 0 (by decide)) u128 128),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 3 2 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1062,(R (zp true [7,31,62] [] 0 0 (by decide)) u72 72),Z1062,Z1062⟩,⟨Z1575,(zp true [21,26,41] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.2.1.1,(zp false [5,39,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z344,(zb 30 2 (by decide)),Z344,Z344⟩,⟨Z1155,(zp true [11,35,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp true [31,38,62] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,23,33] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 59 2 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u120 Z1245 120),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2015,(zp false [3,18,39] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z932,(zp true [31,61] [32] 0 1 (by decide)),Z932,Z932⟩,⟨(R Z1409 u92 92),(zp true [14,22,61] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.1.1,(zp false [5,17,18] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3078,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3078,Z3078⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,bk109.2.2.1.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z985,(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z985,Z985⟩,⟨Z1430,(zp true [14,35,62] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨(R u45 Z2312 45),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z188 u72 72),(zb 17 0 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R Z188 u72 72)⟩,⟨Z1096,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z1096,Z1096⟩,⟨Z1600,(zp true [21,59,61] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z366,(zb 38 3 (by decide)),Z366,Z366⟩,⟨Z1178,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78),Z1178,Z1178⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2764 120),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,25] [16] 0 0 (by decide)) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1307,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),Z1307,Z1307⟩,⟨(R Z2072 u56 56),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2976,(zp false [17,39,53] [] 0 0 (by decide)),Z2976,Z2976⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk1.1.2.1.1.2.2⟩,⟨Z1002,(R (zp true [7,19,35] [] 0 0 (by decide)) u72 72),Z1002,Z1002⟩,⟨Z1503,(zp true [19,25,26] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp false [5,23,53] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 20 3 (by decide)),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u94 94) u128 128),bk65.2.2.2.1.1⟩,⟨Z1112,(zp true [11,19,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1616,(zp true [22,38,59] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z463,(m.conC 4 (by decide)),Z463,Z463⟩,⟨Z1194,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u78 78),Z1194,Z1194⟩,⟨Z1867,(zp false [3,5,39] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨(R u120 Z2816 120),(R (zp false [17,18,63] [] 0 0 (by decide)) u128 128),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1323,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78),Z1323,Z1323⟩,⟨Z2200,(zp false [3,33,53] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z2998,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2998,Z2998⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zu 63 0 [62,61,31] (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk65.1.2.2.2.1.1⟩,⟨Z1028,(R (zp true [7,22,25] [] 0 0 (by decide)) u72 72),Z1028,Z1028⟩,⟨Z1528,(zp true [21,22,28] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z304,(zb 26 2 (by decide)),(R (zp false [33,57,63] [] 0 0 (by decide)) u128 128),Z304⟩,⟨(R Z1143 u94 94),(zp true [11,25,41] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u16 Z1633 16),(zp true [26,31,62] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2662,(zp false [9,17,33] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R Z510 u78 78),(zb 54 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1222,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),Z1222,Z1222⟩,⟨(R Z1939 u102 102),(zp false [3,17,18] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2876 120),(zp false [17,23,51] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z907,(R (zp true [21,37] [16] 1 0 (by decide)) u102 102),Z907,Z907⟩,⟨Z1362,(zp true [14,21,31] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3057,(zp false [20,23,33] [] 0 0 (by decide)),Z3057,Z3057⟩⟩⟩,⟨⟨⟨Z141,(zb 5 1 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z141⟩,⟨Z1067,(R (zp true [7,35,61] [] 0 0 (by decide)) u72 72),Z1067,Z1067⟩,⟨Z1579,(zp true [21,28,35] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,51,63] [] 0 0 (by decide)) u128 128),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z349 u72 72),(zb 33 0 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1159,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78),Z1159,Z1159⟩,⟨(R (R (R Z1676 u80 80) u92 92) u128 128),(zp true [31,59,62] [] 0 0 (by decide)),(R (R (R Z1676 u80 80) u92 92) u128 128),(R (R (R Z1676 u80 80) u92 92) u128 128)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,23,63] [] 0 0 (by decide)) u128 128),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z565,(m.conC 1 (by decide)),Z565,Z565⟩,⟨Z1275,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1275,Z1275⟩,⟨Z2021,(zp false [3,20,23] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z941,(zp true [61,62] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1414,(zp true [14,25,38] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 61 0 [63,53,29] (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.1⟩,⟨Z990,(R (R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z990,Z990⟩,⟨Z1434,(zp true [14,41,59] [] 0 0 (by decide)),Z1434,Z1434⟩,⟨bk109.1.2.2.1.2,(zp false [5,20,39] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨(R Z192 u72 72),(zb 17 4 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z192 u72 72)⟩,⟨Z1100,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78),Z1100,Z1100⟩,⟨Z1604,(zp true [22,25,31] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z370 16),(zb 41 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1182,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78),Z1182,Z1182⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2775 120),(zp false [9,33,54] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1311,(R (R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1311,Z1311⟩,⟨(R u120 (R u112 Z2092 112) 120),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,⟨Z2984,(R (zp false [17,51,63] [] 0 0 (by decide)) u128 128),Z2984,Z2984⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zl 62 0 [63,60,58,54,46] (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1006,(R (zp true [7,19,59] [] 0 0 (by decide)) u72 72),Z1006,Z1006⟩,⟨Z1510,(zp true [19,26,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z263,(zb 22 3 (by decide)),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u94 94) u128 128),Z263⟩,⟨Z1120,(zp true [11,21,31] [] 0 0 (by decide)),Z1120,Z1120⟩,⟨Z1620,(zp true [25,26,59] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,33,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z483,(zb 48 4 (by decide)),Z483,Z483⟩,⟨Z1198,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u78 78),Z1198,Z1198⟩,⟨Z1876,(zp false [3,6,23] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u120 Z2820 120),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78) u102 102),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1327,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z1327,Z1327⟩,⟨Z2204,(zp false [3,39,54] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 0 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨(R Z1037 u92 92),(R (zp true [7,22,61] [] 0 0 (by decide)) u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1537,(zp true [21,25,28] [] 0 0 (by decide)),Z1537,Z1537⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z310,(zb 28 1 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z310⟩,⟨(R Z1147 u94 94),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u16 Z1637 16),(zp true [31,35,38] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u120 Z2667 120),(R (zp false [9,17,63] [] 0 0 (by decide)) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 9 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1226 u56 56),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1962,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1962,Z1962⟩,⟨(R u120 Z2885 120),(R (zp false [17,23,63] [] 0 0 (by decide)) u128 128),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z922,(zp true [28,35] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1397,(zp true [14,21,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,6,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3067,(zp false [20,23,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z161,(zb 6 4 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z161⟩,⟨Z1072,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z1072,Z1072⟩,⟨Z1584,(zp true [21,31,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,57,63] [] 0 0 (by decide)) u128 128),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z354,(zb 35 0 (by decide)),Z354,Z354⟩,⟨Z1163,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),Z1163,Z1163⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [38,59,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,24,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z577 16),(zb 61 2 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1281,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1281,Z1281⟩,⟨Z2038,(zp false [3,20,39] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2952,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z960,(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),Z960,Z960⟩,⟨Z1418,(zp true [14,26,28] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [5,17,39] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3105,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,bk109.2.2.2.1.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z971,(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),Z971,Z971⟩,⟨Z1423,(zp true [14,31,35] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u128 128),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z167,(zb 10 3 (by decide)),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u92 92) u128 128),Z167⟩,⟨Z1083,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78),Z1083,Z1083⟩,⟨Z1589,(zp true [21,35,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z359,(zb 37 1 (by decide)),Z359,Z359⟩,⟨Z1168,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),Z1168,Z1168⟩,⟨Z1756,(zp false [5,23] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨Z2734,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z613 u80 80),(zb 62 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1293,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78),Z1293,Z1293⟩,⟨(R Z2047 u111 111),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2965,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2965,Z2965⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zl 61 0 [60,57,53,45,29] (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z995,(R (zp true [7,14,21] [] 0 0 (by decide)) u72 72),Z995,Z995⟩,⟨Z1466,(zp true [19,21,25] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u128 128),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 18 3 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.2.2⟩,⟨Z1105,(zp true [11,14,22] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1609,(zp true [22,28,62] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2575,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2575,Z2575⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 42 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1187,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨Z1853,(zp false [3,5,18] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2804,(zp false [17,18,20] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z767,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),Z767,Z767⟩,⟨Z1316,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2990,(R (zp false [17,57,63] [] 0 0 (by decide)) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zu 62 1 [60,54,30] (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1016,(R (zp true [7,21,31] [] 0 0 (by decide)) u72 72),Z1016,Z1016⟩,⟨(R Z1517 u94 94),(zp true [19,31,61] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zb 23 4 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R (R Z294 u72 72) u78 78)⟩,⟨Z1128,(zp true [11,21,59] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1626,(zp true [26,28,31] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R Z2651 u56 56),(zp false [6,51,53] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z499,(zb 51 4 (by decide)),Z499,Z499⟩,⟨Z1204,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78),Z1204,Z1204⟩,⟨Z1885,(zp false [3,6,57] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2831,(zp false [17,20,54] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1354 u92 92) u94 94),(zp true [14,19,22] [] 0 0 (by decide)),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,53,57] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 0 4 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1042,(R (zp true [7,31,38] [] 0 0 (by decide)) u72 72),Z1042,Z1042⟩,⟨Z1572,(zp true [21,26,35] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,33,63] [] 0 0 (by decide)) u128 128),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z340,(zb 29 3 (by decide)),Z340,Z340⟩,⟨Z1152,(zp true [11,31,59] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1643,(R (zp true [31,37,61] [] 0 0 (by decide)) u102 102),Z1643,Z1643⟩,⟨Z2674,(zp false [9,23,24] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(m.conC 2 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u120 Z1236 120),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1969,(R (zp false [3,17,63] [] 0 0 (by decide)) u128 128),Z1969,Z1969⟩,⟨(R (R u120 Z2891 120) u128 128),(R (zp false [17,24,63] [] 0 0 (by decide)) u128 128),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z929,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z929,Z929⟩,⟨Z1404,(zp true [14,22,31] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨Z2242,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z2242,Z2242⟩,⟨Z3074,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3074,Z3074⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,bk109.2.2.2.2.2.1,(R (zp false [20,53,63] [] 0 0 (by decide)) u128 128),bk1.1.1.2.2.2.1⟩,⟨Z982,(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z982,Z982⟩,⟨Z1427,(zp true [14,31,59] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [5,18,63] [] 0 0 (by decide)) u128 128),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z182,(zb 14 3 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z182⟩,⟨Z1093,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z1093,Z1093⟩,⟨Z1593,(zp true [21,38,41] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z363,(zb 38 0 (by decide)),Z363,Z363⟩,⟨Z1175,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z1175,Z1175⟩,⟨Z1781,(R (zp false [6,63] [40] 0 0 (by decide)) u128 128),Z1781,Z1781⟩,⟨Z2759,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u72 72) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1304,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),Z1304,Z1304⟩,⟨Z2053,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2053,Z2053⟩,⟨Z2972,(zp false [17,33,54] [] 0 0 (by decide)),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) u128 128),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z999,(R (zp true [7,19,22] [] 0 0 (by decide)) u72 72),Z999,Z999⟩,⟨Z1477,(zp true [19,22,26] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.2.1.2.2.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 20 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.1.1⟩,⟨Z1109,(zp true [11,19,26] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1613,(zp true [22,31,61] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 44 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1191,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z1862,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z1862,Z1862⟩,⟨(R Z2811 u56 56),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1320,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1320,Z1320⟩,⟨Z2177,(zp false [3,30,51] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2995,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z2995,Z2995⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) u128 128),(R (zp false [23,57,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.2.2.2⟩,⟨Z1022,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),Z1022,Z1022⟩,⟨Z1523,(zp true [19,38,62] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zb 24 2 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u128 128),(R (R Z298 u78 78) u102 102)⟩,⟨Z1137,(zp true [11,25,26] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z1630,(zp true [26,31,38] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u120 Z2659 120),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z507 u78 78),(zb 53 2 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1213,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),Z1213,Z1213⟩,⟨bk45.1.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2870 120),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z904,(zp true [21,26] [32] 0 1 (by decide)),Z904,Z904⟩,⟨(R (R Z1359 u92 92) u94 94),(zp true [14,19,62] [] 0 0 (by decide)),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,6,18] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [18,53,63] [] 0 0 (by decide)) u128 128),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 3 4 (by decide)),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.1.1.2.2.1⟩,⟨Z1063,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u72 72) u102 102),Z1063,Z1063⟩,⟨Z1576,(zp true [21,26,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u128 128),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z346,(m.conC 5 (by decide)),Z346,Z346⟩,⟨Z1156,(zp true [11,35,59] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(zp true [31,41,59] [] 0 0 (by decide)),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,23,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(m.conC 8 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1248 u72 72),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2017,(zp false [3,18,51] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk49.2.2.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩⟩,⟨⟨Z933,(zp true [31,62] [32] 0 1 (by decide)),Z933,Z933⟩,⟨(R Z1410 u92 92),(zp true [14,22,62] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3080,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.sepC 61 (by decide)),(zp false [23,24,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z986,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z986,Z986⟩,⟨Z1431,(zp true [14,38,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 17 1 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R Z189 u72 72)⟩,⟨Z1097,(R (R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1097,Z1097⟩,⟨Z1601,(zp true [21,59,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 38 5 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1179,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78),Z1179,Z1179⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2769,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2769,Z2769⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1308,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78),Z1308,Z1308⟩,⟨(R u112 Z2080 112),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2978,(zp false [17,51,53] [] 0 0 (by decide)),Z2978,Z2978⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u128 128),(zp false [23,30,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1003,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u102 102),Z1003,Z1003⟩,⟨Z1506,(zp true [19,26,31] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.2.1.2.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 20 4 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.2.1.2.2.2.2⟩,⟨Z1113,(zp true [11,19,61] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1617,(zp true [22,38,61] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.1.2.1,(zp false [6,30,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z474,(m.conC 10 (by decide)),Z474,Z474⟩,⟨Z1195,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1195,Z1195⟩,⟨Z1870,(zp false [3,5,51] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u120 Z2817 120),(zp false [17,20,23] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1324,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z1324,Z1324⟩,⟨Z2201,(R (zp false [3,33,63] [] 0 0 (by decide)) u128 128),Z2201,Z2201⟩,⟨Z2999,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zu 63 0 [62,59,31] (by decide)),(R (R (zp false [24,27,63] [] 0 0 (by decide)) u92 92) u128 128),bk65.1.2.1.1.2.1⟩,⟨Z1031,(R (zp true [7,22,31] [] 0 0 (by decide)) u72 72),Z1031,Z1031⟩,⟨Z1530,(zp true [21,22,31] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z307,(zb 27 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z307⟩,⟨Z1144,(zp true [11,25,59] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1634,(zp true [28,31,61] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨Z2663,(zp false [9,17,39] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨(R Z511 u78 78),(zb 54 2 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1223 u56 56),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1955,(zp false [3,17,20] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2878 120),(zp false [17,23,53] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z908,(zp true [22,25] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1365,(zp true [14,21,35] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3059,(zp false [20,23,39] [] 0 0 (by decide)),Z3059,Z3059⟩⟩⟩,⟨⟨⟨Z158,(zb 5 2 (by decide)),(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z158⟩,⟨Z1068,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u72 72) u102 102),Z1068,Z1068⟩,⟨Z1580,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1580,Z1580⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,53,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z350 u72 72),(zb 33 1 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1160,(R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u78 78),Z1160,Z1160⟩,⟨(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128),(zp true [31,61,62] [] 0 0 (by decide)),(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z567,(zb 61 0 (by decide)),Z567,Z567⟩,⟨Z1276,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),Z1276,Z1276⟩,⟨Z2022,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2022,Z2022⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u92 92) u128 128),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z957,(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z957,Z957⟩,⟨Z1415,(zp true [14,25,41] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3102 u92 92),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 61 0 [57,53,29] (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨Z991,(R (R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z991,Z991⟩,⟨Z1435,(zp true [14,41,61] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk109.1.2.2.1.1,(zp false [5,20,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨(R Z193 u72 72),(zb 17 5 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z193 u72 72)⟩,⟨Z1101,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),Z1101,Z1101⟩,⟨Z1605,(R (zp true [22,25,37] [] 0 0 (by decide)) u102 102),Z1605,Z1605⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u16 Z371 16),(zb 41 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1183,(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1183,Z1183⟩,⟨Z1833,(R (R (zp false [29,63] [40] 0 0 (by decide)) u94 94) u128 128),Z1833,Z1833⟩,⟨Z2778,(zp false [9,33,57] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1312,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1312,Z1312⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2985,(zp false [17,53,54] [] 0 0 (by decide)),Z2985,Z2985⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zl 62 0 [63,60,58,46,30] (by decide)),(R (zp false [23,33,63] [] 0 0 (by decide)) u128 128),bk1.1.2.2.1.2.2⟩,⟨Z1007,(R (zp true [7,19,62] [] 0 0 (by decide)) u72 72),Z1007,Z1007⟩,⟨(R Z1513 u94 94),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u112 Z2472 112),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z268 u14 14),(zb 22 5 (by decide)),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z268 u14 14)⟩,⟨Z1122,(zp true [11,21,35] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1621,(R (zp true [25,28,37] [] 0 0 (by decide)) u102 102),Z1621,Z1621⟩,⟨Z2626,(zp false [6,33,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z484 u14 14),(zb 51 0 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1199,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u78 78),Z1199,Z1199⟩,⟨Z1878,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z1878,Z1878⟩,⟨(R u120 Z2821 120),(zp false [17,20,33] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,38] [16] 1 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1341,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z1341,Z1341⟩,⟨Z2205,(zp false [3,39,57] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 0 1 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨Z1038,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u72 72) u102 102),Z1038,Z1038⟩,⟨(R Z1540 u14 14),(zp true [21,25,31] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,30,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z320,(zb 28 5 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u128 128),Z320⟩,⟨Z1148,(zp true [11,26,59] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1638,(zp true [31,35,59] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨Z2669,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2669,Z2669⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 57 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1228,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z1228,Z1228⟩,⟨Z1964,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z1964,Z1964⟩,⟨(R (R u120 Z2887 120) u128 128),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z923,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z923,Z923⟩,⟨Z1398,(zp true [14,21,59] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,6,63] [] 0 0 (by decide)) u128 128),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3070,(zp false [20,23,57] [] 0 0 (by decide)),Z3070,Z3070⟩⟩⟩,⟨⟨⟨Z162,(zb 6 5 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z162⟩,⟨Z1076,(R (zp true [7,59,61] [] 0 0 (by decide)) u72 72),Z1076,Z1076⟩,⟨Z1585,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1585,Z1585⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u16 Z355 16),(zb 35 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1164,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78),Z1164,Z1164⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,5] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z579,(zb 61 4 (by decide)),Z579,Z579⟩,⟨Z1283,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78),Z1283,Z1283⟩,⟨Z2041,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z2041,Z2041⟩,⟨Z2958,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z962,(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),Z962,Z962⟩,⟨Z1419,(zp true [14,26,31] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [5,17,51] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,30,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,bk109.2.2.2.1.1,(R (zp false [20,39,63] [] 0 0 (by decide)) u128 128),bk1.1.1.2.1.2.1⟩,⟨Z979,(R (R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z979,Z979⟩,⟨Z1424,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1424,Z1424⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z175,(zb 14 0 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z175⟩,⟨Z1089,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u78 78),Z1089,Z1089⟩,⟨Z1590,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),Z1590,Z1590⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z360,(zb 37 2 (by decide)),Z360,Z360⟩,⟨Z1169,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z1169,Z1169⟩,⟨(R Z1778 u102 102),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2754,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2754,Z2754⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zb 62 2 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1299,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78),Z1299,Z1299⟩,⟨(R Z2048 u111 111),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2968,(zp false [17,30,53] [] 0 0 (by decide)),Z2968,Z2968⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zu 61 1 [60,57,53] (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z996,(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),Z996,Z996⟩,⟨Z1467,(zp true [19,21,28] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R (R u109 Z2328 109) u111 111),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 18 4 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.1.2⟩,⟨Z1106,(zp true [11,14,31] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1610,(zp true [22,31,35] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 42 2 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1188,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78),Z1188,Z1188⟩,⟨Z1856,(zp false [3,5,20] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2807,(zp false [17,18,23] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1317,(R (R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1317,Z1317⟩,⟨Z2155,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u94 94) u128 128),Z2155,Z2155⟩,⟨Z2991,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2991,Z2991⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u128 128),(R (zp false [23,51,63] [] 0 0 (by decide)) u128 128),bk65.1.2.1.1.2.2⟩,⟨Z1018,(R (zp true [7,21,35] [] 0 0 (by decide)) u72 72),Z1018,Z1018⟩,⟨Z1518,(zp true [19,35,41] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(zb 23 5 (by decide)),(R (zp false [30,39,63] [] 0 0 (by decide)) u128 128),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1131,(zp true [11,21,61] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1627,(zp true [26,28,62] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨Z2652,(zp false [6,51,57] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z501,(zb 51 5 (by decide)),Z501,Z501⟩,⟨Z1206,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z1206,Z1206⟩,⟨Z1886,(R (zp false [3,6,63] [] 0 0 (by decide)) u128 128),Z1886,Z1886⟩,⟨Z2839,(R (zp false [17,20,63] [] 0 0 (by decide)) u128 128),Z2839,Z2839⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1355 u92 92) u94 94),(zp true [14,19,25] [] 0 0 (by decide)),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [3,53,63] [] 0 0 (by decide)) u128 128),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u94 94) u128 128),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 3 0 (by decide)),(zp false [24,33,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1044,(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),Z1044,Z1044⟩,⟨Z1573,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z1573,Z1573⟩,⟨bk113.1.1.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z341,(zb 30 0 (by decide)),Z341,Z341⟩,⟨Z1153,(zp true [11,31,61] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u16 Z1644 16),(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2678,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2678,Z2678⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 59 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u120 Z1240 120),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1996,(zp false [3,18,23] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z930,(zp true [31,41] [32] 0 1 (by decide)),Z930,Z930⟩,⟨(R Z1407 u92 92),(zp true [14,22,35] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3075,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),bk109.2.2.2.2.1,(R (zp false [20,57,63] [] 0 0 (by decide)) u128 128),(R u1 Z18 1)⟩,⟨Z983,(R (R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z983,Z983⟩,⟨Z1428,(zp true [14,31,61] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk45.1.2.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z183,(zb 14 4 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z183⟩,⟨Z1094,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78),Z1094,Z1094⟩,⟨Z1594,(zp true [21,38,59] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk113.1.2.2.1.1,(zp false [6,20,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u16 Z364 16),(zb 38 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1176,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u78 78),Z1176,Z1176⟩,⟨(R Z1782 u102 102),(R (zp false [6,63] [40] 1 0 (by decide)) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2760 u56 56),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z618,(R (R (R (zp true [7,13] [32] 0 0 (by decide)) u14 14) u72 72) u78 78),Z618,Z618⟩,⟨Z1305,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1305,Z1305⟩,⟨Z2056,(zp false [3,24,39] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2973,(R (zp false [17,33,63] [] 0 0 (by decide)) u128 128),Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z35,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u128 128),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z1000,(R (zp true [7,19,26] [] 0 0 (by decide)) u72 72),Z1000,Z1000⟩,⟨Z1489,(zp true [19,22,35] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk45.2.1.2.1.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 20 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.1⟩,⟨Z1110,(zp true [11,19,31] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1614,(zp true [22,31,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z455,(zb 44 1 (by decide)),Z455,Z455⟩,⟨Z1192,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u78 78),Z1192,Z1192⟩,⟨Z1863,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z1863,Z1863⟩,⟨(R Z2812 u56 56),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1321,(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78) u102 102),Z1321,Z1321⟩,⟨Z2178,(R (zp false [3,30,63] [] 0 0 (by decide)) u128 128),Z2178,Z2178⟩,⟨Z2996,(zp false [18,23,51] [] 0 0 (by decide)),Z2996,Z2996⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk65.1.2.2.1.1⟩,⟨Z1025,(R (zp true [7,21,61] [] 0 0 (by decide)) u72 72),Z1025,Z1025⟩,⟨Z1524,(zp true [21,22,25] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk49.1.1.1.1.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(zb 24 3 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1140,(zp true [11,25,31] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨(R u16 Z1631 16),(zp true [26,31,59] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u120 Z2660 120),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z508 u78 78),(zb 53 3 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1215,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),Z1215,Z1215⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2872 120),(zp false [17,23,33] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z905,(zp true [21,28] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1360,(zp true [14,21,22] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(zp false [5,6,20] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3047,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3047,Z3047⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 3 5 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk65.2.1.1.1.2.1⟩,⟨Z1064,(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),Z1064,Z1064⟩,⟨Z1577,(zp true [21,26,61] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,51,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R Z347 u72 72),(zb 31 0 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1157,(zp true [11,35,61] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R (R (R (R Z1674 u80 80) u92 92) u94 94) u128 128),(zp true [31,41,61] [] 0 0 (by decide)),(R (R (R (R Z1674 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1674 u80 80) u92 92) u94 94) u128 128)⟩,⟨bk49.2.2.1.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 59 3 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1254,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1254,Z1254⟩,⟨Z2018,(zp false [3,18,53] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z934,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z934,Z934⟩,⟨(R Z1411 u92 92),(zp true [14,25,35] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3099 u128 128),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zu 61 0 [63,57,53] (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z988,(R (R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z988,Z988⟩,⟨Z1432,(zp true [14,38,61] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.1.2.2.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨(R Z190 u72 72),(zb 17 2 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u94 94) u128 128),(R Z190 u72 72)⟩,⟨Z1098,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z1098,Z1098⟩,⟨Z1602,(zp true [22,25,26] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [6,23,63] [] 0 0 (by decide)) u128 128),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z368 16),(zb 39 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1180,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78),Z1180,Z1180⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2771 120),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u94 94) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1309,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),Z1309,Z1309⟩,⟨(R u120 Z2081 120),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2979,(zp false [17,51,54] [] 0 0 (by decide)),Z2979,Z2979⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.sepC 62 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u128 128),bk1.1.2.2.1.2.1⟩,⟨Z1004,(R (zp true [7,19,38] [] 0 0 (by decide)) u72 72),Z1004,Z1004⟩,⟨Z1507,(zp true [19,26,38] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,23,63] [] 0 0 (by decide)) u128 128),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 20 5 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.1⟩,⟨Z1114,(zp true [11,21,26] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1618,(zp true [22,38,62] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨bk113.2.1.1.1.2.2,(zp false [6,30,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z475,(zb 48 0 (by decide)),Z475,Z475⟩,⟨Z1196,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u78 78),Z1196,Z1196⟩,⟨Z1873,(zp false [3,5,53] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u120 Z2818 120),(zp false [17,20,24] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1325,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1325,Z1325⟩,⟨Z2202,(zp false [3,39,51] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z87,(zu 63 0 [61,59,31] (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z87⟩,⟨Z1034,(R (zp true [7,22,38] [] 0 0 (by decide)) u72 72),Z1034,Z1034⟩,⟨Z1532,(zp true [21,22,38] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z308,(zb 27 1 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u128 128),Z308⟩,⟨(R Z1145 u94 94),(zp true [11,25,61] [] 0 0 (by decide)),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u16 Z1635 16),(zp true [28,31,62] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u120 Z2665 120),(zp false [9,17,51] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z512,(m.conC 3 (by decide)),Z512,Z512⟩,⟨(R Z1224 u56 56),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1956,(zp false [3,17,23] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 Z2879 120),(zp false [17,23,54] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z920,(zp true [26,28] [32] 0 1 (by decide)),Z920,Z920⟩,⟨Z1371,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,6,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3063,(zp false [20,23,51] [] 0 0 (by decide)),Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z159,(zb 5 4 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z159⟩,⟨Z1070,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z1070,Z1070⟩,⟨Z1581,(zp true [21,28,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u113 Z2521 113),(zp false [5,53,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z351 u72 72),(zb 33 2 (by decide)),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1161,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z568,(zb 61 1 (by decide)),Z568,Z568⟩,⟨Z1278,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78),Z1278,Z1278⟩,⟨Z2029,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2029,Z2029⟩,⟨Z2942,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z958,(R (zp true [7,11,19] [] 0 0 (by decide)) u72 72),Z958,Z958⟩,⟨Z1416,(zp true [14,25,59] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,17,30] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zl 61 0 [60,63,57,53,45] (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨Z992,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u72 72) u78 78),Z992,Z992⟩,⟨Z1436,(zp true [14,59,61] [] 0 0 (by decide)),Z1436,Z1436⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 18 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z194⟩,⟨Z1102,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z1102,Z1102⟩,⟨Z1606,(zp true [22,25,61] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [6,27,33] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z372,(zb 41 2 (by decide)),Z372,Z372⟩,⟨Z1184,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78),Z1184,Z1184⟩,⟨Z1837,(zp false [3,5,6] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R Z2785 u102 102),(R (zp false [9,33,63] [] 0 0 (by decide)) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z724,(R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78),Z724,Z724⟩,⟨Z1313,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1313,Z1313⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2987,(zp false [17,53,57] [] 0 0 (by decide)),Z2987,Z2987⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zl 62 0 [63,60,54,46,30] (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1008,(R (zp true [7,21,22] [] 0 0 (by decide)) u72 72),Z1008,Z1008⟩,⟨(R Z1514 u94 94),(zp true [19,31,35] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z269 u14 14),(zb 23 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1124,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z1124,Z1124⟩,⟨Z1622,(zp true [25,31,41] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨Z2628,(zp false [6,33,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z485 u14 14),(zb 51 1 (by decide)),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1200,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u78 78),Z1200,Z1200⟩,⟨Z1879,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨(R u120 Z2822 120),(zp false [17,20,39] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1342,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78),Z1342,Z1342⟩,⟨Z2206,(R (zp false [3,39,63] [] 0 0 (by decide)) u128 128),Z2206,Z2206⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 1 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨(R Z1039 u92 92),(R (zp true [7,25,59] [] 0 0 (by decide)) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1541,(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),Z1541,Z1541⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z323,(zb 29 0 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u128 128),Z323⟩,⟨Z1149,(zp true [11,28,59] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u16 Z1639 16),(zp true [31,35,61] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u120 Z2671 120),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z533,(zb 57 1 (by decide)),Z533,Z533⟩,⟨(R u120 Z1231 120),(R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78) u102 102),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1965,(zp false [3,17,39] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R (R u120 Z2888 120) u128 128),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z924,(zp true [28,41] [32] 0 1 (by decide)),Z924,Z924⟩,⟨Z1400,(zp true [14,21,61] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3071,(R (zp false [20,23,63] [] 0 0 (by decide)) u128 128),Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z164,(zb 9 0 (by decide)),(R (R (zp false [27,30,63] [] 0 0 (by decide)) u92 92) u128 128),Z164⟩,⟨Z1077,(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),Z1077,Z1077⟩,⟨Z1586,(zp true [21,35,38] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,9,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z356,(zb 35 2 (by decide)),Z356,Z356⟩,⟨Z1165,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨Z1731,(zp false [3,23] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u128 128),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z582 16),(zb 61 5 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1284,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78),Z1284,Z1284⟩,⟨(R Z2043 u111 111),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2959,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2959,Z2959⟩⟩,⟨⟨Z967,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u72 72) u102 102),Z967,Z967⟩,⟨Z1420,(zp true [14,26,62] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [5,17,53] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨bk45.2.2.2.1.1,(zp false [20,30,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
