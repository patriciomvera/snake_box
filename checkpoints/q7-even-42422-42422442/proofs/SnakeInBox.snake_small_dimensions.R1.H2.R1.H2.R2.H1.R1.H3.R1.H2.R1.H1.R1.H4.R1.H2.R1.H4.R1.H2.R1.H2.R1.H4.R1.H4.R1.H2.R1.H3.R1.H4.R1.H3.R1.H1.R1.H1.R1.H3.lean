import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s32546 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293461) (lf 1071971067906097212) (lf 90117)) (node (lf 57727649128485) (lf 1135014321366990912) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 9372062969021915398174) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 6272640657369000624136) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187435657) (lf 3342661) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062946280693907620) (lf 7527046280379342618640) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 1135009369000722478) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 801734195516096524) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957257) (lf 3539321) (lf 5435957257) (lf 5435957257)) (node (lf 16443023509) (lf 7527046284777389129752) (lf 16443023509) (lf 16443023509)) (node (lf 8117540287063797563540) (lf 9150485886046581620800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783987) (lf 747687702123823140) (lf 17114783987) (lf 17114783987))) (node (node (lf 14765211796) (lf 1116999920575774750) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956087) (lf 8264898036627138740254) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 9372081032898448162936) (lf 2056403) (lf 2056403)) (node (lf 141304358985919) (lf 1062940778772791334) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1335435) (lf 3227941) (lf 8781695121958818873412) (lf 1335435)) (node (lf 11342749833) (lf 13826023502) (lf 11342749833) (lf 11342749833)) (node (lf 128106595147973) (lf 8265042157312772997160) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 9445525674049088651272) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3473749) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 7527136352371890192400) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 14227767342) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127393965) (lf 1098975073886666764) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 878285499884830736) (lf 1220629) (lf 1220629)) (node (lf 1499289) (lf 8264961083723387158552) (lf 1499289) (lf 1499289)) (node (lf 1777815) (lf 139650862661696) (lf 1777815) (lf 1777815)) (node (lf 141303956283625) (lf 9445498667844487168036) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140077751713934) (lf 900827139401121836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117051) (lf 1008893184392413214) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843421) (lf 122606552842276) (lf 1843421) (lf 1843421)) (node (lf 70927023611969) (lf 801734196187250730) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498123) (lf 16912449603) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262142083443769480) (lf 837764092583591980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 8560226073697495678984) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370651179753903570950) (lf 3440993) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 35737416572945) (lf 9371873810140984098832) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396576851988690042896) (lf 9371783759039157452854) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 139654017663182) (lf 1099008059235991564) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 2080579607) (lf 878288798956634136) (lf 2080579607) (lf 2080579607)) (node (lf 1116998272919339160) (lf 9298023787849274884120) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 8120967257) (lf 116561923440716) (lf 8120967257) (lf 8120967257)) (node (lf 16980598971) (lf 1062939679261163556) (lf 16980598971) (lf 16980598971))) (node (node (lf 1368227) (lf 116561319460910) (lf 1368227) (lf 1368227)) (node (lf 4362575921) (lf 8264979101420431556638) (lf 4362575921) (lf 4362575921)) (node (lf 8657838161) (lf 129757338239036) (lf 8657838161) (lf 8657838161)) (node (lf 1157564759124410560) (lf 9445795908718429044778) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 83572547584016) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 9298167914032467279916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 801730896981164044) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9346855575561) (lf 3309933) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289920813158002606098) (lf 7084261376612771282968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 696403) (lf 139650191573046) (lf 696403) (lf 696403)) (node (lf 139104933028053) (lf 855761998687207438) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10268893321) (lf 13087473688) (lf 10268893321) (lf 10268893321)) (node (lf 1126002723126591642) (lf 9150539907251877609496) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 778333) (lf 139651802185806) (lf 778333) (lf 778333)) (node (lf 141304224768237) (lf 9445795905419894161444) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88858040197222780681601030) (lf 918841538850160698) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 112160789856286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 1152996279987568648) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 8707908135768241799218) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 1153049056546455612) (lf 155659)) (node (lf 11342766245) (lf 954873085252239432) (lf 11342766245) (lf 11342766245)) (node (lf 57729259987013) (lf 864783491727212584) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 7674593206973476683784) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941189349415) (lf 9150359758868735950864) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 12885426222) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478797) (lf 936842186350477324) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 114910844559503) (lf 3391869) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512784544503578662) (lf 94568200896536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778329) (lf 9371864829330008408128) (lf 778329) (lf 778329)) (node (lf 9372063017957968363702) (lf 8560036937906308562980) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1802388) (lf 107213658374184) (lf 1802388) (lf 1802388)) (node (lf 34638576148527) (lf 6862963501421172195358) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056347) (lf 122606552645644) (lf 2056347) (lf 2056347)) (node (lf 140204310388927) (lf 9445588740936546369574) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1089541) (lf 3162407) (lf 8781695128555888640080) (lf 1089541)) (node (lf 15637815465) (lf 14228676692) (lf 15637815465) (lf 15637815465)) (node (lf 128107132035269) (lf 112161460944936) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 855758700152324104) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652990688889487364) (lf 3408215) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637770711055) (lf 105562780467216) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092016033906830) (lf 1135030259721961518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930401964) (lf 107756703416332) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268876947) (lf 878304191582781456) (lf 10268876947) (lf 10268876947)) (node (lf 16711606441) (lf 9371765728147973521432) (lf 16711606441) (lf 16711606441)) (node (lf 1827015) (lf 112163608428616) (lf 1827015) (lf 1827015)) (node (lf 16712114393) (lf 8707655926492527198244) (lf 16712114393) (lf 16712114393))) (node (node (lf 4362330129) (lf 11543273516) (lf 4362330129) (lf 4362330129)) (node (lf 105015911309471) (lf 6863008537417445982238) (lf 105015911309471) (lf 105015911309471)) (node (lf 16980353229) (lf 1004407181648838694) (lf 16980353229) (lf 16980353229)) (node (lf 70926620958785) (lf 936842186350624810) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 1135043458626453624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7181279307) (lf 8264979109117012951084) (lf 7181279307) (lf 7181279307)) (node (lf 66527500509225) (lf 9445669789237164769288) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365063) (lf 3162467) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766697) (lf 9298167898639304491024) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573321) (lf 109963377180726) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577896691) (lf 738668408241160206) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282175639) (lf 107212584632344) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 109961363914776) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 9298167931624653324364) (lf 8120901657) (lf 8120901657)) (node (lf 16846315707) (lf 7231979450987862016036) (lf 16846315707) (lf 16846315707))) (node (node (lf 10773096719422698307588) (lf 138549404860462) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 11806492703664705601584) (lf 7527136360068471586846) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 9445746397716005191888) (lf 140751649374268) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1157563659344150720) (lf 1044931877553012784) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 40133852274697) (lf 3277117) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538393350157) (lf 6715326490739862650896) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323595) (lf 139649520484396) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 936838887815544844) (lf 1925227) (lf 1925227))) (node (node (lf 1140973577) (lf 3342703) (lf 1140973577) (lf 1140973577)) (node (lf 16308953267) (lf 8264852997332330070040) (lf 16308953267) (lf 16308953267)) (node (lf 1990867) (lf 109963645616186) (lf 1990867) (lf 1990867)) (node (lf 16980549861) (lf 1062927584633257998) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 774708756708950046) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 9298167903037351002136) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007699) (lf 136353669906516) (lf 1007699) (lf 1007699)) (node (lf 1153060609606975724) (lf 7231889380094826070054) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1035927981128999074) (lf 13087752250) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 112713432342661) (lf 8265096195010743402526) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 9445372551661757775880) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 1044939574134423612) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1153052355081388092) (lf 1204357)) (node (lf 97318121824393) (lf 954875284275494988) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874309) (lf 1134999473395974184) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 9445480638052814864392) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399556) (lf 3359055) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637904994343) (lf 7084369458605781860368) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929432590) (lf 1008916274136809518) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429720636300764741676) (lf 1153014971685486604) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 936845489248256136) (lf 3359103) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12819292327) (lf 954846689523777560) (lf 12819292327) (lf 12819292327)) (node (lf 974931) (lf 116561118134336) (lf 974931) (lf 974931)) (node (lf 113643749955258445950943320) (lf 6494019616045590200356) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 4228112399) (lf 1008898686447255592) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705583) (lf 94568603549726) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321741) (lf 14965768204) (lf 6510321741) (lf 6510321741)) (node (lf 9445881518900173848766) (lf 8781695105466144456742) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 9445831971600308535400) (lf 1409392645)) (node (lf 32438747504683) (lf 15033983072) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595131529) (lf 116559507521576) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1062924286098374664) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 3359067) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 7527172381168909221904) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523155985) (lf 17046683694) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438094895) (lf 130849266171916) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253525) (lf 900827137522073616) (lf 1253525) (lf 1253525)) (node (lf 2040001) (lf 9371783742546483036184) (lf 2040001) (lf 2040001)) (node (lf 2023575) (lf 116561655005256) (lf 2023575) (lf 2023575)) (node (lf 9445854497302812360920) (lf 801730897652367396) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6509764625) (lf 1144008874291871788) (lf 6509764625) (lf 6509764625)) (node (lf 864796144299327646) (lf 100066161770526) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778319) (lf 122607358148656) (lf 778319) (lf 778319)) (node (lf 141304358969569) (lf 1153014971685634090) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 4765048839) (lf 4765048839)) (node (lf 33538393350187) (lf 6346364587667236257808) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893197963) (lf 109962706092076) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 9445831918823750402056) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124955783) (lf 3342691) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995944616) (lf 139647641436176) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912724066449) (lf 113261912113206) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727597867093) (lf 9445471634152094990350) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282224791) (lf 900827138058944536) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276699) (lf 112160387203096) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 139651667968076) (lf 14564368537) (lf 14564368537)) (node (lf 70926889558125) (lf 8560172045895129923620) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10773348923200854310916) (lf 918841538581725238) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17248559281) (lf 105563719991326) (lf 17248559281) (lf 17248559281)) (node (lf 1153045214564909264) (lf 1153037515835310142) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227907) (lf 1153018270220517424) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59927477723173) (lf 8264852992934283558928) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960662733) (lf 837769590141796398) (lf 130306960662733) (lf 130306960662733)) (node (lf 8255266859) (lf 1098968476816801804) (lf 8255266859) (lf 8255266859))) (node (node (lf 44533509398543) (lf 3309941) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466533) (lf 7084306412609045069848) (lf 1466533) (lf 1466533)) (node (lf 51132995510293) (lf 116560715481146) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523817079) (lf 9003083042754686468110) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 878307491057238046) (lf 1269899) (lf 1269899)) (node (lf 1423205656265465900) (lf 139648178307096) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1810643) (lf 138553498501216) (lf 1810643) (lf 1810643)) (node (lf 1153060609204256988) (lf 8560081975002093977638) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1384489) (lf 918841539252813888) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 123155906297886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 6493992579054663139336) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 936856480001851452) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 9445777905315035807806) (lf 1204359)) (node (lf 128104447402121) (lf 1135019269370642508) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 105564391079976) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 8560054936911655288840) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3211601) (lf 2885804043) (lf 2885804043)) (node (lf 61027123601455) (lf 8264979093723850162192) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912858267791) (lf 1117004865827602478) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639725) (lf 936845484885409804) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 1134990677302951960) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 9298167925027583557696) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872528070710259417176) (lf 7674611236765148987428) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 999886538786652302) (lf 819749701120606252) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672799) (lf 819741997224280094) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369933) (lf 1004407180038225934) (lf 8389369933) (lf 8389369933)) (node (lf 70927023841377) (lf 7231916403891613597738) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630683653) (lf 3260715) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 16644333688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769540) (lf 136350717116456) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 7674701293364533772296) (lf 16577847527) (lf 16577847527))) (node (node (lf 43432789811215) (lf 3539291) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189365777) (lf 8265060158517142978576) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 7084387493895012302902) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 1153029265336860684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408773) (lf 1116999919636250640) (lf 14295408773) (lf 14295408773)) (node (lf 12953395353) (lf 7822284261949826400280) (lf 12953395353) (lf 12953395353)) (node (lf 5973385289) (lf 139651399532616) (lf 5973385289) (lf 5973385289)) (node (lf 8523833403) (lf 855774093315112996) (lf 8523833403) (lf 8523833403))) (node (node (lf 319523) (lf 107215269134382) (lf 319523) (lf 319523)) (node (lf 1144019871287656606) (lf 7084387480700872769566) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827023) (lf 116012436029500) (lf 1827023) (lf 1827023)) (node (lf 141304224751809) (lf 8560172049193664806954) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 7084234350616960499728) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 9150512896649229615148) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 1062927584632881164) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927828394321764490) (lf 3309929) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 864788446778294416) (lf 6198817661073102192664) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 941365585509941392) (lf 9150593966940080570422) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104933028083) (lf 8560054940210190172174) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677893641) (lf 1008913529116033048) (lf 1677893641) (lf 1677893641)) (node (lf 855786745484361882) (lf 8265069170114444247064) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885001) (lf 116562057658446) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419804) (lf 8707908128071660404772) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8412490009117514285188) (lf 13087719478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 109961766567966) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 792708304429219848) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 1062947375842558002) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111943) (lf 3195205) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577771) (lf 756683905322778640) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697860) (lf 864793387331960878) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726091) (lf 936839987327189004) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473613) (lf 3424633) (lf 3288473613) (lf 3288473613)) (node (lf 16443138213) (lf 9150341748868272947224) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632852) (lf 138550948364346) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130803) (lf 1153002877057728532) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550660251) (lf 1008895937332641822) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244511) (lf 756691601904173086) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 9372081019704308629600) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186634616894) (lf 855775192826740774) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26940786663433) (lf 12886237248) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899528711) (lf 136350046027806) (lf 4899528711) (lf 4899528711)) (node (lf 8929278100447367282850) (lf 7674584199774221926408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211535) (lf 1098986069003108412) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 1153035862406725692) (lf 155653)) (node (lf 57727112224777) (lf 1144021520621748288) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 9372080983420424912926) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 6494001586253917896712) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261177481) (lf 3375433) (lf 110512261177481) (lf 110512261177481)) (node (lf 129754184655018) (lf 7600833256674315042832) (lf 129754184655018) (lf 129754184655018)) (node (lf 44535523106831) (lf 1144016568389681198) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250155) (lf 93462515236876) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 7600833261072361553944) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 8265060184905422045248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 7010510435711887654948) (lf 16577880247) (lf 16577880247))) (node (node (lf 14765211796) (lf 1134996726899245086) (lf 14765211796) (lf 14765211796)) (node (lf 35738356146207) (lf 92369580261406) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728667) (lf 116007604027400) (lf 1728667) (lf 1728667)) (node (lf 141304358953151) (lf 1071947978161750054) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597579) (lf 3260709) (lf 9003056050843736145988) (lf 1597579)) (node (lf 15637749925) (lf 1008922875703066708) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035271) (lf 109962437656616) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 801715504489578504) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3490133) (lf 13624500363) (lf 13624500363)) (node (lf 34637770743823) (lf 7600923328666862616592) (lf 34637770743823) (lf 34637770743823)) (node (lf 8191291231262545068174) (lf 1144030862041055278) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930598604) (lf 1153018270220419084) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46730922074131) (lf 878288798419763216) (lf 46730922074131) (lf 46730922074131)) (node (lf 2039991) (lf 100065759117336) (lf 2039991) (lf 2039991)) (node (lf 1728711) (lf 9298276011418640646208) (lf 1728711) (lf 1728711)) (node (lf 17249018101) (lf 792723698397610020) (lf 17249018101) (lf 17249018101))) (node (node (lf 2080579601) (lf 918841537910636588) (lf 2080579601) (lf 2080579601)) (node (lf 106115691372703) (lf 10603577374) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 1153037514090479652) (lf 14832804045) (lf 14832804045)) (node (lf 70926889590881) (lf 8707664936990316838954) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 837764100167843978) (lf 16913031292) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443753096) (lf 11543101484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 8707800026287440527368) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81605370723237347941498886) (lf 3473761) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91880723694654925561987088) (lf 116557896908816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858317001) (lf 7527136373262611120182) (lf 114912858317001) (lf 114912858317001)) (node (lf 139654017630414) (lf 1153051255569743884) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 3691192343) (lf 878294296514854936) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 9371810764144247308312) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 9371900864724097204300) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 1071946878650122276) (lf 17114816755) (lf 17114816755))) (node (node (lf 1400995) (lf 123158389325870) (lf 1400995) (lf 1400995)) (node (lf 70922862567473) (lf 102265185058846) (lf 70922862567473) (lf 70922862567473)) (node (lf 106390194929471084095537232) (lf 130856044576828) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9482770506747171569856) (lf 855780690384879664) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13356032135) (lf 3506491) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350181) (lf 9150269686876188377104) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 9371954890327439704108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 90163980304396) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1140973581) (lf 3342701) (lf 1140973581) (lf 1140973581)) (node (lf 11289920815357025861650) (lf 7379409281792660979736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942163) (lf 8265006138411358617658) (lf 942163) (lf 942163)) (node (lf 16980582645) (lf 882783596854083598) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876937) (lf 1116999920173121560) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026797) (lf 9371900836136794882072) (lf 35738222026797) (lf 35738222026797)) (node (lf 761931) (lf 123159530176596) (lf 761931) (lf 761931)) (node (lf 141304224719085) (lf 9445831934216913190948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88859811084653856798556166) (lf 954870335869190202) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 9150503881753393463326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 6493893499862860808200) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 8781695112063214223410) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 1071986461069115452) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 13423370312) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 954855485616799784) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454313395251101828) (lf 3375437) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637904994347) (lf 9371720687753653223440) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465414) (lf 1116998268757737518) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792429645) (lf 1044928579017981964) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 114910844559497) (lf 3416479) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512784544503578646) (lf 9150359763266782461976) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729159) (lf 7822347334334842257472) (lf 729159) (lf 729159)) (node (lf 2039929) (lf 8781397866791225835556) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 819747502097350696) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 7379472335485979164702) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956932425629850) (lf 122606955347980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099734106334) (lf 8560172046994641551398) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 872488965) (lf 3211559) (lf 9445831958406169002064) (lf 872488965)) (node (lf 128104984289417) (lf 1135023667417153620) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455598217) (lf 9371864816135868874792) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 882780298319200264) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797105876965343236) (lf 3424599) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61027123585063) (lf 9150449830861283524624) (lf 61027123585063) (lf 61027123585063)) (node (lf 1712209) (lf 1144037459110920238) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 114354578489356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220755) (lf 864770297587589136) (lf 1220755) (lf 1220755)) (node (lf 16711606425) (lf 7084387477402337886232) (lf 16711606425) (lf 16711606425)) (node (lf 2023647) (lf 9371864833728054919240) (lf 2023647) (lf 2023647)) (node (lf 17249018089) (lf 8781442902787499622436) (lf 17249018089) (lf 17249018089))) (node (node (lf 6509813777) (lf 13087637548) (lf 6509813777) (lf 6509813777)) (node (lf 140200551866551) (lf 7084369466302363254814) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 1004399485335765034) (lf 1810637) (lf 1810637)) (node (lf 141304359002361) (lf 1044928579018129450) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1006706695) (lf 3326257) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578863022218) (lf 1144050657881211000) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5167996939) (lf 102266124582956) (lf 5167996939) (lf 5167996939)) (node (lf 13282196222757368004680) (lf 8781695088973470040072) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 113809185431687) (lf 3228003) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318390276241) (lf 9371954874934276915216) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912858284177) (lf 8265060179407863906358) (lf 114912858284177) (lf 114912858284177)) (node (lf 9224480056519836713138) (lf 7010501416418004992014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 878301993096364056) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 9150485864056349065240) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 9371954907919625748556) (lf 15101272277) (lf 15101272277)) (node (lf 16846250171) (lf 7674701308757696561188) (lf 16846250171) (lf 16846250171))) (node (node (lf 10773348923201055662114) (lf 138551552344110) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12953575601) (lf 7600923336363444011038) (lf 12953575601) (lf 12953575601)) (node (lf 1013431976714764496) (lf 140746079068220) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162371) (lf 1062946276330930224) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926016521) (lf 3326269) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477755949) (lf 6862900443329807499280) (lf 59927477755949) (lf 59927477755949)) (node (lf 130305886871749) (lf 9298276000423524368428) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1044925280483049484) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 3482023) (lf 26939175854089) (lf 26939175854089)) (node (lf 12550824083) (lf 86871619387416) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 112162668904506) (lf 1728659) (lf 1728659)) (node (lf 16980549845) (lf 1071934784022216718) (lf 16980549845) (lf 16980549845))) (node (node (lf 3959676955) (lf 878296495940796446) (lf 3959676955) (lf 3959676955)) (node (lf 1423172670715281452) (lf 9371954879332323426328) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1007691) (lf 138552693194836) (lf 1007691) (lf 1007691)) (node (lf 1153060609606975708) (lf 8560054953404329705510) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1035920284480454790) (lf 1135014320964337722) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172896167502018) (lf 116558836432926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 666607515668217864) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 1062953972912341052) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1153055653616320572) (lf 1335429)) (node (lf 128104984289447) (lf 1008918479804039244) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 100066832859176) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 6494019600652427411464) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3408207) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 8264961079325340647440) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967755) (lf 927853678659469358) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824868412175078228012) (lf 96761050169356) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114361021636750) (lf 3383707) (lf 114361021636750) (lf 114361021636750)) (node (lf 12819292311) (lf 1008889885857529880) (lf 12819292311) (lf 12819292311)) (node (lf 974919) (lf 9150539929242110165056) (lf 974919) (lf 974919)) (node (lf 13872528070710259515496) (lf 6567806592340562624548) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86441664369572064459407374) (lf 1008913530189774888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705567) (lf 9150359766565317345310) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402717) (lf 1004399483456716814) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 9003074048749571244070) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 9445831973799331790956) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1117015865977405536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107668971721) (lf 123156577386536) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 1071931485487333384) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797121270329483268) (lf 3391835) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169870) (lf 109960827043856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412361) (lf 1135043453861691438) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538450182190) (lf 134148203708428) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14295441557) (lf 1008913528579162128) (lf 14295441557) (lf 14295441557)) (node (lf 1384601) (lf 7379562404179991855128) (lf 1384601) (lf 1384601)) (node (lf 9076798002143725928598) (lf 123158724870216) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056315) (lf 7010564478907416199204) (lf 2056315) (lf 2056315))) (node (node (lf 6510092313) (lf 1144021519279570988) (lf 6510092313) (lf 6510092313)) (node (lf 1144019871287689398) (lf 9150404802561591132190) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1040479) (lf 1004407182319927344) (lf 1040479) (lf 1040479)) (node (lf 141304358969537) (lf 8560145027595900534826) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9597689991) (lf 3277107) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131661) (lf 684626311284719632) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 112161729380396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915945) (lf 738668406630367244) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 711647915559436422) (lf 3178857) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318323159184) (lf 9298275985030361579536) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085556881) (lf 8265096208204882935862) (lf 123709085556881) (lf 123709085556881)) (node (lf 66528306045013) (lf 747675607495917582) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159239) (lf 918841536568459288) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 9150503878454858579992) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 9372062994310682837068) (lf 15101272265) (lf 15101272265)) (node (lf 70926889558077) (lf 9445615761434799013924) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 11611218085) (lf 954870335600754742) (lf 11611218085) (lf 11611218085)) (node (lf 140750441922736) (lf 9150449838557864919070) (lf 140750441922736) (lf 140750441922736)) (node (lf 843877) (lf 1153044112905076798) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 7674701315354766327856) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 86871082516496) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 864791188308672558) (lf 130306960629957) (lf 130306960629957)) (node (lf 7181262891) (lf 1153011673150554124) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140957193) (lf 3252619) (lf 1140957193) (lf 1140957193)) (node (lf 1466517) (lf 7822176175558769311768) (lf 1466517) (lf 1466517)) (node (lf 64327135043605) (lf 123157785346106) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 7674584206371291693076) (lf 8121147447) (lf 8121147447))) (node (node (lf 1532059) (lf 900827138461597726) (lf 1532059) (lf 1532059)) (node (lf 1564735) (lf 9298275989428408090648) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 139653010145376) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 9002803832771928522790) (lf 2089087) (lf 2089087))) (node (node (lf 26940786663461) (lf 954870336271843392) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 9150593953745941037086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 738665109706276872) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 1044942872669356092) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 9003074061943710777406) (lf 1335431)) (node (lf 11879653541) (lf 1144026466477916236) (lf 11879653541) (lf 11879653541)) (node (lf 99135164195684672269221896) (lf 9150449844055423057960) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 792708305234821128) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 3375445) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060943) (lf 102264245534736) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967695) (lf 13825065006) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 1044931877552914444) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 6863008534118911098904) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777875) (lf 9371954901322555981888) (lf 1777875) (lf 1777875)) (node (lf 13872528070710125199448) (lf 8560054952304818077732) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 999903581552459926) (lf 878301994438541356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216607263) (lf 837756396002197534) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101305045) (lf 1071979316391034894) (lf 15101305045) (lf 15101305045)) (node (lf 70927023841345) (lf 8560081977201117233194) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 16644595832) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7969930299079227113608) (lf 138549740404776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863553039) (lf 3318163) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416622121) (lf 112159850332176) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388905489) (lf 7527109351664846848054) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144045712696983758) (lf 1062963868517138444) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1745045) (lf 1135014318145765392) (lf 1745045) (lf 1745045)) (node (lf 16711688361) (lf 8265006119719660945432) (lf 16711688361) (lf 16711688361)) (node (lf 8120901717) (lf 113263388508236) (lf 8120901717) (lf 8120901717)) (node (lf 17114833147) (lf 882795691481989156) (lf 17114833147) (lf 17114833147))) (node (node (lf 352291) (lf 109964249595950) (lf 352291) (lf 352291)) (node (lf 1144019321196298398) (lf 7379535385880762466334) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2089183) (lf 122609505796156) (lf 2089183) (lf 2089183)) (node (lf 141304224555201) (lf 8560226092389193351210) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134610055) (lf 3473719) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964965) (lf 7526956208386795044880) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 116559775957036) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835670185) (lf 1152999578522468364) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927828394321764486) (lf 3342697) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466419) (lf 6346391613663047041048) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 9371954895824997842998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712114419) (lf 792711603769704462) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573011789929414664) (lf 10200834072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998078634) (lf 113259898847256) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564270233) (lf 123159127523406) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 8781695104366632828964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 1144021519950659638) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9150485867354883948574) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 74770817318920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1153019369732145202) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92918464454789) (lf 3227973) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125925) (lf 92368640737296) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815690) (lf 918836583665713198) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726059) (lf 1098969576328445964) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957261) (lf 3449251) (lf 5435957261) (lf 5435957261)) (node (lf 1351829) (lf 6715389545532692463640) (lf 1351829) (lf 1351829)) (node (lf 102762974708232082422267924) (lf 139650460008506) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114800375) (lf 6272640672762163413028) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550627475) (lf 1008913529518686238) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956091) (lf 7084306415907579953182) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 138555109113976) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186097745982) (lf 882796790993616934) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 57727649128487) (lf 12885450816) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 138549069316126) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069)) (node (lf 3293455) (lf 1153029265336860732) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 1062977062656868412) (lf 90119)) (node (lf 57727649128457) (lf 918844288233209928) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503777927) (lf 94569274638376) (lf 15503777927) (lf 15503777927)) (node (lf 7852630117) (lf 6567788562548890320904) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261243017) (lf 3408201) (lf 110512261243017) (lf 110512261243017)) (node (lf 129753983303844) (lf 8264916043329066860560) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028331806735) (lf 954868679756480558) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 855777391849848844) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 3219847) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307680295) (lf 7822194189957278826520) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 112163071557696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 7231871364596804927524) (lf 17114783975) (lf 17114783975))) (node (node (lf 1802394) (lf 1135014319085289502) (lf 1802394) (lf 1802394)) (node (lf 69823350956079) (lf 9150341752166807830558) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056395) (lf 122604673794056) (lf 2056395) (lf 2056395)) (node (lf 141304358887615) (lf 1153012772662378534) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597587) (lf 3309861) (lf 9445777908613570691140) (lf 1597587)) (node (lf 128104447385737) (lf 1008922877850550356) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614601) (lf 9150485872852442087464) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 7674647250169005228040) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 909820593553129611) (lf 3539285) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 61027123585067) (lf 7822284257551779889168) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125297806) (lf 15033172014) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598572) (lf 97860561813516) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46730922074117) (lf 878294295977984016) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953510041) (lf 9150404799263056248856) (lf 12953510041) (lf 12953510041)) (node (lf 2023635) (lf 9372062987713613070400) (lf 2023635) (lf 2023635)) (node (lf 136905641238745) (lf 7231916400593078714404) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4362330137) (lf 1008913530458210348) (lf 4362330137) (lf 4362330137)) (node (lf 140200686117047) (lf 1116979577059917854) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353237) (lf 1004399485067329574) (lf 16980353237) (lf 16980353237)) (node (lf 70926889590849) (lf 855777391849996330) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578930204834) (lf 17046986878) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1663051) (lf 7527091331768779194412) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8781587002582412951560) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 3490145) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132681343016) (lf 123154966773776) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085573325) (lf 105565330604086) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712696983758) (lf 6125057700878335901710) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 774708756306296856) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399027) (lf 7822320290746845429784) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 123158993305676) (lf 8120901705) (lf 8120901705)) (node (lf 17114816747) (lf 1098968476816998436) (lf 17114816747) (lf 17114816747))) (node (node (lf 1466531) (lf 1335342) (lf 1466531) (lf 1466531)) (node (lf 8657575997) (lf 9371783745845017919518) (lf 8657575997) (lf 8657575997)) (node (lf 141302345474257) (lf 130856849883196) (lf 141302345474257) (lf 141302345474257)) (node (lf 1157564759124213952) (lf 882802288551755824) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1122313) (lf 3178813) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 9297843639466133225488) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 136350985551916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129196200) (lf 855774093314916364) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 26939175854093) (lf 3162479) (lf 26939175854093) (lf 26939175854093)) (node (lf 12550856883) (lf 7526983234382605828120) (lf 12550856883) (lf 12550856883)) (node (lf 1745107) (lf 105565599039546) (lf 1745107) (lf 1745107)) (node (lf 16712114405) (lf 936826793187835918) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563877013) (lf 1135014318682636312) (lf 14563877013) (lf 14563877013)) (node (lf 68723839311931) (lf 123155503644696) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007709) (lf 9150593983432754987092) (lf 1007709) (lf 1007709)) (node (lf 141304224653533) (lf 765703200144965670) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811120682653817520134) (lf 1008913531397734458) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 9371864810638310735902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 639585917903945736) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 882809985133166652) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 1099008059235991612) (lf 1106053)) (node (lf 128104447402149) (lf 1135017070347386952) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 1008898681950552104) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 8781397851398063046664) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793297612932) (lf 3457357) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189349391) (lf 9664053264) (lf 26941189349391) (lf 26941189349391)) (node (lf 100948774286038799349235726) (lf 1135012667535654958) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 1062942977795899404) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96766755192968) (lf 3441021) (lf 96766755192968) (lf 96766755192968)) (node (lf 11437512784544503480342) (lf 9297933715856727310360) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974937) (lf 113262583201856) (lf 974937) (lf 974937)) (node (lf 70926621139061) (lf 9002758795676143108132) (lf 70926621139061) (lf 70926621139061))) (node (node (lf 2080563215) (lf 878301994170105896) (lf 2080563215) (lf 2080563215)) (node (lf 69823216705591) (lf 7527046288075924013086) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 122607358050316) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 8560226090190170095654) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 8781713156148537688168) (lf 2483101701)) (node (lf 15637749897) (lf 1144030866671910996) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906181) (lf 113260972589096) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 936823494652952584) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017446539126980612) (lf 3473751) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 9298023783451228373008) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523156041) (lf 16643981358) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413527748780) (lf 127550328635404) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295408787) (lf 864770297789153296) (lf 14295408787) (lf 14295408787)) (node (lf 1581225) (lf 8264979098121896673304) (lf 1581225) (lf 1581225)) (node (lf 2023623) (lf 113263120072776) (lf 2023623) (lf 2023623)) (node (lf 17249018073) (lf 9002803831672416895012) (lf 17249018073) (lf 17249018073))) (node (node (lf 6510092319) (lf 1116987276527599660) (lf 6510092319) (lf 6510092319)) (node (lf 140200551866527) (lf 7822239229252087496734) (lf 140200551866527) (lf 140200551866527)) (node (lf 2072797) (lf 122606955495466) (lf 2072797) (lf 2072797)) (node (lf 141304359002337) (lf 1062942977796046890) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 1144052856904466556) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 9371783753541599313964) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004648) (lf 9003056017858387312648) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113810124972175) (lf 3260771) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751766673) (lf 136349106503696) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573265) (lf 112162400469046) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 8560027918612425900046) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 878304192119652376) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 7822338305145354944536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 136353133035596) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134010) (lf 8560145024297365651492) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 88255274378863047984037892) (lf 837769597188259894) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559295) (lf 7822284265248361283614) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564942040) (lf 140752454680636) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 1071953475719888944) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416781) (lf 7084261372214724771856) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 9372062976718496792620) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742763) (lf 1062939679260966924) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898505) (lf 3178869) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308986035) (lf 9150296712871999160344) (lf 16308986035) (lf 16308986035)) (node (lf 1744981) (lf 9371864826031473524794) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 1152999578522845198) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302683) (lf 878304192522305566) (lf 1302683) (lf 1302683)) (node (lf 11658900736126696767532) (lf 136349643374616) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 104576584825608356753915930) (lf 139652204838996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153060609606910172) (lf 792724797909237798) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8486322021408760414342) (lf 1144021520219095098) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 9150539910550412492830) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 7674512142180183867400) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 1071961172301299772) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 8560172060188781084734) (lf 1597573)) (node (lf 11342766217) (lf 13691543628) (lf 11342766217) (lf 11342766217)) (node (lf 57729259970569) (lf 102265856147496) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 765686707470549000) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3440975) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060967) (lf 100065222246416) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300559) (lf 1008918473160097838) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788191944442740780) (lf 855780690384781324) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 936845489248256136) (lf 3408255) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282290327) (lf 10200924184) (lf 12282290327) (lf 12282290327)) (node (lf 581655) (lf 123158187999296) (lf 581655) (lf 581655)) (node (lf 13872528070710259515480) (lf 765702100633337892) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 105014032031887) (lf 11275624488) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638307647519) (lf 9297933719155262193694) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820749) (lf 116008006680590) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 792726996932493354) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 9445831974898843418734) (lf 4630618117)) (node (lf 90068884532267570048622626) (lf 1135030264486920288) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 119311039013001) (lf 9298167911833444024360) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257863) (lf 1098953083654209544) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 9150485859658302554128) (lf 1450033) (lf 1450033)) (node (lf 44535523123217) (lf 1144050653250650158) (lf 44535523123217) (lf 44535523123217)) (node (lf 13503516619794991923246) (lf 140746078781452) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295441557) (lf 10939924496) (lf 14295441557) (lf 14295441557)) (node (lf 2039977) (lf 7527136356769936703512) (lf 2039977) (lf 2039977)) (node (lf 1777753) (lf 136352864600136) (lf 1777753) (lf 1777753)) (node (lf 8523849851) (lf 8560090981101837107236) (lf 8523849851) (lf 8523849851))) (node (node (lf 6510092305) (lf 102265520603182) (lf 6510092305) (lf 6510092305)) (node (lf 9371810785588751548574) (lf 9297978755151535980574) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 778271) (lf 1071979318672736304) (lf 778271) (lf 778271)) (node (lf 141304358772929) (lf 8707718980185845383210) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416811) (lf 6715299469142098378768) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 9150503889449974857772) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 792711602964119564) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600770206283894702214) (lf 3211625) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105564995944592) (lf 9372062961325334003728) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085524113) (lf 116560447045686) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724936101522781798484) (lf 9445480641351349747726) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6715326495144419672198) (lf 954870333587488792) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001528610987) (lf 9298077831044803428376) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711950553) (lf 9372081008709192351820) (lf 16711950553) (lf 16711950553)) (node (lf 70926889492541) (lf 8560226089090658467876) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11611185285) (lf 1008913531129298998) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 9298023791147809767454) (lf 565315) (lf 565315)) (node (lf 876645) (lf 639585914816921608) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 9445795912016963928112) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454791) (lf 3547567) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723149) (lf 9150296708473952649232) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707854109071898132676) (lf 1008906378532012078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 792724797103849484) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 3375481) (lf 26939175837705) (lf 26939175837705)) (node (lf 2007219) (lf 8264898033328603856920) (lf 2007219) (lf 2007219)) (node (lf 102762974726248130400632900) (lf 9371954898024021098554) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800691) (lf 936830091722719252) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671579283) (lf 918841536971112478) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 9372062965723380514840) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 9298276029010826690656) (lf 2056413) (lf 2056413)) (node (lf 70927023726655) (lf 9445525690541763067942) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 22542605918217) (lf 1008913531800387648) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 9298167906335885885470) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 7010501413119470108680) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 1062957271447273532) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 8560226106682844512324) (lf 1597575)) (node (lf 97318121808009) (lf 1144026468625399884) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 9298023796645367906344) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 7674638242969750470664) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743847) (lf 9371783738148436525072) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717199) (lf 1117005965339246638) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 1062946276330831884) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 1581239) (lf 7527091320773662916632) (lf 1581239) (lf 1581239)) (node (lf 1777863) (lf 136352327729216) (lf 1777863) (lf 1777863)) (node (lf 17249018103) (lf 8707628904894762926116) (lf 17249018103) (lf 17249018103))) (node (node (lf 999903581552459918) (lf 837764099630121004) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691405495) (lf 864777994169073694) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305037) (lf 1004399484933111844) (lf 15101305037) (lf 15101305037)) (node (lf 70927023808609) (lf 8707655929791062081578) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 16912449571) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560226109437932765320) (lf 139649252048936) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 8560172030501967134728) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 3375457) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189333009) (lf 9371864802941729341456) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750395921) (lf 8264979114614571089974) (lf 53331750395921) (lf 53331750395921)) (node (lf 139654017663206) (lf 1062977062656868364) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14295408773) (lf 1144003925214478352) (lf 14295408773) (lf 14295408773)) (node (lf 16711688345) (lf 105563317338136) (lf 16711688345) (lf 16711688345)) (node (lf 5973385241) (lf 9371873843126332932172) (lf 5973385241) (lf 5973385241)) (node (lf 16980599027) (lf 936838887815741476) (lf 16980599027) (lf 16980599027))) (node (node (lf 417827) (lf 112163272884270) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 7527109338470707314718) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 127557509644348) (lf 1826975) (lf 1826975)) (node (lf 141303956119745) (lf 8781695107665167712298) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 7600743184681767469072) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162573) (lf 123156845821996) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129425608) (lf 765702099425329164) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 927828394254614662) (lf 3178861) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11289668611578869858322) (lf 6715326495137909162008) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1008921229322158224) (lf 136351656640566) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980549875) (lf 9445525677347623534606) (lf 16980549875) (lf 16980549875))) (node (node (lf 84122774184073) (lf 10939990040) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078618) (lf 8265096191712208519192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711884953) (lf 136353267253326) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 9003056033251550101540) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 30239724216359) (lf 878307492936286266) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 9371846796239801221150) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 882780298318807048) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 8707718984583891894322) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110510650499205) (lf 3260741) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577765) (lf 6715389541134645952528) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062970472097464516) (lf 1008908577555300398) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846282987) (lf 1153012772662198284) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398541) (lf 3473785) (lf 44533509398541) (lf 44533509398541)) (node (lf 2007205) (lf 6862963498122637312024) (lf 2007205) (lf 2007205)) (node (lf 134704470204565) (lf 8265042170506912530496) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 10940039198) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211759) (lf 7379454321087469649950) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826971) (lf 139654620758136) (lf 1826971) (lf 1826971)) (node (lf 115457138711701987074490430) (lf 936839987327369254) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 57727112241161) (lf 13087801408) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 139648580960286) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 8781388844198808289288) (lf 7315726437) (lf 7315726437)) (node (lf 3326223) (lf 1044949469739221052) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548871) (lf 3408153) (lf 1071984262045827132) (lf 548871)) (node (lf 97318121824421) (lf 927851487487967304) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 837761893560336424) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 747672308961034248) (lf 7315693637) (lf 7315693637))) (node (node (lf 6198790635083801870468) (lf 3424585) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129754184655012) (lf 94567664025616) (lf 129754184655012) (lf 129754184655012)) (node (lf 61028197556239) (lf 1008911876090232878) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 882798990016725004) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059465) (lf 3375485) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437260579116744491030) (lf 8264916047727113371672) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 9150503900445091135552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 7674593222366639472676) (lf 17114783927) (lf 17114783927))) (node (node (lf 14765211796) (lf 1144021518340046878) (lf 14765211796) (lf 14765211796)) (node (lf 69823350956063) (lf 6715389548831227346974) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 950373879711924232) (lf 1663131) (lf 1663131)) (node (lf 140204578824383) (lf 7674701309857208188966) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 9445831951809099235396) (lf 7158066364012550996100)) (node (lf 11879653513) (lf 14228414548) (lf 11879653513) (lf 11879653513)) (node (lf 128106595147913) (lf 8265060171711282511912) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 8560090965708674318344) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3359063) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049810447) (lf 8265006115321614434320) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125265038) (lf 1117015860944044078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1067481769849749676) (lf 104457765879820) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1243039678052057092) (lf 878301992559493136) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711688375) (lf 9297978751853001097240) (lf 16711688375) (lf 16711688375)) (node (lf 1728663) (lf 9372081002112122585152) (lf 1728663) (lf 1728663)) (node (lf 16712114409) (lf 8560081973902582349860) (lf 16712114409) (lf 16712114409))) (node (node (lf 6509813785) (lf 11544059948) (lf 6509813785) (lf 6509813785)) (node (lf 140200686117023) (lf 1144001175226794014) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810645) (lf 122606687060006) (lf 1810645) (lf 1810645)) (node (lf 70926889394241) (lf 882798990016872490) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 13221798021) (lf 13221798021)) (node (lf 1053936882281627786) (lf 17047249022) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302231115) (lf 9371765739143089799212) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755017) (lf 9002947931467330224136) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113809185431691) (lf 3514795) (lf 113809185431691) (lf 113809185431691)) (node (lf 11215841098488869093392) (lf 9150593946049359642640) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858316945) (lf 8265042165009354391606) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852679219) (lf 6493992582353198022670) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671562903) (lf 878296495538143256) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399019) (lf 8265042148516679974936) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 9150593979034708475980) (lf 5973286937) (lf 5973286937)) (node (lf 17114816699) (lf 1153011673150750756) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 1597486) (lf 1351717) (lf 1351717)) (node (lf 8657575985) (lf 7379562407478526738462) (lf 8657575985) (lf 8657575985)) (node (lf 141302345441489) (lf 140746078969916) (lf 141302345441489) (lf 141302345441489)) (node (lf 1157564758855778496) (lf 936845484885508144) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 22541666230281) (lf 3244349) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416805) (lf 6346391609265000529936) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 138550008840236) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020815994978472) (lf 882795691481792524) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 44531361898509) (lf 3285391) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 7822131139562495524888) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 9371810782835944980538) (lf 1728707) (lf 1728707)) (node (lf 16712114389) (lf 1044913185855340558) (lf 16712114389) (lf 16712114389))) (node (node (lf 972861642219094152) (lf 1144021517937393688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570860077) (lf 9150593950447406153752) (lf 68723570860077) (lf 68723570860077)) (node (lf 680011) (lf 9371954912317672259668) (lf 680011) (lf 680011)) (node (lf 9445872513900345131228) (lf 7010528451209908797478) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 819747502366670982) (lf 12483584058) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681115943859833552900) (lf 113260301500446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 7674485120582419595272) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 936853181466918972) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 1153051255569743932) (lf 1138821)) (node (lf 11879653543) (lf 927853686511222860) (lf 11879653543) (lf 11879653543)) (node (lf 57729259986953) (lf 11274666024) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 9002758780282980319240) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399558) (lf 3490125) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026184060971) (lf 1143993478645399568) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465358) (lf 1144019866924613678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590572) (lf 1071950177184858124) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114358941237384) (lf 3506557) (lf 114358941237384) (lf 114358941237384)) (node (lf 12282388647) (lf 9371720692151699734552) (lf 12282388647) (lf 12282388647)) (node (lf 680007) (lf 8265096213702441074752) (lf 680007) (lf 680007)) (node (lf 70926621122665) (lf 9445480653445977653284) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 4228112407) (lf 900827139132686376) (lf 4228112407) (lf 4228112407)) (node (lf 34638576082975) (lf 8264916051025648255006) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321749) (lf 14160461836) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099197104318) (lf 8707908129171172032550) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 9003074085033454960744) (lf 4630585349)) (node (lf 1400875) (lf 15033720928) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 8265096200508301541416) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 1044909887320457224) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887797121270329483274) (lf 3490135) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 61027123585039) (lf 9371810759746200797200) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412365) (lf 16912449582) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 129749620326412) (lf 1957999) (lf 1957999))) (node (node (lf 10268876933) (lf 878307490117713936) (lf 10268876933) (lf 10268876933)) (node (lf 1581209) (lf 102264782405656) (lf 1581209) (lf 1581209)) (node (lf 1630359) (lf 8265096218100487585864) (lf 1630359) (lf 1630359)) (node (lf 16712016089) (lf 9445525689442251440164) (lf 16712016089) (lf 16712016089))) (node (node (lf 4362280977) (lf 1116999921515298860) (lf 4362280977) (lf 4362280977)) (node (lf 140200551833759) (lf 8264961087021922041886) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 116010288382000) (lf 794719) (lf 794719)) (node (lf 141304359002305) (lf 1071950177185005610) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131685) (lf 5829855753602429288464) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 105564659515436) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 9445777875628221857800) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124955787) (lf 3309923) (lf 113810124955787) (lf 113810124955787)) (node (lf 106114751733905) (lf 138548129792016) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085556937) (lf 9371864823832450269238) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528306159701) (lf 8707601871202370748430) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671546503) (lf 878307490654584856) (lf 10671546503) (lf 10671546503)) (node (lf 105015911276715) (lf 8265060162915189489688) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 138552156323916) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 9445588739837034741796) (lf 2072701) (lf 2072701))) (node (node (lf 10773348921001831055364) (lf 878304194132918326) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 141300197744817) (lf 8265006123018195828766) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942032) (lf 1071979319612260414) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3219847) (lf 1098975073886765104) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538124849165) (lf 7822131135164449013776) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 9372080991117006307372) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 1071946878649925644) (lf 7449960491) (lf 7449960491))) (node (node (lf 3288473615) (lf 3277173) (lf 3288473615) (lf 3288473615)) (node (lf 8929061901273685835922) (lf 9297870665461944008728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 8265096210403906191418) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513108) (lf 8781695092272004923406) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269907) (lf 864780749256523806) (lf 1269907) (lf 1269907)) (node (lf 1423205656064114732) (lf 138548666662936) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1827037) (lf 136354475212896) (lf 1827037) (lf 1827037)) (node (lf 1139548161054703836) (lf 7674638259462424887334) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035927981061849222) (lf 900827140743299136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 9371900839435329765406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 6125057697579801018376) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 1153025966801928252) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 8560226103384309628990) (lf 1138823)) (node (lf 15637749927) (lf 13691805772) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874249) (lf 8265006128515753967656) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 7674611221371986198536) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3457359) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994319) (lf 9371765723749927010320) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 13690830894) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127639757) (lf 882802288551657484) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114361021636744) (lf 3441023) (lf 114361021636744) (lf 114361021636744)) (node (lf 16577388711) (lf 1116976278525034520) (lf 16577388711) (lf 16577388711)) (node (lf 974871) (lf 9150593972437638709312) (lf 974871) (lf 974871)) (node (lf 13872496543863466164312) (lf 7010528450110397169700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014031999119) (lf 13087604776) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672815) (lf 9371720695450234617886) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369941) (lf 122605076447246) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841401) (lf 7010555475006696325162) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1144037463741677664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 9371954888128416448552) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 1152996279987961864) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 3490139) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622125) (lf 7600977371862391160848) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412305) (lf 1144052852273938478) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773485263) (lf 1153025966801928204) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220741) (lf 13087408144) (lf 1220741) (lf 1220741)) (node (lf 2039961) (lf 7600923333064909127704) (lf 2039961) (lf 2039961)) (node (lf 6510288981) (lf 138551887888456) (lf 6510288981) (lf 6510288981)) (node (lf 8389615675) (lf 9445534696641506197540) (lf 8389615675) (lf 8389615675))) (node (node (lf 303139) (lf 107214866432046) (lf 303139) (lf 303139)) (node (lf 1144019871287689374) (lf 9371765731446508404766) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843423) (lf 116011630624828) (lf 1843423) (lf 1843423)) (node (lf 141304224751841) (lf 9445588743135569625130) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208302727) (lf 3408183) (lf 11208302727) (lf 11208302727)) (node (lf 33538124898341) (lf 6862873421732043227152) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921925) (lf 113261241024556) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 78069352218636) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927820697673220230) (lf 3228009) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105564995911824) (lf 9372080975723843518480) (lf 105564995911824) (lf 105564995911824)) (node (lf 1008921229322191048) (lf 123157516910646) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13724936103172250566740) (lf 765690006005432334) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1253401) (lf 1008895936929988632) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 9371864807339775852568) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 8265096221399022469198) (lf 15101272217) (lf 15101272217)) (node (lf 68727329366077) (lf 8707800041680603316260) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15369347237) (lf 12215148598) (lf 15369347237) (lf 15369347237)) (node (lf 1614019) (lf 9371810767442782191646) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 765686706262343688) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 9445831940813982957616) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110510650499207) (lf 3178821) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292645) (lf 9297870661063897497616) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769924) (lf 12214255662) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16846266603) (lf 91263491948556) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361882121) (lf 3408249) (lf 44531361882121) (lf 44531361882121)) (node (lf 12013838485) (lf 92369177608216) (lf 12013838485) (lf 12013838485)) (node (lf 102762089264516544363790356) (lf 136351925076026) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800631) (lf 1062930883168141332) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 954870333990141982) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244527) (lf 9372080980121890029592) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810587) (lf 9372063005305799114848) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186634747998) (lf 8560090982201348735014) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 57727112241189) (lf 12885426211) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912811079) (lf 9371954882630858309662) (lf 6912811079) (lf 6912811079)) (node (lf 1597603) (lf 7231862342004387381256) (lf 1597603) (lf 1597603)) (node (lf 3162383) (lf 1071964470836232252) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 8707908145663846449220) (lf 1204363)) (node (lf 128104984289445) (lf 1008919577168183374) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 9371810772940340330536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 8560081958509419560968) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3424597) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 7379562399781945344016) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 1008922871206674478) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 1071953475719790604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 734170311808974864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499305) (lf 7822239225953552613400) (lf 1499305) (lf 1499305)) (node (lf 2023641) (lf 138551351017536) (lf 2023641) (lf 2023641)) (node (lf 16712130793) (lf 8781415881189735350308) (lf 16712130793) (lf 16712130793))) (node (node (lf 999903581552427150) (lf 878304193461829676) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691405471) (lf 954849988058660894) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980386013) (lf 116009483075620) (lf 16980386013) (lf 16980386013)) (node (lf 70927023808577) (lf 9445525692740786323498) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 16912769148) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262138234951729288) (lf 9372080988917983051816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 9445615746041636225032) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 3408225) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416622097) (lf 113259361976336) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750363153) (lf 102266795671606) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407344877774) (lf 1071984262045827084) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1237015) (lf 1144021517400522768) (lf 1237015) (lf 1237015)) (node (lf 16711491737) (lf 9150449835259330035736) (lf 16711491737) (lf 16711491737)) (node (lf 6510288969) (lf 8265096220299510841420) (lf 6510288969) (lf 6510288969)) (node (lf 16980599019) (lf 1044925280483246116) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351843) (lf 113262784528430) (lf 1351843) (lf 1351843)) (node (lf 4362592305) (lf 7822257243650597011486) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 129756532932668) (lf 1843297) (lf 1843297)) (node (lf 1157564759124410592) (lf 9003074050948594499626) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723179) (lf 8264825971336519286800) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 9150593961442522431532) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129425576) (lf 792723697592205324) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (node (lf 11289920815357227327522) (lf 6862900447727854010392) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1008921229187940496) (lf 138550679928886) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104933028069) (lf 8560090969007209201678) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893333) (lf 10201096216) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998013082) (lf 116558433779736) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9150593986187708924056) (lf 138552290541646) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 114852675792886373586534460) (lf 9445777891021384646692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 30239724199943) (lf 900827140340645946) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 8265060166213724373022) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 936823494652559368) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 8560226096787239862322) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370117) (lf 3293509) (lf 110511187370117) (lf 110511187370117)) (node (lf 96768634470564) (lf 7379472327789397770256) (lf 96768634470564) (lf 96768634470564)) (node (lf 1062970472298815684) (lf 1116994970222805038) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040943819) (lf 792726996127137804) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473609) (lf 3506553) (lf 3288473609) (lf 3288473609)) (node (lf 2007189) (lf 7379472332187444281368) (lf 2007189) (lf 2007189)) (node (lf 9003002018649834406084) (lf 109964048269376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 6567788577942053109796) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261716) (lf 13087522846) (lf 1261716) (lf 1261716)) (node (lf 35738356211743) (lf 7822176178857304195102) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 139654889193596) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 1044926379994873894) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26940786647049) (lf 1116999922857476160) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 9298275992726942973982) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 9445471630853560107016) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 1062963868517138492) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p32546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1f946d58c3a1a92003c0070da91f3e47988668ee316b43b746d58052082470481b905fa0bec7238ded0d8e046417140078052082470482f91c3a06fc0038293052a379c722809d0d02074c1234007800e41f21b7c19701a5001e01482091c12213c3e7882b037207c41118e410c56078c0278de7013a001c42987d5119a21343e6886503aa06fc2ff86c70bb619a4123827b1c5a390c3ab836e83ab0be40ea8e1c8d2b0f5430584f307cd075e239846b0b1500a617c8e1d005207566ef82691c5900a617e8e470d2a075c0218ded05fa391c0238e3b09e638b4014800f03aa0bc471281bd0232049c3ff87cd109a0b8c1a490a91c2d0f0e481884c85c31f8440741d79c5a0bf472382f91c3a0bec6f687711c8618143ab82e11c921da41e182f11c4a1b1c08c81d71bbe00c41b886d510d61f6c47141d783ae319a170c2fd1c8e0b8434ac6c707e50b8617083f385e23892170c7710d2a0bf47238e2d1c861d5c30282fb1bda06f408c88ed0f9a213417182e106860d141818e39079a0fcc30b86231c8238ec1ea868f1c8a1e141d943f39c5a0bec6f6811905fa391c3b88e430eae18146ef80310daa13b42798e3b07ae0fcc2d4876f0b0a11ea36ac6d5024e1f6447848e38ee20bec6f682fd1c8e13b42798e3b07ae238a476c2fd1c8e38b43b88e430eae181417d8ded11ba23b436a84ed09e638ec1eb862311c70fcc22a90b28ee30bec6f68e2d05fa391c0df861d03b209ec1788e1711c638940dd83490d8e0464171909f10a223cc41b469585f637b471682fd1c8e0be470e8e430c0a1d5c85d8e411482319c51e8c3b14860bc40eb81fb1c4a382436381190d1e39143b8884d0f9a237447686950daa115485c47718c7a06fc3b882e08d1f19ac314868ea1770bf47238e2d1c861d5c30286170e56197c17886270c62389472281bd0d8e19ac520868f8d1e176c46e890311911dc618181e88ed31da42ba8770a17313b427983f31c7542de1eb83f2a16b1e1435e50b385fa391c7168e430eae181434a50b18c621982477c6310cbd21f643e88e711dd42be02e81eaa15b1fbc4828844a157079c0f480170bce092a854c1bf0686090a471ce1705f23874835828d11c601746f348e39c2e0be470e81bf20d60a3c0f5863d1c891f6e3ed88e2a14f240c41450a58c621c8432f482d81f202b23e9c7d3105923462ed87db11a1428e33b86790b15427e17c909f1c39428641489031085427e6ef909d812e094c119509b905642664828834a12f0d247164d87840e06fc84b81d90bba177c6c35097801a003c0f585e7048d425633d8246a127025c12e836b04664204432508da1021fb2843c3d7008e188c1f748d387ae011c31183f0900320a43e688d30c991f663ec8800a103240c41942f985f2420283ac82b120a213a6c3c1eb08ff005c123447988fe15cc23c4693a0b6061a17cd0751c76188c13e8e431c5a377c13b8e1703aa19b412682fb1bda421c71282f91c8e181472387571bda00c404b866d049a361c8468693212302c4847c8e10fe722ec3f9508d87ae11541f783f321171534844c5a70a05421e01883d7012e06ec1a48119047220cc3e687ed0ffe02c4093845509da0fca83acddf04ee385c04b827d1c8619b40dd8e2d049a181c22f8035210e38941a4823920ea20ca843c03507aa0bdc17c8ded1c8e13cc05883e7210b1fc443dc8f310f541d63e69074a103086c0df907f1c7642040078029008637b417882fd1c4a391c71681bd02321b1c27981270ffe1f3442682e306860d241218e16a107025c13080b0a103086c83f8e3b037e076417d82f105fa177c2fd861d1bda38947238e2d1c86046427981bd0d8e1d5c36a88ed0f9a213417183430692091470b507f837e011c31181d8a0fb0bf4723507b91be41e64798820806f182401b81d0a0ef1a140518248a0eb1fb405848cb8fa6232c2ed46ad8b36152c2e546a98d52177c35648118376013c14f81e281b7244c40840d981b2005c06d5073a0ea41cc55d84ad157d41d65598d29096234b2839c4bb096a34ea838c04d0c56078a837cc3b18721b4461848fd8146162a444c09d0cf6092a3efc8f911f621ca333c66717b11f7647e88ff0fba1f7c444880d083a145628a815aa0db23ac444506b9c1238741448e16a0d316dc2a984d50b95419e064904e8ccf2e0c3248bf88ccb199c2ee8664a0cb07ec0f98dfaa0c716dc262844d0945413e0b68198885b16e48274421885a108429950618d021afa82fc67f0d751d2e3a587490bf1110e0bb8026887b110c28e843ca0bb0f5c27e861f07e519fe33f867d0b15416e0b78171004d416645f90579216227282ac1770149414648588bea09b154c2db84c9209a41442b987850b91414e2dc83fb089a130c25150518b6e1324827c3fb094d41361fd85b70992128a825c7470f1d41262db84cf0b3a1722823c7410edd1b0e340824a8d831b0c2f386c0a08b16b40c450439032231c48d48998486091c0b986830d0a162a1adc879120a22621acc35b0b120d62820c6130cb940fe34b903d8d3617e281dc6990d3a17e281bc17903352f4e2a487148ac315845e98d17034e2cfa2b0d03717e606945b3450989c214242b084f8a07305b40cd5037836606b45764e678b2216bc25e85430b8537de0db81cc9bbb37dc019802d1bb937de733802b1bed) (ReplayFast.packedGroup 6 0x16842e6c5b70aa617328d9c79521a546c62db85550b9906862de81a0a35f0dcc81cc5bd2071140e2a785a709ca04ec28151ad8aea060a8d5c5ab030146a61fd84cb0881140e3738502a34f05b40c051a5a1be009a0cec5bd0339468e89b8714a33f16ec8cf51a18c261bbc2f4865ea33f05441d79038a33b050c18650bd8e0a42f28cdc5a7030945362d384e5027645328ccc5b907f614ca8cbc1fd1e01204e4308812a1bf16f486f518d8b6e4632447c8c7111d4656451890ea327185c330519183ba3e128c7d1490e2d032606280c9004d46362ce84cf0b95462e2b68883122622c28c4c9090eb5461e2ce84c508e9461647b87108fbf1f7c1e451838e7e1cf42fc51818aee45fe2c4876e910f23ec443517d8bf21b7c37c873094ff01b453f517b828e02040b351798e3223d4488c9130b6624443bc511d8b6e4472428c8f310a145de39c85b3071a1bdc3bc50fd8b7a0fec26590fca2eb1bcc38c507d8b7a0ebc83e5173889a11ea27bc4e109ed45c62db85cca2df19d4899516d8c9231428b5c3df204945a61fa841c9bcf153c6f347d7801622ec3eb50978b76425a405d06d1015228e46388a29c1b16dc2ab85cc9bfb392c6fe81f71c1922464898890a2cf1d04371876aa12b070c84a5165872e456a6f3c4e51bcd458e2dd87ab0df61e32414c3ad0b7620a26f3c6e11bcd45862de8828a06f16f481b515f9f02117473b515d8b521db28adc1dd061921064758840a2ab1c54484d155121145668a48714827b04ac09b8026825b04f40965157889a162a8aac90b11ed454e38391278b761ebc89351518aea15dc1ae514f89c21b4427c514d8dd6140a863c5bd218d425e1d59096a297126c06c5149a0ae23da8a3c6f12169422e272908a90c3242c430514589c20f7c27a51438b4206128a0c73521a921564898854a1af169c86b513f8b5a04c40c4513d826244ee0b9912aa27316b48705137a1ba23d289ac3f5114f244c4538518a2671c0438285f8a2631684870508989ca4222897c121030544b6098912b8b5a060a894c919112f23ac44b51278e761e32892c6eb0b4a1daa891c7bb223944862de83ad206d447e3d6911d8b3e1732871c16d21c5446e274858aa23318dc330409189ca024288bd05b0309434e2db855521a544562de91148a5714ac2989115873e40da6f3c5a50a0521d62728de6903721d440d51138b3a134c2e5485991f62162888c8c1101323ec40446fd8dfa1be42fc412d825a009a887c5ad221544362cf910b8e821daa884c5bb074e1e342c4819aa20f16ec1d39038a20b1d143a185f8a20713a43a186caa2030a9c7e650ff8b761d1c1d68792a1fb033425150fb89ca168c28150f989ca140a87bc5ab21eb131c2268476a1e7184435244ff89ca13fa462c8c7118943c62d68766812304cc281408f811e003404850ef8b3e1daa876c63121d7184433046e58db61b942fc50e98e6e0d943ad50e78b5a1db2872c2e506b9438e2de83a302a2066a870c16d0309419e0a79066a1bf05dc0628198a18716840c1485d90ea217244ed0c3113943362db8555219943764898910a1b716cc37b83810ef143660988182a1af04cc0c150d58b661bdc1cc8778825304bc0948026a17716dc85d50d38b421732868c3fb0881433e4858908913f227c3ad88fb121943362d087bd0b99432e20f8885913a242c44250c991f6227a863c3a902a240da85ac5b30e6a1e6c85a8779218b2424861c90b1229430644e890b100d42fe3a386fb0b761ecc1d0878ca177155485d50bd8c621e2a828d05112111b7e36c86df0bf120664638818a177167c3db85cca173231446388fea16b1e6c859c7350eb520a60a390368d5b16dc35641cd807607323f1c0731052240c3f150a98c8218fc299509f8d021af284bc74720fb1c1c3c647cd838219043e650758be6179c02b81ea901b231c406506b8786207282ec6110cbd392630a84210cc5391e30886a683a306dc16e800303a1073e0db81ce9c8b02842c548218c321daa3e7c7cf1041390e2ac853288ff18f4340847f03dd38ee33d82449c73184431b82130cbd389633a82849c3b19bc1538099046d28f631b8213215d20d6027829f036e20d40f185d30bae072c51e8e08906b06dc414882b1206241440e88350396175470448e780b614ca411c82306da21a6473886886a30d440ca83b09c2f18c435e4e0981320a7c11b4ded879e0b5a6f3c59b0a05377e04e8246948316b43b54a3da102207243fc8bb10fd26a6853881c91e306dc0e848ed814a238e2b9818491af0ff422048cd83ee3822435c20f03d9214e31985f8909f0f2c16b484d880e193a421c3ff004d20ce04b80b0901f0f5427983e48fff025407280a88fdf00cc3f0c1b70c0607423e6c06303d90be6022905c805323cc46b40078052082400341d58cea1a920bdc17d02f6009a003c2f11c4a00a40f8800705f241ac3f088330f9a210c0ea8e1d058e03e46ef47e19c1200a41118e410c56001c17c906b1c2e07540f89097037608d411985d9000a00240f1907505c51f6648287ee8fab16a43b547cb906e1f4c40847578f96002a347c63121690fce414890310860b0a003c3f30d02001a1f9c029041238240dc82231c82075472281d305fa0bc47168e471c4a17fc36380070cf6390c3ab89a90d1d001e003802903a60d0c0df8244800f)) (q (ReplayFast.packedGroup 6 0x2a62942c1a315892a5e37886f3152d49fe2c79210a4fb49fc93e528387be13da940c89d2281468e39a91a30ef142e638a90b90b8549fe93f8aed03562d9a93fc1b103462fca93eca6314ea069c563527b82822eca93cc5ab03092476164828690bb217448e52778a7649d63688597242149ce4688826a35b16240c150998b1246b2422d099108949c60b9924ea4c7498c21c526f8fb61a42488c911117929fe0338a7ea4db1b4438a526b801e02228f0c53923c149a604e802690ef18443b445db8bb621da933c681048d1b5633d86d4a3f347e424852658e720e443bc5263808242da930d2530b5a1ebc39d876d0c3216ec0b983a10d960d7c893867503861494899925f87b6162a92ec4090e2d496e27a925987ba11da92bc631220949561ce81730e82439232cc6550cb217e28b7d2530e761ebc2d6876d0c32449c8b7878ea4a71ebc39d8a40a4a319d42fc42e582e60b928f2c00f23c90b96172924f8e8e0d72926d08507c5492e2d5858aa493220441352478aae2232922c6b90d6e17e2921c61b07dd22362d0917088cb13d44468464a293452438852418e6e22ba91fc8a911fd48f64558916a4771d1c3c9523987f6128291bc447115d48d637c84eaa467161c23d52318c3e0fc2917c3f520c948b62c7853709720f7c8ed522b8b5643dc226922987e2186c23d517f8b5a45fa913c05d03dd45fe8bf912aa44b19248ba5223828e437c8338128a4431eac39d921f8df61e2a90ec5ab234d475637b91d4a437188c85b5219828e413a461c8971185485e1fd84daa42b0ebc0cd52138a964532865c3df0b2a432c27b5211a2b213e2907c5ad0309060609d8180a41b04ec280520ba32a1d62904c48b22521dda903d05709f14816298819aa4071b3427a52018b0a11f28fac1730e8247d28ffc053011147f61d691fb8e8e1e328fcc897102d47de8c1858aa3eb1db43b5858b0c3219e435351f3808211e2174c70305d213aa28cc56b0eed107628c906d083924162a58904910b435489b8bd28cff05e40d0441f8e8e162a0a6c41f110a13d208fc14d023d127633f849d08a547c61fd84a2a3df460c3b551ed80820fb28f5c6190d49240e2d0906882a7054c48151e98aaa1edc2e451e78e6a1d6282cd05909e947962d58692a3c744a424551e187be13dc8efc461111b223445051dd892244a43bd51db89ee415c45f85c2916322c448d51d98296009a8ebc6f123ab1cd43bc51d3833205e41d942e79156245c3bf411f85ce047a8e8c61f07dd473e05a810e8fbb1f7438c51cda29213d28e5c44d094147262d085caa38704ec8e151c78c0637da8e2c58f0f461b442e1905909f1470e0b691c18b4e06028dfc14b023d46f631e81ee916b1cec3c747d78fae22d28ddc7390ef142763d6909ca2cb18541f750ab8f461b445e9509d8e0e424e39d878ca0e31cec3c55065888e122a71dc68708f53826234858a922720943f980b280b30164299490b8c32186c398852d087124162cd85c89207053401348fb88c2122c448888a91f319d435347dd8a8e1f72479c1bb212522660e1889891d71bdc8b241cd8c1e0732474c1c11c7523960e190aa91b7070c71d48cf83723822435c1c110d511fe0e1847e919307e483248c783fa41c216fc1bb213900de0db803683c306e40f041bd837a0b7a171c1bd05c50b760de82dc83c706e40f14237837608da119c1bb046508e60dd8238846b06ec11a423b837608ea1f1c3d507c50f961ea83e487c30f541f043e787aa0f9a27dc4e109f5072e0db81ca891b16c424644f989c213e227ac4e109e9170e2d785c28ef316cc3bc41938b6a064a3bdc5b30ef51dde2d987768eff16cc3bf44918b621242245c5b10915123e2d8848e839306dc0e448b1918e22c2454c8c71151002e479800a8fcf23cc3f34879920a21e240fc905103d2236475888c915723ec45548bb91f623e2456c90b115922be48988ae90bf244c42f483f922620fa436c86d11d122e643688da910321b444047fb91761fea3f4c8bb0fd1176e48185da8eaf240c3ab48b7920623923fbc9030fed176e46485da916b233c2ed456d917215b2459c8b50ad922c645b856c915f22c42b648ad916615b228cc8ad0a3122ae4558518915322bc28c47d191521462005c7d1001507960dc81e4a37305b48dbc14703351df62d9877c97a71bcc5e950bd8b7642f2889c5b7222545ee2ad917aa23f16ec88f51238b6e448a34ac0390d2938760dd8e1c9bbf070c6ef50af838242ba833c5bd20cd413e2de904e9113070c444504b8c7a4182365c5bb20951b0e0e186c287d70f5c1f543f187ae0fc2275c4e90d95047e275811e83b306fc0ec41ed838207b20f7c1c103dd090e0e182428b9f16dc2e745cb8b6e172a2e4c5b70b9107ae0e081ea83d307040f441e78382079a283c4e50a0d140627285008a0b1394282445387b6114a1f6c3d707d90fbe1eb83ee894716e425145d18b6e1742125c1c3049509160e182448493070c12442478386091a252c5b9094912862dc84a0894f16e425344a98b7212a23c9c5bb0f251e2e2dd878a8f1f16ec3c74df9800e37e2177c1c505dd067e2de819e833316f40cc419b8b7a066a3c6c5bb0f191e462dd8790a31b154c8c651638e76458a8a9c3a522a5440e3809102947b070451e5077838641da6c3c2771b0d41262a99048a36b) (ReplayFast.packedGroup 6 0x1ebc39d878f0cea0f0c1ac823505160b3c0de8c0503fa07dc6fa8f391e9e3c5c085834922463d2c2e08c48846b1cec3d7878f05b6000c56f8675078608d4893828b059e06f479c8f1704ba3992145cadf00060a2a40bc1a712c10f0e40b930a86db2bdc0d38b8285c7006c00e913285170cb41694235846a3e9412c8ea6846b09bc12b8e84837b187498381d880071ebc39d85ad0eda000c13c83d28007454c89387010e0a1ebc39d85ad0eda4af473c916320ba1dac17e869d0d421bac3c78675260e42dc126874f077a000c0de8f6b1ece3d9477d88391ed106f616d83590eda09343a781bd046a3c5c7b78fa4846b0c144e683451e2a07dc4c5898d207506f616d83591f664c54762400385b60d648a991270e021c143d7873b0b5a1db495e8e7922c641743b582fd0d3a1a84375878f0cea4c1c85b824d0a5a147c3a783bd037a10e414582351de6000c0e5c2e31e99000e779824d0e9e072c1a4800306da3d220e5c62b1de6093477a81cb0c0607dc41388b91fca10443274235846a0f0c2ecc34906963de21e1c3c300060db478240038c06000a1e1cf7b06db104467442359f163dfc11a8f08837b0b6c1ac8e790cea09343a78823037a4c544e682e3060a3e2c11a8f7e85c73fa480a82358c1e000a0dec6030006072c40e9081078606f41a58f7903ee20d4770823389361afa0dec2350bb206f4171800904661afc24d836d060a07dc41a8ee086db3de41518ed28397180c47881cb007607dc7bd4235847208d404c86bf09363b8414e8ed280070d241b6800310ce219483c908111e2000411c48239cf219d4126874f1dea0d241b6886910ce21944289081047208d4004809905ba1afc24d88231d953bd679c8f011de70d2c762c305139b27344e7903a9cf307040f6801d207521a62ec85d706920db4433886510a21f4c84082e3037a002411986bf03d2126c4118f031d9607744084823860a0a8c762428b85b60d6495e82fd049a0ef4411828b0bb221a479e834906da219c42882e302320bfc77948698bb2175412683bd00063fc47f3803b069623c440e83c303d206f41828f7c800717642ea834906da219c83c885111e2000c1714823a03a3ff47aa803b0c1e23c498a882290730d141b686030076219c83c88f085170bf4126828b059207a41de82ff1f0e0d2c73c8837107241e4434836d1dea3fc479e80390c0223c27c3cf4b1fce3e1c7b7c60303ee0dc2145c3bd065a0a2c7a58fd31fce08041a48c1485170d2c98c836d10ca420411a828b053a07a47b753199f8e3cf41008c149cf308e411a8097053a39e298bc02322654c5698a834b068a3eaa98acfe906923eca989c2cd07a52b7e3d783d295333ad412c8fb094d72a6456f81b1034e29aa988c8770cbd4c3e1398f14a61b1ebc39d878f06ba0d640be9266a6171a04122530983fa3bf2983c013002a44ca913c63d244d4c162cd854b22e14c0e53084bd16a146ee37891baa60316442e152ff874e032297ec5910972170a97dc0d1019e009a97cc5eb0be21afa97bc5df0d7d4bd60f787050c7a1e4a979c5a709fd205e1ac835d02fa091a2b3c817112e20542da80b907ea22ac2b3848ca5e305cc0c252ef8aea15dc1af52ed8a5e053c25192d188a2009a206c40d114d06261cb91e28273169c09c8188a3c71ac41fa844723c61dfa064d2d101914bae82d919a81930324221d2d1033e06740a78442a5d301ec03a802682ff05fc2bb8188a5cf1cdc3ad52e582da05fa971c4d1022d4b860668112822b020c08a52df839e4b7632792db9172209a96cc739122146b62d691ad0ed54b5e0bc819ca5ab1484297843ea5a7100c06584a295bf2b7c0d58a56a5a305d40a5819aa59f1e645ba5249a4920f8a8dfc175237d1d7e38a89090ebd4b362d691a6a07b19d481e52cb8b521a843b652c98c9e4b1e03987e911b14b163a3852b0f194b0e24d84daa583111c2474409881213d293dc14324f547660a791d8a57f0e7c1e952b18b3a4ac295ec2c907a54aee26685ce968b14ec2a28b44a2131ed490291710a3e1484884523fa47e1c6295cc287111209fa95bd2b715a148162bb8575074e481495a52b78f2e2b3a95ac3a70f1944d62d89134a567154c26a85d0883b16c41fa841ca31f14ec8c784f8a563134c2e752af8e6a2212956c5ef0d4d4aae05e91f9a3f2064a954c173030511962ca83df08c92c9e0d38b26a54f2bbc952c1b114ed4a8e3799276a54341e43f8529f8d1a1d7294dc1a718054a6694c929d25363e541378e7ea53b093c13282631d054a6e12b82591d254a6692e8f231cbe0974788525da4ba39741348f14a52f093c13382631f594a4e12b825b1f95497612982511cc5481e08d8154920324041cd8391175124065cc839318e1215e42b838d07322e6a42bc39507120e5c5e247178a824a4a205c4e10816226c4529057114e0b8447b815b081e1c5a284d20710ad13ee02290b685cf0fd4173440b89c2142427d840b02b6201417088a712024972205c40b082a229c47a8716a52b05140a18aec8913064c244877ea52714ec2a48b5c884710cc2118532a52318d43198532a51f163c27c528d96c2150c6b2528b96ca4a145f8528996e2069c5fe52879726069c58548778c2621da3e7c4c308ed0dc60e587cf06e1244648885c2965b2c845d781a315252a665e08b2d0346))) (q (q (ReplayFast.packedGroup 6 0x139c507c1730e82162a503ca0f095e12e45034a0f941e12cc50248238aa2208a793c73b0b760f6c27385ad02da162a525cf270f521e845254f2793fe1e745014e1f95be387c79381f51ee14d86371935f8b5a4d763b5935b8b1206129acc1a712c94d5e0a48532a6ab06ac497535384f21a9a228c0c708a2128a9a8cea10d4619dc3c5534f8a6e170a905c597241613e2280c59b0a0113f627e83f0a1b71e6c86d51c58a8247129a6c09d24cd29660d58a5894d70d9c535534b886211da9a4ccb1194a1e7465649c99392272c2fc4af196f6305c0d38af0a68f35bc6bd87991af94d160e281c306c14d0e27585f89e07013c78148c78372231a9a0c9a9039d4cfe02b8086a67b179c123533ba5b6193299cd32d039d4cde0d98adaa66b0c446cec63703d136266ce8d8d1b22098c6c44d9da66a36741348da0a66b09941378db0a66700cc98e4c6f98c21e8463753318c2e0894997c03f03b14cb63f48824a657179c353532985fa1daa422c25310894c9e2dd85b70f894c966bf87a11ae14c8e31e81eca643183498fc033012a4c767f388f0a63718dc0f64bcd979a0f7c5e3506b8cda08da16ec2dd20d623c298cc63d03d14c5e02e81e6a62b0c749034ce78736339a989ccb10f323292987c66b0d214c361c3839918e54c263d3879b19554c1e3cb8ca6a5eb321c3cc8c8ea57b18dc6d4528980ae07aa903c05703cd47de02b8dcf8c6e07aa6dac0e1009601ba6d9d0790add366e20384d69b3326a481e43099b36366414c83089b3336646d94d9b9b36373c14b8db4a3af0e1c1c0837b17513f9e95080a89b5307ac00e85f89b4b1fcc0544d93809a3f9a184c2af0556364c1848da49b330a6c14a8d99061236a28b7c63d03d545b61518099046d079602681e4a24f1ea43d28d78a1cf105c32750a18cde08da83dc6290c9d40f602782ad1fcd407631885b90b7619d435d4fe78c5a078a7e9c04f0c56078a7d9c79d1ae13e8604e86c29f17078c7c3c64f117220c27bbc13102fd3dbe18081829ed318f4857456f8066072228bc57d0ade0612184c5b90b7a027402e80dc860f0c2428b83069ecf15642ae808c82bb05749034f4d806a0f8c7a5d08501553d260168df69e67018c02e84a29e6319ec13c8dde9e331824789907b0d213c5e3148f16908b025c4224f178c064b7478942338cea18f41194f13806637da422c66f051e0b1c42282369e0b013c3158f0385260b1c85081e29dff174c2eb86909df722043f54ef5812e0a2411b4ef38aae444a3bdc6b10ef53b2e1fa84b309193b16298878b0f1a18f418d81ee9d4b3a9469484b31a753a9625784b91a593a8633a86a29d1312842548e81820e137a73cc05502ba2192732c54f0b4a1b8427f4e618f2e475a713c5a923ed3816218861500820fc2232c53908c9380e30886190e6137d629f84b30b85047608e809b004d265629f85930b8523ce48c891b112e2314245850b0b8521ae7498f2304e63f2a41ac0410c2a10c41f743578cf6187413d86a683974a246b940038f5e1cec87385ad132a45bc00a85f10bc6007400191270e0a147c3d7873b22c6454c1de876b06ae448c1e9886b05ea1a9c164827904fa0b3482e832f1be2021c4348f131e623ccc77f8e61053a072c4794823826614021abc73b0f5e16ec4ca916f07b6449c292858b0bc61e3c3508823106a0d5c98648238e761ebc3b582fd0d42208a6f8c925132606c44a148238e761ebc3b580031be20bd44114df1932a26ac8b749b58b4a16a485b49958f5e265498989a7038607140df80031045265689387050f5e458c4ca832d262126561968003038607141ac81bf038226546f88f131e623ccc77f829d039626d26f8c0130382071400d8869065e021a6f7c61b0c3e1da2624c45b082234a256fcadf040207ec1028dee95bf2b7c10181f71c052b7e9848df093cf3cbc1378ea2939b3cb41378ea0933f267c79f8ead04ca3f224cfc99f1d36098c735499f84de09a4793499d8b521a6c3b6498d980a45b4632486990d2080c0fb8e0490d33ddc0fa8e2690cb00f4046483989461afa411c82310723e841378e809073095c12c8ea490473c4c798825d1cc117662ec8f3d04b23aaa2ecc25d04ae39a21e1cfa91d1209bc78c425b87861764741825b1cc51766130930e87873abc7a082591f590c16182825d04de3c72182ce8d04ae39b20e5cf33068e3c4a0dec61d0ed1000e0de87af0e761e3c16d8003104619d41e141bd85b60d640de89e924a60b6c1ac87af0e761e3c89388230cea06f437489e7226506f63d7873b0f1e208c33a81bd0006449c8a98343060a0b8c41a92f503950c162f185e522dd072e2ec8f67068a3d920dec7af0e76439c893870522c62634196912700061ebc39d878f0cea06f40e5830505b6454c1e1835910724c5465f4839860a32fc1a583451e2a07dc609423583ee07ec79141cb846a208c0e587af0e761e3c33a800305b6449c3829163078620e4983832d10c920e643b861d1071072e3d7873b0f1e19d400182db0e9e0ef41e1886910ee187430d81cb1f6521a689387af0e761e3c33a82db06b2000c382870122c61a9c4349315131b0cb482e498b8136034a434c99d133e40f2432d31103b220e67d98f4d04ae3fa241ac1c30d024c5c12448238f5e0a2e39d90e6846b1ebc39d90e715be000c16d91270a3e) (ReplayFast.packedGroup 6 0x495422b81412782069c0e58cf30de205ac1c987390ef215a648a891b1032064c05a85690e3611246b14569888a111c8f88d5a88af49548a985b507ee2d945b88b2f0b221504378816b07261ce43bc8911122a415c2248b5f0e36115c225d3ad09ed11262a6914c881f08c41a643f980ee11021fbc3f715d62fc45ec85490b2212e42e188bd1182437445d83f917622f4c366925317fa45dc9c48bc287f30fdc575854917e216445ec84b90b8622f486e915317fa1bc492a8bc324ca2e8a1fbc31d07ee15241fc81a71a6633cc66b840f1ae61ebc929873b224a1b346b18bd30b2a0f7c8e6440f9a6645dc48b88bb22ea19241968c3287f30c741fb81410a9216b493081cb034e4aa40c086f11a66335c0908d63073216541ef84f71136229482b856905c223dc0ad840f22e90fde5b28b490b22150425c85c3117e415c1fb93c30f5e494c39d91250d9a45145af43f796ca16b49548181024248b45af412589ee0494091871b115613d4224844b07f20fdc36986cf0fad4f0e5b886f116ca2d2459785910a8212e41c992d8a7834a2c0d393bf83562982986c9090e25475e7d183ec99830dfc1bc8cc0a1a3475c9868bc49fbb003400780d29fb3154c26490d0978f1eb48494b3392121d6254fca9f1666068c5e34fb59e52093c7ce4fa3826e05fa5e5c17103092cde49781a312e10d1e1a38fb51fba0d247f54347868e3eb41a28fa2868f0d2c1a38fd895472a8c59b81a317954ef61ec84e70a654eee59e8bd103462aa2557cbd71686068c55753b58a764ed29dcd05d0c224caa9d8c8230aa247449d8502587be1924812537f8b5a4d6a2ecc08126fe1762986c37926194ede220843b0c2a42da38dc4e10b2a22b20c6c6f1112206342b447138e26143438d53b5a39a1c6a920c16b2481382e29d8e0a9307260c4c28026a76705cc86c53b18266422285ac37b06ca42d29d7d1c5275b04840bf41818b4e05cc0c051f1899647c2453c5b5088e0fd420c88831122229c0c6c18d091942d637885950da242d29d5d12f24ed4ea62a984c90b954e9e2cc83df22a94e9636690f98b4243e29d1c5990da20f7c874919509e943e62a5813b21f14e8652881a915b515a62d990dd114e15a48ac539f899a172c28e85210946161c0cc53538b2a4a0a08dc14f0236009a986c37506f62eda52fd30d035206b452f530d95d206d45274da9838236a295ec1c125793c661398f189e0b07ec782409f8ae6027a865c5392195242e308890aa58b19ec9a9529d87364c3277ac2531de9429630990a4a527052c0cc528d875a4b12127c24f2525497638b928c92034a7492e485792021dcc42b51758a9245d2968c79f25a14e4e2dd9392a577168495d534f8b1e4d3a27ec61f09f9436e39a90da9d8b18c482e4b4580c23b120aec05502b90eae2a48b4485cb0eac172521582a248520e6c1b7039923a613c88e8a73b09e446d539b828e4452280c54b0a014e662ab9122a3d3167c8f452d18e720dec8acc6f10ef1100e25384a508064b428aac6d122b213d224ec4b307ea122a04fc09f093942ce3789155216523ee22388faa72f05e40cc520d87ae169c9065395a72a1e9c3d189fea72b28043d48a48a727139c1ec855d0df614ca9c8c2cd05054e3e3dd9304a71b044c086808309ad25ae0d3896aa7171b8c3b453898b5a4bc29c3c2cd050d4e0e7858a42a6ff17ac2f1865ea4131a9477851878a6e165c36887a3113e13e2785ca170d1a26aa778c5ab26fd37f60b983a1249d208e2d388228d770f5c1ed91868b373c2c866938307ae17d42f585e3126e28ec5219387034616843778a2912c21b442ab85cb0b361324262865d1416285c1ef8dfc8b373c2c2d089370346258470687b5148e4e0c52190cd14764e1c51486d10bc617d437785f1004617ac00e818b01aa288435d80b90b363bc2785d0cd02be4e0c78587950f6a4e049c49379144228ec50b8a0b1486291c256844707ea1bc439a92090b371ac44e344ff8a96166c27f537987b617c41ec85eb099a4de29c4c3d707b616742698474a70f0f5c9c2c54b0b3648329c0c3d707b217ac2f1855309aa10e421d80830cbd3c2e98292b12566178c2f5865d0bea1bbc1eb8a3b142e282c5218a2907be1b446fed0230c920cb44cb4adf95be37f40fe82031e154dbe3a6858a82bf178c2f893830d460f5c1ed85ab02fe11dc0af84d326de04c44b0415fa702057a705c6d12415057e1eb93830be2178c35185ab07b611dc25581850b1205fc0af938521ee3ddc4b28e0b12c6256409091c502762552705c6fb0f66382a9c2d38502fd057e9c1815ea70b04c4784415f8be2178c35185ab030a15f40bf815f067a25820afc5f50bd6057c4b05383a6e61eec89f8816a703069c518537f87ae0f6c23e537d810a17629bdc6f125b14de635e84a0a6ef134423b53758d7a12a20b2c21d03b1057e0b2815ea6e716b49b553718b5a1dac17f9044a6df068c49b536d8de6102a784cf091266068c4ac4f09834e06ac4904e4b8b121db270fd35b0ed9382e97c878a95bf392c7c881f51eb5232656f8e1f11923c240ff8e0a8bb30f5c1ec855b087d0f0e2ec83c2902f205c51853618f724d829b5c17f030a0bfc9b4c58914814d9e0e3825b04e20c129b2c3530b15057e27383d9064a057c3848532a6c71d043b653578e0e4d5a7b8c5ad07b6)) (q (ReplayFast.packedGroup 6 0x3054678902519d23324696816b0e7245dc223871b122930562da8c15186230b4611816b0e7213842ca844707ea22ce45588b299e333c46988649283d37be3858665187a34e48128d6c879b37bc1f543998e160cb4481866508aa35ac61d8d3707be192418e91d719be40943da83cd1afe0e6480a41258e720e4c8ac8915122e415c0925421877a032aa0fc6f10e720e4c8bc541da17a4c42a0dc2ff26bd50660b8920ea82f494ca0ac2ff02fd504e2ef85e70cbd504622b9282a81f10dc332540d86021dbaa05c1e703d201848544875827621d2a04c171049121d62a5887523a21402a03c1a3159d50162a4814102b54ab6051824a8bc3178495654038cf60922a00c1bf038609fa9ffc39b073231d29fec6eb24a54fee3d793aaa7871ed41d093c322e145962149164a7f314ec8a747dd8fba05fa9fbc7371c154f5624a858aa55f186c33c86a2a24b19ec3514f638c221974402c5e70d451f7609085990e9e0ef438580cb0b4204ec19693e91ec61b44837831d16be335437988050f6a173c2e684ab0fba34c2402c6f3028235b48a08399122e201445d885927a93d8e09d83bd01960bfc19685a10242115438582fb063a4abc3da91710b9a3d8c28f866523ae33e48189027224a2f2c9fb808f1ca2080c20a8c22a7ef0b349c3827f0cf6092a892c66520621d3c22a86a9224a26323eec64900da1f729fac1a316bd4f2e3468c5aa55f4f2c93b8b5f1ada4abc66a4805900a201c86e90571cc2453c6b653f3817212329f8c053010d4fbe0d18ac2a7db177c2f786eea7d70f2c3c653e98a7615245af53cb8de64f2a9f3c1a314f54f9613e86a8a7c7068c57b47d78b4e0bf43eb53e18e0e1e429efc7370e6a33d2920c5b524814f7629d85451a5d4f6e22384af0d6223cc3be53d987fe11029ebc4af26014f568ba815b03fa0c3238acb330e294f4e11e835ea7a30c741dd508ba1160e4c1cd8c7ca11733d41c78caa8faf422c3eb53ab8e761db2972c5a70b154a7e0d18ac8a3cf19242ca83df276911963438464a3830e8436551bb920e43748a0517b84623ec2855c737215545360b7811e94df29bc0d88ae6a2570e4c8dd50ab86ce4a7a56ec6d10d1a479a534cadd14d2069c52a4add835606c456e4cf9874247ea065cf770195289e911917a8197032c0b68a271a2a2cf467c8cc50de64eac0658a27167a34548a68cff19f233142a085910972170c46088bb02da44ac68f90ab238145360658a271a2a2cf40b6914d198a1bcc97293ab824204ec9078d1124ee347a972c16d2256347c97291c1a3823442972c6f30a8205b485581b111fe2aa44629301095e34349d5857321f945360658a271a2a2cf467cc1510b2206c48639039209e2aa467280cd19f2399e2578d0c99f315041b983af26f63482513ccf9144e2d946998549229a438c66b86f31ccd45368718cd70de605b49668d71274e47046b14a27a29a4b94513816d0276483c6b54a27a5ca45342a08591027604dc5af8a27145234c40d884b91586170c06488bd06e60e9c86e8e611ad94f2e3788ce0a29b438c0b692e5024248b466486f324ee483c69b4cf999f2438c66b86f302fe399e8a691391ae133e667c817f1cce16440b6813b026e2d7c5138a2903622b0c0648ca1074e0e7c6b68cf1030a15cc87e8d5922ee111c25786b111e5399e871813b19a933e673386d102fe04dc09593cb22721bcc2a0859102da2dbc5218a3f03622b3c83380c9004e0dcc1d3839f018a35fc67c81850e7215cc48891f1095e357a9e5d0e32272337a733d0e32796399c87053cf819a413a733c5410ae6169c5af8cd517a623fc46293011cce12bc56190fd1ab14f2e89c85410b22438c0b693cb16de337c3798bd3242223fc09088c52602399c0c184af159e15cc87e8d5ea79715042c8817f0242453c8e29057095612f425788f7026e04ac9e593cd8de61c529e5d0e313ae276454a8cd1019a4bb482753c983622a5290bc43f242e10f29e3c45724594f1639a891081973ddc0658d1517a2069c59e53c38a3e47ea065cf77019513ee30d84faa0b30fec22846d38de21b4a08ac4b907be41642e140cb8196045418e8bb0822b045437991cd17d64f0609d817ea39b4eb493b40cb81960c748e65265894a12a41fd84dea39b045466b86f302fe4536090813b24ee358a892c68d2065032e08a81a7278225744b0817f024204dc095813b16be471491684ab095e2d245ad83fb08a2009c03b80cb021d045608a8bfb224a44fe7bb8b6ea24b069c6b847d7a10e141a08ad13f02291b4e25c89108ad312e45594115863a04521fbc4ab022d072e82d920e822b04541fb8aeb17e24e245e18bb10de616442a4844917d62e8c2b481cb24a61b349d692108ad3050c8bb891710b223ac1968b8288af0484822411587ee16b422b811512ba25845b28b230a821bcc0a29389165e05ac1c5856903961ebc929873b0eda1b3430c8b150e2a23d447f80db118a064c98080b5017a12ac5ad842d0dba49122b4c38b02d6051437985410b2216d48bb8739122a246c4888819089212ac257819316be2d6c05a871b07f61114251411588ae0fdc0a093c1034e335c379938919e605ac1c585691ae6494c3668bd3194a23d406d885503260c3405a80bd03ba356c61984cb059e04522b4c38b02d616d48bb87390ad1115e2da83f722a6) (q (ReplayFast.packedGroup 6 0x1a1c39b875891ff2d0c58e480da74e0b94a16831d07f32cac59d8b350e6e15042d593c1167251141fc836702fe313c090869f095647121fcd3ad230d0b969d382e51fb20604a1f943b034e0c748e642e585ca4e9ca1f8d3f034e4f0468a817f024204ac09b8cef24f205c41fc92770de6335a1fccce302d60504669838b07f223d447f80db101a064ca0280b500ca043c2638d57017a327a1fcca251446009c66991750c8a0cb46178d2f09a2210c1fc4d3fa74e069c18e8d1485cb4e9c9e082e51a7e38ec7ec942d28832c745a18b4c9c7714d40658e3b16ba2d0c5904e3b8b262d7c27086d102fe048493f91c524b61bcc255889b21922c6c58e9241121a1cdc2d584451c761d6269fc2e5278234fc7ec943f034e47369d68cee9a7f0b9438593c10abe50fc0d3817f0242338c39b944119df332c9518d3e99c732f49518cee96871bcc8e642e5a78214d49d38ce3288e0b947ec831d16862cec59a8b390de21cd42c986d10e2b455455284590e29511e67193c1274e50b429a870b0abe0c74a22cb2b166a2ce439b85ab09a21b440bf812124161a1ca21d23324f1338e9d38ce31fb20c74a1f943a99c71c2c9e0855f0a6a4e9ca1f831d19c551062d584d124f2161c23d86871c16358a671c17f0242069c6818ce31a1e16ac268873709c2165c368925b2416226c3439241088a11eaa1fc1a7024950f60d38d14a877069c681542d81964e9e7bb84e3034a2dba936c53b24d94e967bb9410a44b15149d351e78a8a4892271cf7709c534be9ee8cd3244a34ba271d411034a06a41de84e314c250449d28fd9034a16848f354278da24f328f3c4d322261ab429a91e68d3f05fc7d181850276161c23d84770d3e0fc2a08c1ad28494fe601681cea45348a423b53bb89a61ab29dbc6d121d131c61c18c70a7531134263847aa74b06945a853a38b424eca8f3cb2f16be1b448f353858c1e23c29b8c5a125514a0e0909276a4c7017406949fb87be27ec917c4ad245d496e2cb93f8a40706b40d28b4ea3cf165c27090e9120e243c92088a3088a496a861c6f3218545fe291858aa1f3165c87450f19a52192461450c3828a48fa85cc4c50b953fe626a86ac9fb305cc93c4aaf8b262a962a090b8954708a43324133826605fa4fdd42713f52a7e1ef89fb8a76165427a495f87be334a4adcea31c42038476e42c1858230ca496c61b07d5223e36891e6910f111c1fa84ad017a12323afc6f30ebd0eae1ef8ff887330fec26593b6824b3ddc1cc942d07560492344c6e90dba17e21d5c1a913f5063622288ac824b0e64a168887024a0eac0c68a6089171f4c3f8418d8d1204942d08903031a1cec3d6911f260a173c28f853509561e2c3578b4916b62d7c22383f50b2a0f7c24588fb11261a1c82b920321e10636092868912062d245ad8b710a8a111c25683f5070e06344818b49095a111c2a2888b1136484c5af859507be4a0c23084f502421a1c366917e8757049453081250d120eac9c48b2e8757240c5a4943b16be165495d87ad16e20eac968891520ae5042443c39913f650b2345c55309921722344c4e3024a2dba271c9fb0352138a229c68508a5138e271812512062982271c9fb0352138a323c8870831143e7f8845f1d55138e4fd812514c22d2454f8b5f0d5a12ac2668b5b09c624b459744e3a74a111c4af895b111e1a34344868b0e6e0d941bc816b07ea111c2a285990b6a43a4483890d10be2244920850f11760d34246851109c6387438888370c8e232a447c73706ca16643ae890f111e11841ee9384953f15149d1892b165d24b60b9892c93f7049459e49f78a264192421c3d9108504964958124925b04ec861492b82e6450a092c1a5024922c626483fb0aa6498c7ec412599ca43e409287ad0e764dc2092d0f90b42484c4fb812502d616d40c581a3155e4ea45528739072622c455141258316068c5578a9f125a24ac0928aa493ef484c48189f713f63484688812519fd4db63ec87e4a1f3069487c8d1e824b0f7c2ca84e102d605042a485b50de204928e8c7070f1543e60c590f9277605042da890319fe05fc09091d126d94ed626692d2a6db16642a48d1107be4db49da8cc50c920c7c60c51d18da2344287cd3bb08aa4e1487c890302724742a1dc4cd0d5950e60229242a86f1f0498248fd91fa2262a1ac6110cb950b6a168b64a157166485547e3918e01343f15433994a0adc62e5431994a0aec619542d834a50b2376c13b0dd950be368875aa1130e1c1c18caa8ddb1bb4844542d8732345263ac38306fe31d2a15c6c3255a50a60b8858aa84f225c450450f888e2244457850f20c950960d28b64a7974f2c6b5542383de100431e84a8900b177440253e78bd617d438493bca6df17d42f883db26dd4dd62f185eb0cb94dae948865ca43717ac1ec85f107b64dd22f6c5e50bda197a908c53b24210e667bb83988fbb09e435443998fba4f041cc9420a04b011c90d501585f605fa6f7c121255133c62d087bb26d530560d18ab287331154385839916de448c3dd8553065a0f345af8c15169122c627085951161305657b866520490e66196839919e2448c3dd8553011e0cb4385866527ce068c60a8ab29163111c458915899e30e64a034c158c9201b47274399865a05042a485b508aa1c2c481866507321eec9c492bb079a505c6f786f1063a) (ReplayFast.packedGroup 6 0x16b470f42c5858a211c3e9903c8f971f2c46754958df61e42a49c7850d81524631b90ae8daf182c36b5259a4b234528b6c66d22d921f622c841307c5203e12686a68daf13cc407887d0dad1f3629083150f99523e2f38660a8d71e9c62e5469a8d251aaa46c66d04711f363e681ed00c214caa45d395291327d451a87a5146536662188662991736646458ca70f4a321a645c7a70f46322a6ccccb319521ea464641cf9b32073a8e9d1d307713c0e31681f31e05521e3d18aae89c71e942715485802e003c045548384f64cc2a40c7a30f3a2dda565cacb0f3a1e8c56b4acb95961e5c5644e5d802e003c043430582c605fa12dc25b060a09d412f8e5ca8ff3f1479d81f31ef510ce39784330cc94cb6017932d00e551f604c8e1d28f7030c3fd883aa8f3180c0e74831906220f4a3bc1e3000a08da331c6150cc5172626a811d8aa6172203ec117022606140bf807d00ee0472a3ac4d319de49e40bf8587008a11daa39c89b26a533be9dd8cee825304a48d353a1874e000a0bac17503314e7e0b6912ca42f069457c4f75899a4e7a59dd3a114cf06bc0d28a6695c307d40ff8f7494bf51b490b84de94b3297c5708a59167551c671b84151ff551be1fe843ea8db15642aa84dea8d734746b787a11af951a6a348d210f3a3452a34c79f0f5235caa33cc3328cb30e43d18c3a97ff30043cc8bfea65b4cb40e65463813a092a0d0c3ad02f247ec3658531269a068277dcefb07c551863d187971ae5517e04e8242a8bb05ac0a2838b0325516e025802b01c201caa2cc5fd0c56439a736c601118e0f8c43c882a90d721ac736400780d612ec00340918aa20242341c6830491515e2de816d22f104be097817e891f224486e848ea8ab1ed498249f7a1ba224435889f70eed514e2aa85d0a8a318f416682cf24ce513e00b81eaa89b0804789544b809e0a4c0f1544980ae082c04652d382da0672435d2d310d6098c1328eae90d74b4c74e826f10d54b4e138827304ce3a4a736ce6d25a6397c13a886aa5a709ac9694e6d9e5239b41348f40a88f1cec2cf87ad0ed551163418244a88316b49b1543f8dee1e844884b2b8de62caaa1ec7070f25123e248848f0a261462a1dd0970e0e092c341878aa73f03349cf85730aee128c2978198a86b1d1c3c5541186225042a16c41507c5507e1a786c2a82308240f354058aaa1ec48b846858d0a091a89bd13721b536062aa87b11119195e32b86512209349669287a71b01434600d802101a5330666090d0813f161c04f490b8ab2242a947c537251d4f762a093dca55f11ac95753538a724d4a949c17525254ab634292ac8817151c20551f58b5a47d22b3c4b50acd478e25691e283131bdc0c452eb82724baa976c14b25d9053629c814c96732ce423b53db95521e8456853a784260b5a6c0cd230f423602969c26d1cc549fe39a875ca4bf1b8c88752599a421e6468f4d259a4a1e64691523f8802128a91ccb710f322dba6abcd5719fd48ae2638110a1f7153c87d5203803a008c1ec80d3094527de25789f6a39b18740e986a6a0b3132c82c4cb9871e32e28bfc6a1050934fe34d92448dd334fc36e85f90dd234fa8bcc4e724bd3e7e12e8f9ea2eb164c3ae44a5889a12928b4c44d22fe12a28abc5b922ad456e92c84f6a29f21e446a514d825645328a4c44d098648e288dc5f90e96446a7c6c707074a1e42720ce411eaa07d47c6511fa29213e2821d0430325430e2c893daa17b0f7409084f68a8b3ddc2a250418736321a71dc44d25a5355e2598d0c99c7186c85b4a238242056a2a2c54505ca16b434f8fa319c616fc5118cef920633ba697c8fd0142091a671c545287a2cf23b3d0bd286a41043b34c7187be2d722a2c545066606b409282e50b5a069467184070d3e3e8c6384cef89a649e42c3922889fb011427e4c7196a249e42c3922909a62d9215bcb15056e2c221bfc37f18e12d6628e84a29643049461349578de245e22a2cf77034a2bdc0d28ce305ca255c9c486490a8a2dc4a0f8b2e92af0b944ab87ad256216fc0d28af5824a2d424abccef19c6151420382e50b6a06940d6812515ea25644ab85ad0d3e3e8c9018649039650645ae8d2f24f213840bf8b590b060fd46ab90c31641355e39d85bb0e0e054c299840505fe34fe174903f0edd34be263922a99df0b943858ce3080e1a7c2af4cc1870e3302671cf77034a5044172859f20d22d225a6d11f0a3e2f1a1acc1f91b25072e7d181ca838b07140e183588d3f04ec82242e5a74e347c5a682e50d3e4e9c59e42e59de60b9220fc44f02fa107a647c3f5095a106a5a6d3a71a0a0b942df8124965705141ca915a8d3f4e9c34f8d1e9017056c40591688d3f2cac5a682e509a646342ce93a71fb2152434f4b4d85ca2cac889854b274e344259cc61b0d492cae9d381a714451a7e368859719ca1cdc34f817f189e04841b3889f913e453a58ec1d305960a1a511c1251a0923fe2a486f3247d239e1c78c8e913b179c3524711922e22ec38842e59eee0b92406ce61113a496a3acc58703090fe602f88e685cb4e9c17283f91fb20604a168b35169a0c7447f47158de21cd438a43f985ca4e9ca1683f927821d645ae817f024249dc379831d16411d66172942d27821c5c2c9880d288216ac93c817f0b0e04845af86d1238a49fc92d84ab0de6432423d8b1b121a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff66448ca50f521e9c3d08cad195e4884658423b8b161cec82f409981320a9c242947b04751ad6316848501861ad443687fc99bb07f431584150c0e3e1c463416180aa05840434cd783ee18ac0278f8a99a3084c88c4ccd8fd622e43274ab18c5620020b2c03f02c9289e0209242921b00ac22d942c8e27116c07b8ab0896b1c4c5ab8ccd096a355450e8a1b29511c4e25a939f1aa912d63a787a519a2350c48684b50e26352a25ac90d19a2350c2718be5028e413c2cb86d10f4a0ef450e8a1b036a2af451380cd1a5634f46fa88bf219e43e425a8cec921b138c5f2816d16ae06cc6a585a1225e33446a184e317ca165c36887a52422496c37990c9199e243486390f919d933463a7870b077a3344a1b8d4a99ab05b486b4cd183663ddc5ab4713a7461c4a25acd091eee2d5c2a487a50302431c6a18ccf0de649d4090937109691c4e1de87131a9606cc0d68b5717ca30ae8dc832107651c4e6aa8ced077a33546a9853b0da243e486788f7279a1c4c667831f185619246688d2a99ab0cdc5ab81a522622f92668c5530f822232666c1af157912d60d98d4a825b04b46f3449187ea12d42484cc98d6247722b5d497269d15963ce8541096615ac7658891112e22f448c85c30aca45622b5c5410de215ac2b18910998b150465fc6d10de2468a28cc5a1234d0ba639e82e8893b37d435888bd1122437428c849c982716a4350936297631bec8fd4b23a252419254ac6e721f527662ce84c508ed275e32d94e0921f1eec2e747bd8aaa1ef42e848a78f7a46c2451c5a922d11eae94886608e1b1e841c290c288131b8c39d87ab148105360a68cc5081205b45d881a50e1910262048cdf225a2c8c0a68cc513ae27640d28bb1295206bc54a44098812335c4518a95114e2c8c0a68cc513ae27640d68bb1244605fa204c409197e229c9d18b22914f05346628409197e06cc4958cd6914705346628409197e06bc0da8b232746335a204c40919ba053466288a71762069445148a7829a33140b68337164606cc8a18cd691470cdc591440988121c367bb8b228813053466284e3176205b4204870d19aa1b4487c890f1146496c09081b319ae16840d78a9520d246ac6648a9f19991c360a68cc509c6470c5d84409829a33143d3879b0f4a335c6708d8119b905367bb8b2318ee2ec40a681a719ad0536a718a9518ee2ec47bb8b230b7e43342d0906919ba33242a4840919be1eec95893052576173c6668cd5065a33442558595024a0f7c2708c130c9201b4453870d02991026a718a950b4241a466490cd19ba31dc5d8840919c24f0ca2a87b5197e335495892bb09c2165c3688ccd19a22a7c2239241113510267bb8b23219a33742a494e3152a16848348cc90b7e31dc5d881410b6a1bc49e48125199a3f649dd8cbf19aa44ac27085970da2245448b871120ae102445554e398ee2ec47bb81a316454f263cc879719ae433466e4c779eee2c8c8988cd7279231dc4eb89d9293f3e8c0644c779eee2c8c8988cd727920e9c670913119ae275c4ec8c770f3252a466f4c7782da44c466b839f074e3384a50919b19aa333465f873918ee0dcc8368cd121c205fc2b9812121fa48b4664506d8b2212bca4f48a59f2a0f3c7d848a18f52151228ac3910d621ce43bf42e187be12e49a988a1114a41b417085150835001e49b8a0b000e285aa70c5590881537e24d86c0a9bb16ac3ac847ca9b71e74619542d8c0250b2a6cc1790e8e0eb41af54d781e602a2a3bc62d0cde0a84a3b4529a14e420440885d7119d109e294851d0a5e148c948822b084e1982a6ac2290cc13c1e7d58f7f053e3b9a0e3c1c71e0e07f472041c7838e080c72048019002078a6eec02f1bb9534e30886a2a9a340447d882a11f09451e2cb86d1228d2b5656a8799158d533e68e87a31a3d533683b867b1c8a0922a65d08d046d53260a38198a98f290c4bf84e31475531663284e31721530e5668a7309c62b3a5ccca6d024a2a821bfc37f29862ea41bb8b98a9870dd41be8b9aa10b421405854c181d2038c6ec54bf882a3d329abc5bb26ad25be0b6897112de416aa5ecd1307be3402a5dd0f11a990dfe1bc837ea973026c0b680d4a96f0254071931ca7db117c7a6531d84e6182498e489d8bba22728f5d3ed23d54fe630693f89bc7378c0798e5498e731e45ce838b18e54f560ca93d4a96b08b433254b3a12e5114985878a8c6718cc948842107e2153c3324e438cc2197c37f8e42849f52cc94b824f1f2952ce7918f4104aa3c52a58c121259952be0928c94a83b037c16953d384ba095c73547118de21c4489542f785ee05fa91ac73b283947e66f98e1504b2376a428c21f0cc11d2e79883d10ed11b6e013817b27a50b761ef814c84730fd425a80b923f107462fc865f0e961b6c17692348013074441b82390002002416e41d1a0f221440e849a982c652ba0f2c02d03ca26a46fb54af807a089c08293f0a95b18241398f12a9570a5435a5397828e4e5aa54d067039542e644890dd20ca144c3bb419b8b3a42e208dc17903364b4c09b811b030a027497754a785120c32955c3f52555529628f9170a947481487054a18b564382828c53f097242ac82893009ba33744a058f88881f1cdc1b3840ea93f1ac422388f30ef5527683e85892429526e03181eaa933155c8e45497891e22f270fc6a1108f) (ReplayFast.packedGroup 6 0x1d363a681a512fd1d3687c85f5068617c44c2874f0e9a515c2d090c0930b43e41a185f10bea069489389850e9a515c2d0907ca24f42ec860447587ae0f6c2d58474a1f33604860c1b3146141f60d98a34a0bf1d1c725c5b70b4205cc8bc4d278e821c52684d0cf21f11c562de817922f1154636885930f46150438a41358aa204d267dc3d710451bfe37f85bd02a24ef2662c67b1bbd32fe2bb8e4a996b32ac1bb8cf49947328c6928d7699670de467d4ca3a24e349c3d18d1a8d6b19ac35a4c9da14643ca64cc45f1d69320613b816498ff19b477a43a38d5219d435285dd0c3643dc35f430da2620c346528a8d03620e8a231c5b1088e22bc2314c0b806a02c258cc5391a124d4a583c2fd0e612c1670d8a2381de3792186c30d194a2c141d1854914460e9c1b98b070f2a32c44e289c7197e419c9758ca0960f4c146588c6f194110663878418944727144e38b0687473ddc58a430da2720e8c7bb839f074e0dcc1e5833119c20c3458b8c7f196a32cc2a1873922ee1bdc2c9891b1222231425592e102da49e464e93d719310c3689c83a70662338419683a31eee0e7c1b986f30a82328c6058b19190230440a1873922ee255c48b880910b2288c1864c0ba272328c1b983a7066233846628f771816470c5884c0ba2720e9c1988ce10a820e8c37983731946398448b873512ae21644048cc502860c340a1832d2386302c511c17f03fa288a651c54107461bcc1d3833119c232dc8e18ca302fe048493a4ce199c21e743d18cb699c332d43cc8cb2837b0bf40de81d887470e8c0a64c6f8f2e32fa468c1b90c5a23424dfc9bb096626fa626cdf303f23c02583d4a9195d2c168668cac8e97310c4d3874b1356527a3a5cc051eee0dcc1d3839f0e96107457e8c4d028623ac42c891723aa3e2a3a5c3a718d20dcc60281dd1eee107437b9177122e216418681430e960cc4585474b980a077437b8373083a45dc48b8859061a3ddc0a188bb23ce2a045838f8b198a470c582435f82f21d041cf819d06ba0d7c3a592be988306cc57e4b3b872e430a285cc6f189d123620e84af091a224444b88bd12324c0428690c30ef21ce4620448d888e12bc2c8841d25821234358850b0a264b6462045679232225c91740b998ce02e4282c59f21c102e663380b921762e4463290bb0b7e10742a287bb2562338205ccc6701724e646278a8703522e4205ccc670a0a2cec6278a870f76223429a859f0b9e42ec540905f16162b6c57d880b0de641f4262938916062bf405c85668ecf1cec3b34eb9888210f41f4884299c31074632812518a5299e1ef8eb885d31b7417445058a0a0c84584450598ce430485d850519c20ef4282841d14ce15145c84a6794ce141628281af134e26aca548a868a0b438c6274135826a141287dc04522c9435e2d093c2a19710748668c6518a60494864d1311721118e445846295033ddc5408c508ebf14ec368875e95032a046278b09120606bc5434a8198a244c45c8918d20fa432448181a3150143268c6907d0b7e10748668903024a427283ec5bf083a2c0486681251615417e0d18b909d97111c45794728acf159ca2e4d538a3e1e2a6a1c59d1c19318621b84de8fab165c630473d828623aa2f0c73d0faa178269ec09529ad31be0d98b08912b06cc5854647912a1c3c3234c6d805e50b2631c1a71611055600e802502aa4ef2630c53909f1317e268847a98b31beca4a92570f1929fe7b68edb053e3e5220ec41d14fe360462c841d0662417c6274c59883a102453f4969928a069c4b44b9586224c62586c04507d929fe3ca8a7f21a6107253fca7f189e318c5868b950f422c3c9cf81ad172d2e56586841d066e2c1a586cc5d14fe06cc627474b85ea1d2a53fc331083b10746a9841d14fe3b2a544c1e926321c148384a7f883a34f49d0832f161210745ca49ad833e067429885892569202e57d814515b510763ca9305135a2c3460292470b4222342e685cf0a6a12ac4c6814d18a2316c2708c5f2562131420e8b0b151231640a18a7f101604840d1921d1725317e3ca930518b616842e68c51131a173c9238c051612314c0368c5e94fb068c53e441d8de62c2462b814300da107262fc4ab275a432a5a6c3df1c7926b618e89ad189e1ea41908c5d18de2c245a683af034a2e424d6cc610f2a0c7462789ad1616491c6368c5f0e7641f46a149ad98c20c7462789af135a06bc0d28a8929522e4a630cc6121830c74627509d83462a22684d0c102b531be630909d169931ae0d28c4e98c334246334b0d961a46cc6304b0d961a31941968c4f0f4a319a586c32d189e2c345a6cc650f3e31a2586cc61161a2d32630cc5d21922c34630916318d631bc62750c998d6313c19a8c6c98d73184586833b000634f2630c33518d6317c63087a5219131ae19a90d718d6432286bc7a721930cb4627505fa8d6319a586c32d16193b2e6328c5d0f46319a69ecc6518ba1e746344b9598ba069c5c84b0d866a3b2c199831f189e31943d2905f07620ee469e8b95161934f62d08d3d288d417e3d28f8ba272319a7c3c5a10b9d3b2e19a8d53989e3174637c7a918c931ae63087a918d5318e63787a70f36318a6a1c1ad172531b66a18c6d0f52318a6a1c79f0f42317a69ec2ff255134ae0d28b089a131e946324ce1834a2e4a5cac1a51729337e05f87fb105d)) (q (ReplayFast.packedGroup 6 0x250c4dc44b58aa2230c5018a2d031224947ec84b4924b349c5268189144212bc6f791c48aa3230c2d589250b7a3dc40c48a210de2263c2a88a010e1a272a2a8c35f144206242a0898f27ae22f486e85510a4246bc730498f8bea062438585e30b7a3dc437785bf11861f0c2d5835f1432284436889bd128728842f885eb0d621b1481a477d8d620e143be4551918616ac2a88925943a0d7c51081890a824f5c46088bb0b7a3dc44cd93cd218e276a2a8c5ab11860d7c0c485410b7a28847b8855113e228049eb8735117a27dc4dc455183121bc4510855114221c344e04551831216f47b890c70b7a1c2c9f38147036625942a88952918716fc0c4870b1e4e229e89085310f9247f23bbc77721fd0d7e0c4870b000e1e543d4835f13ba292c445d1fd0eef14c4890435f83121e743d1800706be27ac9d089ec86bf06243ce87a30f2a1ddc1af8a4c8eef1e54946474d8a2e3dc227ac1b312e106260c484f512fd1bfe4c7806d1261144e4a1892489eb230c2d084f513fa28ec45388c289eb001c4f488c3274606944b041898a26001c0c486ff13ca13d43a6895889eb144c0c486ff126606bc27a46ff89ea062451d9127126e1d340d7896089eb28ec27a88c28313144c51d800714421ddc44588c30aaa1bfc8938e4b1206472439984ab029a271c0c48a0a9187144c518488b911627947ec8a12911715548898a168eef144c51d8007148e1ddc89389e48eef3bc451d45139476282428987771de2291a3bbc00713da1ddc4ee83a70f664be4a4a4777a0fa15ae0d9894c8a2746c451d90171412285c51085130f321e543b985bd0ad60d7c521456b9ee22aba289c9c7095e164435887770e6a1434861849d06e60e5c96b80b5091e15ac45e888b27ae15642a186ff22c2252a286c4af0b22143428985c311864192504c97f034e2822479c1a712a91dde2c8844711e642e43bb88bd0a1a170a8d9c1b5126d46c600389e8a20f156421f50f99ee224ea80bc0071fb227a2778c6fb25f243fa557caaf0f421e9c5264aaf94021e6450149ff8e8e16ec1ed84e702e6492a40bc1ad13fd1d36011801d01ae4e5a003c74d000e28ea09ac6d11449001e7bb8007102e001c2cd8134934b282c3248996933728b43688a4c932b28a43688a42891b06c44bd42ef949a276c51b8a1d145a1bcc25786d1155d07b651a8a1920da2932003c0070b4243844bf400792fe04d47bb832d026a001c8838531074e07b497c879083db1d342f185eb0cbe04d40038f27091a0e9c8838343004a17d487182ef077a0f5c00a801d0f2a07b404392d509ba11d48398995202e3f7c1a28ffc932b032c87841ed826a001c793848d074e0d0c01285f521c60bbc2f88023049607b2246c5f10bc6528435141ed826a3bc49c881ec800f44e40034347a9b630f2003c1350e9a0d0c0b685bd09ce008c00e87bf26de16ac00392d307a6035c2f185f10d460d0c01285f521c60bbc01182cd049607b69c18346800f178c2f884e7068605b42de936f0b561a8c09a90e3132a1d342f5801d03da12349f380230796092c003817f27220bec435874b1335001e3a685e30bd6197c1eb8015003a021c6f884db25aa001c4644995865a04d2246c13506862884011801d0a42441c8279039016a035c1968373227205b493c85f10046092c87180150bc61a8c9c881d904b61d2c62289a5091a26ca09ac9fd0e9a04d44ca91b112fe27f487c81af01be26144b050f98e9a04d44ca90f8a36306a487cc937270228c24cac9fd132a43e44c29184a1f306cc8d94995932a15044fe87a9026a1d3451085451cca176487c93d7142d43e687c8501236143e645e90dd25a222fc86787a90b1e4edc0d990f88bb30ccc2ec51e7a6024d3c50851b3836a24824c2c023003a051c4c24d099a124eda87cc94112ca3c9c4b34ef38a9a4bca3adc6d10eb53426484926c99f7156c9ab413593fa1d347798d09026a28cc67d91b2826b34241eb882313fa3bcc09a8a3114421d34874854121f24f5c0d981ad12a652844a050f9917a437496881b312ce06b47938940a1d328ec3d48a309a1328a45058ef313fa04d44ca93dd144234243d4858f0966170c45e90dd25a243a47938a46a1d327f487c8d099de628c24cac74d147504d6779874d13fa288409a8a0b147628c45218a2909661ea49a786d11a1222fa09ac74d14420f5c5058a3b1462290c25987a90b26265445f90cf21d21b3409a91e38366258247fc14311fd3bce4fe91e71de61684a2b873302da1d345108a0b1476291c1bd86f124f2285c8f189c69de7479c2df89fd0e9a25fc51d8a470f3e049450b81a512c23bcc0d48936a3cf479c3d6911d0a3e4be483851e793fa1d3489894c6a3bb24840d48940a36706cc4b151b1836625528d3c1b312c9468e0d989669287263c4a15185835a06d449145018a9a483227fc501060213fa3adc75b219e46128bcc1b113e9263e0348067131d31de8718c76822b14dc08a5169a43e45662c492789ccb0f5c1ed85ab26ed1d363a6833113f928361d9903882bf057c7784a099eee258212dd36704b5222e1eb8a091cca283227ad0cd13f911862cc84e107be14e4920888b113611843a884f4a25b06a449951278aaa16f427385a102da223485d87b126dd43e60d6897ea18306d4561474d8e9a0cdc4b0507d828e4e4a4c2c0d7209d) (ReplayFast.packedGroup 6 0x1a4259dcd9f040236f2510c1fb14412b761048b94955f07ec2458a20953f005c3614a4d8bfa1a42436c49b292520f618893168d6719bc5168629107a21b43594a4b8fe6535a51bca2d146b369441d4a2d851e4282416c28f0cde08dc41d87f31059289644087f501652886315944a943b01046714a138c0607dc508c62b0c9d2826039800501510d6614a8358940b18c45024a07903e51e24e9c72b0f9127264e989c91a4a345a4a4c4151291072640f81c8940b13a4273861124a1280e33a86be9403042416b49f7809603ac03949f58b0627ce2b8818489831e143e0435b87c60d6c26049ed8fb202aa35ac0e70d6927ae24289e5a07a278e41787fb018527861288eae93bf277c4f08e7f04be3a4a4f0c27504c23e524efce9d1f3a09747e545518c5200b410184170aa127762ee85df0d7912fe25f8d2889cb139497249d38e16274a4edc01d0046034a4e9cca313921e743cb8d1893a314e48a249cf9afa272e3cd8d7a8e27104c38949c999461e843cf879b1ae9270e1d891d1076d270635e909f1c4926fe4dd8fa0937b19bc1508d93213608da4ddc35526c926e601580f700e51ad602786b4936f084428346b5855a025435a48539d623d0c139900a8e071c0c42942bf958a0afc65249ad82f2493a4cdd2452441263e3688a9e8daf27f44e382bf126d00e601c86d68f9b14c43e64989854e51f24c2c37f18e5254e019931c929b00cca5b4949805e39b238cc7970e311c562cb87148a5700ec295448f805636d2080c101091d1bfe0f886fe92870e9c4d649298e0e52ca43ec60710f92496132944c9223167467741158b220452010c02300411b5613d86d491ef19d487948f380ca3772461c03f289122ee10b93348b4b0f6c2d24823a436001a3ebd379000d027e2bf809e88a7028c229468581461a1235dc6bb000d1ba62d486e88f871a04a1547338a76447a38cc59915b91c5629d91548bb3139c9b745d38b2a4782010c02123c9169690180068b3704ec3eb4491a25212422b5c6370acb08649444551a5ba07222a6c5ab0b4e42da295c60f24920732283c05722dd14063048df6815b02b495094ac815b00cc22e80e7015912d60e1800f00460274221449d8c123d220b3c347187101fe2ad807f02cd123e07f80f31d31112673a8e9f055a395221fcefd1e560ab476342e59bee174ca2541ed809e02a405f81898fee1fb20afc39f019a4b5a09ac1351469001e172800702be46c40c08189000e07b47bb843f144211249ac86d111e511269ac85410f461124508895527ae230445d8bd3063a274a224d3ad238a12bc0d3895283db07b451842ef824a284a172c9fd089210fc003818905ca138c51a42e5887e46c400381891c961d1c17782e50352138c49d444983121c2c21f9395000e15140d69354887f4e248d8435fa6aa27d2185c51f20e107b62cd800792fe001c0f6830b22622792185c1ed12fe16f40c4835f1ee228d418590e3222a275429086f3241a28940bf812124ee1e543cb928d146d0c2e1af81ed12fe16f47b88a3503123ddc4ac85490e1627d4a44843f13aa1bcc0a18449091e289493688f510aa437486d8a37075a49c416d830b06fa270a247c5bd1ee228d41eb85a70a0e1c543668747279a44dc51b444993aa1bcc3859489146a048493b813b144910fe863897e86bf25fc0bc914285df1e943cf8a4c83db25fc0f68f77000e27a41cf92d705de008c00e80d685df10fc1cf92d7016a112424e852b218e0d7c1eb83db0be2008c2f1832d091e47f41e982cd048e1a9417792ef08f9123e1cf849d0a5616fc25a42ef831215042df8a21140e0bbc8f386f1117a230424788bb0d621c644c48649137512d60c4870b0be217ac3df86bf247512762de8f7088934454290920c887f0624224849d073e4b5c88a8521087e1c2c2f585e3065a197a21fc3d707b210e4083843e893b12d436683d71de6112424e84b5031216f40d88ac30da243e224ec4b5089206242de849d12aa1b447b88964896b140422485bd031228847b884b512ca25547ec8953095e4eba25ac4490b7a3dc4871835f0312288425a89d314561bcc2c98aa5095e252225ac4490312438c1af8a210b1e15049d684f920ae23dc45f8bd327ae3f644e8444986be06240038a21096a11244f585930a02278c0b690e3139e1bcc5529211095e04848d589e08893153422489e28a9b4e844f686f10b1e52c490844b5800e25341af8189144212744f186d113d64e844f686f1036224a48718e65139e26dc59d89e0893b1b341eb8ef283db25fc00381ed13ba15ac003897f03da0d7c0c4854114420f5c0a3816d104646e482789e306e602d42c7849d13be37d42b288c113da22ec793921513d6509c4e7449d92fe062438585d9130907b61af81891442230c0f684b514061bc42a88a010b2648342a689ef093a26e22a8c5a51a4d12d60f6920d0a9a148446185a707ae208c8d194570e6616f47b8835f0312150451086f1234e164c25a89bf235e244225ac49d0e1a3f6450241ed91860d7c0c485bf0e1628842f885f50bd6178c2a88d270e2a1f0c39984b5124a250c4e483851fb207b24a1c1890de217d438585e31a4e1bbc510894313821c344a4cfd91421250e1af81890da2250c0d993b3129124960c484b50aa217d438585e31a4e1bbc2df88c30f860d7c4f98a010da2))) (q (q (ReplayFast.packedGroup 6 0x1c648ca898ea4af347c3468d04a41b33fc1ef8d04a3973d0c75882591f5d23ae48b885911d532f61c88397197945ce16692be8e1b0e443865089a11248345fb4e25a02238947764d3f8b52131c8b98d3f2395494600380cd1045493e29d83bd1af2272436887de90b71e946b8464793f6191c91748419082216a925c3f5157d49261c2837b173511963668464a4231bcc68447df8fbe4f32591c7ad17f91df63be86b1164534262cb8d08a37f18b4a5541e583ea0792201c25f08051b2631c86c8a36f17f498749d387a2274a056c0950159452e08492c298df165c8df47cd8a7631ba293c5270f9940d68db92589ee307f4a2c430b8f5a0c2a73fc02d1ee11d2622f903485db1d2417646f98df239fa43ec02f10f9249602e94108af3180c4924021802e008204fc579013d374e084914a8c6717743194dd19ba6374208dc1c5023534263d28d088ebf165c3af42e18a6e0b8265ac5b927a90b1614982c497772eec65a51bf8f4a4eda66bc60319ad17862f08768838f01940e348a38b72228a7dac871079137a653284e3149d05f60be844f223533060728de8910f32b46a68d5d110e34d22b3c6b10ace1df2175c2eb237d144628892108ef30f641ed8fb48a2314443bc43b5876a33047f7477b8f4e2b3a386c6b10ace1dea286c6b10a1a1c32920cd450f4e353a91dc25b083948de0a68ca503ba30ca613cc951996077461352238946001a90dd0a30d4948561ef8ffaa42316c491b520d870a0e1c5d0520388be3dea8fdccdb186e07746554c7d9ffa3cf40fb8f7c977b1484298873097770e141bd8c7c82eb2eec1ef8bbc80f7043482a807b25d247640ba50f58b5243d28f3c4c52395479629990a9293547863088cd0a36f4c943d3879b1ae52f6e1ef8bdaa36309b43ae51af95123e128d5c247001e07628d4c78f0e8a518a8d3cd911fa1468e83886992265440676d91011f2937766ee8edaa32f47f41d685310cfd46260ee8e76a2c324cc0d989208bdf17a42f75105a20a487a8aad24501b145160858478a26f156439845ef8bde1afa894c4171001422e8458bf0a2431e9c5b7508b8f4e2fea83ec57529490e660f98f3c8103156c0408398994335b46ac86b11941410e37d8ff99c064d427e7d26509b50d762c2858706b93f16254883f8ae616143b5449182d61ce41c990428177145435880bb09210ace41f82b29f6b12a40034f999ad61e9c6884f2d83562b0a794c08120f9243e2cf890e9d7b3af47948f3f04ea39aa794c27104e63ab275ecebd1eb209bc80248759f463fe49dd88749e3b511447e4eb3824a2e0a664c39b017a3322738c5f30bca1a9260fd1971be5305e71b8f47040640224e6c03d021d26663a589988f13307c3cc8c168e1315dc1b042638e121e2413182651d651e264e68fce8e133d1479682691ce11b263c486c90e113c4698b920702192006026862b259117fe2ff870f10013a5e28e851f0c853a367d7829b1dad36c62b98577014936b67e28e9704ba3e626d5cfa303b136466c88fb104d23a426c8c25304a23ad212fc3d907b61284003424f849e364412f825104d63c7212fcf2904be3c426c8c24f252e09c47da4d8d8d061db24e8c59513a1362e46d94450ed90266337809893cf362c4f3826304d239ca6c5ceb51e8e09947e849e1a242422c5d0839117ed277e4ef8db11b1a09746d549df93be36b41348d8a93bf094c1288d9084ab277c12a8e8d04a62782746c2551f5a09a4746425584d609b412a8e82a24f0a4c7b25121a1162f0288fc24328be02840cc4e178cea385a2e9c4470ba5354e85c8c0486170c2c88e4b7d9aa6502a0bbc06916f9035e02980d901ae05dc8db8e5c8f5718443d55113824a30e287fcc3303622bda84dd09b187543e637d878ca18730e41a3800328cd42e616483d107960b341978af714f6068c0d88b83186622342909038a15b16143c384a885db0bb427550a18b96173c2aa87c0a1371e5c61c507d8ab646a2821c4a109461abc05a90430efd32e61c0943e975713142ce85ce94db165c39a879b0de21b448c4926c94b329645368bab0362068c5e74bab94b206bc5364985a4c20912056c27301590dfe1bf898517560e241ca8bb8975732e45d54aa78b5a411a344c6891483460c5204a6d94b229b40d981a514e129b655381a714d926b61d689aca0cb014c24d8107203940d6303803507c5407604e80d69f3b187413e816508de3e7280bc9ed0fc93e7613e88d320fe087c2204f718c06080c6fb4f2b809a07d40394ef38cde0a8411b4ef18bba4caa4dec09703ea09644de4e9f8b7616e43604e7f8db213aa3f1c02b0fc5153e2a783f0936b39fc652436f8386507c9a1409b8c6219d435e87890f0e407430a8e9f032e0dbc7ee809b0b16075c4da8ea09d3f185421085330cba153c1f8892d1fba06540eb4e9d8b4645ca74cc30102fd214630b885086df016c1b7465f8c2e087c32f443b8ab210ea73fcc890f4e32ba736c20d1ed11c5e92e87170a6e14f45b3434b9fde3f6c1a58fb09a4f349c70340118022022a72ac27f1c974a6420e4801809e18ac14988009a4f349c7bf4e25a44e3e126fac29f054e3e0a6eecf6d055a3f3259ccb390d5136d670d81fd1f91349e1018f009a4b0c840a64cef9a42347c3cb8d1c93971e7c4e54ce3a15a0b1a651c7f301f202ca639c66b08be) (ReplayFast.packedGroup 6 0x502c6138f8492af116c22e8ffb09f6403a2b0c175167e2b8c166817317e2158484b8ab51eee06142b985a723e2475c7fd8957034a340c68783df19f9158657182cd0f862fc41dc87471eee0b341dc82cb0ac2487c98c8ae485832b141608d148f873fbc5a287c3212e42248208d1a8f8731d494e87c31762346a5a2cba1179e42241be9097175d2cfe59f8f7714b12cfe59f928a965b2cb49ff839717412cfe5f88d45067a49d2590d31715cb48dc7c24ae39b9237348fa8f62953f37f44f0c2f302fd238e7828f8489cb2a7c8de44b1992a32441ef8c9e89273bb40718eb48713093416c417582ea05b48a1817502da0e24258906701be001c51792eb1d6a05fc9078d631ae23e8c09582ff05f6009c8098f470126437c36889530a4235bc807904315690e260ba89e102da062c57193cf019a0674297815111c6128c1c484cb1dda14c429780df090237246e690ad168a1e2c7c28493009e162c27285ad23ae3d8c7fd824d1d6a00d404a818981520624060438987663fbc5dd8389197a321a571c9e11a2a351456282bf1fa20b5c16a824d15c6101c25d8ff895c707c411482270436083c8048e371e8e3e143018f4925b6284a56cc73b0b5a32d255ccac7035e2d9a258c4db2006351456284b11ab52ad66ad8d730d8240443588ca493c30cc44f0438999ea336c1c48caa954307d47c249e19a8a50846b7417782ee2b8c0358ad882ef019c0bb4957969e31c45a348c39a9604946bb47c39a06049468b47678aea4d6a2a5cb2118710ed60928ab882eb230c7bb854b0f8642ec4618f770a961f0c3b38175076a069455a43b595ca068c1da8d0115550ed60928545154105d64f083b50b3e447498285cd0a6a0f347fd8bdd02ea255c5f18bdb17d905d60ba8bbe92af0dec39c8957063e199a4f0c59f260a17341e692c08ecf230c7bb854b0f861d9c4f081a511863ddc2a587c30ece348c61285451a0d27863e189e10ecd2b9659a8125167d27864f08ab58352298c2a292d094c7298c0928a5a93c3348c59a476793c2167c39d876d288e18646e48dcd06164c142e688f9079a1d9c7fd90091792199c0d78a7305962f0485a49e18b3e4c142e683cd15c91f0e5f88b65034a34522b0c5450ac1152e46189e12176230c4f087c31eee2e3c8da888d0a96475c7fd8ab525760cb436086652022402465094bb024a0f7c69a4ab59696068c8da888d0a96475c1968665011e4024a3894bb024a2ad25a5d1b5111a152c8eb8ffb065a199480494bb024a2d841ef8b4a971f2e3c487517b84b23ad25eecbe517de0f7c5ee4b8f911a46d41968433256927863e18b8f13c23fbc19383baa22726dc7c24b8f97e235bc0928d448f87230c5c787c29c4b0a24146828f1c492f0633d92ad1c8a092a5c7c59f22a6000c8da90cd0ece402419691af2976199c0928c3903f60f2c7e847c391863ddc3e1840924a61b342d693fb0006454c93a8b4f1a8e32546658bc11f6219ec4bccbcb04951f0e92985ad27f6186436691530e76000c6e48dcd15d225ec4bc8baf17422e3c8d187c31f622f042048bf29783050c1b98bd30de623d41e58855294e3f425c7cba117822e3c46d917aa16b0bf413f48c39eee230a64cc55d208529b68128ffb006a117c51b900e918729b464c90b511862fc285acc9914da230c6a28125066235ba7b1c6a924ba403a461d1b5111a433428f88c3251a403c7b19351216a0cb430e9112a16b3d8c19692709ff3137c8014de98df651b47fc4c9994da37a485a8c9917e12b967fd8ae515ce0f7c5714c99a5664c148eb8ffb17c24b7464c900ea5bb4aec446851f0b42501495986a9100a3d8c9a890090c3a0614333858905961e2c830827ea5931b4498650b5a16a37a42a281a525a22d9285acde9259234526f4ca6d14b230946f485a1280a530c0d78aea9bd306940d48de91b02298a612ca59260a30948da91d7258130966128d23a60a16848da91d7280a3fec09294bc984b2cd40d18aa094db348c61290b5260a4b2496e888d0aaa2ff45f58bf914da2fea96ec545034a4b469599305111a475c2aa8ffb16962d4c1ef8b60a5934acc98291d71a023fec2a28bc89a27403c4968ffa9a034acc982888d23ae15547fd8d011a0e0f7c68952c197923fea94bc59924fd4a461098f8499674a5c9488cb31a414ad63339008a52f2f449248bfca5230e1c1c98ce4a16b309469193050b4245c42aa9291252e2f445fe8bfb17f22f0c85a8beaa52f049468e81a516d9444e804808f0cce305c8895271a9764022612cd23184a230e9388fd1065a4acc2d0888d219a173c21990090cce52ec0928c39040a08040fd8e371e8e230c7c25271a56621d416682cf0d5249c48074c259a464a3480792971fa24c1419691b5219a475c7b1808f201238dc33394bb28e208140928c24a52f1aa419693e5217246d48668f63011e305a948cb5117c2068c55d528da60a0cb48da9271a19a475c3328ffb20123264a5d4d239a4649c494586a9059a4f441e952719a46403c92e9271251549d60928d6ea4bb49746b85271a02a4e1a51bc6a9049a0d5c30e8fb11d42025c51b9010a4cb06945f8525da4ba3172691c3b713c23fba5eac68d1aa11d6e37887350eb52f36691854517a92f265e68bc8a4bb1a346a2525983f23c3a862d0c523a946561cb91d4931f2dbc3468b508e33)) (q (ReplayFast.packedGroup 6 0x47fa4f1c0951442013c4f14a27820e022a4decfb1012e28b2478cf470c1e00d447845698ad23ad401a82c101823f4403a85bf137a0d5c7d88d91144e400c26f80df146e255e4ab817e944f025c01a80fd111604e43f6900921020fdc5169010937b3ad401a8fd100ea16fc7a389e7137a20943f987ff1dda222c7409002911703f444580b2937b07342bc81f103e640247c28611223115a62b490031d6a403c22f860701823f441368035058201d42df84df01be041c0598eed0fe21fd483c87db18e640444de83f720123c147c285078416141a1fbc63107ed26f675a8fd1201e09b44788f468ad33ad4807845f0c0e03047e8826d006a0b0407e83e7016640443f8887b0e921044804863118a60a1c1fbc22523250b061fb8ffb058238dc0608fd107ee3fec8438f4703fe279c75a802b01ea37246e6900f050e127441287f30152024c04b8fb123ae169c44c43f79d6a03047e88e3707ee15a48079003005603d403a85bf09ae12044de83571f62364404b80a90fda42043fb8a2d2022126c776804b051a030a4dec3dd1d6a38dc0158fd101ea3d1c4f381ff0c1e37dc41287f30fd21ffc0548eed000a025c0398fb128e219ec44490092712534a2b4d003005603d403a85bf04da181c22f80b30fe21fb43fa887b0fee1f6c6368c732012404426b848109363bb4025809501860a4c14b8f8511763fba1fbc56901820fda46ac005137115a60608e3700ea16fc2b48ff8908b081407a88451f6219ec20a860120f6235446c881f0fd215e4a2d8f471dda09ec6ef45699fa23ad407a856915751d662b98758897f0c140474139882204e21f3c0b3211e4c3a060c0c11d6a01d42df892d20063a9444583e7097e403c55d83e1020a05fc4af803d1e8e490c7fd860f1e9a1044804822b0c2243b421384a6925b042c26f43e781823ad40bf83e7201231247fd813b23d90f9e03a845d097e2aec0828eed012a08ac41a8ffb006a181c73c904f01561fc443d8be107ce06b40c8920d07963fba09cc45b0c023d32091c5fd08be52fa060ce371d6a01d42df80c10246402409c900309be042406f817f1dda012c49694391ff524b64af8e37082a24b24afc17f27ca255e180935e925b38dc75a8dc91b9a3d1c258932d0f87093412c86a91f621d5e8fa85ad241e1624a6641399d6a030409190091c6e26f422d895702723fea1f0c097012a1f0c7d841239c6e00ac03a85bf0c224b146688fb11f0a025c02681232006137c26b810901be1204776829f01861fe43ec8d3d049a096477888511e8d048e30892c51f6238dc03a80f7024612e422d8ab31ff6421c7a384b104b2308c1658c50824738dc07b861119a23e1402692c51f62025c0dd802b01561fc43f6887b0fce048c7fd82c1925a04e609c9242824738dc1ea841307c21d5c1f1807300e2048c30584b11df20c0480940c19c6e3ad403a85bf201e257c06f82c12006135c084848102fe3bb451380c108be3fec09d91d68183402404a8e37009600ac03a80ab0fe21fb443d87e70fee31b40608ffb034e421c60b848e944f01d471b895f02123bb42df84d70902289c22f90fb1ff5289e04a8e370096037c015807501561fc43f687e70fee030c06081ad0322069c7f7848f03e219941e581f11b92373459a855d0656502c8c88cc28583403c22e82c1201226f620b8d28858301d475284ab201e0b044de824d04e609847a38fb110a2517c83b923e937b117403a895f01be00ac05987f120f221ec43e8ffb210e18547a38cd10c122a8478942c1a01e11741a182c11a52104c6298ffb04e6421c7a342c1a01e117403a895f01be00ac12682c1016609dc3f88f4720f221ec3048f1310fa07d47fd8f850c2a33424afc5bf09be400c07b845d1575222e22e845b201e289c7fd486f81c63bb23efc45d08be400c317c42b1ff5158680889bd1f0912c671b8f47182e07d43088cd11f090b067d8900f049a025c142948d210e20ec7fd87f308be302a0efd01120ca3bb20bacfb104c23ad203ac175125601d20c4c0c51b6101d603a8175218e05d4571824d00ea062c16080df20ce222c9788eb5156a15cc2d38481019a43f48eb8eed28463fec04a8f850962158401a81df03110b063ef862f066a0b023efc88b12be0afc31782c11eee2b8c0e98f471fa209341138229041e38dc8048f851cfe18ac301881d03ca429c463837d079221bc86e837d03022ae438b87df0d9a443c5368e611ae129b69278d6692bf18bc68a42c185ae0b047e8462f95c6438c1cf92bf05922c8496b40518c5e01440f1495788ba116c68947c39e623bb22b0cccb12be331a19fd05713a101d659f856117e201d47e88ae51a8a04945a283291add01d62b08b3f15ca2fc40ba87c3077201d40ba87471fa22b946a28125168a037c5718173030a483c0bf833f0b4e38946b78fb1243e3f4475a8a6d12ae0a1c80188051627126c830433f990e329c0d2833f162501d60ba8fd115ca2d140b98eed1fa20614089810d0ae6169c041807523da135ca118ffb1f0a0a4c2584b45a8623452572cfd102ea2b8c75a80df02e605fc1e98185241e0e841ce85a7156a0cb47888f85184e255c53690031e8e0a1c26581f3125a30bc90a8c208ac32cfc0ba8ae31d6a05cc6e48dcd059a0b2c2b08109030a05fc80185a712ae340c5ef81a50a8a2d3c6a3855d0656) (q (ReplayFast.packedGroup 6 0x181c9f640ada67201ca054c3111fdd01d618b8532800b00147fd80ad047628742cd8074813f0a341448eed1f0a082c7b44075800a3fec11d8835201203040568a1d0b4e010430d83d7080e3ad46e48dcd1e8e01d412689e704b223e47d890110cf63cc43558eed013e3e141568cd6813f070c02b88e920b61d0447e4075800a3fec11d88352012180c75a8033018210ac80180ad143a169c020861b07ae101c03a8dcd06363f4407e82010af23c5c412882720221fcc45c86750ffe02a4509864f1dda024c04b8f850c4e014c04f8fb103821b0c82d911a8637180c75a803307c20c6c3f890791bee07dc7c281c100ae445a18dc0a9097a02c211dc0051ff60f9475a8e37005600147fd80ad0182101c7a3823b1fa2279c07a81ff06363d1c2b78eb4893b00ac3f987e911aa02a2211c02b1a7a4db44fb423b9e8e3ad471b802b0c360f5c203849d047603dc80184230852180c804449d9e8e09649628fb0885f3334a2d423b9d6a0f847a3802b01521fc43f690790fce420473f900904763bb451e8f2b1f0908ee9628fb11e8e3ad4a2d8e1d03e207d48088f8511de18c447c81c1172a31644e040ad800a3fec1eb80c1080e3ad4807823b085e10ac02088350fbe400c80485fd015a06fc31190250a9a1a4c7e880fd157601dc24e46938c4632040b28fb1049a04ec325c0970cda3be43488031212102b6804900f20063ad47a382730c963e14056828718a502b66e48dcd015a3bb40828211215e4c5c9f881492151192e0fb8a1325b652b2056c273006617f407380ad07ce07dc889901084773ad406080051ff608ec8074527849a086c0ec449d82761a4a249c277013a226211dc23b07cb166c812423b9c6e00ac2038f4704e608ec7e880f503fe127418dc8250fe61fa4504423b9e8e09cc71b802b080e01d42df823b200610a48048c171cfe20943f98d3d1dda452c78b901084773d1c13986091c6e00ac6e48dcd01ee11741f380b320221fc483c8df703e2305c0fa861511de18c47c285270e3e1082002c0c11d6a001418d84931fa20b04807823b01820014203831b09263ad47e882c1201e1d5c21b90090c0212ac01a83d500ea16fc1ab8fb10376025c33985910f863bb408392c320220a3c3378629145a1acc41b802910f6232c32583e50dea1b3c55247c3812e00d43ff87f10fda1f4c8408a21145a3e1428390108eaf3f4475a9003047614a622d80fd006a14a405985d50c021fb480490812906222c7d842c1880e1f7c303874904da1f0c43f85290ce603944709003012e3bb41608fb089270c6c0028493201e1bb630e827d02c9124e18d80050182101c75a87df0926400c21b843520121d5c12681650c421bb48098d4109e6236617d8ef88eaf1d2443f88e10c0e01d42df8673236e0254808914b1dd9124e3ab824d04c205949988fb10bbe40246ef8eed012a124a3abc74910fe23843038673261e025c04a90111f623bb4338c27726990c6e0028eb5006a030420380750b7e3d1c307831b1fa2279c2949003086e40242bc8201104a209c3f988b90ffe41ec7769011020e4b0a294c03501fa116c92680b286373ad406080050ce2403c7a38dc91b9a0c6c12c87571f61124e073813886373ad406080050ce2403c1f08f470c1e00d420380750b7e37246e6867308b6400c21b843520121d5c7d8852920220c6c7768493146a387218dcdc91b9a014c18d81f103ee3e1485781e7062a42a218dc66f1b9237340e6881d214e4204a3b82371f0a0a9410890af262e3fbc18d90a88a53452c4db8eed1f0a07dc294881d03991d5e13c87570fb919ce01a908507c519c67a38035080e1f7c3a4827310fe220447087f5016602c404b80951f623bb4160856981f6400a160c43720ca40248db9010800b03042038eb51c6e0b047e880f50ad21f0c807800504770d5c8d340059d6a030420382c11fa238dc07a87c3201e15a401a88d90476402410286010ce21fc43ff80a91dda001404b80731f621fac13d934d117241ec8084671840a00a43f3907b00e627dc808804d1dda08cc7c2423b9d6a03041608fd1080e38dc2b488d9095603d43e1900f0c3a06fc01a80751b92371c6e58dcd06ae28dc7d885ad012e02a43f887ed10f642044458a2d0baa19c4339901107c60f9431885910a6e4d3c45e88bf115e415c0b48187024213e4366876b0b0a460c11d84cb126d23662038e3701ea1f0c807803507ba400c21e845b01661fc43f6887b21020f8c2ea888b06ae3ec2445c0971dea08dc7c2828d0c6e08348578eec8f8700d4136845f144a1d222b4ceb51fa203d401a8f4713ce07fc0e6932d104a00146d242c18582257c1608e371d6a00d40608407201e181c22f874910fe220446c87f50a5609341308fb11b0e3e142b4900903fa28422b4c617043e36aa2b0c04302fd14ae07980b2858338dc75a80350182101c6e48dcd1e8e183c160900f07c214ac80187c308470f8421190091cfe292c412442387c201d42df8dc91b9a18449628fb10ac202a43f890791e9207c40fa8f851c7218dc293871f0845158606f80e109b63bb424d8a3d0ac114ae07b845b1e990b067a38e37006a117c3a482730a56220460b81f50fea3e1469e8a3d1dd9030675a80c11fa20b042b48ffb210e47b402088351e8e279c9d89009006615e441287f30ffe222c7769003020e) (ReplayFast.packedGroup 6 0x400c7e8901105da3bb407881df1e063e12176c2c120063f44808800508aa0bb47c281f3052a3ad401980fd19c602ca176c21900a10b060a980511fa2001422a846f1ff63ad401a82c1007e1874176824d1b224cc40ec900904163e142119011269a3bb404a80e509162882211c0510582054c30e803f05da09340ec820b1f0a07c40028eb508de3fec01a8fd108aa108c776809501ca12ce81e848b891602aa211c15305da09347e88cc51b210bb60a982c100a200fc0028eb508de3fec01a8fd108aa0bb48088267201218042118fb1012e02c433987f1080e1f4c2838f8514423bb4083849b23fe350c26e442380a20b04176901104ce40240a9861d007e001475a846f1ff600d47e8827b20ca0764776820b0ffe2abc7c242ed82a60b0430e8051007e001475a846f1ff600d47e8845505da3ec41fbc27b07cf08840ec42ed812e20b2160c153000a279c75a846f1ff600d47e8845511e2328c4124219843252420a9c0511fa2001422a900f02a606fc01f83f7201217f416090031d6a11e413680fd07ae0f9c80885071f0a07ec3158f0505da3bb47d880531f4205ec93c43e78bfa46dc1f388e100020b0e3f980ae8583403c1fb90090bfa3f440a98051000a115475a826d058240442838f8503f618ac1768fb120ca3bb40728f048583403c002805102a60fdc75a82c11fa209b480484550cd618a48db88dd11c21f6c8539081116e1fcc42582c31f0a07ec14a8a2128ee46fc16381e31dda3ec424080df00924072161c03f000a115402b820b0586022c77680df012a02ba160c0511fa20b0431743f782a60144002822507ee18c413384791c0a366417d8a9487ef054c02882250c2e00fc0028dc91b9a40441fb84791c0a10c433086650c6639e454a43f7a01e3f4475a805102a64cc41268225007e001422a843705863bb404a80e5015e1fd43ed86048587014c5134267886e0fda0a9d00f1fa2001422a8f4704ce054c80182c306b3402418dceb501fa00cc489857885db19b4144926f10610b0e8078fd102a6400c7a382670c12014400284551d6a0a1c23c80fd0066381405983e70b461fd4808847b0fb6113c348866d24ce3ec20a9d00f1fa23d1c133800508aa3ad4143803302a63e140ef9009040215e478c88250cd619b43f990111f6202c4049926682a700cc7e882670c120144002845503e6140440e8825104e42043f987db18fe054a0efc56b00a1054e3ff930f03be3ec2028cfd1000a115471b831b02a60b0c12682ed2006040c75a8d910cf601448048205082e07846ef8eec83c300ac04a901728b5014671b80051fa20c6c0a982c3049a0bb48018eb50056364408184551b8e372c32284231f0a01340fc8359202223dc9a68eed0222025414980ab0fe21fb43e987e70fee01440f089b900de030c47f84b3159a47a45624359800a3ad4015810308aa0d6441587d90156024c84a44238cf6187410691aa85db0934002845508de3fec75a8d91005e03d433d82ed20224d34776804b012a02ac3f887ed10f61fdc63690090cc618c47c282930186120435f42ed8cf6001475a80f508de3fec017847108aa211480490f305da3e1402681f906b220ac41787d90fd202ac0398093080e500c3a0876b04461c9c33242ed8cf643cc31b820d20ba513c8b394028587054c18d8e371fa2001422a82c32006040c75a802b01661fc43f687e721020bb42cd9009040a105c4dc8423009a3bb47c282091ed1166e002831b02a63f4471b82c31d6a00ac22a9003020602cc3f887d30fda4204176859b1f62222c2eb86631f0a01340fc828903c5198e31886751cda0834876864fa0a61afa2cdc153000a0c6c7e88e3705863ad401584552006040c05987ed21020bb43fb827b269a1b5477681110c9e1d3c02580951f0a02e40fc8293150a108c25980c285db3ad47e89011137a40447e88e372006040c13d8cc51dda0444252848515050b0e002845508de3fec75a802f01ea02cc3f887ed0fe61f4c43d87e721022124636900905da3e1402681f906b240441618fb111160a242eb81e285db3ad42378ffb037e115431b820d21d6417420384c307c6001c2ea860b1116404c7d8867b0dc9054e18d8e371fa2001422a900f1d6a00ac13680f501661fc43f687f50fe600a43e9887b0fce42043ed88490cc63ec42cd900308f23bfc3498153201217f410290e682a73ad4136802b000a115407a80b30fea1f6c3f687f10fa61f9c84086631f623bfc6e48dcd02a63e1402681f9289601cc77684071f4206044694153837e188c1eb86810c6217e4023820d1b3a513c0a9870304964794724872505d91a4e80790110c0b4c3c30282fd2025198e136866d11162934804459b88aa09b42cd901101ea37246e682c3201208146368eff058e3fec233846d0cc63e14a2582911dda26fc7f746638cc63bb414b8add1fdd198e31e868109363e8491390970d890b0e3fb80f5005618c45898eed009602543278f8503f20a4c03782c3034a02fa327c6310c2e412c10690530cc1166e9878359236e181c3028f8520123fec8098637041a011c21486630dce48c22b7d47118da453c83d431b9c6e3f4400284551e8e00b40ff8eb513ce03d40598db30fe100e63a7821f10a2197c0ec907f080e1c2c37180431ff6404c01c8ef8862f00b47f38e7e8477022c029886e8183)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ee830844d213e04140298b13013a0b5c069920508f506e60028051001600c47c28eb50c62403c0dc8f470c2e087c42881df1f6206ec0f0ce3704ce10c423c41bb800a1154026802b03761fc484141df84ee1a048d541bb880e21ec3f3874913723fec2149002837300140058eb50c62403c22a8273006652b441287f3012202cc0588fb1012a4184776849b1d3a400c23c80f71c0a38da0bac03b02e902a61148d5305ad00c6005863100a200146e48dcd04264c640f5801700c6018472185df0c2e277435f9097089a3ccc36184c7050a0b4a005c051000a1154808800b00621bb471b80a9201206e47c281fd1d6a0f8401581bb1dda3cc4a6889491b263fec415846f0fb2400c07b80aa837700ac07084b2837302a48048051001600c4376827d000a1154103907f1d6a3feca3883e10c0250747a640a980a2002c018861d04fa40440028455043e076483f80431ff63be41ea80a91f6206ec33781b91f0a18b417e82f120263f6c30581de837300c4005805104fa187410f81d9001a38e4191931a815300c4005805104fa187410f81d9001e001436a94030b521d0499440319e8e02a454c8f470062002c002909502fb028493c4149a012001422a8e37182e03840f0841728e211bc80140a99e8e001422a81492012180c0be8fb101523e140fb8eb501224a8478940a98016027c71b90110cde0144002845504223ad41f080910fda420470e82371dda0a940549316813f001422a8e7f013e20920becf47029200c40058f472012001422a90951d6a024c01980b10fe241e43f041499e8e002c8088051000a11540a48fb10cde05f4a688eb507c2532c048417d80a240440028455147a3bb470e883b013f1fcc04f414980a2002c7a39011000a11547988eed0292054c7c2804f055a3ad41f0803301621fc43f687f702ea3fec2379003090a039c0614175a0f24e120a4c00500163d1c01880510cf643cc2d48f311dda070c30890111b9a38dc0168eb51a7a1fc43e9814903ea12c47c2914911d218dc003817d21290526602903d252100c6005901100a2001422a824d04f23ad47d883e10cde02443f887ed20f2420411b8e1d29a20a947768fef147a40243018e7f1e2638dc0f88105109d002e8088051000a403c018800b02ea0934807866b08aa0b0410e933102ca361c83f90090bf618847c28ffb0c52404c0dc83d505f60bc41058ef8801700c41269011201e0b0c0ba8e37201e014400284551b0e3e1400590090bfa07f40a48eb500560b7c1638eed01c2025425942df805607f42d1846d11a6400c20380f710010b1e0288dc91b9a124a005c0511b0e3e1402681b9000a115430b821f1d6a076483f802b00863fec23c8ef907aa0b1c77680e1012a02ac3f8887b00161a5408c901305ea3f6a163c10905a50b0e01882c1a01e3d1c10cc2731d69052671b856f1ff500de2d59156806340448078051000a11540189009236e237446f908110f600dc10c8e3702923e141608fb11de6025c75a42c19902188431190131ff61a5446c4149807e08746e48dcd1b0e015c7d88e1d1dda041485793f10116481c0a4855b2151086601b9011000a11548db88e10fe6237c43d802911ba429c0288dc91b9a31b47fd82191f0a07f47b888c7207a400ca6882ab1dda119c23682771fde26eca2f421980a2001422a8d871f623ad404b802b016100de01b9010813f3ad4048c033106500de0028455236e237c83c8f470fde3ad2018d00f202201440028455006e185c10f8eb5013e38dc6408fb1012e47dc7c28ef310761fcc05880af006200d406f8ef91ff60c0470284310b460244047409f80a23ad4808800508aa00ac04f821f0c2e19ac6c382771f0a076483f81b90c5a010c7fd8ef907aa181c17e82f12026082e7ed81df8d2a1b1c2ed4037a01e4044028800508aa3d1c75a8033006e027e7d8809701621fb48408e1d20d63bb451e94d0806f3d1c00280512022403c04f8e371d6a00cc115845502a63e140ef8eed012a1ad405890030fe2042c21b9079011e058c01b8ef883bf08ac0828053203a4524045808f23e6503c19e82d682a708ac8fb409f9e8e182475a8153013e3e120a9c02d000a11540fa8f49104a1fcc295409f9e8e014451e8eed012a03844a9405180a2054c10c803f0c3a027c12683e6813f3f4416090030586402410c81df02a6014400284551d6a03f41058fb1013e025c05787ed0fe6420442482df058e07c40fd8f8500ae4c8c56e830f0695082e30e803f04f64d340ec8eed0416238a161c21903be0b04801815300a23f449988225049a43b475a8407086214a47fd421993ce3d1c7e8821920120b04801800508aa0c6a10ccf4713ce3f44002805103be0b0c7c281f30582400c22a82191f623ad401980fd01661fc43f69079210237dc2ea8ef48433077c160900302a601447e8800508aa3ad401980fd01661fc483c87d304323bb41618f8503e60b92161c6310ac908660e18dc91b9a014c7d082191c2e3e143a381f3039a3fec1eb804102f6075a0efc2c12006054c0288fd12022077c12689e7234e187401f81d904163e1414a933120123ad407e8cc51dda12144f141df8582400c7e89011000a11540ef8fb11d6a03f404b82c31459077e0ef81530c3a014401f83f685870b0c41d41df8582400c7e8800508aa3d1c1ac8f470582) (ReplayFast.packedGroup 6 0x3d941538ed28c1318246fa82a11dd518267d782ad1dad18161fb92448bb7490468245d7884226d40ee814c8bab07d470d45a39d26038c76d459b8d02418482c824a8adf18c484f456b802e003c0464569847a47622b2c56503e607ec79f45659e0208047bf455ba1162f42010c2fb004114ae2ba8bca8a53069c5304507958a1dec5544501a12e3e82259c24d048912c68ec904e88ff02740cb80dc851b24a423f4289851a3b5c1448ed2851b0a348934103820603d475544939e023b2479f85ff1e89122e4fe8a470f4228c2233c79903622dba214cb71036235ca211c03f267d108660c8c330f4e30ea1fbc9fd14861e9c51843e3a8d20a2c119c23301670f8c6b787a71af502be6a68d450f46353a005d01500150006057800101650f9e5688acf0f322b121f1c7a910b50f8629285810f150d665548ad10f362b3a1a5c79d18050c6e9898cae813f30ec04f8c3285e300ac03942ed85f21cc2172ccef1396273c3d28d7e85bf40d4163c767243d0a4e73b92031f0100c60188f8305263baa161d23528d10b066ed8e3108be38aa147c51d0951099e5658ad515a505260a48b728477491c8da808e846f32b465287a3195d07860f08cae8467533c68a420b840a07e47bf40d580b603520f0c7fd194a0cec3d18cac83bf33846559307195107365628acd0f3a2b420ddd34728c23ecc6bf41b9959e2b143d18acc82eb14743984149a59e2d9a091d2f5191902c607f8a22813f1e6461e40919d1a0a3c1468eea8017002c002405180a237cc1028f3e80a308040ff8e2e807331340ff81f31c0d00c614a829b1da500a62d58898801721ac143841c800b014400580290cea00c4376827d0c3a38dc3528039201200140f881fd03b23e14006916e800b01440058029006209f430e86750d4a00e480486ed1c6e001422a8eb507c200ac0ba8f85009a0244237900301ee105c055936d00e50246002845500a2002c014803104fa1bb471b861d0cea1a9401c90091d6a0f847fd94710c0203cc7a640398c6200e2018c00b00a200a400284551e8e00c40f8809f1c6e26dc7c281f7201243b420384370862400c7fd80b10076183c1f18fb111021fd475a82590121027e7a3867500ca07d460b84b11f0a18c451e864e80633d1c014800b00a2001422a80311c6e027c80180b11f623ad4019825901221fc483c8df7039a180c7fd9009045610c487640b18052002c02880051b92373413c8f31212a022c7768eb5012616a423980e711ee3fec09c9008813f00a40058051000a11546e48dcd08de11c47fd8eb501163ec412c809125420732045c67504f2236c69787410e8e277435240319e8e002c0288029000a115403280311f0a0134045900301623ec475a82590122027c3f890090fce184431889b9080e5352058c029001601440028dc91b9a070c13c8f31212a1a147768eb5004602840a486110c62389c47b408b80ca3d1c014800508aa11bc7fd8eb50c1e022c7d8825901224a847a4408b8052001475a8471001619d40288dc91b9a09e4798909511b634bc77680a10e8232740a440319e8e019400580290cea0144002863d14061af422680311e6607ac0f78213212e40244748fb122f6027a018c0510052002c31e8a03000a08cc2618eb51dda47840a4402980a2001422a900f006240242fe8eb5016200a40f8808b1c6e048c23c862320fe320417d824d0c963ec2091c00b00a2022c71b89b71f0a02c401f802903e200148078eb508aa042c06b81b91dda3ec404a829f04c241ac41d87f3210602bc01a862f0475022e01481f101620014028800b201e00c48048eb508aa00ac0fe8f851ed2361c56e8eed1f623fbc1309083211a45b2014c0b1000a0144005900f0062402475a85fd08aa048c71b89b7043a00fc7c2862b037611e4311907f190209347d8866d0f961a4477688df020a014c014884d011506ee4db8f85043a042c06b8eed03723ec433682610f9506e613b82d281af042c24d8dd329be0b5c1d380d68247403c01890091d6a17f401581b91f0a048c80180f72251048e018900903723e14315800500a2002c8078eb5005602c422a8dc91b9a06ec776809501c2048c0558ffb0fe2119c23687d3118e20441548fb11fde09dc4dd930a837701440058005201e00c48048eb5005602c422a8dc91b9a374ca6f86711f62420c3f887d310f6231c636829d1ff63fbc233846d032a1e1c2c541b9800a0144005900f0062402475a802b016217f422a820702ea3da46c3824d1dda3ec469e866d24de1fd2058c0312012002c0288f470162305c0fb911281630014028800b201e3ad4019827308aa52b441287f3012202c40598fb1012602543618eed0ad2374c58994df0c7247f20bac0650c7a081c0f5907f00923feca388c6d005e22043f5941d00e500c6807800b00a2001431880311f0a3ad40dc817510a20784028800b03e2185c0ef8fb104c2025c336863110a2101c32f800508aa37246e6802b21061fc43f6871f10f642043a488cf291a41ac7fd8eed06860a742108fef06620c8c0cb83b082eb06e40f8800500a200c47c28eb5201e11547a3827303ea38dc0ba8fb1050a19b404887ed2102233c776810505a505d60188f8503723d1c0fa8e37000a01440058eb50066403c13981f10c62115483081bb1dda414c04a8661016218543f881751ff5)) (q (ReplayFast.packedGroup 6 0x3f1c1cc8f7c846b15947b682351f9102ce059827f107100e628780391ed920e672580b3801620e416b82d10ffa042408287df054a097c2e080b3084220cc4c8883b8d3a468a059c00b0c96184468a8a2f107640d40599105243e4564402483ba3461f6e9c4920f02da0eda25dd4690fb60e9425d85ad1a66194436f91ee907318243fe47258e4a3b4a41bcc1918661ea461c4833983230cc3d08c3c90631c9c9af482d905a1a74283482d8a0e2b1449a91a327b51fd62d4935c8fe73b5c76482591cad1fbe7c1900703ee3d0a3f3c61700c301846ce47cb890a26223cdc63726210b0616091c11f1a2392048c09122011dee9a48167039a0af4880405180a23c8c70d82031f91140628092268bab17543bd40618c6e373c03180608eeb0b0484f43f7855e0fda3abcf67160d1c7e03284a08d9f1c1c54440e98b8219aa058cb05016203a476d46c38e764b2a349c29f1d051a461568ab08c5f18c458945d581da3aac0708ee481db03dc0768e568aef015402c4289851229fa295c0311bb907ee0798e9283f336d40fd81f91c5d143e01c85d51e450bc602682f089431b3c72b80e91bb5125e85c82d287c70f8c3b644678e3e39da22ecd4d1a8a1e746a843f78eea32c21f1c57524010e966a88d050f42351216fc577246501860308e4285274bc416f42618b564ea2057c3a50e0e0982005c0af0016083c80a8293015e0014005862f07c6211c1fb82cd064e1a421fbc005206a0b1c160c63d26320b040f543e387c6514416683f7106206ea149c00b052610a619882d687ef16ec1f087670fd90a4e00580af000a0b5c149828b0fde1f9a1b7c9b71f1a481a160c017212e1b0a149c82d000909863b3878c81b3385471882611bb502be80a80af000a18bc21480d8815f0a4c002862f01b2002c057884705820b34167868526164d3485f86c1213e027c20091f10c62192c49684a285830a4c057833b0526001431780d9001602bc42382c1217e1b0c37d8bcb0aea4faa160c681000a1af404f86310c960f2c19e8e5d02fe0bcc125915125e10a4e002862f01b210a40578335000a002c42385db08ce1084149810b0a1e20d422e8c7c8527001431780d9015e211c81a86fb05262ec43c6852b0d850a4e05780050c5e036400588470842192c393872f0c620b442ed8467206a1bec1fb86810f0e0b0411e909706de175c30a82928583108431786810c9618c435f85db1d3e3e84361810f001e2f2c8b284970ae20b04299879b0626175c7c08e77129a3c02233c0af00160cd416b42eda8da0bb452f40af800a18bc06c80af085316ac7ec82df97961b0a057c00b000a0f8c16f82cd108e06ec0dc817f015e26a40b189430fe902be00283e300160b7c48e80d9059a211ca3380af037606e432588ef0c2a0b040338f7729461fca16fc00507c618bc06c841d10624c2c9a684a1037608dc1d087570d65036606c82c7000a0b7c349891d01b2211c04f800b059a0f9c18d846707960cf4193817f029a26a40ee84290f961dd47bc4467800a0b7c349891d01b2211c04f800b059a0f9c18d83cb067a0c9c969814d03ba10a47bc846716591a4e16f80050c5e0364423800b083a128442986b506360aac1e586928d6b1bec33942df800a036442382de81b30014317800b07c6036448e88470376519c11b8f8d029a07741e58f830d6a3de41578ed281b300141f1862f083a128441881bb046e4704a2f80d8906351042d68d8a905b211c0dd482794c220460d58aea8feb1fd43fbcb6f16ca1e8c5b647f582ae06c494547f396da4a2c3d18b6e8fdf0c7498c47ed9f1a2df233ec63d1ed24c640f583a50e0e018c3c685850cfa20e23f3c1bb079619123f0d09b28ca30da3efcf7d1f520a8480047db945e27e43d08a448f973e0c7a181f51c651e9e51f8a2f0f4e27e23e1c5ab2885193e70a864f1c651e6e76481f51da51e261f683eb001a17740f5477b9c5a376c0738de48d8b1b148038ee7055e3fa2381c77b1fe6105c715429d853a1c0a3bdc411082638ba3abc2a90d2511763ab915f0e3e07dc22e8f408eaf401422e8eac8e4b3b9c0fb8ec88e3f398c0fb8eac8cd73ff479e82031c590a8e33587890f4e1e6c61b429d85463b4c14e8ed685470aa41518f648e073b847bc829f1f491bd678a8f01053e3b22376d0071f560a9c77346cf81c603cc6f246cb83d2079c2ee800d03b118e67588e7705423a0a287c50f1ffe18e475746c585c6080c7198de5055e38a2171cf431d920abc79c423f91ca079c0f4823f286a1774171464d8c56180c32692db1e25192e3258d268c6718cc0fb9007055a3b9a35ac6cb23511ace7748e5704e63b22349cf391fd609cc753469183ce07a400b933c81b30364319827320160ab477446738f1650d4a2246718d9651143c744a189423e02325c64b03ee07f46f9466d8c06080c99d8e7e8cd730d461f87a11839198e70a8e33054e3792091c123261232a43d08cb68c9f0a84703464b9e7e38bc0fa8f7e854b192c1528f83053a3eba325cfa51fda0a847bc464587c216ec9f087910a3e502a152c2ab054a3d9231cc45b1fe918ce7a182ad1d91128673b82731e01036675882ad1cad034e342945f013a034c02d805f0942445406c462f850a48ea310cfff1e7a09cc755450f8a1e117422c8ea881a7407406984a10a5e4452304c6091f06) (ReplayFast.packedGroup 6 0x3c40428175020a0cc441982d104fa192a0bac429016503f632590b8810b02cc19880f1016600c400590350c72021441990350cea192c08586c10d7a10043ed84a2810b20cc16c882104fa0212078c00b1c2e00c2059c00b00623b140b380b3202a08d2059c167037651a4762867501660b3436086bd08023bc4263844d0946041487a907f0c9502ce0b394691d8a0734169827904fa0f2c32584672692027e14e80d701f631f2042c72501c6119a01cc03901fa027a01fc3d907b6488a01cc0f11cad00c60058085006202cc8e08889010a002c33d8031007e02cc8e0824503861de441d852b03c200fc29580850062002c33d80b32382091413d8039046a303a01cc03f0a561de4042800b0cf600c405991c1048a09ec0e182a5243e195c1258c0f002e003c01c833d011902ce01883e10b76021400580b304f60d5c36a85a9069d02ce018800b010a070c059809d212a22243a3921f0c1208ca059c031007e002c042817501660b1c11940b383e21de433d81c320e220ec899841d10ee02ca0bac03f0062002c042867b02ea1084119823522d2534a0bac03f006248841618235106d02ce4cf8619037a1c3c13140a38cf6070c89994351111027e76d80e71f8d00fe018800b010a19ec13c803f130a470412480a124f21f7201fc00b010a19ec018827907c216ec9ce87470d6a34bc2d682328063002c04280310c3a00fc19680b2806300fc196800b010a027c0518175046a00fc6198167067a2bdc01882c5034e22248b98b82858b08d40d88a7a806308d41a3824d077a0b141d28031181d027e01f832d013d0d3e33d864f11b5027e00580850cf6377c0518175046a114c0b3803f001602140e1867b132e027c19e85e1068e10740de86fd0bf2190c08683fd069d114e0ba8167007e002c042867b067a29ec6ef80b11cba425201fc0a302ea0214a348335007d0e669c48888837b267c2fd861904c60e640de8f6d1f9a3b6c0278690837b099424940f19d2603c4755403fa06a002c419823503f209ec01f81bc82eb028c042800b1e6205d422986d5206a0b3c04f831b0fde18cc1e58ed307ee3de20bac17506aa114e042800b04f21c020bac08500163cc413c80a30cf6070c16c9469206a208411385e10ef2002c2ea85850d3611bc0ba903f0dfa1ca4a378643080213721dcc01724d50e9611a8f6d1e4619347e443999d2639dc2ff8e56869f15ac84a422d892a114a111c5ad141d028e042800b0146184411180b384f619ec8d540a3816608b4051800b074a0d3c3508355866206ea1a7c00b010a02cc1d283550c2219ec35183b907320d3c21b84d7020e43ac31a87271f890d3e0058611010a19ec0e1825f0dfa0cf4393848b0ca20d3c2fc4399906a503c1cc43b9816620d41d2835518c20cc41ccc16708ba0ee41cc845b28fd028e059822d00161844042867b0d4e1a942d4835501660e9420e86531b12070c25d90950146028471385650ca20cf42b545658aca199225dc5eb000e452433043558166002c30880850cf608ac13c8e470d4a16a41aa810b1b161a1488584771c0a10c4370866486ab0214059800b04f208ac16940fd81fa0394772434f87a6044c4448355069e13aa162ce931d6239dc1dc82c51cad0e96059822d097602cc81a800b0eae1a8441a808504f21844419947f07720e9421b84d7020e198431a84a90fb7161c90743a58732116c1d244bb816640d400587570d42021413c86110cf6318412f882109760e64116883289770e9481a84bd09751d5e0058085206a1c0633d8655a41e4e24a04448b822605fc029886487733a4c73b81f31cc502ce059848b06760ee401c80b31062027a329cd9f1b5e09946c7448b891602140058611077202cc01c88330ca61c9c81a81c314810ee6042800b0cf602cc13c861110621a92059d469016600e41dc464f8e8234ba059c1bb28d2002c30880850cf6070c13c8f311c8e1de42d4864f08d202cc16793491b1642543a080a11146137432a911b1b4e37141568d968167193c33284d10165193e2ea810f0399040e32787011f8e040c716470181ee03f470d464f9d26040c6ed420b807e1d5a0fcc1f904163db231cc27d0c3a076437180432359182641d84dba1d227f2105c1f904150ee61968166854b48d411b420b8416381a042d015010902ce25081cc810b3954059800b010a0b3c16587fd054a0ee426d823322d21aa226dc73b271244e44e143b98fb640d2042c0b300160ee404282c909b61824354833b046e0a941d382370c7206e4079864f108e49e2304c08507720f2c45a44db8166021416483b90c12136c19d823689b71de420e800b20e2329438087050b820f0c2c289c5207d02161dc800b05aa1ff431c87df010a08cc8b48de8810b0b543fe86390fbe0ee41f080b300161a8426d84df24420a9430487a901e6193c0428ad914b10ee605983b9105a0cec9a4863903760734079864f241e44e4423c053131520b6059860906764d221dcc7fd206a51a4152832922720ee23efc00b04be1f7c07d882c908b525445a823282eb1a5c34d903f0dfa05d43214821a7b62b122c2cfcf108a15cc2c288208bc31b642f048458d4e19e47e747a995522b343d48ac490733cfc75682591f5502ce72a8839066202ca41cc0b307960a949a487670f1d1596a07934a8a1f2db43ce8b708733))) (q (q (ReplayFast.packedGroup 6 0x1460188013010a3da498b805101470c4432240518062004c0288085262e028c19189c880a300c404280131ed2080402e8dcf014640540288832814700c40098085012320f41e94085814602440098031001639544448085046606ec28091c081470824018409b8e0602ca048c0310026017419481ef0bd6179c2ee9227067608240058085011f40d435280a304fd021601880130412002c01cc3991ca9004e01880390026021410882d7002600c4042821101360dbc07881ba810b026c00980390062021494492070c7a190407e808f1916272404883e12876397467d9484811f03f40188013010a4a2431f86410c7a015c6e79207013600e4195820b011e39742ac8e5528760c4415181230612091403a40fd8062004c04292890c7a481c04d80391f1a03c40ef87e104ce0af42d140f1864e481a04dc0310026026c1088057240e00e416b8325010e00f4822409b8062004c02b80390016026c04292891b9e18f410081670ef64d240de80fc813700c400980570072002c042928920ea481c6e7863d0c820cac11f8311061e023c72e80870ab239541258041212a304c1ae8fcf087102160188215002703c404d8085002600e4018800b05a609e40ba884f0c8905d618d83e70e3e198a078c09b010a004c01c8031046a065c160809101622a3204dc0130072098c0428031263200e404d832705ad026e04280312632004c1938234810b00c410780b1002600e428380b1002600e419d81b88027004c01c8031010a12843d481cd22a62a22042c031041e004c01c80310382002c0588a8d0f52073493080850ef2024441d88da810b00c4009803901621ea40e6915324c213941048e54802700e4018833100260b5c0ba9163172a0802009c331007200c40e0800b042e004c01f85d51042488433a863d0d7e03c404d80848027085c018820f066200e401881c1001602c441092210cea18f435f80130bc20a3472a861d126e266a10bc2170061098e25081b880eb0c5403a4245967636ba11fc337084508d601c80b10a0d07e622a80aa832f02c41f341758162208204dc6df107d021604284a2807305d401c80310016065c04d8235108a0b443fe820104f209f40fc8421062222ec90386ed0406198a11ac3e10b760b347c687ed040207a42ba85890bba486a04dc19702ea1de401c8031001608d4a34903510660b443fe827904fa1a8434c809b0dda07e410186630646481a04dcd9d061e026a11ac19702ea00e4018800b059a0f2c1988e3902ce4d2411a93150d8908d618e86ca83f33d0c76482a71e29065e0ba80390062065c3fe809103f2191410082330d6a0c4411f42018d9e41c20fcc00b007205d40cb87fd012206f433d877900620704a349035106603f431b86111b3a4af48c1830f0df1065e0ba80390062065c7c68f10832f05d401c80310016065c0b39349012206f40dd879b01f906f633d827b0c3a46aa07ec051240e0c4417180fd1db608047734197864e3c4204dc1c10c6e184482e809b0d4d05d6018863d001619d401c81750d7a065c98c8707172a1e3439d83230465065e31e86750d7a4c6450182cd22a619f426386a882eb00c401c800b0cea05d431e86bf251248aa0bac1751caa187433a8ea10c7a4c641748da882eb18f43ba40398072058e1078030807300e40184139a41a344207ec0fd1f9a0fdc7e140fd85360a5c7f6409b8dfa1b7c0ba408ba20e135a042c51d0a5a380a01cc215021900c604580fd027200c416b81bc806304e404580fd05ae00c400580fd21da19d49b994d30c62184404581390a0e08cc3d3808500721afc24d8605089a17d404d8c58807300e421b80b08273065c0de80df01fa022c9b98421010a16ec018800b136a0b4413c827d0c96119c085810518fa0a7437a89f51e0e1c942e0878703ee02540bf8d15027200f40b18f7b16ca4abc30d854d034a162c0b6908a837b0214045937304661bec07e8421001608d40fc86d50416014c14489b4832f0214045937304661bec07e87a70b76002c01886750c2218c4a6990ed140a13442ac8197140618141fd9053233217d43a1810518b210ec393831303ae0d4488141978062002c07e90ed0cea4dcca6986310d7e4b8c21890f681e300fc35f917d0dbe03c204dc6fb0cea18c48768a050d7e156424f9199013610ec0cb8fdd02c103f60459373066a08ca009c6a109be1a7437d82ed14be09146f383d7216e1b64009903a81e320fc5ac409f9d4a34cc6a284ad1ab5022e13182a501e200c4005808b05a609e413e80fd092e3b1411b81b908ce192c1e5809e81fb002c07882a501160b4c1318085006219d416181bd04fa1a8c64c94d31216023c07e42c3801603c41528263010a37a40dec3cb0df645643c6408b84c6002c07882c90d5200c433a86a50bba280c2268085083a187419d8237054a06e404585ab1671022e2dd849b08e206f4045930b0a4a33e2152c00b006203c416683a304c703c404283cb000503c619880850062002c1968ec5202a08d486183a7065e03c2122c6fb226d02160428335048907860e1844323a615a41d941bd83c206f2122c085065a51a20f0c6f504b2038c76b41bd9cee363c72b808b0d2502ce7fe8e2d082a3fc2042c0b3010a0cc441940f186da30ca042c0f1010a02cc11a833112ae40d20bad18309d640ea042c0b30016) (ReplayFast.packedGroup 6 0x24446b141c58de6077c9518ae716ba04944888d4080cf05340e281b9065e099c5fd8795065a29cc5f58bf117062bac03386d10b4245c42e791b5047610cc33394151c99099e0e2832f03721bcc1339407038a05fc090832f03721bcc133879527de05142da86f30da24a1420591b518290b7655d8ab30c9201b416e4267865a05fc0908b6f03bf1e545af86d10b2e2d9457b918f236a10020e2c14d065e07140bf812103bd07160e2817f0242068c56192a3159d07160bf8121038906e619781b917f2069c5b641b98b7e0cbc09a81b902fe048417d938704ce1e8c22e87f684cf1a1c133836106d62ed49fb8bac86d72c9c39b81a71c162c7a1b0cb1b034e2ea2133c1c5034e077e5fd92a317d507165b792a316bd06e62df81c50f461fdc0dc81a317f5071653481c5254e06ac2298a64838b07145a18a6e838b2d0c796416790aa2caa09ad3890269053e2878b648293053c0a48ae124b10586378879724ed04d64958134829f05246ff81f31c2105267108ae11e5d04d6198816721c60e7c196814f222a4e6c0a491c308863e8c2f185f5000e264c4ea89591466271c09a86ef02be0774499816100ce383a0b3c31d0662099c19682cd1e224bc42d3858d0aea05fc090817324f205241a183bd153e071419782f305f60bfc38b915106c20a1c1b9868708ce11840ef81671a9235d40dd812482cf0934210833b0ea60dac433907902ce1e5c66c8d650a121cf20b3ccdb1aee47ec6b386f3231e059c7b985791cf5099e198847f073a0e841b992f10b56169c0a4832d038a119c0ef832f08c24a7c133842088cf2fcc5fb8bf50f9a2fa2230cb6716d211845ae442191861084233448b96ce2ba40928b4e88ff4bc44f0915088cf33643e68cd2838b1f840e241df994e077ca5742678346099a231d29f17e911863e68b6a838b152c5c041498292071454f8461088649440d8893a88c34e6c4b28442838b0cc42308149065a438c54f939b088649444e38df10362249c49f81c5127111860a48a9f0662438c9cd91c30886271c4b3895512960e5c3e6896288870e7c08d817e82930c74221814908bb069c5fd4453834e4a92221c149065e2dba1a5c1ab15dd0526198814882cf3e4c13d8f0c829305240b392f1030227846fe915106e6069c5db8bad0f9a2eca0b3c32d029205fc0c089e1024237f41a58167034e2e149518b7e8697110c22981a70695114e0d38ba508463002221c7a3034e4a8c5f781c5173d0526196817f25e204842d3832f13c237f48a8814906e6110c5928b29101a2c7a221c44325462be45768b1708422dd2221cae716c62bcc2108b108877032c5a844298de21cd43cb86d1166649b2211c73d072e21748ea4421828a23ac8a041c58e7a0e5c42c89171cc1007e0118017001e007c0e2440f93b6208a0e2c1c50db510063248b4887fb1924674401987fa2ff2008c01900210ff63ce8bf887ef2fec3cc8bfc86972ffc3d1834a87e71cac464435186a22d420a4c5bf29020522161c3ad032f1ddc0cb94d8834306841614245848a2db216ec59505b90b0625682c087cf07dc326420d841a1f9a1f0c03f25d90a76256829c80731e5c01c43a5805634f21ccc5fd20f5016e02d847e872307f4400436f83fa1f8a1b6cf9d20490d7694c940310d50d462578b5a868f0b34167874a829f4c5c0f3814f0cfd002e0058fd086771e5400542e78a720b9a192c3930e6a165c173c1450dee13842d982e905cd0c6e1cb90c48627051c506420186f60802174c14509c205ac29c83f5115622cc40a848728b904b6827812d25a50b8e17181b305d10b8e1718b4086131e6401c42c982d60b22176c15b2222170a174c1b115590b8e0da8a6485b32da40d78ac885874c2c88f85310ce502de1c5816b016e0b0c20742c9871e103a163c38f16290b16332841d150226348b542c390265172160c3df0a720fd4323429d87be165414e42bda61619c2153c68d08c50a9691e8514854733046f0429d87ea23ea14dc447095a1182146c7971a9d0a265fc8bfb0f2e2ff2131c6d10b2e49b448492e6848b2dbc3cb8b7081771bc405d40918b2e024210bc21716e503f607e8b6e81e303c45b6423f870e492211ac4d308f1085e577812516a9085660d854516f50216964808484171ce43864209a3b240e2077c0ef2982378a077c0ff01de03e46ea420187260e445ce41ef80da2c620e0cb99155506f68678084832f4d3496b41758de646720b1cb0b09c62b6a096c151076502ce0598b6c824706945fe40fd95d6138c5b640c781fa031c57540fd834a06a453040f1834a2fe2074c1a517f5031e0d281af14e502ce57a8aea81472fec0928d4e812316646a0408f8b4240e429085ca810b165ca17405194c6293a01cc5970da214ec85940318a761d6a002c00b0009004e1f981e2801700c4009803900160414108808f05ad002e005808f0062004c81a80851ed2028c98b400b811e01440188013007228f402e81c1001602147b490af05ae0b4410085eb0c82042435080b31066538433580e9013e34cc063812d23ae1c0a047c0130062021418e9316810b058c01c4051806200e4005861d04fa081c6d540398062004c005808500a242bc83a85dd0bd6024407880391ed2023a01cc031010a004c0058051012200e4078d0af0c7e01746e78f69041608cc059c20128d1)) (q (ReplayFast.packedGroup 6 0x318c04240cf8172438c5c840b9883a053405c88bd21ba063c067938918cd03460d88a868173033c7ec8085017206c454380850172069c0678537010a10745c88c5302be058a05cc0cf0172034458480850a6e13b420e8c51150e3f640978c5302c74f5c62b412f825e0202068c08503562e449cd8b08819f033c0a680850a6e163c27085af083a1bdc0688c4b22ee0e3448d92d9095e04a462994a11721034604285370b1e107406885c3117a43748bb8c4a81a302e4042858f09c216bc20e84ab18a2312c62b917707f6245406881631721034639c86f701a1033e625814d0dee021429b858f083a0e3496c80cf096e2a1a094c819028a05ac0c984831151033e0678a8681a305140b5818d0921033e04281b1019e3ddc58140cf810a163c29b86f7083a0e3496c84bd036206ac05c81750b5608e482989a713562e4458480d1019e04a211ccf7715fd05d67bb8b0082c70d1c970416182fe42f487b40b9817204840b08b91083a021491694a118a505860428161017302e4632817502c62e420bac0850b1e107429b80b918ca05d462984b90b8622f486e8c77259a319c0c7d195188505d60b1921d1721058e04281a7067a2c2205cc17f010a02e45c881618262318a05ccf8b01722e440b1812102c1058e04285bf077a1074065921d18a502e636880850b7e0ef420e80cb18a616ac38584070a6e02e409092a91896069c3888b090672263205cc6d10de214dc2c784e10b5e4a3c4068733238a063c206889a810b317405c8175189e058c21d817f024202144068c4307360e5c63b8b9082c705fc62e8175189e43340b181311615058e62e8175189e43340b18b93034608e462e81752196313a11ccc5d08462a1a0bac17503bb3ddc6954175a19231720b1d13118b902166348c5d02ea313c04287b12262531405c408598ba16848708175189e317405c841d02c607745c9843b010a2e1c37992a31a1204849b88b88810b02e421d841d212e2e241b28737010a0c7c6028649150107766c08c5c82c7058c0ba8c6a82c705d46278c5d03ba3ddc2d080b9280a058a0eecf770b4202e4161949d15fa2bec982940518b64844585417598ba02e4229873728aa316c2cb87b51f0e2a0488490cd1eee1074057817515b6202c5858afb0b6a04940b5838b0de62c0495884c514a208e4581417598ba1ed48da945518b6442486681751726077462a91d7065a0b120eed2b1213905d662e87b5015e442420e8175170e049462292b114f905d662e80b928aa316c36887b5111a147c2d0841d17a64a8c47a812110aa060c2c4878d06e605d462181dd065a3012229cc5d0b424f0c62543f39f46419c0a8914d234905261f981488887164c9e2443ba782316a219c687279609846a044238b4251d20e3c1c71c8223346fc44218842394c13a8ece884309c41378e58880309d47ea43cd84ba3e5a1dac43b16d90e9e652814d084630ca133ce6504cd0e761eb90f7000d03760868117093203721b5c79512fe1a22197c59f121e173426c42eda27229ca174d181241d0b7686889db22a90b365b8880d16bd0a8e7bb81b9a516209c0d381b882ef04848ad41359eee2d9207acf7714c103ae4ad82a301d603d472d407980f24f62033d2b715990066033817f283600640bf8067026a1d8c1809386826b019c00c920f0b1215f42c1817f059a16b409a918105f62f0413f401980ce44e400c406b8b22163c6a0401986620cb4197806705d201ac00c938f2246243c3dd8553086608ec1e6866714e605dc71e8bd917c20f7c5f5401980d62fc41ce82e900d60cbc00c83bd24fa053e0658be080d70ba4197806705ba053c9c79123121e1eec2a9843304764f8c03383cd02ce068c5a88b5f169201ac3248b4c829f0cbc1ce82dd05d206ac17681a3029d0b76197806706d616fc9c79123121e1eec1748ac30aa610cc255823b079a2b3453d8a6115760b7455981250e1e01b45a6436b873a0cbc174852906d62b1a174c0670d42387c93c904507a20ba21ced41700cd0dae0e683b514e10ba68c08301050d08e6174823885db068c24540678662019a0e2c5930a860bb2033c067226207141968c39038a35ec033842100ce3e8c19781c518ee28e45b68a3b1ade06c46568acd08464bfc6be41c580ce44c40338421038a019ca5083bd06d50716033913100ce52848718135077a470c1ce82cd02fe048417d938725721a1c96983a70376032c0e292a31a810e761ce806729420ef420084218f2a528c0dd440181962aec0d88d44873b019ca50832f077a1fdc21d4067863a019a1b5c0cb1a9d0d860d18bc28697032c6754237846e114c231423794ca0d2c5b441b9836229ca033d3c1065e0cb40dc8067046e05fc7d18b6d06d649ec1b08cd886d72db494a8d6f06c304844818911187235a469a81ef1a99099e2d584d100f9077e0ef8bf8846f019c5fc8067065e077e566816783462db2033c06702fe0bec9c382cd04fe19ec09a823702ce06e46b8416782ce05320e2cd4127ee32ea0b3c06702fe0bec9c382cd04fe19ec0dc8167026a08dc5f84167865e0cb40dc80671f4605fc09081c502861bcc2da8167186630c483789030816308a0b3c06702fe0bec9c382cd04fe19ec09081b9026a077c0b382378b4225e20b3cd6324b608dc0b3889a83bf06e40338fa302fe048495181251a82) (q (ReplayFast.packedGroup 6 0x57c0b2806b031a285c01f8051000e17c42f1859d0d76131435280192141063601f818f031a01ac01f85f504b6178c02886ef0be227c435180190f6a3c2c819418d80d61e5450b8347007d01ae22a89fd0bc601442f886a30bea096c3778023003202147858247201a3efc12e8ec0807f00fc4fe815f0be217ac0e086bd04b600fc02887c90bc606343518a31037a1504035948b0bea1bbc00383d709c628a40b28a1712fe409c81984590b8640ac45f849b219e465c63789e883831de412d8051000e070406694c6838346cc51841bd84b628ea0c6c25b002a0f6c2d58313245212ac0b28a3b04b6014401f948b146201ac2a085c3117e415c86789fd148628a45058c6f0faa37bc4f4406b80a2163c2c98a2a807f28c401f80190be2178c02886a5002a008c123833d03b900fe00c85f10bc60144352815f00d6096c01f87bf037a3c2c0c641bd8be2178c028920882cb014412d8995147500fe00c85f10bc60144352815f00d6021412d803f08ea27fc2558a3b145227a49a7873706ce06f445f403f803217c42f180510d4a057c0358f0b031a059401f825f269a0f440ee41658032008c2f885e300a21a9414184df00d600642f885e300a21a9400a815f1e16063412d83d70bd60f3c11c81d90cbe059496a937d20720a120c6c019010a17c40118ec3201e09741238fc082bf01445214081814e299a035c0511462290c12d87a314750146035913900a2103a035c0150be2178c1ce806b00321a9c196833880d70e743a685ad2272014415c8007002a063404082551c1a057c0e0806b2272014415c825b130225c44b6898712ea25cc9ee873906f61b4a12ac25b0fae1f1a0c6c39d2272014415c87d712c2057c0e084f482ab06bc4a8405180a2055415c8007002a3c9c0c6839d02be07044b8897712ea06cc4a08081278e25ca0e0c25b0a8a205a0c6c73b000e16e427383db0b5a162c793805102aa005400e818d06be25ba0bac255234d057e12d8a3305de25ea028c155057216fc0038f270f5a491c95d82dd12c2167c39d876d0be2178c353824d06d6005400e80890e9a17ac12d865d0e9e0f5c011824b02be276c028827d05ae07c40e081751c6e38fc7278dff0c0206bc1b84175838201a40ba41c184b60c7c0e040518be2178c3538015003a022412d80eb04fe388402891cd0dfe144a16ec0070bea0f642f191e705ba418a0aac7af0656000c9d091530f5e006412d80070b720f5c1ed85f107b2178c929828b0d4e43dc2d289db098612a47bb86c90abe05521b5c59f0d150ae63ca825b000e0f5c2f885f70bd6178c15c8a3b142e43dc49b834714621e745238f2703560daa1a3cbab000d0cae00385f10bc600647c384c50d4e32fc8a142b988aa0ae43ca8007146228a42cf868b14160f7c2f185eb04b6197451d8795000e0f5c00a801d2576491c49b808912c201a471e89a5065a06bc4fe42b98f2a096c2f885e30b7e136c51d80190f3a1a9c1458a4684b73ddc12d832b13fa478c518425b85720e742f885e300321a9c00a825b067b0b3c19cc1d904710cae15c8007099a1f5c3d89452858b14fc97e42b986560b147bb82b9129e248489881b512b10cae1628f77057247744a742c5858a1684a0282c50b42001c2dc832b02da42ec97885d886570ae459b81af063f06944914313800e0f5c1ed85ab0f9d0b1615c8f77058a458449742c5857206bc8bc42b9a19a3ddc4b08a31036224da142cf09124612344a0425b803217c4011825b0507091c0ee425ba6c200642f885e30d4909566c88f9f1d4508e62f88023048e04ba0eec255050602120c7c00707ae0f6c4ec418d831a248c0da897a831b46148964177878a0cea0bac9ef035225ca0afc9c70dae006404282b9126d04be142825b0109045608a8b9b19060e1c63c4115822a0e0c6734115978a0e145dc40d186f20ddc5d340b98a8249e40bf8121238a482c255868705bd021604280b901a23ddc58440b982ee3ddc04280b9022a313c0d981ad128e25145858adb0586467c8e194a915fa2bec62d921118cd045605c94172782319c05c8fa302ee3ddc042841d18b604bc08a839d24f23f6497f817f031e04848e284ab05be1a1c7058737189504be7bb8175065a0c744cc411598b63e8c7bb8085083a04bc0af818d022a1b444d792ff031d06364d192ff0319057e0428aff1342069c97f8b8a825f3ddc0af812e831f4a1c042418d810a2c040d38b8c82bf02141ed8007128e43f44b5412f825e3e8c97f8b908173037c7bb80b9010a2c3c0d381b3172e057c6278c47065a1d2a0bbcf77010a0cc4285417592d202120b1c5ab09a21d640bb817e82bf02e44d989b115160fcc5cb40b9817210ea067c54126f502e60bf813702be033c8638f7702e602e462780850a6e10740d981b5128e251457d8a5107021bdc8338f8b027a49e422190df018a2c0425584af07c22c0a067cf77019e02e462793370109057e7bb80cf0172313c04293371f1602e4627816306f6057c0428365228e22520b1c0b9189e021462080cf171202e43b98c2a82bf033c05c8c4f0ee602140d9815f17122bf4195831282bf1ce47bb80850172313c0da81b3019e14dc2c78773128e251456d8a5102da3e8c1f9927915f628345808cb90a5e476425784ab08a22c0a067c0b903ba313a05cc0cf064202e2067c0cf025f) (ReplayFast.packedGroup 6 0x5fc1658121257204340328083163234ca183cd1506ca0cec0d28bf102da05341b5814302ae0cf451781af23362b146b1906702fe48dc5a2853d03ce048409e83c91f0a39dc049887306821cac17d88091efe3c0418b815a85b7140c6b142b19a2a49941a58d7319e632943a3835f029a0dac1d694d9135a08bc16d83710df60cd43c99237168a1abc183884105610dc6679834b114e35ca1b5cd1506fa32921afc34b1ae634540d2919f17e10d2e7bb8b650ee60cf40428d15145e06940d78fa317e22b140b6800702fe419c0c2813d018a07846d8433d9a2a0cf46b883690696093400287c91fb23454a1986a924ba3f2c19a82d0867b0d2c19e8d1517e244f4a12433d9a2a28bc9cf8285067a2d921a5cd15049a50cc6528a2f19e608c41b1834717e216f40b6834b0b5a0a1416a8daf1e3a3e521a5c24d1a2a50cc6528cf306ee0d8c1a38bf11ae20cec0b683c910e2433c85592791a890d1e68a81a502690cf60d78ac4867345fc042432f834a2f62195cd69024a2faa18fcf791c523f947f48cdd1fd50c76050818486130c2413482511bad0c4ea018d8c8613376412e8e1285d300640bf81370602076430e82e885df0cec80742dd8d02053a003c00707e50b0600392fa83c3001c0f0413d800e04f215cc00709610a3e0038d3e80f7001c03d428d800e4762142c0072951074600381d08237001c08d407d800e01f2141c0070dd1072e00381ca82f7001c0bd40c9800e032213ec0070cb109d6003924484e3001c372426f800e44ca131c00720b507be003903e829f001c2fc4027800e009a05cc0b90e1600c42d590e10376053a044c0892942022405c879d029e02e20e0c1c11f623a441378f20829f3f6400c808524f205fc2c1857d02e200a418e82fb10ae0eec94c83d103823eda05cc0311eee02e46bc8b7729424a6a05ccf77006202e45b585491fb24f7c00c808519ea0d9c9e0817f0676359c09086d10b2e227a05ccf770032021405c8fd916621cdc1b393c102fe2d8c09091868173069c7ec85ab0f464f048708bc517de1cdc36880b88113001c0188019010a022450d8d551a961e8c0a78be521c6333c3798fa3238603246a0839f19da0d9c131414f8062352c7bb81a716ad02266a780311a8a00c4044814f000e1e5c00c8085077a3e8c8e18d4106120d9c50a834b073e03220a7c797077a053a044c1a71eee2d42018d1311206433421188750b6e16fc7bb8019006216c40448bd91a6234e45a48d351a5204940a084e10a7a1bc42ca84470f2a1e5c4468d370a3647d467483930e7205ac2b6871b1166206c48a8488811300c42d8913110ea240c21191d70b4243342db8f77003207bc6be8b6d1a9a2fe46b485470b2a111c1ef84e10112448c3dd832d0a3630e48fa806d19ee323c39c816b231502266a684ad1ad2006404286a91af609c43468089225e174a0f7c0312262108c43a85bf1eee33c40f78275095612b47c38b510f2a0a0a0f7c019010a16fc43a8423226233c40f780311afe353c05182c10d6232ba13ac019010a16fc43a8423226233c40f7803107ea024436882751aa22f8414687351992325a13ac44713a20f7c34691de83df35ac6a08d6d0f2e09f2018c03103de44c45f341ef8846433413a80311a7621d46ac8f7716b605041968c2d275a07ba018c423219a09d401885a110ea16fc7bb8019010a13347ba92bb121e1e5405982831af635f40448d4d17f235a40c18121063a4d4c940814c8507006404280a304fa35046a88be105031b4439a831d110a053213ec12517d61c645fe4275920616fc6968d351a523dd495d8bd90f2a0492018c03104ea13341968c2c84eb00c443a89030846475c8668019010a47244878f870a421aa43ca827104ea4f3c28c8c771ab2357c09092a284eb006404288750846433448191d7121e1aa41388f870f2a16fc196825f9d6630a2018c8751206108c8eb90cd03e2199412f84cd0061097e6ac8d3b1aba0f7c3248ff28063240c86681f10cca21d421191d70b7e0064042890f1f0e1aa43ca825f1eea09c432480a300622f5480242719af635346b483df0d1a3fd2018c6a90c92028c8028091006210ca12fcd591ac234ec6ae8d5f0b2a1a34214425b9af6192469b40999e363b347ad80991ea909561fe8cf6831f18840c7827104ea39a2127c78513b908e600c886b0109080610088e717ad0826003820884333c7c1378e8e8383070412b917a83833d1c12e8e72837b06f47a38e7304ea3d820dec1bd0432403a0dec27104de3b0a0c7cf5704de3aea0c6c41506dd059691c8b6482bf084c030415587ee069c91c408f911a0a3c19740899af60d9c0b98cf680d73e6c74582691f5501460e181bf28024a64042403f8502093c04240258bba4bda011c007038649a200ec741288900561378f1a800f4f0412d806b000e057c3d28a3a800f0594003803f00464aec9238015003a168434580890bc617ac12d865d00d617d402886ef07ae40c47289027082a05544984023804600fc2f180510be2063c3514023807e096c00385f100464dd49c084c90b4a097c347808e804700fc35d85e3000e22c4505803f0d7601ac1de805104b61f0450b879520be008c03589e906ca17d412d85e300a21bbc1eb8a2902ca0eaa011c03f0b7e014412d8015004a008c00e8a4914320494898898280d7))))) (q (q (q (ReplayFast.packedGroup 6 0x168421189032176472426680f11a42341467f8d1f1a1a44c42cc873522864bc40bf81691966048406d889b26a6140c68840f1817615548e484cd095642ec48180f516e22dbc5a48b5b0e6a03c41fa8cc9162903d607a9131024503d605d81a501e315548e484cd1206108c2d0913125e22f645f38be11786082c5d140dba1ba144205dcaa9014f3ddc051d131018d020655481a5011d00e601880b9007202047bb8aa914c206942828a72810300e405c80310b3e41a421180811a3a35f469a8d4d0b66028c5fc9143271205fc0b48cf702421ce40d28b6d293204cc2668d691aba13842ca8eca814728e41424081810244e42a28b2317a21bc42118be10b3e41a45ec897d03961d649da8be70ace2e8a040c5450846167c83485cf257644c42558bd917a22f845f38bfd07ea1bc43be8ba2807300c405c87c100722b3c6bd92b12262028a01cc7c10072029c040854522622ff2053cd1d1eee44c407840818de24acc9588545010244c45ec922517c10206982913117d500e63e08aa915a22b343788acd29864c1428c9283158500c605c8031219a020401c8ad100ce03d456780b9219a2b3405386ad15860a0404740a781722b3c053918d15661cd425584c5157e0fd48988a7319922a32053c0b9219a2b3455d8125011f44c45394039810202e486680390f2a491c122913103460a2201cc0810172023c053913117f62ff437885a1003202149e08beb24ee00e4090836725522f0a053d0cd22622fe2047c1a30172023ca4c8081219a2db45b880a716dd023e04081a3227e02e4040808f0346029c7bb8b70814f05fc09093c102620b341cd8b14811f43346bd8d7d011e33dc9d18166811f1cd486684ab003202140b581a316da04cc6b484e10b2e023c69a84cf099235346ae80a7054d023e86681331ad200640428d250b2e155c1c9873521aa0b9c48a8d5d219e066c8558d4c810302e48668031273244e40ef80b900624e2489c939901022a6c1b08b2e810302e486687bb271e243c891808f227212ac29a93990176046c04080b316e22d7c57584c522562d6c48a891907ea415c44b93f30ac6036a08dc0b9011e02ec018938f121e448c89c853527322b445308ac314e6138437885b3017204940a0912b1576245c262924b1155020605c808f0176068c3dd91b5271e168400c8085026a43848eb8be101022faa05dc7bb236a4e642d0803115662d240d190e117b1023e05c87bb236a4e6408d808f0176068c5a440bb8172023c08d938f27324fd405c808f02364e648668167011e046c0d1808f0176243c25587bb0032050c04240bb811e243c9cc8b7116a213149c48b5b165e02ec58a40db81b61b349af40dba75a13e2047c11b121e448c29a851b0f7646d49c79399219a00c400c85b715a229845668ac315661bc40a084e1054a47d455d8a9b0b2a1ce40b58393011e226c22b9352811f16d43dd80db21ba22bc0c9877f088a02d4357808e854b13840a086f10b6a12ac2629389157e2a6c1fa91350e7205ac1c988ab0fa2220c40a891703261dfc24388ad054a102c0ac84f108350a962778418823700c4176890f09561eec8da938f0b420064042811b21c22f845f58bd90287029c9078cbf08ca4da208dd1230a421eec8da890f273243342629389026a2dc45b68b2f16922bac5ad811b207104d689187bb2712243c26285350a4246d49c790cd026a2fe46be8d691a6a357467b8c77207216cc27083f502861bdc152830c826b44e43dd9389121e13148da8bfd17b22f9c5e180bb1745046e05d830c817304d405c814d064e0b6c7bb8b65026a02e463b8bf10282046c19e8d71003202141de8d6f019635147ec8cf302d63294164838f10c620640c980b5017a356c13084c70746129216dcf77026a02e463b928a823704d405c814d0f2a0cf41a181bb212e00646b8808519e60d9c19d40b9826a0b6c5f8816d01722b1419e8d71003202140bf92791a8a1aa492e80a71d5e0d9c679839f02350b6e7bb8b65250a02e616d813500320cf46b8808501720d9c679831b17e232941ca8325068606ec17a8dfc86870cc409a4325826a02e400c8085067a35c41b38cf31fb21aa492e82db0ea6406c1d0835485b704d47bb8b650032021419e8d7101720d9c6798fd91a8a0c0c1de80cb1ade42fc6b98335074d02e618d8bf1026a3ddc5b2833d1ae2006419d80b90d0e49741308fd90b56356c679875929ba317c1ee8d330a8e0d0c6b780050f6635cc19282da86870cf46b886f30e2a0d2a05cc33b06362fc409a833d1ae20d0c6a28fd924f233cc0bf85890e6e048405c8d73068e35bc705834ba782358a1a3c0190f661bec3c583a3201d02e609a833d1ae21dcc8a080b9122a35bc867850324fe165c6b1434386760cf46b8813500320ef422a80cb0d5235bc17787b31ae646ec94b431b826a0cf46b88019077a05b493c8ca51a8a1aa492e834306760bbc18d80cb1ae61ecc6b74343826a0cf46b88019010a28bc1b38cf31f460e7c064431b86760c6c94b433d8b5a43845f89373067a351409a87950f7249d219ecfd9067a04d400c8085065a0ba4a0c835c867b04d4158c17f07a20bfc3fa4135826a0d1c15843079dda1e1477042b1a2722fc209ac1351ae234541af814d02860ac41a181a517e20c1c19e808503a605b468a81af233649e45628d631a8a) (ReplayFast.packedGroup 6 0x7e05985750146000c575808916e225741d6801f016e419c05ec13d02fd02de05180b30b4202e400c81608167000c8708aea815f000c89c8aea8147000c575913100062bac051895d050a02245b8800315d6028c9d080af1679028e0018aeb22622dbc051808916e2000c57580b3075a2cbc58a8231167a0a240b680850b7602e419d80050f921e040da8a6124f22d440b3898f20a236fc7e58fad1692082c17a84b303360a1c041865b0bbe003c2a692d48167028c59e808500062bac0448b71233e065ca50814d165e059c4c783751fd5028e042800315d602245b883bd22120ceca5080bc810b000c575808916e2028c0428b6f06ce0da45978b3d073e065a042c0a300062bac0448b7127422cf41b18085165d02be53081b50171028e0018aeb014644e45b740a380322cf40018aeb01122dc44ae8365165e53641d680f11f460822001c0a3167a4e940518b3d0006062c0448b710b42501407e40a3814629840c580af016e16fc8668423016502f60b3898f076a1ecc17740b780062dbc0448b71017202dc597873700320d9c9e0817f16be04848c38b6d0f660012057c0b7165e000c5b7801906ce028c53080af029a1e5458a82c910c62064a2e80bd16b64aec19d40b7877a000c0448b71217e3f6486b87f7076902be0018b6f064e02bc3fb83bd076a3f6459787370172164c1638162814706ac05c812901460534057c08916e21ed405740a381122dc40d580b9025200640018b6f0b424f0c59780b71629000e0448b71000610245b68b3d01461abc0a28a6102ca228405c416581122dc42048b6d0b5a1eb4a2392130b924aec95886cd16be2d245ad89fb16a10516001812983522cf2051c08916e2000c59e81ad061602e2001c08916e2454c0a6814524c22cbc0b5800306e62c543d7895d24a60a2c30c86dd014602e48da8b49121e0c2c25586af04ea4aac5ad40a3a77e02245b887af0516494c30c840916da2c548a9814d24c22cbc00c80a305a2203c83886790a5a04a4a2e881510b22cac1968af6825302d405e84a916b5028e0448b7112ba072c92986dd0f5e0a2c30c86cd24c200642d6831b165e2c5411893fd16be000c1b9873b0d2e07bc137840502fe1e2c147812106021abc5ad928f120202f4159889a8113022459e812915d61dcc0b285bf014505960448b3d02524e945754129819e04a45978165218e053458a8089167a1e844ae828516de465448d88c50e6a0e048338fd916a20b148368b4916b605fc82c813c82cb02240b0c0cb167904a67d18089167a033c3d094a102da25740948199057214bc0a8814d22ee246c462919b16be06d49a78a61095611441a84129a9422d440678089167a1e841bd873902522d6c8368b148253033c0448b3d019a032a067d1310171032e0da8a6081131dcc0b294a115d602249e08b5e81131dcc01880cb16de0c840b2936116da02240a681ab14c2143c5979177122a415c48d838d0a821bc42d984e10b1e033c094816116b502260658b6f26c2438c0448aea82cb0cc40b2432181964e245b74165806216fc1de850f0769032e0658fd901961dcc018879900322cbc0b2814d22ee245443094a115d60b2458a4165965e1dcc06580310f32164c39a90e315d60e4c0b1d0e315d600641b392790b0615f40b88b1500520b24118885f1f4a3a0c48391b11149032e3b980310f3216fc1de83310769028e0d480da8113062c5b680890f2a028c1de8545018d028e044879516da1bc405184ed27d21dcc59e80310b7e163c3df83b50b5a495459781ab07264b648958a610956245482b8fa30eb2058c914408996da1dcc0b28b3d006216fc28780cb035600c45309373011105965b683bd0f3e06a42a28a6081471dcc0b280b900620c8459e80db01be028a0b2c37702ca3ddc5af416586421dcc2818b6d02ca0dc453041658b7e05944ae8b6f000e2bac2718545019602221bbcf770d3e2d7a1b8c8111eee438c0da8b3c862734140658d1c849b0934189401d849a00720eac24d03a90d761268e70858709341ae4085849a0b0a00fc01f0109006600c8084832f09340cb42bd849a0af20d0c24d03410dae126889c869f09341a74361849a19ca1afc24d265d034e12680d283c30784042434b849a19521a3c6c301090d0e126925c80530934014433d849a486a192c24d21290c6e1268d8a861b093477842f5849a447a176ce1f01090b9e12694cc85cb093487942db849a2ce216ac24d28050b4e12683a285a3093447c42cd963a0212165c24d23d50ade1268682854f0934a2242a5849a1a12144c24d056d0a1e12688fc8503093446d427f849a4ee213dc24d261509e6126934c84ef09346ef4249849a41fa123c24d20ed091613d8084848709dc042424184f2021211ec2410109074e0e9808483b309340ec420b849a0b420efc24d05a5066e12682428327093416a4167849a1aa20a1c24d0d5505061268248826b09341234133850e0212091c27f0109046e12686a481eb0b2c04240f1847a021206dc031017200e406d879521a644c45fc8bd10f3e2ff206dc79501b6348492381a516e1036e06d8aa906b21e7c85d8acc81b71e54869842312064c1495d82e50b421e542e784ab228605fc65f81210d0e02ec3cf8d4d1a6a35a42e98d5c8177341467f8d0d0ba6344201cc031017200e42aa80bb1eee)) (q (ReplayFast.packedGroup 6 0xb6468c42698b5a1f1212fcc85162206cc64f42559a1e342c2578d40828b183c0a24221844208ca0d6cea31cb63adc14b8191077e2e720a2c0330289002607a8019181200249698c0d035a2de2126c36715ad08c630c811a83b7167c126411b8cf6046a074c4d509a60fba005c0e9001505860b081db1ba108861109034845f06c400140c99f460322110c7950ece43e210bc22106bd07be0f783d1042b40540994209859200620f7c3d102fe0cfc93c8173003205c417d82c280d701ac14440a1814227d42c541d1a04a4634469408981120c8419341c7853e06320dbca8f04622a720b4c16d11da0ae2092c7b50411048e3958aa281d303a41368269201d03a6761826b1d69032e00180b9019606cc5e840bb8bd20742048c5b70b12024204cc5a125e206142c480090b6e160c048d0150093048c5e08132801305fc21180df0b7e3e8c00485e5037e070c2f9812f0d460bfc01dd44701b5002607a82b50b4206142c4816902fe1d648988bcb25e2108c8348f7704c601249da93c123ae278417d82ff06363604a23866506820024097822f0526092ca1d943d0cd21e541b98311012202647ac902d205e3f847c7901f036e0d84363862d07aa49cc01d4099a26202645c185451871026689884231eee16fc04c821701d22f3204cd1310846168483485bf01322fe45f0832b111e2f6204cc5a120d2199421191d71eee151468e8cf706ca06947568ff308be2d4a048c4230b4241a47bb85bf03de199c10a812504aa1cdc2a2834d10c23ed468e400981ea3ddc6c08341060616848348665288e108c8eb81850b12160c89892f101be16dc2df86871782201450191d1287a1e5418880bb038e041400481ef0cce02442a282150cce07bc09282550e6e1d744838891110d002604c836100123bbc8108f911fc6401c75f90291f7a116c14f834918f500260048e8b1f723dac7dd833d1db10026337825f00120d247fe87cb1dcd097e76f87cb1fbd026679a8f1b01320d2479f41c78b4241a407a866522624bc421180df1eee16fc12f864b15be071c092829d1cd637ec7a88f1b1eba025c209845b0c163d3214ec869053a19bc1a4800906c31834307902284bf03d412f40bb8b4203d40bf812122624bc42118f770b7e12ac085825f0b4241a433284231eee192c001836101750c6e2df8374842b0c6c10a437581be036a1b0c1a517860d945fd433d88b612141568c92824b52ec0f7866704aa04941b28d1c84bf085412f8af9034a2e1218dc1ef0cce138c90b403f837e070c01f42cb8f5a4eaa128c33d04a10ade2ef8140836b1d0415b4151836a06cc0a8429d853a3dac0fa8e18853b080c0fb8e0084f70bfc398424da882093212bcc1f040607dc7034209a02a0824099820900320f2c14e832d025e09ec28f87050ba2418426681de84130cfc00c8257288e16748b8851b0a3e0d8430e82cb04121e32165c0190b760f2c14381e084af0cfc00c8d81260a0b2c2ce91710a3e0cb49e192b100322f1c18d884f04ad0d8608d81d50e8a1e2a13dccf9003209ec1b042098b12450a0c0c1a5000505460d68f77149e05b42c9873502a20d9493c8a57218e060452a8ac30a6e4c0c65c4151835a3ddc527816d24f23ddc0a88a5521b6246c46281cd035a293c0b6919b15864d3c29b8735122a433c8ba90570b26296c22c844a82a345347bb81ad149e0544827891f041229747d182c0841306b47bb8a4f14a605b4104927914b50dc62c1857704c507363b981cd10420d9e2df877301b507361988773039a16fc06d43638b56436219fc019067e0d6e33d83518696059a0c3d0990b5a44ec0c3858305cd0cfe19f825da02a0782035c06b04ba094c7e4433f8032059c1e89372867b36b412982691f4d0c8619083cc84a336b41288e8685133a2c1448eac864f02241908e94843308648e5425785d2078210cc21904ba095c73742e9865a0ba2190c26904a23a1217ac665002a032c333423794d608da175c5ad02fe4dfca06419b8b42066c8a1428da06e12d414642dd8b5649e40cdd2f102e2066a164c56103b10b1e33d834b05c90b160bf9279007a098a159c2a502fd0a9e3b0833c854b187402181d8853b1e4483e878e802b20e49e98014851f1864168428b89b241cc0c74287854a26ec14341438cf618740a1428984a23a6a143c2a5054e39140cd42858cf60d2a00ac0151d1509d621086b28017002c2008ea284b716b400e876c84131e8428641ef84b630ea01dc03b270905ae0e1816a83c34a6409141ab84c6162a069c0d3003106a600c81e080fb014403e419981ee1272099c86b0265014e2ba87088047014c0114011885a00442014197825604dc011416b8c620b720b2c7d9074905867a781612031058e20880350c02116c1ad405990ca39e402c41619f120f9c75b41459fce37da094c0af0171047e2388e0881fb02e47338d04819702e40d38002816f1cac79440b3a45e0a744498751067d02be0d9800281470bac08f83b281133f0c75382531f49007e0df8027008e11da001c0a300322cf405985a10172032c0448b7100062bac8cf814d162a028c83380af16de007c59787370166168405c85a716be14dc00c8b3d224216ac5a8858d0ae602144ae817f024248b48c3813d16922db40628db121fa2d6c9eb88bf20ae433c27b875d08be0cd457b88e52311) (q (ReplayFast.packedGroup 6 0xcc01f8e3101c2012c20a80ac807f04cc004803f0422016e16b804180120f4411d82ee807f3d0480286031d5e00cc02d4013a00a04cc00480131c6210ac11384be80273d047578033040600fc7a082031d5e0384025803300e6101c004809500263e0481e80711056120440f87d91cfe07e414540139e82080c75780e1026600241078a79055e213c7f5401183863ba475786af1ffe039c24280131c62017c80281631fea0104004822700222afa02fc0131c623ba47578fff01ce1214019809502a63e0402782ad01861fe43ec805f1fea116c055405f88620a5c70240139dd23ffc2428eaf01ce02543578013200a017c7748eaf1ffe039c0048ff508f21c4c22d842d156d017e7ff8dbf1b82185402f81f103ea01847c0405f9dd236fc6e0805f02be3e02009c6030c52080c20b842e8013002471880131dd2018c8028eaf202a3d0404a80df062e01d480a812f042a082c03ec3d100f901d610a8159042a03d40098009021e38c40319005202a04bc7748eaf012a037c05b8feb00ea01f46df821501ea40540978dc1050e0b3c2e2826880eb36fc10a80f5001238c480a812f1b82037c0098ee91d5e02540319005016e3fac143810f00ea027a05bc04b0552064466f88c6813f085407a9015025e01f60cd82ee80eb0024718807500c640140098ee91d5e025406f87850b8a402c1568071031a0dbc2408ff5080e11b426b4009842a089c10a810b1ffe01d480a812f00263ba4757809501be01f47c0805f2016027c830909f00124aec177409f842a037c0098ee91d5e025403a810b1ffe01f47c0805f2016027c36081050013085403a80131dd20f443c2820b1fd60aa4004409f8c761d64251407d842a042c7ff807500263ba44db92892016190424284a7185901d60319005202a3d0410a80131dd207c410181f71c623e0408589b72512481c7ff900b0c820c4418a8485094e3fac0cf819117cd018e80a812f042a36fc6e0809f0bba177c309807d1f02084c0f481eb002e018c125831100ea0c3c39791510cca411c2a989d305dd01f605b8e31013e184c80690151e8207d403e821500263ba475790151e8200cc04f85fb0c2a3fd405b8e3103ea02ec7ff804b01be20ac3f2903d00e6402c2038025099a048c17740bb8826116c77d945a816f02ec05b900a8177004c774821502a63e040858fff013e18548a2822b1fea3abc80a812f004a15bc05d82a91fd6093c177904d28a6199205dc45b192d02de04f86151fea3abc10a810b1ffe116c0a98f81228a004c77482ad192d027e10a822900263ba46e08dbf042a057c7c09015025e027c718810b084e3ffc05b900b094e0ab42428c9a816f070c3408631216205ac05d859a813f004c7748dc11b7e08540af8f81009e40547a08eaf012a037c0fa809f20160ab481e882f0fd21fec24780bf032206947f583cb1811027e80a8f411b8236fc10a815f1f0207d40978eaf00263ba42b790b111de360420382ef28b642943f2900d00fb207c9fc4071809e0ab44f2405f809e0ab44f5405b839e3e0201fca070fc900e620380ac8027037c0388fcb007e041c71881dd00fa00e4589862f10da09e424d904b0c4e40147f58f81040a0efc0268291002500e6805807d03de01c40998fcb007202e40e4805b1fd60a64644405b99120a544928f80807300fc03e81ef0f2a01c40ee81071f96037c6df8dc10b7e134c26685c50b8e00e4116805b1fd60a641df8c8880b702743c1878100b6162c299819500be037203ec03f00e204cc7e580df05de403c98285bf09a613541e381d11fea036c0928138807f01c404f803f0d5a0744099403f813e01c408281ef007e1f1c3e485ad0e761dbc03e84fd02fd00fe08281ef1ffe00fc05c81c91aae33fc13084b91a0900fe038810503de3ffc01f82670172072405b409f820a3ffc04f890303de1e5405c81c929ba0c4c05bc0fd019a02dc06541c9836605367bb8002813f3fd408281ef1ffe0534a6e809f019a06667bb80ca829b01c408281ef0f2a3ffc01f80df0b7e1ab401c8d810f5a066467f8d311a6a34dc271875f17b2001c0a6419980e2104c2088e31200a19941128132820b3e1c1774071820a04247ff8eaf00e20a740cc82ef25624acca2981c90cca3fd4624900483930bbca2985cf0b3e4acc9588293053e187c30a8789201a401412b906e83330a740388f411d5e04247ff81051c6207241e890050416105c1018e7f033220920e4c29d00e23d0410681051c623abc015810901be52447c081f504ee048c20382f103921f9214fc2ef05264ac495983ea84ef09dc105941307a21ef4177429d80e23d040828e311d5e00ac08480df04523ffc80284170c060e440acc20f1f0101c61068eaf02123ffc0828e311b0e090c7c08277009a177c0ac80711fea0924199800280e3056401580df082601c43f28879121a401410f82c8841b04bc0848fff020a38c410684070826105c7fa900511a60a5e0918292841b3abc7d68097025e0414718802b02123ffc06f8dbf1b820a5c14e8ff5087a116c1068f8102b2013480b8070853b042409780470c461d642a6847b07c905660ac82fb1ded0a5e09780df052e3fd43e19086852f3abc7d68097025e3ffc22d8f4d02fe182c180900c85272414177428fa562167c877828f05950a1614281e085133e64687426b85c6) (ReplayFast.packedGroup 6 0x29da105c1b322622a4a104c1c9017108162a980bc8333004453940a7814e060202dc20500b63ddc00181a50331081656381c903310516072814484030d1408a4013802609520ffc01304bd06b600981ac83f3004c57840cb8026032a051c013014507be009831283d3004c100411580260452096c013025907960098d1483a3004c5a241cf80260d620e6c01324ad0706009837e8377004c4e141b7802615120d3c013264d067e009820a8327004c0c9419980262aaa0cac013152106360098aac8303004c554417d802634320bdc0130f9105e60098d1e82ef004c60c4165802630720b1c0130f89057e00987c682b3004c1db415580262f420a9c013068104e600983b0824b004c68e410780263442082c9f50a2e075a07ece9711ad03ee2ac854e81e3004c13540a5804e05ec07880a481f314dc8ed40f382f20ea487240e78026341206ec33b1ff5035e7e187851fa102a60b383690151034e00987c5000902f60698f7700060cbc05e40d3a2623ddc09480bd802633fa05bc6f323720dcc3d286d125461f34a438121095e48746a840b38de6342486040ab80261f2400240a98d1a002204fce2b08be376a04cc013180e30441b28c088117004c04c408182fe01f6833805e80df4b1c1cc403380320bf44f381e102661d8c118400b8026006437386eb0f9205d436a800a8033004c3ca806f04660064a34873b0b521dac03e8e99006501f6009879500de51a411980190e7626748ae869700ea09bc849834705020d4c9074075802606fc0e1803280e3004c672406f802602e419d806f00e2156c7bb81a7010901c6a50801880df00643ca82ed0f2a00649c586e324be0cd48d682a500c600fa00cc013003244e40cc401982ee3ddc009806f00e200642ed80130d5e343468f823300ea140c2ac8289016633fa03ac013046640d43d3879501961bec833817f21c217bc012813d04f603140b58db080df004c05c806f046501c6009903504661e5490f801300e10066009903504661e5400c921f00e315d47bb90e1019501be2838337045d006600990350d721adc11987a704e2006202fc0c5027900660098233066e004c19d83c50466006439782210f2a032c68f83af02da1d4c3aa88bb24f20cd482185d71f25006600982330df61e545de87310aba004c3d380b90006032c0d8850720ce437c05e40138026006454f801300be07bc00c8fd9067e51041aa405f802600647ec833f03de017a033c4a901150186978806280bf405403040538bbe523a020c05325e10066196805f0032187410440198082078402f833f0032018e0be82d48083017c19f85ab0032010418e82d480830f4402081c10031010602f833f00820f4403182cf066a3ddc00c833b0376528c11b406380be0cfc02080b900c63ddc2d590e102a9018e7bb83d100be0cfc02094a301720064031927905a616242e0921f0786134417a406387a2017c19f804129460cec11b801880bf0cc480a805f025d01860de801880bf08e41e8801904b606f40dd83cb05790106174803f80660ac40f0403380665284211819880670ce40c981e08063113ca14402d8e761eb4147830a80233ddc0c04009805a00cc2d08031001236fc6e0805f00220b2c55480190f760a1c80793631f5a07340db4011802200cc0188009155a04941264011805a00fc01980310022402c004874f00c2403c020806680c31e140f787c080bf00b401f801120160ef402f874f00c21e94260900e80c300fc01880091599017e01880330b7e036c01985a1006200241658ace80b744c453a4041824a2aa2016c0311fd600240168aa9003207bc1e9832d03bd00b61de802c807f00240198031219a00fc7f5802d155100fe01f8033219a36041db892b006500fe898803385de07bc0048033007e3f2c0e482be807f004480582ef006600b47f58785001237b43e287c706521c8c55383b2805b00241df8fcb03260b5c0f88229044e083c10d90051c623e047a0862b009a00b48e38603103a0794853837d03c500ce0188009155100c601880331f9500c60188e31007e3ba4008900b0082419406b821d025d010675780fb1ffd00fe0718eae806703e4757403181e63aba008d0151e82004401881f1006638c4099804100bd00ce10181ff03ea016a018c133002204bc019803100fa00240c940338c5a18a401f4031801200c40549004806300c47188f410cda00640188e311e8239fc40e90a7104a1fa40198011025e0274016800900c23e04898926280c33abc004804d01e6020403740338e163abc7a080311c6200b40198011001236fc17787c90f8e1cec0308f81009a231c1558feb01e60bc4037840702ae137c26e80cb0b5632d2030c20f140100ce0198e31026600c6113803100bf002416b405b9f9600fe8028a3d1f0100ce7a0803f00663ffc80286030aa100ce01f80331f9600447a08a3d1f0207d400480a8807f00cc7e580110d5e002401f812f0452034c1c4403f9e8200b47ff90050c0618a4101841725bd00ce15a813280630f4417780138b7e049401840119dd23d040048eaf026604bc0088013006638c4070803f07a20bbc8079143219a049465f8066807f00240c982d7274e07c47c0903d02ca20aa019c13300260024115805a802704cc7a08009200a004c0f8820300b638c2009c0131fea40147a086031d5e)))) (q (q (ReplayFast.packedGroup 6 0x38dc19d84ff003a087c30b81df03b208d400780431a82076c6f584f31c6a434c8d0401d9c6e0cec00b8009013e002c04d8e2f003e077c11a84d521e2007200fc0090016376c139821b1be500768698d4c802f002c0c98017008a05fa00bc0172782007c0148031204a42dc30f8771003a04ba018c5ad09a2510a014c8d307e20fb401f85df0695007e9e08017003e234c1f682dd025d007e00b80090016240c002817b01a63ddc00f855909a216ac23d82df089e060c0958029037e092410f8eb8805316ac23d844f0afe16ec014812e803f011c0e64017a782186c00b88d307e20fac007804508de007c33d808e803f02f400583c3007e47e420b836b29aa005200bc01708de010200dc4a100b5005e020846b08e6186c005807502e205bc0b982d5002e45240c981d51c76007c01f4017808201d40b8817305aa0fa430d800b002e0754293803e802f010403a816f02e211cc01d83e90c36002c00b85bf006206fc0ec82631086275c00d80aa806301d40b8817305aa05bc239803b07d2002c01f835d02f6210c01840758c3611cc01d805d0209005e30d804108e600ec00b805d8b0215ec2c482a6802f01d402084730076002c08283e902e205bc00b835d108646340bd803193ae067a00bc57d0b060fa423584730062005c50f805c80eb0104239803b07d2002c03c80870ec2005c046803f037e01d2046c1c31e62098c04681d71b72370c2428d94811b36ec6e284851b2d005e34b8017003604d401f401b87fe006c3b0869707d211ac30d89f503b20154103836d020a275c10f80fd0a3e05b40af828302721e4a043c3e908d611cc30d82db06ba046c0d3817b02c619dc07d86fb020a160c0b8816f04c6210c1fc836d0fe60f0c242821880f3002c211819280eb098c08240318846077c2a985b70d2e1d8403a808700ba088c018807905aa087c01f40878a4613a413e8440808313ec0bf403b823a0012005c03b0016002409994dd00820bac0e640419eee010401d81330012002ca6e82eb008f0d0c0d9898e808300ec0cd81dc801700ec0998041008e188c048808701d21344002902500160232048c03b0266010484388d3277600ec09988d3000a00cc046c503016500ee01d825c810f045c0204077861a1982031c59f0eca001202ec5ad035500ee020867b058e00ec04d81110c360274407811b05aa11ac4fa805480770b1c020803b06b611c4237846909a202f402e86d50ec2018c02a851705cd018e6c18db7082a36f202ec0410076015c1ad86531b1201740b180630e8e05cc08f405d9b1211a4238876100b3088c17340578cf6134c1a8403b8cf6010406f80050b7e134c40781670c3200ea020c05b008203fc0fd805a80ab145c11140418162040c70d8d831b0a376c020826504a600246f98e150cf602740a08055028608b4111405588d2088c36a40499f5610547d340419c3609b46ed403d815e04ca011c189027900060bf82fb0266078433d805d002e04d4048801902fe0bec0f08041007a04ac011805100ba005c15c82ff0276145c1828091000206e402e804102fe00f428b830500920244028807702c605ec37d872d00b20dc44f9400180ae04cc03f808700023ad473980551cf9021e76a8ed11dda01560f983c103f1000602a805701ca016c03b80871e1e02343ff8001006a11548f68f52811b368c3f887d314423d7ca5a872f0f55021e98f85fb0c1a183c1f8902680ff3b747518f2f1fae038c990405d808205fc01e812b05f6078401181330cf60bcc1828767009202440288759058a021c046813d01be47c4049801900fe059c40285fb014a1afc02e815302f6001c8e881bb035a4ccc79b8f4f04023d1a02ec759008205fc01e812b05f607840118305011a021c089813300a20b140248167014a024400c8263030a15c421b8425086a145c385832300ba413c299813903821c740b0405d8eb201040bf803d02560bec0f08023060a023404391f1022604cc33d8051027a0b140248167100a1afc0f580a500fe17ec21b84ab0126037c09d8a1d00ca0244090813f02ba062c02e80b701e63a4c73a8e5f1d3607dc04c40f3a6663c947638efd006a07b205bc43f2666112202ec01903a2017405b8003036607140b240b78576000c0e2817880bb074400c81ff0a6e4d3c460880902b6000a020c05d01e21d9c048805102fe04c417d8137026607844448197051a03cc020906702a6016c00c814921fd01760bf80910262032a020c17f00ba079c0cb8319008102be30c807e809305fc0989139012206e40bf8049060204c489c80df015d012690780b70b1215f42c185ad27120122078c10d01de016a048d1430b0602dc0b985a1012102de0b9817102fe0b0c2b082a503b20adc0ee40b382f6057c39d8770805b037c06585bf005a036a057c0cb0b7e00ea04dc43d013602f2053c75921f9028e390817b0bda072a047c11b2276050202dc14d00b644e40ab80a70371016e02d8199030101fe099912503c1016e0c0808f017202bc03f818d01e220a466a833700b602cc54d407f831a05b407881cf019e06cc0a8800300fe0d8c55e407f866e335456191b9028e486449e830302da016c54b92a3016e48940908ac1017a01fc05182c0811f062c047418d831a06040e4919f01b506360ca8f770416000a078c14d031a055c0d280f12262) (ReplayFast.packedGroup 6 0x9630d846f101d008e65f8f6f0ed10076142813280373ddc065401780b6000c06381a302a900560c9801380023ddc01640078dd6234a000c17f20ce0004062801b000205fc833819720ce528489c8001018a005c0bf400182da450c89c80192942000400e8007033e004c015833502f5004e000801d005e001e000801d02fe001c0df8043048605a2003c001003a03d4003816d227206140bf90672942004c0c48016800f05b48a191390ece00548278531000e1e2c0bd8001003a14bc29094c902fe1d6483394a101460be4011810f08722192011c10b00cd004e89c816d228605fc00a919f209e14bc2988001003a419c07a81e7000e1d9c3c580230482070c09e823d004a0bcc881814f0c4a0f74009816d2992450c0944013800205b4827813f299205fc09081850b4e16348a194a10006004c2558019017203e408340138032043c03281e50a86056c403880920ae230427b80130b8500963b38015209e14c4000801d01ea001c3c5816d228644e44e9402393a6190a003c001003a00540b6819d209e14c429094c9233e05fc89c94a10f0a00942f780231d4204bc0b5827b02a5000600a816d033a413c297875909521e140008007004700540bf81bf008605a40d08242800f05b48a18015033a1d64827852f09521e140c285a72272029ca50800102fe02f4a648121003200ac07a8129000602e4073810702ee01b41704001802a05b40ce8759209e14bc2548785030a169c0bf94a12272029c586914300320004028807b03420cd40e982cd000e00f403f83c103dd005e00b812e802b05b48a19139003205fc3b3875920ce528400a93cf019a052c0b1812d268a4054018401d82da450ca50938d0001005600a805102fe007403e8112802b0054011802f0485008e0bf816d030a06fc8338022802b44e4a508027038600540974027804e02040964027a94244e40b691430032058c015801d02fe1d9c3ac9067268a017c94989cd014900760b681850b4e450c89c801902fe1d9c3ac90672942009c05e81630052042c084812d209e4a4c9a2801d006300ac09b80a48057059c0de401d80864094052801d25a900a601380bd02fe419c00080510106017c078402782da450ca508d9a801f0d3c0ac8089001e07a408a401b837e04f200bc0150279001e7d1817f0256419c01390df0a5e03241b98759018a4154049800722620cec12082450352000408980f103e2020c26b8e89060e1e1406b8eb51e8e051406e40158bca17cc351400f847e034408a400b882a01aa004d3c111a50016005819f0452002c0cf90150012006c007802b000a3b240708f15002e3cec00a81c7041e3c02004c009006a002433d9015000a367c6d08017013600a417240058016064c0048005006200d633d834b02ce11c403040318056043a002c00b008200240028455061a405400d800b001e00ac3f980e104b2005c7d3860f11e6012c056840700921844a6a40058016006c007802b202a1fcc070805b04b2005c7d3860f11e602ec1e1804b006200244f687e500e6101c02481230c2208a400284d300ed00ae0058017033e064c08482290135006e00b800b0036395c0158a3d006900ae005801b1cae005c0158035813604240c9402b801e40547318e7703ea0134004800b0036395c7988e83002e3aa430788f300563ac431682a12682078a015c61105a207540c9863121ea280a00dc01b001e012c00b8ea9202a398c30788f3001600ac01a81f1007202f420a82291d5900d680a80171d5200240078035080e1054756861121d6014c03b836b069600fa01ac05b002e3aa480a8e630c1e002400788f3017a134426a8005015a080c756872b04fd00ae8e7805a8013003c00b901511e6002c004803b0056026c0c7887d082622043f58035008a03b413a804b008201ca022ca3d033e064c73b81f101be01340394035801221f444087eb082609cc07b803504ea28f40cf8f0103e20bc201ac607008202ea015c00b005608a40cf402b802e4054004803b001e002c75e8415017a00d400b90151d7a003c004803b082a002c002802b041e067a020c1f1033d00ee75482731e7500be10d819e805700bc7548f7b1fe6064c0fe804d005602f406f810909960dbc0378ee305523fdca498fe4805f02f40c980df0212132c017874911021fac01d8ee71da607f4178403b812a0302017c02f1cae3ab473b804b03fa337403782a91d62524c753403589aa064a018c095012e3b5a007c00b001e03648fc80311c0e081c15940318062003c70a80d923f2376c0208e23008a00d417d8dea806b38d436380171c56182c30e83d5006a046401d84f308aa049c16888031c6619bc4684045801e3a648fc4041801e0bdc8fc403b802e38ac71a80df012e00d47a586948063064c005401b816a1282007c00f058e003c00b809b1b0a360c00d83250502015c018816701a611c420f40319b0a360c014c063069d006e007800b1e62006a00fc61d0daa017402c400f8016064c0058ddb001209cc6f9802903e2003c00b809f003e026c7178d871c0e36146c180df0212379404a80311c6600ec1548e2929261e1414384cd0b5a034a01dc04f002e3f4c41787fb017e030c0c8848129260c7a018c2ad05ba325a014c19f0015007e00582731be6007610f819e801f002c6ed800904e637cc00b809f1c56)) (q (ReplayFast.packedGroup 4 0x402d400f80220026004800f00b600145fd815508462f84054808a801f05340d781548017006c2df8f770016036a002c00d000a016c045801a801b3ddc005c0df002d00261048154800f06dc02d4005804e001400a80090032001c4f3861d042d001e00393890cf6050412385ad0ec2145c0504009800e4e242d685b700121d844fa82e6801316b400980052712001c33d814122e2154c2ab83b8800f00540f0861d042e001600a801d0b5a0084002844d000e11ec23e84c30011001e0108005089a16e40038761004600542d689f5006e01540b6800e800b004c02d801501de16b41758185002652e4006817102da03542c3857d0b0600a40108007000a00542d6861d0d2e009400f81d90612094400583330371002e00a87b7099e171c9b5800b017900a60108007000a004c02d80150b5a483c2c1857d0b0e0b7c00f81010611008e89c8013000e1eb4151402185d600541ab89df13ea16b430e880f2146004c0b68f77002d001e01485ad000e0d5c0114007805200848248029000e0086009805b002a16b400c803301d61dac04e81b4800f145c01485ad00420c04003818707c500860148769221a008416a4029805200540ee861d0b5a203c39f9328805300540ba8019000a0c24009805b209202f40348f770109009e00a82eb0265) (q (ReplayFast.packedGroup 1 0x2c6c08005001204940bc800d000e00442d092f100e100463ca85a122e2173c98282050022004c083817d0536039a009c4d300b50046266805a8003) (ReplayFast.packedGroup 0 0x600040024003800a3ddc00181b1019d00167bb80cb001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32546 : (runProg 6 (evenMask 217) (s32546,get4 s32546 0) p32546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h87 h90 h92 h94 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32546 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R Z7784 u94 94),(R u1 Z4 1)⟩,⟨Z1002,Z4584,Z1002,Z1002⟩,⟨(R u107 Z1827 107),Z5311,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),Z6793,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z185,Z3641,Z185,Z185⟩,⟨(R Z1143 u94 94),Z4805,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1996,(R Z5540 u87 87),Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R Z6960 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3864,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u90 Z1353 90),Z4958,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2203,Z5758,Z2203,Z2203⟩,⟨(R u107 Z3037 107),(R Z7402 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4244,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1579,Z5203,Z1579,Z1579⟩,⟨(R u109 Z2323 109),Z5872,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3241,(R Z7535 u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z7824,(R u65 Z29 65)⟩,⟨(R u92 Z1029 92),(R (R Z4660 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1866,Z5385,Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z6828,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3712,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1161,Z4860,Z1161,Z1161⟩,⟨Z2043,(R (R (R Z5573 u56 56) u87 87) u120 120),Z2043,Z2043⟩,⟨Z2780,(R Z6980 u70 70),Z2780,Z2780⟩⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,⟨(R u92 (R u90 Z1442 90) 92),Z4997,(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u107 Z2230 107),(R (R Z5785 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3089,Z7422,Z3089,Z3089⟩⟩,⟨⟨Z776,Z4336,Z776,Z776⟩,⟨Z1602,(R Z5230 u87 87),Z1602,Z1602⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6316 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3274,(R Z7579 u94 94),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,(R (R Z4715 u56 56) u120 120),Z1078,Z1078⟩,⟨Z1888,(R Z5420 u87 87),Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z6869,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z322,Z3760,Z322,Z322⟩,⟨Z1218,Z4888,Z1218,Z1218⟩,⟨(R Z2072 u56 56),Z5662,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7032 u70 70),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4056,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1464 92),Z5019,(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u43 Z2248 43),(R (R Z5824 u56 56) u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3141 109),(R Z7457 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4400 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1639 16),Z5263,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u16 Z2455 16),(R Z6588 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R Z3312 u120 120),Z7629,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,(R (R Z4747 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1964,Z5501,Z1964,Z1964⟩,⟨(R Z2677 u120 120),(R Z6935 u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z354,Z3816,Z354,Z354⟩,⟨(R Z1278 u26 26),Z4927,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5704 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2984,(R Z7137 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4108 u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1517 u94 94),Z5044,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2297 45),(R (R Z5849 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3186,Z7485,Z3186,Z3186⟩⟩,⟨⟨Z957,Z4524,Z957,Z957⟩,⟨Z1753,(R (R Z5288 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2508 113),(R Z6730 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,Z7723,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R Z7790 u94 94),(R u1 Z12 1)⟩,⟨(R u92 Z1017 92),Z4600,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1840,(R Z5330 u87 87),Z1840,Z1840⟩,⟨(R u49 Z2529 49),Z6800,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z189,Z3656,Z189,Z189⟩,⟨Z1149,Z4810,Z1149,Z1149⟩,⟨Z2015,(R (R (R Z5547 u56 56) u87 87) u120 120),Z2015,Z2015⟩,⟨Z2742,(R Z6965 u70 70),Z2742,Z2742⟩⟩,⟨⟨Z389,Z3874,Z389,Z389⟩,⟨(R Z1382 u28 28),(R (R Z4962 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2211 43),Z5767,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3047,Z7406,Z3047,Z3047⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R Z4260 u87 87),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1583,Z5211,Z1583,Z1583⟩,⟨(R u109 Z2327 109),(R Z6044 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3255,Z7545,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z7834,Z35⟩,⟨(R u92 Z1033 92),(R (R Z4680 u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1875,(R (R Z5393 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u49 Z2576 49),(R Z6848 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3718,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1165,(R (R Z4864 u56 56) u120 120),Z1165,Z1165⟩,⟨Z2048,(R Z5579 u87 87),Z2048,Z2048⟩,⟨(R Z2784 u120 120),(R (R Z7002 u70 70) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4008,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u92 Z1448 92),Z5001,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2235 107),(R (R Z5792 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u92 Z3094 92),Z7430,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4355 u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1610,Z5247,Z1610,Z1610⟩,⟨(R u109 Z2363 109),Z6372,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3283,(R Z7599 u94 94),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨Z1093,Z4724,Z1093,Z1093⟩,⟨(R u45 Z1898 45),Z5459,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2648,Z6873,Z2648,Z2648⟩⟩,⟨⟨Z331,Z3765,Z331,Z331⟩,⟨Z1238,Z4896,Z1238,Z1238⟩,⟨Z2080,(R (R Z5676 u56 56) u120 120),Z2080,Z2080⟩,⟨(R u113 Z2921 113),(R Z7073 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4068 u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1471,(R (R Z5025 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z5830,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3150 109),Z7461,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z904 u26 26),(R Z4414 u87 87),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1647 u28 28),Z5269,(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨Z2482,(R Z6598 u94 94),Z2482,Z2482⟩,⟨(R Z3316 u120 120),(R Z7655 u94 94),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z159,Z3602,Z159,Z159⟩,⟨Z1109,Z4772,Z1109,Z1109⟩,⟨Z1972,(R (R Z5505 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2681,(R Z6940 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z358 16),Z3825,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u90 Z1284 90),Z4932,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5721 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2990 90),(R Z7141 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z618,Z4194,Z618,Z618⟩,⟨Z1534,Z5049,Z1534,Z1534⟩,⟨(R u45 Z2307 45),(R (R Z5857 u56 56) u120 120),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3206 u94 94),Z7494,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4540 u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1770,Z5298,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6747,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R Z7771 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7795 u94 94),(R u65 Z21 65)⟩,⟨Z1021,Z4628,Z1021,Z1021⟩,⟨Z1849,(R Z5338 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z6805,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z193,Z3680,Z193,Z193⟩,⟨Z1153,Z4839,Z1153,Z1153⟩,⟨Z2021,(R Z5554 u87 87),Z2021,Z2021⟩,⟨(R Z2757 u56 56),(R Z6970 u70 70),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z402 u70 70),Z3880,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u92 Z1391 92),(R Z4973 u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2217 43),(R (R Z5775 u56 56) u120 120),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3073,Z7411,Z3073,Z3073⟩⟩,⟨⟨(R u16 Z732 16),Z4294,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1587,(R (R Z5218 u56 56) u120 120),Z1587,Z1587⟩,⟨(R u45 Z2331 45),(R (R Z6068 u70 70) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3262,Z7558,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7848,(R u1 Z40 1)⟩,⟨Z1044,(R (R Z4696 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1879,(R (R Z5404 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z6852 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3733,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1170,Z4868,Z1170,Z1170⟩,⟨Z2053,(R (R (R Z5583 u56 56) u87 87) u120 120),Z2053,Z2053⟩,⟨Z2807,(R (R Z7006 u70 70) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4016,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5011,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u107 Z2240 107),(R (R Z5803 u56 56) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3099,(R Z7435 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z795 16),Z4366,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1619 u87 87),(R (R Z5254 u56 56) u120 120),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6460 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3296,(R Z7604 u94 94),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1097,Z4736,Z1097,Z1097⟩,⟨(R u109 Z1931 109),(R (R Z5477 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,Z6883,Z2662,Z2662⟩⟩,⟨⟨Z344,Z3774,Z344,Z344⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z4900 u56 56) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2088,(R (R Z5689 u56 56) u120 120),Z2088,Z2088⟩,⟨Z2958,Z7081,Z2958,Z2958⟩⟩,⟨⟨(R u107 Z557 107),Z4088,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1504,(R (R Z5032 u56 56) u120 120),Z1504,Z1504⟩,⟨(R u107 Z2272 107),(R (R Z5834 u56 56) u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3169,Z7469,Z3169,Z3169⟩⟩,⟨⟨(R Z908 u26 26),Z4484,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u92 Z1669 92),(R (R Z5273 u56 56) u120 120),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R Z2486 u80 80),Z6626,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3321,(R Z7659 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z163,Z3615,Z163,Z163⟩,⟨Z1113,Z4779,Z1113,Z1113⟩,⟨Z1983,(R Z5521 u87 87),Z1983,Z1983⟩,⟨(R u49 Z2699 49),(R Z6944 u70 70),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z363,Z3848,Z363,Z363⟩,⟨(R u92 (R u90 Z1335 90) 92),Z4942,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨Z2173,(R (R Z5739 u56 56) u120 120),Z2173,Z2173⟩,⟨(R u43 Z3005 43),Z7170,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4216,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5053 u56 56) u120 120),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2314 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3210 u94 94),Z7507,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z989,Z4560,Z989,Z989⟩,⟨Z1781,(R (R Z5303 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2516 113),Z6781,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3375,(R Z7776 u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7811,(R u65 Z25 65)⟩,⟨Z1025,Z4644,Z1025,Z1025⟩,⟨Z1858,(R (R Z5378 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z6813,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3690,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1157,Z4854,Z1157,Z1157⟩,⟨Z2029,(R Z5563 u87 87),Z2029,Z2029⟩,⟨Z2769,(R Z6976 u70 70),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R Z4977 u87 87),Z1397,Z1397⟩,⟨(R u43 Z2225 43),Z5781,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3077 u28 28),Z7417,(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨(R Z772 u80 80),Z4322,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1591,(R Z5223 u87 87),Z1591,Z1591⟩,⟨(R u45 Z2337 45),Z6140,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3267,Z7571,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R (R Z4710 u56 56) u120 120),Z1067,Z1067⟩,⟨Z1884,(R (R Z5412 u56 56) u120 120),Z1884,Z1884⟩,⟨(R u113 Z2612 113),Z6857,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z309,Z3741,Z309,Z309⟩,⟨Z1204,Z4878,Z1204,Z1204⟩,⟨Z2060,Z5653,Z2060,Z2060⟩,⟨Z2830,(R Z7021 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z503 78),Z4040,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u92 Z1456 92),Z5015,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2244 43),(R (R Z5813 u56 56) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3121 45),(R Z7453 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4384 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1623 u87 87),Z5258,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6578 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3303,Z7613,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,Z4741,Z1101,Z1101⟩,⟨Z1955,Z5491,Z1955,Z1955⟩,⟨Z2670,(R Z6897 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R Z350 u87 87),Z3799,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1253 u120 120),Z4921,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2098 u120 120),Z5699,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2973,Z7102,Z2973,Z2973⟩⟩,⟨⟨(R u16 Z576 16),Z4104,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1513 u94 94),Z5037,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2276 107),(R (R Z5839 u56 56) u120 120),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3179,Z7479,Z3179,Z3179⟩⟩,⟨⟨Z932,(R (R Z4500 u56 56) u120 120),Z932,Z932⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5281 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),(R Z6719 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3326,(R Z7701 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z177,Z3633,Z177,Z177⟩,⟨Z1125,(R Z4785 u87 87),Z1125,Z1125⟩,⟨(R Z1992 u70 70),(R Z5532 u87 87),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2713 113),(R Z6953 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3860,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u90 Z1342 90),Z4949,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2178,(R (R Z5748 u56 56) u120 120),Z2178,Z2178⟩,⟨(R u107 Z3028 107),(R Z7264 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4234,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1575,(R Z5194 u87 87),Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z5868,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3234,(R Z7531 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z995,(R (R Z4574 u56 56) u120 120),Z995,Z995⟩,⟨(R u43 Z1793 43),(R (R Z5307 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2521 113),Z6787,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3384,(R Z7780 u94 94),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R Z7786 u94 94),(R u1 Z5 1)⟩,⟨Z1005,Z4588,Z1005,Z1005⟩,⟨(R u107 Z1828 107),Z5312,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),Z6794,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z186,Z3652,Z186,Z186⟩,⟨(R (R Z1145 u70 70) u94 94),Z4806,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2003,(R Z5541 u87 87),Z2003,Z2003⟩,⟨(R u113 Z2725 113),(R (R Z6962 u70 70) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,⟨Z1360,Z4959,Z1360,Z1360⟩,⟨Z2204,Z5763,Z2204,Z2204⟩,⟨(R u107 Z3041 107),Z7403,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4246,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1580,(R (R Z5204 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u109 Z2324 109),(R Z5994 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3244,(R Z7536 u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z7825,(R u65 Z30 65)⟩,⟨(R u92 Z1030 92),Z4674,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1869,(R (R Z5386 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R Z6830 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3713,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1162,Z4861,Z1162,Z1162⟩,⟨Z2044,(R Z5576 u87 87),Z2044,Z2044⟩,⟨(R Z2781 u120 120),(R Z6981 u70 70),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z463,Z3984,Z463,Z463⟩,⟨(R u92 (R u90 Z1443 90) 92),(R (R Z4998 u56 56) u120 120),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u107 Z2232 107),Z5786,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u92 Z3091 92),(R Z7425 u94 94),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u16 Z782 16),Z4340,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1604,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1604,Z1604⟩,⟨(R u109 Z2360 109),Z6346,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3276,Z7584,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1089 u87 87),(R (R Z4716 u56 56) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1889,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1889,Z1889⟩,⟨Z2626,Z6870,Z2626,Z2626⟩⟩,⟨⟨Z323,Z3761,Z323,Z323⟩,⟨Z1222,(R (R Z4890 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2076,Z5664,Z2076,Z2076⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7033 u70 70),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4060,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1466,Z5020,Z1466,Z1466⟩,⟨(R u43 Z2249 43),Z5827,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),(R Z7458 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4404 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1640,(R (R Z5264 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2456,(R Z6590 u94 94),Z2456,Z2456⟩,⟨Z3313,(R Z7652 u94 94),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3595,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1106,Z4748,Z1106,Z1106⟩,⟨Z1967,Z5502,Z1967,Z1967⟩,⟨Z2678,(R (R Z6937 u70 70) u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u16 Z355 16),Z3817,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1279 u26 26),Z4928,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5712,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u90 Z2985 90),(R Z7138 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u92 Z605 92),Z4112,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1521,Z5046,Z1521,Z1521⟩,⟨(R u45 Z2299 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3195,Z7488,Z3195,Z3195⟩⟩,⟨⟨Z959,Z4532,Z959,Z959⟩,⟨Z1754,Z5289,Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z6736,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,Z7724,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,(R Z7791 u94 94),(R u1 Z18 1)⟩,⟨Z1018,(R (R Z4608 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1841,(R Z5334 u87 87),Z1841,Z1841⟩,⟨(R u49 Z2530 49),Z6801,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z190,Z3671,Z190,Z190⟩,⟨Z1150,Z4812,Z1150,Z1150⟩,⟨Z2017,(R Z5548 u87 87),Z2017,Z2017⟩,⟨Z2751,(R Z6966 u70 70),Z2751,Z2751⟩⟩,⟨⟨Z398,Z3875,Z398,Z398⟩,⟨(R Z1383 u28 28),Z4963,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2212 43),Z5768,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3052,Z7408,Z3052,Z3052⟩⟩,⟨⟨Z724,Z4266,Z724,Z724⟩,⟨Z1584,Z5213,Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R Z6052 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3258,Z7547,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z7842,(R u1 Z36 1)⟩,⟨Z1034,Z4688,Z1034,Z1034⟩,⟨Z1876,Z5396,Z1876,Z1876⟩,⟨(R u49 Z2579 49),(R Z6849 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3719,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1166,Z4865,Z1166,Z1166⟩,⟨Z2049,(R Z5580 u87 87),Z2049,Z2049⟩,⟨Z2785,(R (R Z7003 u70 70) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4009,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u92 Z1449 92),Z5002,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2236 107),Z5795,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u92 Z3096 92),Z7431,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4356 u56 56) u120 120),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1611,Z5248,Z1611,Z1611⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6404,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3291,(R Z7600 u94 94),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3551,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1094 u87 87),Z4728,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1899 45),(R (R Z5460 u56 56) u120 120),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2649 u56 56),Z6875,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z333,Z3769,Z333,Z333⟩,⟨Z1239,Z4897,Z1239,Z1239⟩,⟨Z2082,Z5682,Z2082,Z2082⟩,⟨Z2942,Z7074,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),Z4076,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,Z5026,Z1477,Z1477⟩,⟨(R u107 Z2269 107),Z5831,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3151 109),Z7462,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4416 u87 87),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u92 Z1656 92),Z5270,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R Z2483 u80 80),(R Z6599 u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3317,(R Z7656 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,Z3604,Z160,Z160⟩,⟨Z1110,Z4773,Z1110,Z1110⟩,⟨Z1975,Z5506,Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R Z6941 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,Z3830,Z359,Z359⟩,⟨(R u90 Z1286 90),(R (R Z4933 u56 56) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5728 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2991 90),(R Z7142 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u45 Z634 45),Z4196,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5050,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2309 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3207 u94 94),Z7496,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z985 u87 87),Z4548,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1778,(R (R Z5299 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R Z6755 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R Z7772 u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7796 u94 94),(R u65 Z22 65)⟩,⟨Z1022,Z4632,Z1022,Z1022⟩,⟨Z1850,(R (R Z5359 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z6806,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3682,Z194,Z194⟩,⟨Z1154,Z4844,Z1154,Z1154⟩,⟨Z2025,(R Z5559 u87 87),Z2025,Z2025⟩,⟨Z2759,(R (R Z6973 u70 70) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3881,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u92 Z1392 92),(R Z4974 u87 87),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2222 43),Z5776,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3074 u28 28),Z7412,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨Z750,Z4296,Z750,Z750⟩,⟨Z1588,Z5219,Z1588,Z1588⟩,⟨(R u45 Z2332 45),Z6124,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3263,Z7562,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7851,(R u1 Z41 1)⟩,⟨Z1063,Z4700,Z1063,Z1063⟩,⟨Z1880,(R (R Z5408 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2603 113),(R Z6853 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3735,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1172,(R (R Z4872 u56 56) u120 120),Z1172,Z1172⟩,⟨Z2054,(R Z5584 u87 87),Z2054,Z2054⟩,⟨(R Z2809 u56 56),(R (R Z7007 u70 70) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),Z4032,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u92 (R u90 Z1453 90) 92),Z5012,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u107 Z2241 107),(R (R Z5807 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3105,Z7436,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z796 16),Z4368,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1620 u87 87),Z5255,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6464,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3297,Z7607,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1098,(R Z4737 u87 87),Z1098,Z1098⟩,⟨Z1939,(R (R Z5484 u56 56) u120 120),Z1939,Z1939⟩,⟨Z2663,(R Z6886 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R Z347 u87 87),Z3793,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1250 u87 87) u120 120),Z4901,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2090,Z5693,Z2090,Z2090⟩,⟨Z2960,(R Z7086 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z558 107),Z4092,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,Z5033,Z1506,Z1506⟩,⟨(R u107 Z2273 107),Z5836,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3171,Z7473,Z3171,Z3171⟩⟩,⟨⟨(R u90 Z920 90),Z4492,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5274,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2490 49),Z6628,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3322,Z7661,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z164,Z3616,Z164,Z164⟩,⟨Z1114,(R (R Z4780 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1986,(R Z5522 u87 87),Z1986,Z1986⟩,⟨(R u49 Z2700 49),(R Z6945 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3854,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z4946,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨Z2175,(R (R Z5743 u56 56) u120 120),Z2175,Z2175⟩,⟨(R u43 Z3009 43),Z7196,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4220,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,Z5054,Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3211,Z7510,Z3211,Z3211⟩⟩,⟨⟨Z990,Z4568,Z990,Z990⟩,⟨Z1782,Z5304,Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z6784 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3378,(R Z7777 u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z7813,(R u65 Z26 65)⟩,⟨(R u92 Z1026 92),Z4646,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1859,Z5379,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z6820 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3707,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1158,(R (R Z4855 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2032,(R (R (R Z5568 u56 56) u87 87) u120 120),Z2032,Z2032⟩,⟨Z2777,(R Z6977 u70 70),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z4991,Z1403,Z1403⟩,⟨(R u107 Z2226 107),Z5782,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3078 u28 28),Z7418,(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨(R Z773 u80 80),Z4324,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1592,(R Z5224 u87 87),Z1592,Z1592⟩,⟨(R u109 Z2356 109),Z6160,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3268,Z7573,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1068,(R (R Z4712 u56 56) u120 120),Z1068,Z1068⟩,⟨Z1885,(R (R Z5413 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z310,Z3756,Z310,Z310⟩,⟨Z1206,(R (R Z4879 u56 56) u120 120),Z1206,Z1206⟩,⟨Z2062,Z5655,Z2062,Z2062⟩,⟨(R Z2834 u120 120),(R Z7023 u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4044,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u92 Z1457 92),Z5016,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u43 Z2245 43),(R (R Z5819 u56 56) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3134 109),(R Z7454 u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4388 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1624 u87 87),Z5259,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6580 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3306,Z7618,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3577,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1102,Z4743,Z1102,Z1102⟩,⟨Z1956,(R (R Z5495 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2674,(R Z6900 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R Z351 u87 87),Z3800,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,Z4922,Z1254,Z1254⟩,⟨(R Z2099 u120 120),Z5701,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u90 Z2976 90),(R Z7109 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4105 u56 56) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1514 u94 94),(R (R Z5038 u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z5843 u56 56) u120 120),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3181,Z7480,Z3181,Z3181⟩⟩,⟨⟨Z936,Z4512,Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5282,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6722 u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R Z7704 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z179,Z3635,Z179,Z179⟩,⟨Z1128,(R (R Z4795 u56 56) u120 120),Z1128,Z1128⟩,⟨(R Z1993 u70 70),(R Z5534 u87 87),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2714 113),(R Z6957 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3861,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z4954,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨Z2179,(R (R Z5749 u56 56) u120 120),Z2179,Z2179⟩,⟨(R u107 Z3031 107),Z7398,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4236,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1576,Z5198,Z1576,Z1576⟩,⟨(R u109 Z2320 109),(R (R Z5869 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3235,(R Z7532 u94 94),Z3235,Z3235⟩⟩,⟨⟨Z996,(R (R Z4575 u56 56) u120 120),Z996,Z996⟩,⟨(R u107 Z1815 107),(R (R Z5308 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,Z6788,Z2522,Z2522⟩,⟨Z3388,(R Z7781 u94 94),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R Z7787 u94 94),(R u1 Z8 1)⟩,⟨Z1008,Z4592,Z1008,Z1008⟩,⟨(R u107 Z1830 107),(R (R Z5323 u56 56) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2527 49),Z6795,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z187,Z3653,Z187,Z187⟩,⟨(R (R Z1146 u70 70) u94 94),Z4808,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2006,(R Z5545 u87 87),Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R Z6963 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,Z3868,Z385,Z385⟩,⟨Z1371,Z4960,Z1371,Z1371⟩,⟨Z2205,(R (R Z5764 u56 56) u120 120),Z2205,Z2205⟩,⟨(R u107 Z3042 107),Z7404,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4248,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1581,Z5205,Z1581,Z1581⟩,⟨(R u109 Z2325 109),(R Z5996 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3246,(R Z7538 u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7826,(R u65 Z32 65)⟩,⟨Z1031,Z4676,Z1031,Z1031⟩,⟨Z1870,Z5387,Z1870,Z1870⟩,⟨Z2574,Z6833,Z2574,Z2574⟩⟩,⟨⟨(R Z244 u70 70),Z3715,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1163,Z4862,Z1163,Z1163⟩,⟨Z2046,(R (R (R Z5577 u56 56) u87 87) u120 120),Z2046,Z2046⟩,⟨(R Z2782 u120 120),(R (R Z6983 u70 70) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z474,Z3988,Z474,Z474⟩,⟨(R u92 Z1445 92),Z4999,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2233 107),Z5787,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3092,Z7427,Z3092,Z3092⟩⟩,⟨⟨(R u16 Z783 16),Z4352,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1605,(R Z5232 u87 87),Z1605,Z1605⟩,⟨(R u109 Z2361 109),Z6356,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3277,(R Z7597 u94 94),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1090 u87 87),(R (R Z4718 u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1890,Z5446,Z1890,Z1890⟩,⟨Z2628,Z6871,Z2628,Z2628⟩⟩,⟨⟨Z328,Z3762,Z328,Z328⟩,⟨(R Z1223 u56 56),(R (R Z4894 u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2077,(R (R Z5668 u56 56) u120 120),Z2077,Z2077⟩,⟨(R Z2839 u87 87),Z7068,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4062,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1467,Z5023,Z1467,Z1467⟩,⟨(R u43 Z2250 43),(R (R Z5828 u56 56) u120 120),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3145 109),(R Z7459 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1641 16),Z5267,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨Z2475,(R Z6592 u94 94),Z2475,Z2475⟩,⟨(R Z3314 u120 120),(R Z7653 u94 94),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z141,Z3598,Z141,Z141⟩,⟨Z1107,Z4749,Z1107,Z1107⟩,⟨Z1969,(R (R Z5503 u56 56) u120 120),Z1969,Z1969⟩,⟨(R Z2679 u120 120),(R Z6938 u70 70),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z356,Z3818,Z356,Z356⟩,⟨(R u90 Z1281 90),Z4929,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5713 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2987 90),(R Z7139 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u92 Z607 92),Z4116,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1523,(R (R Z5047 u56 56) u120 120),Z1523,Z1523⟩,⟨(R u45 Z2300 45),Z5854,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3198,(R Z7492 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z960,Z4536,Z960,Z960⟩,⟨Z1755,Z5291,Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z6739 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R Z7769 u94 94),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R Z7792 u94 94),(R u65 Z19 65)⟩,⟨Z1019,Z4616,Z1019,Z1019⟩,⟨Z1843,(R Z5335 u87 87),Z1843,Z1843⟩,⟨(R u49 Z2531 49),Z6803,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z191,Z3675,Z191,Z191⟩,⟨Z1151,(R (R (R Z4822 u56 56) u87 87) u120 120),Z1151,Z1151⟩,⟨Z2018,(R Z5549 u87 87),Z2018,Z2018⟩,⟨Z2754,(R Z6967 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3876,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1385 u28 28),Z4964,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2213 43),(R (R Z5770 u56 56) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3053,Z7409,Z3053,Z3053⟩⟩,⟨⟨(R u16 Z729 16),Z4268,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1585,Z5214,Z1585,Z1585⟩,⟨Z2329,(R Z6056 u70 70),Z2329,Z2329⟩,⟨Z3260,Z7552,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z7843,(R u1 Z38 1)⟩,⟨(R u92 Z1035 92),Z4692,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1877,(R (R Z5399 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u49 Z2588 49),(R Z6850 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z270,Z3721,Z270,Z270⟩,⟨Z1167,Z4866,Z1167,Z1167⟩,⟨Z2050,(R (R (R Z5581 u56 56) u87 87) u120 120),Z2050,Z2050⟩,⟨(R Z2786 u120 120),(R (R Z7004 u70 70) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u78 Z492 78),Z4011,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u92 (R u90 Z1450 90) 92),Z5007,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u107 Z2238 107),(R (R Z5798 u56 56) u120 120),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u92 Z3097 92),Z7432,(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨(R u16 Z787 16),Z4358,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1614,Z5252,Z1614,Z1614⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6416 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3293,(R Z7601 u94 94),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z4732,Z1095,Z1095⟩,⟨(R u109 Z1918 109),Z5463,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2650 u56 56),Z6876,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z335,Z3771,Z335,Z335⟩,⟨Z1241,(R (R Z4898 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2084,(R (R Z5683 u56 56) u120 120),Z2084,Z2084⟩,⟨Z2946,Z7077,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),Z4080,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1490,Z5030,Z1490,Z1490⟩,⟨(R u107 Z2270 107),(R (R Z5832 u56 56) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3153,Z7463,Z3153,Z3153⟩⟩,⟨⟨Z906,Z4470,Z906,Z906⟩,⟨(R u92 Z1658 92),Z5271,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R Z2484 u80 80),(R Z6600 u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3318,(R Z7657 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨Z1111,Z4774,Z1111,Z1111⟩,⟨Z1980,Z5507,Z1980,Z1980⟩,⟨(R u49 Z2688 49),(R Z6942 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z360,Z3842,Z360,Z360⟩,⟨(R u90 Z1287 90),Z4934,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2155,Z5731,Z2155,Z2155⟩,⟨(R u90 Z2992 90),(R Z7144 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4212,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1541 u26 26),(R (R Z5051 u56 56) u120 120),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2312 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3208 u94 94),(R Z7503 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z986,Z4552,Z986,Z986⟩,⟨Z1779,Z5300,Z1779,Z1779⟩,⟨(R u113 Z2514 113),Z6758,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3372,(R Z7773 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7798,(R u65 Z23 65)⟩,⟨(R u92 Z1023 92),(R (R Z4634 u56 56) u120 120),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1853,(R (R Z5369 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z6809 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3683,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1155,(R (R Z4845 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2026,(R Z5561 u87 87),Z2026,Z2026⟩,⟨(R Z2760 u56 56),(R Z6974 u70 70),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z404 u80 80),Z3882,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u92 Z1394 92),(R (R (R Z4975 u56 56) u87 87) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2223 43),(R (R Z5779 u56 56) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3075 u28 28),(R Z7414 u94 94),(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨Z764,(R (R Z4298 u56 56) u120 120),Z764,Z764⟩,⟨Z1589,Z5220,Z1589,Z1589⟩,⟨(R u45 Z2334 45),(R Z6134 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3264,(R Z7569 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,Z7852,(R u1 Z42 1)⟩,⟨Z1064,Z4704,Z1064,Z1064⟩,⟨Z1881,Z5410,Z1881,Z1881⟩,⟨(R u113 Z2604 113),(R Z6854 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3737,Z300,Z300⟩,⟨Z1201,Z4873,Z1201,Z1201⟩,⟨Z2056,(R Z5585 u87 87),Z2056,Z2056⟩,⟨(R Z2810 u56 56),(R (R Z7008 u70 70) u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4034 u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1454 90) 92),Z5013,(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨Z2242,(R (R Z5811 u56 56) u120 120),Z2242,Z2242⟩,⟨(R u45 Z3108 45),Z7439,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4378 u87 87),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1621,Z5256,Z1621,Z1621⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6484,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3300,Z7608,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1099,Z4739,Z1099,Z1099⟩,⟨Z1943,Z5485,Z1943,Z1943⟩,⟨Z2664,(R Z6889 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z348,Z3794,Z348,Z348⟩,⟨(R (R Z1251 u87 87) u120 120),Z4902,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2093,(R (R Z5694 u56 56) u120 120),Z2093,Z2093⟩,⟨(R Z2971 u26 26),Z7094,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z559,Z4100,Z559,Z559⟩,⟨Z1507,Z5034,Z1507,Z1507⟩,⟨(R u107 Z2274 107),Z5837,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3173,Z7474,Z3173,Z3173⟩⟩,⟨⟨(R u90 Z926 90),Z4496,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5275,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),(R Z6713 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3324,Z7684,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z173,Z3620,Z173,Z173⟩,⟨Z1115,Z4781,Z1115,Z1115⟩,⟨Z1990,(R Z5527 u87 87),Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R Z6947 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z3858,Z365,Z365⟩,⟨(R u92 (R u90 Z1337 90) 92),Z4947,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨Z2176,Z5746,Z2176,Z2176⟩,⟨(R u43 Z3011 43),(R Z7259 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4224,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,Z5055,Z1573,Z1573⟩,⟨(R u109 Z2316 109),Z5866,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3220,Z7511,Z3220,Z3220⟩⟩,⟨⟨Z992,Z4572,Z992,Z992⟩,⟨(R u43 Z1789 43),Z5305,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z6785,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3380,(R Z7778 u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,Z7818,(R u65 Z27 65)⟩,⟨Z1027,Z4648,Z1027,Z1027⟩,⟨Z1862,Z5380,Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6823,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1159,Z4858,Z1159,Z1159⟩,⟨Z2038,(R Z5569 u87 87),Z2038,Z2038⟩,⟨Z2778,(R Z6978 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1440 90) 92),Z4994,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u107 Z2228 107),(R (R Z5783 u56 56) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u92 Z3085 92),Z7419,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R Z774 u80 80),Z4326,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1599,(R Z5225 u87 87),Z1599,Z1599⟩,⟨(R u109 Z2357 109),Z6304,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3270,Z7574,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R (R Z4713 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1886,(R (R Z5414 u56 56) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z6864,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z3758,Z320,Z320⟩,⟨Z1207,Z4882,Z1207,Z1207⟩,⟨Z2064,Z5658,Z2064,Z2064⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7027 u70 70),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u90 Z505 90),Z4046,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 Z1458 92),(R (R Z5017 u56 56) u120 120),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u43 Z2246 43),Z5822,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3137 109),(R Z7455 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4392 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,Z5260,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6582 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3309,Z7624,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1103,Z4744,Z1103,Z1103⟩,⟨Z1959,(R (R Z5499 u56 56) u120 120),Z1959,Z1959⟩,⟨(R Z2675 u120 120),(R Z6933 u70 70),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z352 u87 87),Z3810,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1275 u26 26),Z4925,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2100 u120 120),(R (R Z5702 u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u90 Z2979 90),Z7117,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z593,(R (R Z4106 u56 56) u120 120),Z593,Z593⟩,⟨(R Z1515 u94 94),Z5042,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2278 107),(R (R Z5847 u56 56) u120 120),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3182,Z7481,Z3182,Z3182⟩⟩,⟨⟨Z941,Z4516,Z941,Z941⟩,⟨Z1731,Z5284,Z1731,Z1731⟩,⟨(R u113 Z2506 113),(R Z6724 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,Z7708,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z180,Z3637,Z180,Z180⟩,⟨Z1134,Z4801,Z1134,Z1134⟩,⟨(R Z1994 u70 70),(R Z5537 u87 87),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2718 113),(R Z6958 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z369,Z3862,Z369,Z369⟩,⟨(R u92 (R u90 Z1348 90) 92),Z4955,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨Z2201,Z5756,Z2201,Z2201⟩,⟨(R u107 Z3033 107),Z7399,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4238 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1577,Z5199,Z1577,Z1577⟩,⟨(R u109 Z2321 109),(R (R Z5870 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3236,(R Z7533 u94 94),Z3236,Z3236⟩⟩,⟨⟨Z999,(R (R Z4576 u56 56) u120 120),Z999,Z999⟩,⟨(R u107 Z1818 107),(R (R Z5309 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),Z6790,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3390,(R Z7782 u94 94),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R Z7788 u94 94),(R u1 Z11 1)⟩,⟨Z1016,Z4596,Z1016,Z1016⟩,⟨Z1837,(R Z5329 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z6797 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z188,Z3654,Z188,Z188⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R Z4809 u56 56) u120 120),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2012,(R Z5546 u87 87),Z2012,Z2012⟩,⟨Z2734,(R Z6964 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z386,Z3873,Z386,Z386⟩,⟨(R Z1381 u28 28),Z4961,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2206,Z5765,Z2206,Z2206⟩,⟨(R u107 Z3044 107),Z7405,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4252,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1582,Z5210,Z1582,Z1582⟩,⟨(R u109 Z2326 109),Z6006,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3252,Z7540,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7832,(R u65 Z34 65)⟩,⟨(R u92 Z1032 92),(R (R Z4678 u56 56) u120 120),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1873,Z5392,Z1873,Z1873⟩,⟨Z2575,Z6834,Z2575,Z2575⟩⟩,⟨⟨Z263,Z3716,Z263,Z263⟩,⟨Z1164,Z4863,Z1164,Z1164⟩,⟨Z2047,(R Z5578 u87 87),Z2047,Z2047⟩,⟨(R Z2783 u120 120),(R (R Z7001 u70 70) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4004,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u92 Z1446 92),Z5000,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 Z2234 107),Z5788,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u92 Z3093 92),Z7429,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4354 u56 56) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1608,(R Z5234 u87 87),Z1608,Z1608⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6368 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3280,(R Z7598 u94 94),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1091 u87 87),(R (R Z4720 u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1892 45),Z5453,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2636,Z6872,Z2636,Z2636⟩⟩,⟨⟨Z330,Z3763,Z330,Z330⟩,⟨(R Z1224 u56 56),Z4895,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2079,Z5675,Z2079,Z2079⟩,⟨(R u49 Z2902 49),Z7070,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z545 107),Z4064,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1468,Z5024,Z1468,Z1468⟩,⟨(R u43 Z2251 43),Z5829,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3147 109),(R Z7460 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z883,(R (R (R Z4408 u56 56) u87 87) u120 120),Z883,Z883⟩,⟨(R u16 Z1645 16),Z5268,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2478,(R Z6597 u94 94),Z2478,Z2478⟩,⟨(R Z3315 u120 120),(R Z7654 u94 94),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z158,Z3601,Z158,Z158⟩,⟨Z1108,Z4769,Z1108,Z1108⟩,⟨Z1970,(R (R Z5504 u56 56) u120 120),Z1970,Z1970⟩,⟨(R Z2680 u120 120),(R Z6939 u70 70),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z357,Z3823,Z357,Z357⟩,⟨(R u90 Z1283 90),Z4931,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5716,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2988 90),(R Z7140 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z613 u80 80),Z4120,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1528,Z5048,Z1528,Z1528⟩,⟨(R u45 Z2306 45),Z5856,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3205,Z7493,Z3205,Z3205⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4538 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1756,(R (R Z5294 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6742,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3353,(R Z7770 u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,(R Z7793 u94 94),(R u65 Z20 65)⟩,⟨(R u92 Z1020 92),Z4624,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1847,(R (R (R Z5336 u56 56) u87 87) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z6804,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z192,Z3677,Z192,Z192⟩,⟨Z1152,(R Z4825 u87 87),Z1152,Z1152⟩,⟨Z2020,(R Z5550 u87 87),Z2020,Z2020⟩,⟨(R Z2756 u56 56),(R Z6968 u70 70),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3878,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u92 Z1388 92),Z4965,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2216 43),Z5774,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3063,Z7410,Z3063,Z3063⟩⟩,⟨⟨(R u16 Z730 16),Z4280,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1586,Z5217,Z1586,Z1586⟩,⟨(R u45 Z2330 45),(R (R Z6066 u70 70) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3261,Z7557,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7844,(R u1 Z39 1)⟩,⟨Z1042,(R (R Z4694 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1878,Z5403,Z1878,Z1878⟩,⟨(R u49 Z2591 49),(R Z6851 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3722,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1168,Z4867,Z1168,Z1168⟩,⟨Z2051,(R (R (R Z5582 u56 56) u87 87) u120 120),Z2051,Z2051⟩,⟨Z2787,(R (R Z7005 u70 70) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z496 78),Z4012,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u92 (R u90 Z1451 90) 92),(R (R Z5008 u56 56) u120 120),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R u107 Z2239 107),Z5802,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u92 Z3098 92),Z7433,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u16 Z794 16),Z4360,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1617,Z5253,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6458 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3294,(R Z7602 u94 94),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1096,Z4734,Z1096,Z1096⟩,⟨(R u109 Z1925 109),(R (R Z5469 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2651 u56 56),Z6877,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z341,Z3773,Z341,Z341⟩,⟨Z1244,(R (R Z4899 u56 56) u120 120),Z1244,Z1244⟩,⟨Z2086,Z5686,Z2086,Z2086⟩,⟨Z2949,Z7078,Z2949,Z2949⟩⟩,⟨⟨(R u107 Z556 107),Z4084,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1503,Z5031,Z1503,Z1503⟩,⟨(R u107 Z2271 107),(R (R Z5833 u56 56) u120 120),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3158,Z7467,Z3158,Z3158⟩⟩,⟨⟨(R Z907 u26 26),Z4472,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1660,Z5272,Z1660,Z1660⟩,⟨(R Z2485 u80 80),Z6620,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3320,(R Z7658 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z162,Z3614,Z162,Z162⟩,⟨Z1112,Z4778,Z1112,Z1112⟩,⟨Z1981,Z5508,Z1981,Z1981⟩,⟨(R u49 Z2694 49),(R Z6943 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3847,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1306,Z4935,Z1306,Z1306⟩,⟨Z2172,Z5738,Z2172,Z2172⟩,⟨Z2993,Z7164,Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4214,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5052 u56 56) u120 120),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2313 109),(R (R Z5863 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3209 u94 94),Z7506,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z988 u87 87),Z4556,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1780,Z5302,Z1780,Z1780⟩,⟨(R u113 Z2515 113),Z6779,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,(R Z7775 u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z7803,(R u65 Z24 65)⟩,⟨(R u92 Z1024 92),(R (R Z4636 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1856,Z5377,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1156,Z4848,Z1156,Z1156⟩,⟨Z2028,(R (R (R Z5562 u56 56) u87 87) u120 120),Z2028,Z2028⟩,⟨Z2768,(R Z6975 u70 70),Z2768,Z2768⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3883,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u92 Z1395 92),(R Z4976 u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2224 43),Z5780,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3076 u28 28),Z7415,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z767,(R (R Z4300 u56 56) u120 120),Z767,Z767⟩,⟨Z1590,Z5221,Z1590,Z1590⟩,⟨(R u45 Z2335 45),(R Z6136 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3265,Z7570,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,Z4708,Z1065,Z1065⟩,⟨Z1882,Z5411,Z1882,Z1882⟩,⟨(R u113 Z2605 113),(R Z6855 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z3739,Z308,Z308⟩,⟨Z1203,Z4876,Z1203,Z1203⟩,⟨Z2058,(R Z5586 u87 87),Z2058,Z2058⟩,⟨Z2827,(R Z7015 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4036 u56 56) u120 120),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u92 (R u90 Z1455 90) 92),Z5014,(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u43 Z2243 43),(R (R Z5812 u56 56) u120 120),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3115 45),Z7443,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4380 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1622 u87 87),Z5257,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6574 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3302,Z7611,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1100,Z4740,Z1100,Z1100⟩,⟨Z1944,(R (R Z5490 u56 56) u120 120),Z1944,Z1944⟩,⟨Z2668,(R (R Z6892 u70 70) u94 94),Z2668,Z2668⟩⟩,⟨⟨(R Z349 u87 87),Z3795,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1252 u87 87) u120 120),Z4903,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R Z2096 u120 120),(R (R Z5698 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2972 u26 26),(R Z7098 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z565,Z4102,Z565,Z565⟩,⟨Z1509,Z5035,Z1509,Z1509⟩,⟨(R u107 Z2275 107),Z5838,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3176,Z7475,Z3176,Z3176⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4498 u56 56) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5276,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6718 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3325,Z7687,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z174,Z3632,Z174,Z174⟩,⟨Z1122,Z4782,Z1122,Z1122⟩,⟨(R Z1991 u70 70),(R (R (R Z5528 u56 56) u87 87) u120 120),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2712 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z366,Z3859,Z366,Z366⟩,⟨(R u90 Z1341 90),(R (R Z4948 u56 56) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2177,(R (R Z5747 u56 56) u120 120),Z2177,Z2177⟩,⟨(R u43 Z3018 43),(R Z7261 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4232,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1574,Z5056,Z1574,Z1574⟩,⟨(R u109 Z2317 109),Z5867,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3232,Z7517,Z3232,Z3232⟩⟩,⟨⟨Z993,(R (R Z4573 u56 56) u120 120),Z993,Z993⟩,⟨(R u43 Z1792 43),Z5306,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2520 113),Z6786,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3382,(R Z7779 u94 94),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,Z7823,(R u65 Z28 65)⟩,⟨Z1028,Z4654,Z1028,Z1028⟩,⟨Z1863,Z5381,Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6824,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,Z4859,Z1160,Z1160⟩,⟨Z2041,(R Z5572 u87 87),Z2041,Z2041⟩,⟨Z2779,(R Z6979 u70 70),Z2779,Z2779⟩⟩,⟨⟨Z455,Z3974,Z455,Z455⟩,⟨(R u92 (R u90 Z1441 90) 92),Z4996,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u107 Z2229 107),(R (R Z5784 u56 56) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u92 Z3087 92),Z7420,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z775 u80 80),Z4328,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1601,(R Z5229 u87 87),Z1601,Z1601⟩,⟨(R u109 Z2358 109),(R Z6314 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3271,Z7577,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R Z4714 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1887,Z5417,Z1887,Z1887⟩,⟨(R u113 Z2616 113),Z6868,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,Z3759,Z321,Z321⟩,⟨Z1209,(R (R Z4885 u56 56) u120 120),Z1209,Z1209⟩,⟨Z2067,(R (R Z5659 u56 56) u120 120),Z2067,Z2067⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7028 u70 70),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,⟨(R u92 Z1459 92),Z5018,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u43 Z2247 43),Z5823,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3139 109),(R Z7456 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4396 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1633 16),Z5262,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2435,(R Z6586 u94 94),Z2435,Z2435⟩,⟨(R Z3311 u120 120),Z7628,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1104,Z4746,Z1104,Z1104⟩,⟨Z1962,Z5500,Z1962,Z1962⟩,⟨(R Z2676 u120 120),(R Z6934 u70 70),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z353,Z3813,Z353,Z353⟩,⟨(R Z1276 u26 26),Z4926,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2101 u120 120),(R (R Z5703 u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2983,Z7123,Z2983,Z2983⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4107 u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1516 u94 94),(R (R Z5043 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2294,(R (R Z5848 u56 56) u120 120),Z2294,Z2294⟩,⟨Z3184,Z7482,Z3184,Z3184⟩⟩,⟨⟨Z953,Z4520,Z953,Z953⟩,⟨Z1742,Z5287,Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R Z6725 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,Z7718,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z182,Z3639,Z182,Z182⟩,⟨(R (R Z1142 u70 70) u94 94),Z4804,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z1995 u70 70),(R Z5539 u87 87),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2719 113),(R Z6959 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3863,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z4957,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨Z2202,(R (R Z5757 u56 56) u120 120),Z2202,Z2202⟩,⟨(R u107 Z3035 107),Z7400,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R Z4240 u56 56) u120 120),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1578,Z5202,Z1578,Z1578⟩,⟨(R u109 Z2322 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,(R Z7534 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z1001,Z4580,Z1001,Z1001⟩,⟨(R u107 Z1819 107),Z5310,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),Z6792,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7783 u94 94),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32546 ok32546)
