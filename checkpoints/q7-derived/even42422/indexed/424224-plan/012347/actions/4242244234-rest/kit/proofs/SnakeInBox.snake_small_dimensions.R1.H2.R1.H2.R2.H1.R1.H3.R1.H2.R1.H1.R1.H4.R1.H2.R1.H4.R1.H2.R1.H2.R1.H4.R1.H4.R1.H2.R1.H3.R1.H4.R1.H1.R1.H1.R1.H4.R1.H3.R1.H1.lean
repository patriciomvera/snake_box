import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s34024 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208167) (lf 3589) (lf 3589)) (node (lf 8104385361822854) (lf 21238968350) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 101059) (lf 6907425195051016) (lf 101059) (lf 101059)) (node (lf 33866321) (lf 8174478674646052) (lf 33866321) (lf 33866321))) (node (node (lf 4758337233298133508) (lf 201065) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 62216875) (lf 47773750) (lf 62216875) (lf 62216875)) (node (lf 8177645701662856) (lf 9023985094289416) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6489412817325690920) (lf 8175715893671974) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 4464141) (lf 53560908) (lf 4464141) (lf 4464141)) (node (lf 8527424342803602) (lf 14522662278152) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105874121) (lf 16380497262604) (lf 28105874121) (lf 28105874121)) (node (lf 119505) (lf 8598479728314418) (lf 119505) (lf 119505))) (node (node (lf 14868143221896) (lf 7472850127589392) (lf 14868143221896) (lf 14868143221896)) (node (lf 48589976) (lf 15971285258290) (lf 48589976) (lf 48589976)) (node (lf 126615) (lf 8177087061991438) (lf 126615) (lf 126615)) (node (lf 6849983639568037948) (lf 9023992342046782) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 99979) (lf 220475) (lf 99979) (lf 99979)) (node (lf 22726658697) (lf 7472853348814888) (lf 22726658697) (lf 22726658697)) (node (lf 30789700229) (lf 6485625043702792) (lf 30789700229) (lf 30789700229)) (node (lf 120551) (lf 8316178236731428) (lf 120551) (lf 120551))) (node (node (lf 7048439726935172) (lf 203659) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8468057615) (lf 34140126266) (lf 8468057615) (lf 8468057615)) (node (lf 14651005453) (lf 16787446966284) (lf 14651005453) (lf 14651005453)) (node (lf 65920747) (lf 9023989120821286) (lf 65920747) (lf 65920747))) (node (node (lf 7089683) (lf 14183106911304) (lf 7089683) (lf 7089683)) (node (lf 30700053) (lf 28371355660) (lf 30700053) (lf 30700053)) (node (lf 59089609) (lf 17623358165004) (lf 59089609) (lf 59089609)) (node (lf 32830069) (lf 9020143246014520) (lf 32830069) (lf 32830069))) (node (node (lf 57750676) (lf 10878109891608) (lf 57750676) (lf 57750676)) (node (lf 25416259227) (lf 16246165788732) (lf 25416259227) (lf 25416259227)) (node (lf 59093705) (lf 8174064210298900) (lf 59093705) (lf 59093705)) (node (lf 9024756338244798) (lf 8390129521055848) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 43324037) (lf 218445) (lf 43324037) (lf 43324037)) (node (lf 7931189803) (lf 45150252) (lf 7931189803) (lf 7931189803)) (node (lf 10890808901) (lf 8316174478635016) (lf 10890808901) (lf 10890808901)) (node (lf 28625445) (lf 8176265381054500) (lf 28625445) (lf 28625445))) (node (node (lf 9432437527680004) (lf 210303) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 23533014671) (lf 53540940) (lf 23533014671) (lf 23533014671)) (node (lf 16247378252996) (lf 12941557517324) (lf 16247378252996) (lf 16247378252996)) (node (lf 62245549) (lf 9020141366966314) (lf 62245549) (lf 62245549))) (node (node (lf 28628560517) (lf 21244165136) (lf 28628560517) (lf 28628560517)) (node (lf 24878343831) (lf 17622155460628) (lf 24878343831) (lf 24878343831)) (node (lf 6128982939130169364) (lf 8385169639098382) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 66973367) (lf 9023579219876920) (lf 66973367) (lf 66973367))) (node (node (lf 7824008685366414) (lf 28494047256) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16793237037) (lf 17623916806252) (lf 16793237037) (lf 16793237037)) (node (lf 114379) (lf 6908801195208724) (lf 114379) (lf 114379)) (lf 206083))) (node (node (node (lf 43855495) (lf 210263) (lf 43855495) (lf 43855495)) (node (lf 8245123388097674) (lf 7262022797924398) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31325523653) (lf 8176261622958088) (lf 31325523653) (lf 31325523653)) (node (lf 29151847) (lf 6485629070234662) (lf 29151847) (lf 29151847))) (node (node (lf 27821153927) (lf 44074536) (lf 27821153927) (lf 27821153927)) (node (lf 86673) (lf 66649212) (lf 86673) (lf 86673)) (node (lf 8389164117101710) (lf 16791473513484) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62758575) (lf 9023989657692202) (lf 62758575) (lf 62758575))) (node (node (lf 78361) (lf 11976547785744) (lf 78361) (lf 78361)) (node (lf 8668024526163094) (lf 14526159816742) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 42519) (lf 6627325411094542) (lf 42519) (lf 42519)) (node (lf 32831091) (lf 8319479992864828) (lf 32831091) (lf 32831091))) (node (node (lf 15691170269858) (lf 23126890526) (lf 15691170269858) (lf 15691170269858)) (node (lf 25684700847) (lf 7328125834763272) (lf 25684700847) (lf 25684700847)) (node (lf 32815693) (lf 9023436949084180) (lf 32815693) (lf 32815693)) (lf 211225)))) (node (node (node (node (lf 4650039322884967428) (lf 207147) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7661178405) (lf 24471694376) (lf 7661178405) (lf 7661178405)) (node (lf 11428729413) (lf 8385168833792008) (lf 11428729413) (lf 11428729413)) (node (lf 17622443342040) (lf 9018903611069476) (lf 17622443342040) (lf 17622443342040))) (node (node (lf 27017941639) (lf 199021) (lf 27017941639) (lf 27017941639)) (node (lf 49633957) (lf 14043232376886) (lf 49633957) (lf 49633957)) (node (lf 61709003) (lf 12663457324044) (lf 61709003) (lf 61709003)) (node (lf 61197993) (lf 9020140830095398) (lf 61197993) (lf 61197993))) (node (node (lf 21242383) (lf 55674452) (lf 21242383) (lf 21242383)) (node (lf 30700083) (lf 15352396292104) (lf 30700083) (lf 30700083)) (node (lf 30253883081) (lf 16793084132364) (lf 30253883081) (lf 30253883081)) (node (lf 30729779) (lf 8600953629495346) (lf 30729779) (lf 30729779))) (node (node (lf 81563) (lf 14038132103184) (lf 81563) (lf 81563)) (node (lf 8471737907) (lf 17620552712242) (lf 8471737907) (lf 8471737907)) (node (lf 23374409) (lf 9021511998414862) (lf 23374409) (lf 23374409)) (node (lf 6886012574028586078) (lf 8601230923323460) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 68101) (lf 198981) (lf 68101) (lf 68101)) (node (lf 31321313959) (lf 14041354377256) (lf 31321313959) (lf 31321313959)) (node (lf 8036632260609156) (lf 8174474916549640) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120515) (lf 6697971986495524) (lf 120515) (lf 120515))) (node (node (lf 3938827) (lf 215971) (lf 3938827) (lf 3938827)) (node (lf 10633247847107598) (lf 8952248670928954) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 5984585725245949964) (lf 12254091692044) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 61707947) (lf 9019454172193834) (lf 61707947) (lf 61707947))) (node (node (lf 47001235) (lf 15420594372684) (lf 47001235) (lf 47001235)) (node (lf 30689813) (lf 31733897228) (lf 30689813) (lf 30689813)) (node (lf 7895689420968080) (lf 17624163474444) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 64349412) (lf 8598480533620792) (lf 64349412) (lf 64349412))) (node (node (lf 57768084) (lf 23125317656) (lf 57768084) (lf 57768084)) (node (lf 33738815147) (lf 17620555333692) (lf 33738815147) (lf 33738815147)) (node (lf 47691) (lf 6626089265810452) (lf 47691) (lf 47691)) (node (lf 17347443321) (lf 9023997979191400) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 51726981) (lf 216399) (lf 51726981) (lf 51726981)) (node (lf 5372024291182269986) (lf 7895341231806508) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 14112034313) (lf 6909074462504968) (lf 14112034313) (lf 14112034313)) (node (lf 62247653) (lf 8388196248887332) (lf 62247653) (lf 62247653))) (node (node (lf 9434640309031940) (lf 217471) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 25681546895) (lf 54063182) (lf 25681546895) (lf 25681546895)) (node (lf 14918915655) (lf 12254897001484) (lf 14918915655) (lf 14918915655)) (node (lf 17074789935) (lf 8176266186360874) (lf 17074789935) (lf 17074789935))) (node (node (lf 14430743) (lf 22586347536) (lf 14430743) (lf 14430743)) (node (lf 33201943223) (lf 14524548673572) (lf 33201943223) (lf 33201943223)) (node (lf 32941386437) (lf 8174200843947022) (lf 32941386437) (lf 32941386437)) (node (lf 17345866345) (lf 9020281221839932) (lf 17345866345) (lf 17345866345))) (node (node (lf 25440785) (lf 34131213336) (lf 25440785) (lf 25440785)) (node (lf 97855) (lf 11288257239048) (lf 97855) (lf 97855)) (node (lf 128723) (lf 9019863536267284) (lf 128723) (lf 128723)) (lf 200969))) (node (node (node (lf 5507387911) (lf 212315) (lf 5507387911) (lf 5507387911)) (node (lf 8199099941) (lf 14179598638126) (lf 8199099941) (lf 8199099941)) (node (lf 29180138181) (lf 8177086256685064) (lf 29180138181) (lf 29180138181)) (node (lf 61198023) (lf 6626916315456550) (lf 61198023) (lf 61198023))) (node (node (lf 27824823947) (lf 12805194150958) (lf 27824823947) (lf 27824823947)) (node (lf 14444051) (lf 14045649344584) (lf 14444051) (lf 14444051)) (node (lf 10892384785) (lf 13493731356684) (lf 10892384785) (lf 10892384785)) (node (lf 122605) (lf 7331017689952306) (lf 122605) (lf 122605))) (node (node (lf 14955017) (lf 7260506942893072) (lf 14955017) (lf 14955017)) (node (lf 14970409) (lf 14526160865322) (lf 14970409) (lf 14970409)) (node (lf 111315) (lf 9019862730960910) (lf 111315) (lf 111315)) (node (lf 66975467) (lf 8390123615475772) (lf 66975467) (lf 66975467))) (node (node (lf 85543) (lf 25005945886) (lf 85543) (lf 85543)) (node (lf 34275686063) (lf 5780425768183816) (lf 34275686063) (lf 34275686063)) (node (lf 58043085) (lf 6626091413294116) (lf 58043085) (lf 58043085)) (lf 206107)))) (node (node (node (node (lf 83589) (lf 214325) (lf 83589) (lf 83589)) (node (lf 14107824679) (lf 27692932136) (lf 14107824679) (lf 14107824679)) (node (lf 5840189336935760900) (lf 6485350165793800) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 54887) (lf 8315765919867940) (lf 54887) (lf 54887))) (node (node (lf 27017941637) (lf 209261) (lf 27017941637) (lf 27017941637)) (node (lf 16243074880676) (lf 24460193846) (lf 16243074880676) (lf 16243074880676)) (node (lf 61707915) (lf 15962004790284) (lf 61707915) (lf 61707915)) (node (lf 16042568028328) (lf 8599302751428646) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 21242377) (lf 83576) (lf 21242377) (lf 21242377)) (node (lf 13388309) (lf 28362950668) (lf 13388309) (lf 13388309)) (node (lf 30253883025) (lf 15970863194124) (lf 30253883025) (lf 30253883025)) (node (lf 64349875) (lf 8601365946358834) (lf 64349875) (lf 64349875))) (node (node (lf 41760403) (lf 14587887921168) (lf 41760403) (lf 41760403)) (node (lf 5660817894048293914) (lf 15971286831160) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 31769177) (lf 9023161265868814) (lf 31769177) (lf 31769177)) (node (lf 6885977045520137278) (lf 9023993147353156) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 18092549) (lf 209221) (lf 18092549) (lf 18092549)) (node (lf 24874666633) (lf 23398997036) (lf 24874666633) (lf 24874666633)) (node (lf 27041351) (lf 6626912288924680) (lf 27041351) (lf 27041351)) (node (lf 8530729332999330) (lf 8316453114640420) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 40705675) (lf 199555) (lf 40705675) (lf 40705675)) (node (lf 62742187) (lf 30117249096) (lf 62742187) (lf 62742187)) (node (lf 31863445189) (lf 13491046991884) (lf 31863445189) (lf 31863445189)) (node (lf 16805841453) (lf 8316179042037802) (lf 16805841453) (lf 16805841453))) (node (node (lf 22293011) (lf 30115950688) (lf 22293011) (lf 22293011)) (node (lf 7664854567) (lf 14522663851022) (lf 7664854567) (lf 7664854567)) (node (lf 108227) (lf 5851894829828110) (lf 108227) (lf 108227)) (node (lf 64342228) (lf 9021517635559480) (lf 64342228) (lf 64342228))) (node (node (lf 5155429569463331854) (lf 24467500056) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8809175004832938) (lf 15971289976900) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 63051) (lf 6486176410133524) (lf 63051) (lf 63051)) (lf 67501793))) (node (node (node (lf 10231303) (lf 206161) (lf 10231303) (lf 10231303)) (node (lf 25144679083) (lf 26889195566) (lf 25144679083) (lf 25144679083)) (node (lf 14112033289) (lf 8386818101245960) (lf 14112033289) (lf 14112033289)) (node (lf 64346853) (lf 8389845516341284) (lf 64346853) (lf 64346853))) (node (node (lf 10611335695) (lf 51191824) (lf 10611335695) (lf 10611335695)) (node (lf 45963921) (lf 55636052) (lf 45963921) (lf 45963921)) (node (lf 6020685853485730830) (lf 14316489167884) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12886153764576302) (lf 8317828309491754) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 40185479) (lf 7470651104317456) (lf 40185479) (lf 40185479)) (node (lf 25683650199) (lf 16246159497252) (lf 25683650199) (lf 25683650199)) (node (lf 7755433910044820) (lf 6626363338413070) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 6777925770117435480) (lf 8387374836385852) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 84643) (lf 14588961663000) (lf 84643) (lf 84643)) (node (lf 8471207455) (lf 13487288883208) (lf 8471207455) (lf 8471207455)) (node (lf 128667) (lf 9020138414176276) (lf 128667) (lf 128667)) (lf 198925))) (node (node (node (lf 9804456457) (lf 215393) (lf 9804456457) (lf 9804456457)) (node (lf 14645746219) (lf 7894105623393334) (lf 14645746219) (lf 14645746219)) (node (lf 29178038921) (lf 9021511193108488) (lf 29178038921) (lf 29178038921)) (node (lf 64868007) (lf 6627328632320038) (lf 64868007) (lf 64868007))) (node (node (lf 6132957785691270) (lf 47793718) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 25146779283) (lf 14183625169996) (lf 25146779283) (lf 25146779283)) (node (lf 13040392777) (lf 16379960389644) (lf 13040392777) (lf 13040392777)) (node (lf 67493585) (lf 9019867562799154) (lf 67493585) (lf 67493585))) (node (node (lf 24870464137) (lf 27418204176) (lf 24870464137) (lf 24870464137)) (node (lf 16255315481) (lf 16383600024618) (lf 16255315481) (lf 16255315481)) (node (lf 111255) (lf 8175712672446478) (lf 111255) (lf 111255)) (node (lf 17488499299514) (lf 9023992073611324) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 5299825134215644166) (lf 28495620126) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34275683999) (lf 7328538151626760) (lf 34275683999) (lf 34275683999)) (node (lf 48719) (lf 8385310030842916) (lf 48719) (lf 48719)) (lf 199973)))) (node (node (node (node (lf 83591) (lf 214327) (lf 83591) (lf 83591)) (node (lf 14103628297) (lf 44103720) (lf 14103628297) (lf 14103628297)) (node (lf 30791799493) (lf 8314937528044552) (lf 30791799493) (lf 30791799493)) (node (lf 120549) (lf 6697697108586532) (lf 120549) (lf 120549))) (node (node (lf 27022144137) (lf 207215) (lf 27022144137) (lf 27022144137)) (node (lf 14910510631) (lf 28502960186) (lf 14910510631) (lf 14910510631)) (node (lf 14649955909) (lf 17611278523404) (lf 14649955909) (lf 14649955909)) (node (lf 29152811) (lf 8600952018882598) (lf 29152811) (lf 29152811))) (node (node (lf 54862473) (lf 66668158) (lf 54862473) (lf 54862473)) (node (lf 16019989) (lf 28366627852) (lf 16019989) (lf 16019989)) (node (lf 28105347729) (lf 17620136927244) (lf 28105347729) (lf 28105347729)) (node (lf 125557) (lf 8175718309591096) (lf 125557) (lf 125557))) (node (node (lf 49100427) (lf 5921852599843864) (lf 49100427) (lf 49100427)) (node (lf 33738816187) (lf 17616915703352) (lf 33738816187) (lf 33738816187)) (node (lf 31765017) (lf 6274108103346196) (lf 31765017) (lf 31765017)) (node (lf 34291441343) (lf 9023445002147920) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 9710085) (lf 216393) (lf 9710085) (lf 9710085)) (node (lf 61174441) (lf 27425544236) (lf 61174441) (lf 61174441)) (node (lf 60661447) (lf 9019449608791048) (lf 60661447) (lf 60661447)) (node (lf 27576901) (lf 8316590553594916) (lf 27576901) (lf 27576901))) (node (node (lf 53302923) (lf 213919) (lf 53302923) (lf 53302923)) (node (lf 50159247) (lf 27702369356) (lf 50159247) (lf 50159247)) (node (lf 8318658068976836) (lf 16377276024844) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12814616116631596) (lf 7331291494119466) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 28628560531) (lf 6414020422152208) (lf 28628560531) (lf 28628560531)) (node (lf 5588619561984091158) (lf 14524544479252) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 15725791765) (lf 6696319766251534) (lf 15725791765) (lf 15725791765)) (node (lf 33353271) (lf 8390123078604856) (lf 33353271) (lf 33353271))) (node (node (lf 15277104901262) (lf 25004373016) (lf 15277104901262) (lf 15277104901262)) (node (lf 8809174868251802) (lf 16246171031632) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 113363) (lf 8597238751192084) (lf 113363) (lf 113363)) (lf 199939))) (node (node (node (lf 52236935) (lf 214357) (lf 52236935) (lf 52236935)) (node (lf 31590276779) (lf 30110433326) (lf 31590276779) (lf 31590276779)) (node (lf 5911824443228325896) (lf 7331424369671176) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64342693) (lf 8601226628356132) (lf 64342693) (lf 64342693))) (node (node (lf 4866635141830415366) (lf 42810398) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 89745) (lf 58783840) (lf 89745) (lf 89745)) (node (lf 8389164252632262) (lf 16790399767564) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 66969319) (lf 9023165023965226) (lf 66969319) (lf 66969319))) (node (node (lf 41758343) (lf 7189451003418640) (lf 41758343) (lf 41758343)) (node (lf 25683644055) (lf 17620549042212) (lf 25683644055) (lf 25683644055)) (node (lf 48729) (lf 9018900658279438) (lf 48729) (lf 48729)) (node (lf 6777925770114281528) (lf 8317830725410876) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 84517) (lf 17475181277208) (lf 84517) (lf 84517)) (node (lf 17062194735) (lf 17610473216008) (lf 17062194735) (lf 17062194735)) (node (lf 25475661) (lf 9021512803721236) (lf 25475661) (lf 25475661)) (lf 208141))) (node (node (node (lf 4758336132710927364) (lf 197987) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14641547789) (lf 27696602166) (lf 14641547789) (lf 14641547789)) (node (lf 7614145052117128) (lf 9023160460562440) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16267907625) (lf 9019865952186406) (lf 16267907625) (lf 16267907625))) (node (node (lf 7259959083474566) (lf 15419384053818) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 12806297306258) (lf 15421649502292) (lf 12806297306258) (lf 12806297306258)) (node (lf 11827525788405776) (lf 13494268229644) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 131821) (lf 9020142440708146) (lf 131821) (lf 131821))) (node (node (lf 12664958429320) (lf 37810192) (lf 12664958429320) (lf 12664958429320)) (node (lf 16255308313) (lf 14524552343602) (lf 16255308313) (lf 16255308313)) (node (lf 114375) (lf 7331425174977550) (lf 114375) (lf 114375)) (node (lf 16807942717) (lf 8599305972654142) (lf 16807942717) (lf 16807942717))) (node (node (lf 24606232199) (lf 34132786206) (lf 24606232199) (lf 24606232199)) (node (lf 17480431529118) (lf 5992631513925640) (lf 17480431529118) (lf 17480431529118)) (node (lf 114383) (lf 6485628801799204) (lf 114383) (lf 114383)) (lf 197927))))) (node (node (node (node (node (lf 5637) (lf 197931) (lf 5637) (lf 5637)) (node (lf 8104935117636742) (lf 23129511976) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 102083) (lf 7329637663262728) (lf 102083) (lf 102083)) (node (lf 6345578553394901072) (lf 8315216164049956) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 20573393543) (lf 202089) (lf 20573393543) (lf 20573393543)) (node (lf 25412589221) (lf 34139077686) (lf 25412589221) (lf 25412589221)) (node (lf 104011) (lf 11289062546444) (lf 104011) (lf 104011)) (node (lf 12674634408824872) (lf 8316453383075878) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 10876100109) (lf 53577292) (lf 10876100109) (lf 10876100109)) (node (lf 16020019) (lf 14523736024072) (lf 16020019) (lf 16020019)) (node (lf 30253883085) (lf 16792815695884) (lf 30253883085) (lf 30253883085)) (node (lf 131793) (lf 9020692196526130) (lf 131793) (lf 131793))) (node (node (lf 14868143220872) (lf 13763254194192) (lf 14868143220872) (lf 14868143220872)) (node (lf 24878076056) (lf 16246163167282) (lf 24878076056) (lf 24878076056)) (node (lf 8670640303869078) (lf 8317824551395342) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6849983638762731580) (lf 8599306777960516) (lf 6849983638762731580) (lf 6849983638762731580)))) (node (node (node (lf 83603) (lf 203071) (lf 83603) (lf 83603)) (node (lf 48583335) (lf 7895065817026600) (lf 48583335) (lf 48583335)) (node (lf 8036632798268098) (lf 6626362533106696) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124647) (lf 8386546981433380) (lf 124647) (lf 124647))) (node (node (lf 7048439728771718) (lf 211321) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14914706983) (lf 13768892387386) (lf 14914706983) (lf 14914706983)) (node (lf 14649952781) (lf 17612083832844) (lf 14649952781) (lf 14649952781)) (node (lf 62772939) (lf 6486179362923562) (lf 62772939) (lf 62772939))) (node (node (lf 39660179) (lf 15420057501768) (lf 39660179) (lf 39660179)) (node (lf 16009749) (lf 28374507532) (lf 16009749) (lf 16009749)) (node (lf 30253879953) (lf 16386939738124) (lf 30253879953) (lf 30253879953)) (node (lf 31779413) (lf 8598068216757304) (lf 31779413) (lf 31779413))) (node (node (lf 29577262228) (lf 22588444696) (lf 29577262228) (lf 29577262228)) (node (lf 33738290859) (lf 16247776401468) (lf 33738290859) (lf 33738290859)) (node (lf 59093657) (lf 8596276678510612) (lf 59093657) (lf 59093657)) (node (lf 9024755801373886) (lf 8601235755161704) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 51712645) (lf 210255) (lf 51712645) (lf 51712645)) (node (lf 6320051723) (lf 45152300) (lf 6320051723) (lf 6320051723)) (node (lf 14112034373) (lf 8597649457442824) (lf 14112034373) (lf 14112034373)) (node (lf 30722629) (lf 9020690317477924) (lf 30722629) (lf 30722629))) (node (node (lf 9434636550935556) (lf 211867) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 32123999911) (lf 34144844876) (lf 32123999911) (lf 32123999911)) (node (lf 16247379040964) (lf 14315952294924) (lf 16247379040964) (lf 16247379040964)) (node (lf 62233261) (lf 8316591358901290) (lf 62233261) (lf 62233261))) (node (node (lf 55913093) (lf 10877036149776) (lf 55913093) (lf 55913093)) (node (lf 33200369331) (lf 14522669618212) (lf 33200369331) (lf 33200369331)) (node (lf 32940337861) (lf 8596275873204238) (lf 32940337861) (lf 32940337861)) (node (lf 64868023) (lf 9023991536740408) (lf 64868023) (lf 64868023))) (node (node (lf 8139281) (lf 30104666136) (lf 8139281) (lf 8139281)) (node (lf 32799277) (lf 17623919951980) (lf 32799277) (lf 32799277)) (node (lf 128735) (lf 7331013663420436) (lf 128735) (lf 128735)) (lf 209815))) (node (node (node (lf 52252295) (lf 214359) (lf 52252295) (lf 52252295)) (node (lf 8245948021818506) (lf 14042159683630) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 27030030985) (lf 8316999112361992) (lf 27030030985) (lf 27030030985)) (node (lf 27577895) (lf 6626366559638566) (lf 27577895) (lf 27577895))) (node (node (lf 23529857679) (lf 51204136) (lf 23529857679) (lf 23529857679)) (node (lf 23399059600) (lf 7262026287585352) (lf 23399059600) (lf 23399059600)) (node (lf 107089) (lf 17616110380044) (lf 107089) (lf 107089)) (node (lf 34288279215) (lf 6627330242932786) (lf 34288279215) (lf 34288279215))) (node (node (lf 6564361) (lf 11976548834320) (lf 6564361) (lf 6564361)) (node (lf 8668436978551958) (lf 14523744937002) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 60999) (lf 7331012858114062) (lf 60999) (lf 60999)) (node (lf 32831035) (lf 8389848737566780) (lf 32831035) (lf 32831035))) (node (node (lf 8033879178167428) (lf 23395327006) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 25684700831) (lf 8172550771186696) (lf 25684700831) (lf 25684700831)) (node (lf 59095765) (lf 9023986704902164) (lf 59095765) (lf 59095765)) (lf 213273)))) (node (node (node (node (lf 69253) (lf 208171) (lf 69253) (lf 69253)) (node (lf 5513169417) (lf 7260510164118568) (lf 5513169417) (lf 5513169417)) (node (lf 11427678725) (lf 8596275067897864) (lf 11427678725) (lf 11427678725)) (node (lf 17622443342032) (lf 6486178557617188) (lf 17622443342032) (lf 17622443342032))) (node (node (lf 27022135943) (lf 200045) (lf 27022135943) (lf 27022135943)) (node (lf 62216869) (lf 14043233425462) (lf 62216869) (lf 62216869)) (node (lf 53843595) (lf 12938336279564) (lf 53843595) (lf 53843595)) (node (lf 61197001) (lf 8175853332626470) (lf 61197001) (lf 61197001))) (node (node (lf 4463113) (lf 58769443) (lf 4463113) (lf 4463113)) (node (lf 16016933) (lf 17620541702152) (lf 16016933) (lf 16016933)) (node (lf 54894281) (lf 17617720998924) (lf 54894281) (lf 54894281)) (node (lf 6669628066400871474) (lf 9023166097707058) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 79507) (lf 7895474912664592) (lf 79507) (lf 79507)) (node (lf 8471737899) (lf 17622163324978) (lf 8471737899) (lf 8471737899)) (node (lf 31765077) (lf 8319473818849294) (lf 31765077) (lf 31765077)) (node (lf 6886012574028577854) (lf 9023443391535172) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 3412485) (lf 200005) (lf 3412485) (lf 3412485)) (node (lf 48583333) (lf 8951009304419368) (lf 48583333) (lf 48583333)) (node (lf 8036632797480068) (lf 8315212405953544) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 120483) (lf 6909078220601380) (lf 120483) (lf 120483))) (node (node (lf 7084555) (lf 217465) (lf 7084555) (lf 7084555)) (node (lf 45962919) (lf 27432884296) (lf 45962919) (lf 45962919)) (node (lf 5984586550283113484) (lf 12666410125324) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8812479994762410) (lf 6627329169190954) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 47003283) (lf 17482178690124) (lf 47003283) (lf 47003283)) (node (lf 10844766130423828) (lf 32804497420) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 43603) (lf 17624968783884) (lf 43603) (lf 43603)) (node (lf 64349396) (lf 9020693001832504) (lf 64349396) (lf 64349396))) (node (node (lf 81439) (lf 23393754136) (lf 81439) (lf 81439)) (node (lf 25145726619) (lf 17617452580412) (lf 25145726619) (lf 25145726619)) (node (lf 63069) (lf 8174201649253396) (lf 63069) (lf 63069)) (node (lf 17347443297) (lf 9023586199198828) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 69127) (lf 221519) (lf 69127) (lf 69127)) (node (lf 5372023466279846922) (lf 14041890199596) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14114132549) (lf 7331286930716680) (lf 14114132549) (lf 14114132549)) (node (lf 64344805) (lf 8599302482993188) (lf 64344805) (lf 64344805))) (node (node (lf 9434640309819908) (lf 219519) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 32128196263) (lf 54065230) (lf 32128196263) (lf 32128196263)) (node (lf 6020685853485732934) (lf 12667215434764) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12886153764588622) (lf 8598478654572586) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 14433815) (lf 7048438636105744) (lf 14433815) (lf 14433815)) (node (lf 24878337687) (lf 15349182394404) (lf 24878337687) (lf 24878337687)) (node (lf 29718055573) (lf 8596413312158734) (lf 29718055573) (lf 29718055573)) (node (lf 17345866297) (lf 7331843665856572) (lf 17345866297) (lf 17345866297))) (node (node (lf 18979) (lf 7191376222523416) (lf 18979) (lf 18979)) (node (lf 8471211567) (lf 12250333583368) (lf 8471211567) (lf 8471211567)) (node (lf 108187) (lf 8175713477752852) (lf 108187) (lf 108187)) (lf 201993))) (node (node (node (lf 9802355207) (lf 207763) (lf 9802355207) (lf 9802355207)) (node (lf 6051088909) (lf 15416548180014) (lf 6051088909) (lf 6051088909)) (node (lf 31327621829) (lf 8317823746088968) (lf 31327621829) (lf 31327621829)) (node (lf 61197991) (lf 8175028698899494) (lf 61197991) (lf 61197991))) (node (node (lf 23529856647) (lf 45696558) (lf 23529856647) (lf 23529856647)) (node (lf 30174771) (lf 7895482428857416) (lf 30174771) (lf 30174771)) (node (lf 13040393801) (lf 14318368223244) (lf 13040393801) (lf 13040393801)) (node (lf 67493609) (lf 8175442626375730) (lf 67493609) (lf 67493609))) (node (node (lf 5047131659050690568) (lf 12526304652304) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 14970393) (lf 14527771484202) (lf 14970393) (lf 14970393)) (node (lf 114393) (lf 6697969033705486) (lf 114393) (lf 114393)) (node (lf 66975419) (lf 8601229849581628) (lf 66975419) (lf 66975419))) (node (node (lf 7394316839) (lf 26885001246) (lf 7394316839) (lf 7394316839)) (node (lf 34275686047) (lf 5850794512885768) (lf 34275686047) (lf 34275686047)) (node (lf 113365) (lf 7329778860313636) (lf 113365) (lf 113365)) (lf 210207)))) (node (node (node (node (lf 99973) (lf 220469) (lf 99973) (lf 99973)) (node (lf 14103629321) (lf 28498241576) (lf 14103629321) (lf 14103629321)) (node (lf 28642218693) (lf 6626087655197704) (lf 28642218693) (lf 28642218693)) (node (lf 58987) (lf 8597240898675748) (lf 58987) (lf 58987))) (node (node (lf 22722978441) (lf 197999) (lf 22722978441) (lf 22722978441)) (node (lf 89647) (lf 26892341306) (lf 89647) (lf 89647)) (node (lf 8247326714725514) (lf 16236883745804) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 120427) (lf 9021515219640358) (lf 120427) (lf 120427))) (node (node (lf 38084233) (lf 99960) (lf 38084233) (lf 38084233)) (node (lf 30696997) (lf 29973563404) (lf 30696997) (lf 30696997)) (node (lf 54894225) (lf 16245742149644) (lf 54894225) (lf 54894225)) (node (lf 64874163) (lf 9023990731434034) (lf 64874163) (lf 64874163))) (node (node (lf 41760395) (lf 19359920144) (lf 41760395) (lf 41760395)) (node (lf 5660817894048289818) (lf 16246164740152) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 25473561) (lf 9023436143777806) (lf 25473561) (lf 25473561)) (node (lf 34560931519) (lf 8319482677219408) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 5511685) (lf 211273) (lf 5511685) (lf 5511685)) (node (lf 31321313957) (lf 24472742956) (lf 31321313957) (lf 31321313957)) (node (lf 54366919) (lf 7330599735944200) (lf 54366919) (lf 54366919)) (node (lf 117349) (lf 8386821859342372) (lf 117349) (lf 117349))) (node (node (lf 44899979) (lf 201607) (lf 44899979) (lf 44899979)) (node (lf 50159271) (lf 52490312) (lf 50159271) (lf 50159271)) (node (lf 29717011141) (lf 14315683858444) (lf 29717011141) (lf 29717011141)) (node (lf 16805829165) (lf 8597654020845610) (lf 16805829165) (lf 16805829165))) (node (node (lf 22295061) (lf 30115952736) (lf 22295061) (lf 22295061)) (node (lf 8470687271) (lf 17611278558734) (lf 8470687271) (lf 8470687271)) (node (lf 124627) (lf 5992632319232014) (lf 124627) (lf 124627)) (node (lf 126583) (lf 8319479455993912) (lf 126583) (lf 126583))) (node (node (lf 21381328527) (lf 7049401782529048) (lf 21381328527) (lf 21381328527)) (node (lf 8809175004832922) (lf 16246167885892) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 63003) (lf 6626913899537428) (lf 63003) (lf 63003)) (lf 67501280))) (node (node (node (lf 37556871) (lf 209233) (lf 37556871) (lf 37556871)) (node (lf 25144153739) (lf 27426068526) (lf 25144153739) (lf 25144153739)) (node (lf 14114132489) (lf 8597924335351816) (lf 14114132489) (lf 14114132489)) (node (lf 62245573) (lf 8600951750447140) (lf 62245573) (lf 62245573))) (node (node (lf 10615529999) (lf 42807320) (lf 10615529999) (lf 10615529999)) (node (lf 89773) (lf 55638100) (lf 89773) (lf 89773)) (node (lf 32132931215) (lf 15965762901004) (lf 32132931215) (lf 32132931215)) (node (lf 12886153763527726) (lf 9021515756511274) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 48050839) (lf 7892863572529168) (lf 48050839) (lf 48050839)) (node (lf 33201942195) (lf 16247770109988) (lf 33201942195) (lf 33201942195)) (node (lf 8600134121530516) (lf 7330050785432590) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6777925770117435448) (lf 8598481070491708) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 85667) (lf 14588962711576) (lf 85667) (lf 85667)) (node (lf 17062196783) (lf 14311925749768) (lf 17062196783) (lf 17062196783)) (node (lf 8811378329097370) (lf 9020275853130772) (lf 8811378329097370) (lf 8811378329097370)) (lf 199949))) (node (node (node (lf 9808650761) (lf 217441) (lf 9808650761) (lf 9808650761)) (node (lf 14641550861) (lf 12806282834998) (lf 14641550861) (lf 14641550861)) (node (lf 31325522569) (lf 8319473013542920) (lf 31325522569) (lf 31325522569)) (node (lf 60657319) (lf 8175441015762982) (lf 60657319) (lf 60657319))) (node (node (lf 7258857692533894) (lf 51211318) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32664022707) (lf 17482160601164) (lf 32664022707) (lf 32664022707)) (node (lf 10891858449) (lf 16792278822924) (lf 10891858449) (lf 10891858449)) (node (lf 131823) (lf 8175717504284722) (lf 131823) (lf 131823))) (node (node (lf 29165431433) (lf 27686640656) (lf 29165431433) (lf 29165431433)) (node (lf 14963225) (lf 16795916888106) (lf 14963225) (lf 14963225)) (node (lf 108231) (lf 8316450161850382) (lf 108231) (lf 108231)) (node (lf 17346914925) (lf 7331843934292030) (lf 17346914925) (lf 17346914925))) (node (node (lf 5299825683971458054) (lf 30106239006) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34275679903) (lf 8595175556261896) (lf 34275679903) (lf 34275679903)) (node (lf 65119) (lf 8596416264948772) (lf 65119) (lf 65119)) (lf 202021)))) (node (node (node (node (lf 99975) (lf 217399) (lf 99975) (lf 99975)) (node (lf 14107824649) (lf 34135407656) (lf 14107824649) (lf 14107824649)) (node (lf 28641168005) (lf 8385306272746504) (lf 28641168005) (lf 28641168005)) (node (lf 124645) (lf 6908803342692388) (lf 124645) (lf 124645))) (node (node (lf 5921439234722948) (lf 209263) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8468059663) (lf 30113579066) (lf 8468059663) (lf 8468059663)) (node (lf 14649955853) (lf 12251944200204) (lf 14649955853) (lf 14649955853)) (node (lf 65919723) (lf 9023164487094310) (lf 65919723) (lf 65919723))) (node (node (lf 27955371144) (lf 66684542) (lf 27955371144) (lf 27955371144)) (node (lf 30702137) (lf 28368203788) (lf 30702137) (lf 30702137)) (node (lf 59089613) (lf 16248963387404) (lf 59089613) (lf 59089613)) (node (lf 16808995443) (lf 8316455798995000) (lf 16808995443) (lf 16808995443))) (node (node (lf 49624725) (lf 6132958833949720) (lf 49624725) (lf 49624725)) (node (lf 25416263339) (lf 17622164897848) (lf 25416263339) (lf 25416263339)) (node (lf 59093717) (lf 6485214337452052) (lf 59093717) (lf 59093717)) (node (lf 34290392767) (lf 8601369972890704) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 18098693) (lf 211277) (lf 18098693) (lf 18098693)) (node (lf 61166217) (lf 27693980716) (lf 61166217) (lf 61166217)) (node (lf 54365831) (lf 6627324605788168) (lf 54365831) (lf 54365831)) (node (lf 27576869) (lf 8598065532402724) (lf 27576869) (lf 27576869))) (node (node (lf 13904191757451) (lf 215421) (lf 13904191757451) (lf 13904191757451)) (node (lf 62750383) (lf 28507678796) (lf 62750383) (lf 62750383)) (node (lf 15146256012484) (lf 16789594458124) (lf 15146256012484) (lf 15146256012484)) (node (lf 6561611424266754092) (lf 8175716430542890) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 55913107) (lf 20438855696) (lf 55913107) (lf 55913107)) (node (lf 5588619561984085014) (lf 14526155098132) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128983214411523140) (lf 7329638468569102) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973427) (lf 8601229312710712) (lf 66973427) (lf 66973427))) (node (node (lf 15281266963606) (lf 26883428376) (lf 15281266963606) (lf 15281266963606)) (node (lf 96829) (lf 17623379935336) (lf 96829) (lf 96829)) (node (lf 113355) (lf 9019451219403796) (lf 113355) (lf 113355)) (lf 201607))) (node (node (node (lf 39657095) (lf 217429) (lf 39657095) (lf 39657095)) (node (lf 31590274699) (lf 45674542) (lf 31590274699) (lf 31590274699)) (node (lf 5912387943877872648) (lf 8175849306094600) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 60132005) (lf 9023439096567844) (lf 60132005) (lf 60132005))) (node (node (lf 21378702987) (lf 51199006) (lf 21378702987) (lf 21378702987)) (node (lf 45437585) (lf 34150087776) (lf 45437585) (lf 45437585)) (node (lf 7825252091006094) (lf 17615036634124) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62770895) (lf 8601227433662506) (lf 62770895) (lf 62770895))) (node (node (lf 48053911) (lf 6556269740055568) (lf 48053911) (lf 48053911)) (node (lf 6697699689188502) (lf 17622159654948) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 45639) (lf 6486175604827150) (lf 45639) (lf 45639)) (node (lf 6777925769845846072) (lf 8388199470112828) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 11817509) (lf 22590017566) (lf 11817509) (lf 11817509)) (node (lf 17062194719) (lf 5780013451320328) (lf 17062194719) (lf 17062194719)) (node (lf 32817757) (lf 8600949602963476) (lf 32817757) (lf 32817757)) (lf 200975))) (node (node (node (lf 4758337232222555140) (lf 200035) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14645746189) (lf 28501911606) (lf 14645746189) (lf 14645746189)) (node (lf 8177095005538440) (lf 8601222870259720) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12674634408839240) (lf 6697972254930982) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 7259959083209862) (lf 25007290426) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16655125669538) (lf 30097338464) (lf 16655125669538) (lf 16655125669538)) (node (lf 11828556983736336) (lf 14318905096204) (lf 11828556983736336) (lf 11828556983736336)) (node (lf 121553) (lf 8316592432643122) (lf 121553) (lf 121553))) (node (node (lf 14863981684872) (lf 37812240) (lf 14863981684872) (lf 14863981684872)) (node (lf 24878338713) (lf 15349186064434) (lf 24878338713) (lf 24878338713)) (node (lf 114327) (lf 8316587600804878) (lf 114327) (lf 114327)) (node (lf 6849983639570143324) (lf 9023167708319806) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 31052354215) (lf 14177450105886) (lf 31052354215) (lf 31052354215)) (node (lf 17480431525022) (lf 6274106492733448) (lf 17480431525022) (lf 17480431525022)) (node (lf 130783) (lf 6626366291203108) (lf 130783) (lf 130783)) (lf 200999))))) (node (node (node (node (node (lf 5639) (lf 199979) (lf 5639) (lf 5639)) (node (lf 8104935922943110) (lf 23397948456) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 104131) (lf 8174062599686152) (lf 104131) (lf 104131)) (node (lf 9022690991124688) (lf 8385584908751908) (lf 9022690991124688) (lf 9022690991124688))) (node (node (lf 22720877191) (lf 207209) (lf 22720877191) (lf 22720877191)) (node (lf 31855040165) (lf 7191380249055286) (lf 31855040165) (lf 31855040165)) (node (lf 20748875) (lf 11426502024204) (lf 20748875) (lf 20748875)) (node (lf 12674634408300584) (lf 8386822127777830) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 4464137) (lf 54101582) (lf 4464137) (lf 4464137)) (node (lf 14968357) (lf 14524541333512) (lf 14968357) (lf 14968357)) (node (lf 54894285) (lf 17617452562444) (lf 54894285) (lf 54894285)) (node (lf 17624191848656) (lf 8599304362041394) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 15482395) (lf 13763255242768) (lf 15482395) (lf 15482395)) (node (lf 48582808) (lf 16795918985266) (lf 48582808) (lf 48582808)) (node (lf 111193) (lf 8388193296097294) (lf 111193) (lf 111193)) (node (lf 130687) (lf 9021519246172228) (lf 130687) (lf 130687)))) (node (node (node (lf 99987) (lf 209815) (lf 99987) (lf 99987)) (node (lf 44387977) (lf 7895340694935592) (lf 44387977) (lf 44387977)) (node (lf 7473132551373956) (lf 6907837511914504) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118467) (lf 8597653215539236) (lf 118467) (lf 118467))) (node (node (lf 7048439728771716) (lf 213369) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14910508559) (lf 14043770296378) (lf 14910508559) (lf 14910508559)) (node (lf 5984586550283113540) (lf 11429454825484) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772907) (lf 8315766725174314) (lf 62772907) (lf 62772907))) (node (node (lf 40708755) (lf 17481641819208) (lf 40708755) (lf 40708755)) (node (lf 30702117) (lf 31193878540) (lf 30702117) (lf 30702117)) (node (lf 54891153) (lf 16799258171404) (lf 54891153) (lf 54891153)) (node (lf 32827989) (lf 9020280684969016) (lf 32827989) (lf 32827989))) (node (node (lf 57768090) (lf 7470652178059288) (lf 57768090) (lf 57768090)) (node (lf 25684698795) (lf 16795921606716) (lf 25684698795) (lf 25684698795)) (node (lf 56988313) (lf 9018489146722324) (lf 56988313) (lf 56988313)) (node (lf 8989227831901374) (lf 9023448223373416) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 43330181) (lf 213327) (lf 43330181) (lf 43330181)) (node (lf 14373640747) (lf 34136456236) (lf 14373640747) (lf 14373640747)) (node (lf 9816541705) (lf 9019861925654536) (lf 9816541705) (lf 9816541705)) (node (lf 30722597) (lf 8177090014781476) (lf 30722597) (lf 30722597))) (node (node (lf 4830535838627795972) (lf 213375) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 25681548943) (lf 28508203086) (lf 25681548943) (lf 25681548943)) (node (lf 106063) (lf 16240104983564) (lf 106063) (lf 106063)) (node (lf 16317982808236) (lf 9020278805920810) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14588969297028) (lf 10877037198352) (lf 14588969297028) (lf 14588969297028)) (node (lf 25684176551) (lf 14523743364132) (lf 25684176551) (lf 25684176551)) (node (lf 29181184661) (lf 9018488341415950) (lf 29181184661) (lf 29181184661)) (node (lf 17487962426550) (lf 8175856285416508) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 25443865) (lf 39907352) (lf 25443865) (lf 25443865)) (node (lf 49641133) (lf 17624990548084) (lf 49641133) (lf 49641133)) (node (lf 114331) (lf 8316176089247764) (lf 114331) (lf 114331)) (lf 222127))) (node (node (node (lf 6977933276680327) (lf 217431) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8245948290253962) (lf 7895478939196462) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 28104298121) (lf 8598474091169800) (lf 28104298121) (lf 28104298121)) (node (lf 29150759) (lf 9018903879504934) (lf 29150759) (lf 29150759))) (node (node (lf 27824824975) (lf 45172268) (lf 27824824975) (lf 27824824975)) (node (lf 91699) (lf 7895344989902920) (lf 91699) (lf 91699)) (node (lf 10892384841) (lf 12943973445644) (lf 10892384841) (lf 10892384841)) (node (lf 8953285932850350) (lf 6697698987634738) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 14955029) (lf 24465402896) (lf 14955029) (lf 14955029)) (node (lf 8668436843023510) (lf 14524550246442) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 60951) (lf 8316175283941390) (lf 60951) (lf 60951)) (node (lf 33355323) (lf 8600954971672636) (lf 33355323) (lf 33355323))) (node (node (lf 15690632610948) (lf 11978426833950) (lf 15690632610948) (lf 15690632610948)) (node (lf 34275686071) (lf 8383657005292552) (lf 34275686071) (lf 34275686071)) (node (lf 59095757) (lf 5992772710976548) (lf 59095757) (lf 59095757)) (lf 218393)))) (node (node (node (node (lf 71301) (lf 216367) (lf 71301) (lf 71301)) (node (lf 14103629349) (lf 26887622696) (lf 14103629349) (lf 14103629349)) (node (lf 5840188786643076100) (lf 9018487536109576) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 17622443339984) (lf 6626916047021092) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 20573393541) (lf 203117) (lf 20573393541) (lf 20573393541)) (node (lf 62225069) (lf 15417621921846) (lf 62225069) (lf 62225069)) (node (lf 61710027) (lf 13075775757324) (lf 61710027) (lf 61710027)) (node (lf 61196969) (lf 9020690585913382) (lf 61196969) (lf 61196969))) (node (node (lf 10876099081) (lf 58803808) (lf 10876099081) (lf 10876099081)) (node (lf 16016917) (lf 17622152314888) (lf 16016917) (lf 16016917)) (node (lf 28105872017) (lf 16793889441804) (lf 28105872017) (lf 28105872017)) (node (lf 64875251) (lf 8601228507404338) (lf 64875251) (lf 64875251))) (node (node (lf 79499) (lf 14175571057680) (lf 79499) (lf 79499)) (node (lf 8202774059) (lf 14525090789432) (lf 8202774059) (lf 8202774059)) (node (lf 23374361) (lf 8389842563551246) (lf 23374361) (lf 23374361)) (node (lf 6886012574026480702) (lf 8601368362277956) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 5509637) (lf 202053) (lf 5509637) (lf 5509637)) (node (lf 44386953) (lf 14591109146664) (lf 44386953) (lf 44386953)) (node (lf 101959) (lf 8596687384761352) (lf 101959) (lf 101959)) (node (lf 124611) (lf 7331290688813092) (lf 124611) (lf 124611))) (node (node (lf 11278859) (lf 219513) (lf 11278859) (lf 11278859)) (node (lf 50159275) (lf 27701320776) (lf 50159275) (lf 50159275)) (node (lf 5984586550283110412) (lf 12941289080844) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 121453) (lf 6908804147998762) (lf 121453) (lf 121453))) (node (node (lf 7400970914441363) (lf 15421668114516) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 93751) (lf 34415116300) (lf 93751) (lf 93751)) (node (lf 58963) (lf 6484114020509710) (lf 58963) (lf 58963)) (node (lf 32946899156) (lf 8317830188539960) (lf 32946899156) (lf 32946899156))) (node (node (lf 16530971) (lf 7259958260816920) (lf 16530971) (lf 16530971)) (node (lf 33737762475) (lf 17622165946428) (lf 33737762475) (lf 33737762475)) (node (lf 47643) (lf 6485626654315540) (lf 47643) (lf 47643)) (node (lf 17347441249) (lf 9023998516062316) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 3936775) (lf 201041) (lf 3936775) (lf 3936775)) (node (lf 5372024290913567754) (lf 24473267246) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 10890807817) (lf 8175711867140104) (lf 10890807817) (lf 10890807817)) (node (lf 61196997) (lf 9021514951204900) (lf 61196997) (lf 61196997))) (node (node (lf 73231) (lf 42803216) (lf 73231) (lf 73231)) (node (lf 32123997839) (lf 34145369166) (lf 32123997839) (lf 32123997839)) (node (lf 6020121941324106766) (lf 12942094390284) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 12886153764588590) (lf 9020691122784298) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 40185491) (lf 7189176125509648) (lf 40185491) (lf 40185491)) (node (lf 33200369319) (lf 14525085546532) (lf 33200369319) (lf 33200369319)) (node (lf 32939281045) (lf 9018625780370446) (lf 32939281045) (lf 32939281045)) (node (lf 16271069753) (lf 8176268602279996) (lf 16271069753) (lf 16271069753))) (node (node (lf 20003) (lf 7472851201331224) (lf 20003) (lf 20003)) (node (lf 8471211551) (lf 12662652016648) (lf 8471211551) (lf 8471211551)) (node (lf 128715) (lf 8316450967156756) (lf 128715) (lf 128715)) (lf 206089))) (node (node (node (lf 9802355205) (lf 211297) (lf 9802355205) (lf 9802355205)) (node (lf 14641550885) (lf 8952247060316206) (lf 14641550885) (lf 14641550885)) (node (lf 28104297097) (lf 8388192490790920) (lf 28104297097) (lf 28104297097)) (node (lf 62770887) (lf 8597241167111206) (lf 62770887) (lf 62770887))) (node (node (lf 27824823943) (lf 51207214) (lf 27824823943) (lf 27824823943)) (node (lf 15450531347) (lf 26876112968) (lf 15450531347) (lf 15450531347)) (node (lf 10892382737) (lf 15967641956364) (lf 10892382737) (lf 10892382737)) (node (lf 62771921) (lf 8316180115779634) (lf 62771921) (lf 62771921))) (node (node (lf 20574972553) (lf 25002275856) (lf 20574972553) (lf 20574972553)) (node (lf 31748663) (lf 15971283161130) (lf 31748663) (lf 31748663)) (node (lf 111303) (lf 6909075267811342) (lf 111303) (lf 111303)) (node (lf 65922747) (lf 9023442317793340) (lf 65922747) (lf 65922747))) (node (node (lf 5298136284355380230) (lf 27421874206) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25683648159) (lf 6273006981097480) (lf 25683648159) (lf 25683648159)) (node (lf 113357) (lf 8174203796737060) (lf 113357) (lf 113357)) (lf 220447)))) (node (node (node (node (lf 71303) (lf 210231) (lf 71303) (lf 71303)) (node (lf 7661177353) (lf 30108860456) (lf 7661177353) (lf 7661177353)) (node (lf 30789702341) (lf 7329775102217224) (lf 30789702341) (lf 30789702341)) (node (lf 6381115388755739682) (lf 9019453366887460) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 27017945737) (lf 201071) (lf 27017945737) (lf 27017945737)) (node (lf 8468059687) (lf 27429214266) (lf 8468059687) (lf 8468059687)) (node (lf 105037) (lf 16374323223564) (lf 105037) (lf 105037)) (node (lf 29153899) (lf 8319477040074790) (lf 29153899) (lf 29153899))) (node (node (lf 28089589385) (lf 83580) (lf 28089589385) (lf 28089589385)) (node (lf 30696981) (lf 28363475980) (lf 30696981) (lf 30696981)) (node (lf 30253882057) (lf 16383181627404) (lf 30253882057) (lf 30253882057)) (node (lf 65922739) (lf 6909080904955960) (lf 65922739) (lf 65922739))) (node (node (lf 49102491) (lf 17474107535376) (lf 49102491) (lf 49102491)) (node (lf 25685227187) (lf 16795920558136) (lf 25685227187) (lf 25685227187)) (node (lf 31765065) (lf 9023573582732302) (lf 31765065) (lf 31765065)) (node (lf 34560929471) (lf 8389851421921360) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 9705989) (lf 213321) (lf 9705989) (lf 9705989)) (node (lf 31317117577) (lf 25009615916) (lf 31317117577) (lf 31317117577)) (node (lf 60658375) (lf 8175024672367624) (lf 60658375) (lf 60658375)) (node (lf 28627557) (lf 8597928093448228) (lf 28627557) (lf 28627557))) (node (node (lf 53288587) (lf 211325) (lf 53288587) (lf 53288587)) (node (lf 45960847) (lf 52492360) (lf 45960847) (lf 45960847)) (node (lf 31864494789) (lf 15964957591564) (lf 31864494789) (lf 31864494789)) (node (lf 12815647313021004) (lf 9019866489057322) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 22292997) (lf 5569595485728784) (lf 22292997) (lf 22292997)) (node (lf 7664848407) (lf 14522128550932) (lf 7664848407) (lf 7664848407)) (node (lf 108179) (lf 6485213532145678) (lf 108179) (lf 108179)) (node (lf 33354359) (lf 8600954434801720) (lf 33354359) (lf 33354359))) (node (node (lf 25677346447) (lf 7190139271932952) (lf 25677346447) (lf 25677346447)) (node (lf 8809175004828826) (lf 16795923703876) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 6237280849675981850) (lf 7330601346556948) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 197891))) (node (node (node (lf 39654023) (lf 211285) (lf 39654023) (lf 39654023)) (node (lf 31590275755) (lf 27694505006) (lf 31590275755) (lf 31590275755)) (node (lf 14116229641) (lf 9020136803563528) (lf 14116229641) (lf 14116229641)) (node (lf 62245541) (lf 9023164218658852) (lf 62245541) (lf 62245541))) (node (node (lf 10615537167) (lf 51195928) (lf 10615537167) (lf 10615537167)) (node (lf 45961873) (lf 34146942036) (lf 45961873) (lf 45961873)) (node (lf 27836386959) (lf 16240641856524) (lf 27836386959) (lf 27836386959)) (node (lf 66969323) (lf 8319477576945706) (lf 66969323) (lf 66969323))) (node (node (lf 41758355) (lf 8948394743058448) (lf 41758355) (lf 41758355)) (node (lf 24608853655) (lf 16795915315236) (lf 24608853655) (lf 24608853655)) (node (lf 8599858840176788) (lf 8174475721856014) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925770117427256) (lf 9020693538703420) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 87715) (lf 15413595389976) (lf 87715) (lf 87715)) (node (lf 17062196767) (lf 16236078438408) (lf 17062196767) (lf 17062196767)) (node (lf 113245) (lf 9020688169994260) (lf 113245) (lf 113245)) (lf 203021))) (node (node (node (lf 9808654857) (lf 218465) (lf 9808654857) (lf 9808654857)) (node (lf 8199096845) (lf 26891292726) (lf 8199096845) (lf 8199096845)) (node (lf 31327621769) (lf 8389841758244872) (lf 31327621769) (lf 31327621769)) (node (lf 8671741968485542) (lf 8316178505166886) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7259957204161670) (lf 48842298) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32662972051) (lf 7895895551027278) (lf 32662972051) (lf 32662972051)) (node (lf 13040392721) (lf 17616915689484) (lf 13040392721) (lf 13040392721)) (node (lf 122577) (lf 8316454993688626) (lf 122577) (lf 122577))) (node (node (lf 29173822101) (lf 28491950096) (lf 29173822101) (lf 29173822101)) (node (lf 31748649) (lf 17620550615082) (lf 31748649) (lf 31748649)) (node (lf 126675) (lf 8386818906552334) (lf 126675) (lf 126675)) (node (lf 17346914877) (lf 8176268870715454) (lf 17346914877) (lf 17346914877))) (node (node (lf 5299825684776764422) (lf 41480222) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 13150432353438) (lf 9017388024473608) (lf 13150432353438) (lf 13150432353438)) (node (lf 48671) (lf 9018628733160484) (lf 48671) (lf 48671)) (lf 207141)))) (node (node (node (node (lf 75403) (lf 210235) (lf 75403) (lf 75403)) (node (lf 44388005) (lf 7191378370007080) (lf 44388005) (lf 44388005)) (node (lf 30791801541) (lf 8596412506852360) (lf 30791801541) (lf 30791801541)) (node (lf 117443) (lf 7331015810904100) (lf 117443) (lf 117443))) (node (node (lf 7047339141565572) (lf 218023) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14914706987) (lf 48820282) (lf 14914706987) (lf 14914706987)) (node (lf 14651005509) (lf 12664262633484) (lf 14651005509) (lf 14651005509)) (node (lf 62248651) (lf 9023439365003302) (lf 62248651) (lf 62248651))) (node (node (lf 75283) (lf 14045636759587) (lf 75283) (lf 75283)) (node (lf 14961173) (lf 28369254412) (lf 14961173) (lf 14961173)) (node (lf 30253882001) (lf 16386402865164) (lf 30253882001) (lf 30253882001)) (node (lf 31779443) (lf 8386824543696952) (lf 31779443) (lf 31779443))) (node (node (lf 58030741) (lf 21246262296) (lf 58030741) (lf 58030741)) (node (lf 25416263323) (lf 14526165583932) (lf 25416263323) (lf 25416263323)) (node (lf 56994505) (lf 6625951826855956) (lf 56994505) (lf 56994505)) (node (lf 9024756340350174) (lf 9023582441102416) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 18106885) (lf 212301) (lf 18106885) (lf 18106885)) (node (lf 8175441434724488) (lf 28499290156) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 8106588688450694) (lf 7331012052807688) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 30726757) (lf 9020278000614436) (lf 30726757) (lf 30726757))) (node (node (lf 10339228171) (lf 219517) (lf 10339228171) (lf 10339228171)) (node (lf 62742159) (lf 30118297676) (lf 62742159) (lf 62742159)) (node (lf 16245767640260) (lf 17614231324684) (lf 16245767640260) (lf 16245767640260)) (node (lf 62248653) (lf 8316453919946794) (lf 62248653) (lf 62248653))) (node (node (lf 40184453) (lf 7469551592681488) (lf 40184453) (lf 40184453)) (node (lf 25684176563) (lf 15971277393940) (lf 25684176563) (lf 25684176563)) (node (lf 6128138514200037396) (lf 8174063404992526) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64874167) (lf 9023441780922424) (lf 64874167) (lf 64874167))) (node (node (lf 15281266963598) (lf 27420301336) (lf 15281266963598) (lf 15281266963598)) (node (lf 16021037) (lf 17623383081064) (lf 16021037) (lf 16021037)) (node (lf 128733) (lf 6627326216400916) (lf 128733) (lf 128733)) (lf 201987))) (node (node (node (lf 43851399) (lf 218453) (lf 43851399) (lf 43851399)) (node (lf 6556273527833738) (lf 45676590) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5912387943877871624) (lf 9020274242518024) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 8601235784829092) (lf 9023576535522340) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 27821153931) (lf 15419376713758) (lf 27821153931) (lf 27821153931)) (node (lf 88745) (lf 63608) (lf 88745) (lf 88745)) (node (lf 8389164252632206) (lf 12668289180684) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 66969295) (lf 9023439901874218) (lf 66969295) (lf 66969295))) (node (node (lf 48049799) (lf 23391656976) (lf 48049799) (lf 48049799)) (node (lf 8668436978558118) (lf 14522670142502) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 61017) (lf 6697281838933006) (lf 61017) (lf 61017)) (node (lf 128635) (lf 8599305704218684) (lf 128635) (lf 128635))) (node (node (lf 5263725831013024772) (lf 7259546749259806) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062190623) (lf 5850382196022280) (lf 17062190623) (lf 17062190623)) (node (lf 24422989) (lf 9023162071175188) (lf 24422989) (lf 24422989)) (lf 206095))) (node (node (node (lf 4758337233296296964) (lf 207203) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 45438629) (lf 30112530486) (lf 45438629) (lf 45438629)) (node (lf 8177644761352328) (lf 9023435338471432) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12674634408839208) (lf 6909078489036838) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 74257) (lf 52512328) (lf 74257) (lf 74257)) (node (lf 16654588003474) (lf 17484844953696) (lf 16654588003474) (lf 16654588003474)) (node (lf 11828556983734288) (lf 15968178829324) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 67490513) (lf 8598067411450930) (lf 67490513) (lf 67490513))) (node (node (lf 14868143221908) (lf 34129116176) (lf 14868143221908) (lf 14868143221908)) (node (lf 24878076056) (lf 14525089216562) (lf 24878076056) (lf 24878076056)) (node (lf 126663) (lf 9020275047824398) (lf 126663) (lf 126663)) (node (lf 6849983639570143292) (lf 8601230118017086) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 6415535501558918) (lf 14589766969374) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17480430476446) (lf 6485212726839304) (lf 17480430476446) (lf 17480430476446)) (node (lf 114335) (lf 6696735035905060) (lf 114335) (lf 114335)) (lf 202023))))) (node (node (node (node (node (lf 9739) (lf 203051) (lf 9739) (lf 9739)) (node (lf 86569) (lf 7259960408300584) (lf 86569) (lf 86569)) (node (lf 100933) (lf 8314800089090056) (lf 100933) (lf 100933)) (node (lf 15491736383696) (lf 8596691142857764) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 22722974343) (lf 209257) (lf 22722974343) (lf 22722974343)) (node (lf 31859235499) (lf 7262023871666230) (lf 31859235499) (lf 31859235499)) (node (lf 54368971) (lf 11701380979724) (lf 54368971) (lf 54368971)) (node (lf 61198025) (lf 8597928361883686) (lf 61198025) (lf 61198025))) (node (node (lf 10876100105) (lf 55658068) (lf 10876100105) (lf 10876100105)) (node (lf 14968341) (lf 14527762571272) (lf 14968341) (lf 14968341)) (node (lf 28105874065) (lf 16243326221324) (lf 28105874065) (lf 28105874065)) (node (lf 124531) (lf 9021516830253106) (lf 124531) (lf 124531))) (node (node (lf 9925982692320266) (lf 7262018771392528) (lf 9925982692320266) (lf 9925982692320266)) (node (lf 95803) (lf 16797529598002) (lf 95803) (lf 95803)) (node (lf 25473621) (lf 8599299530203150) (lf 25473621) (lf 25473621)) (node (lf 17347436095) (lf 9023168513626180) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 6836920372497540) (lf 222127) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 61166247) (lf 14041353328680) (lf 61166247) (lf 61166247)) (node (lf 8036082504795268) (lf 7330049980126216) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124651) (lf 9019865683750948) (lf 124651) (lf 124651))) (node (node (lf 71179) (lf 214393) (lf 71179) (lf 71179)) (node (lf 14914706959) (lf 14593526114362) (lf 14914706959) (lf 14914706959)) (node (lf 5984022775292528652) (lf 11704333781004) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65918635) (lf 8597241703982122) (lf 65918635) (lf 65918635))) (node (node (lf 47000211) (lf 14183643782220) (lf 47000211) (lf 47000211)) (node (lf 30702101) (lf 31730751500) (lf 30702101) (lf 30702101)) (node (lf 59089553) (lf 17623895037964) (lf 59089553) (lf 59089553)) (node (lf 32946899156) (lf 8317005554812984) (lf 32946899156) (lf 32946899156))) (node (node (lf 29577262228) (lf 7892864646271000) (lf 29577262228) (lf 29577262228)) (node (lf 25684694683) (lf 17617452574268) (lf 25684694683) (lf 25684694683)) (node (lf 48733) (lf 6485351776406548) (lf 48733) (lf 48733)) (node (lf 131713) (lf 9023585662327912) (lf 131713) (lf 131713)))) (node (node (node (lf 51718789) (lf 215375) (lf 51718789) (lf 51718789)) (node (lf 5370334616419582986) (lf 7191378906877996) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 14114132551) (lf 6697968228399112) (lf 14114132551) (lf 14114132551)) (node (lf 26511909) (lf 8317827504185380) (lf 26511909) (lf 26511909))) (node (node (lf 9434640309819914) (lf 215423) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 32123999887) (lf 30118821966) (lf 32123999887) (lf 32123999887)) (node (lf 14919441935) (lf 17614499761164) (lf 14919441935) (lf 14919441935)) (node (lf 122479) (lf 7331841249937450) (lf 122479) (lf 122479))) (node (node (lf 8139287) (lf 6133644954980368) (lf 8139287) (lf 8139287)) (node (lf 25684176535) (lf 15348377084964) (lf 25684176535) (lf 25684176535)) (node (lf 32940337813) (lf 6626088460504078) (lf 32940337813) (lf 32940337813)) (node (lf 17345867369) (lf 8316593774820412) (lf 17345867369) (lf 17345867369))) (node (node (lf 25443857) (lf 39909400) (lf 25443857) (lf 25443857)) (node (lf 49640620) (lf 17624993693812) (lf 49640620) (lf 49640620)) (node (lf 108235) (lf 8597651068055572) (lf 108235) (lf 108235)) (lf 198921))) (node (node (node (lf 70153) (lf 210267) (lf 70153) (lf 70153)) (node (lf 88621) (lf 14179597589550) (lf 88621) (lf 88621)) (node (lf 31325523593) (lf 9020686559381512) (lf 31325523593) (lf 31325523593)) (node (lf 62771943) (lf 6486178826052646) (lf 62771943) (lf 62771943))) (node (node (lf 23529856651) (lf 51206188) (lf 23529856651) (lf 23529856651)) (node (lf 15494707) (lf 14045648296008) (lf 15494707) (lf 15494707)) (node (lf 13040393805) (lf 13081412923404) (lf 13040393805) (lf 13040393805)) (node (lf 67493613) (lf 6908805221740594) (lf 67493613) (lf 67493613))) (node (node (lf 7656974857) (lf 7049400708787216) (lf 7656974857) (lf 7656974857)) (node (lf 94777) (lf 14525087119402) (lf 94777) (lf 94777)) (node (lf 6165082517612825622) (lf 8597650262749198) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66975475) (lf 9023167439884348) (lf 66975475) (lf 66975475))) (node (node (lf 15691169481860) (lf 24469072926) (lf 15691169481860) (lf 15691169481860)) (node (lf 25684696735) (lf 8594763239398408) (lf 25684696735) (lf 25684696735)) (node (lf 115421) (lf 6485353923890212) (lf 115421) (lf 115421)) (lf 220441)))) (node (node (node (node (lf 75397) (lf 199987) (lf 75397) (lf 75397)) (node (lf 7661178377) (lf 27424495656) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336398889988) (lf 6274243931687944) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 52837) (lf 7330603494040612) (lf 52837) (lf 52837))) (node (node (lf 22722974341) (lf 207213) (lf 22722974341) (lf 22722974341)) (node (lf 31859235493) (lf 8952248134058038) (lf 31859235493) (lf 31859235493)) (node (lf 54367883) (lf 14312731057164) (lf 54367883) (lf 54367883)) (node (lf 61182633) (lf 8177090283216934) (lf 61182633) (lf 61182633))) (node (node (lf 21242381) (lf 58820192) (lf 21242381) (lf 21242381)) (node (lf 30702131) (lf 28358748172) (lf 30702131) (lf 30702131)) (node (lf 59089615) (lf 17618526308364) (lf 59089615) (lf 59089615)) (node (lf 65923827) (lf 9023440975616050) (lf 65923827) (lf 65923827))) (node (node (lf 95899) (lf 14175572106256) (lf 95899) (lf 95899)) (node (lf 8471209515) (lf 14526164535352) (lf 8471209515) (lf 8471209515)) (node (lf 25473609) (lf 8600948797657102) (lf 25473609) (lf 25473609)) (node (lf 6886012573489609790) (lf 9023580830489668) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 9703941) (lf 206149) (lf 9703941) (lf 9703941)) (node (lf 61166245) (lf 22581145640) (lf 61166245) (lf 61166245)) (node (lf 20746823) (lf 9018899852973064) (lf 20746823) (lf 20746823)) (node (lf 124579) (lf 8175715625236516) (lf 124579) (lf 124579))) (node (node (lf 11279883) (lf 221561) (lf 11279883) (lf 11279883)) (node (lf 45962895) (lf 28506630216) (lf 45962895) (lf 45962895)) (node (lf 28105348805) (lf 13078728558604) (lf 28105348805) (lf 28105348805)) (node (lf 16805844525) (lf 8175441552633898) (lf 16805844525) (lf 16805844525))) (node (node (lf 76309) (lf 17483252431956) (lf 76309) (lf 76309)) (node (lf 8470687283) (lf 34418262028) (lf 8470687283) (lf 8470687283)) (node (lf 109267) (lf 8595176361568270) (lf 109267) (lf 109267)) (node (lf 32946899156) (lf 8599305167347768) (lf 32946899156) (lf 32946899156))) (node (node (lf 16530959) (lf 11977621527576) (lf 16530959) (lf 16530959)) (node (lf 6697975103968410) (lf 14527778299972) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 42523) (lf 9018901463585812) (lf 42523) (lf 42523)) (node (lf 17346916961) (lf 9023998784497774) (lf 17346916961) (lf 17346916961)))) (node (node (node (lf 10228231) (lf 203089) (lf 10228231) (lf 10228231)) (node (lf 5372024291182003210) (lf 25010140206) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 11964549641) (lf 8316449356544008) (lf 11964549641) (lf 11964549641)) (node (lf 61196965) (lf 8319476771639332) (lf 61196965) (lf 61196965))) (node (node (lf 6316368399) (lf 37783056) (lf 6316368399) (lf 6316368399)) (node (lf 45963945) (lf 30120394836) (lf 45963945) (lf 45963945)) (node (lf 6020685853485732878) (lf 13079533868044) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12885122300288046) (lf 8177090820087850) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 41759383) (lf 7259544870211600) (lf 41759383) (lf 41759383)) (node (lf 25683650215) (lf 15349719267364) (lf 25683650215) (lf 25683650215)) (node (lf 8600134121530564) (lf 6485625849009166) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17345860153) (lf 8317006091683900) (lf 17345860153) (lf 17345860153))) (node (node (lf 22051) (lf 7895888303269912) (lf 22051) (lf 22051)) (node (lf 17062196791) (lf 12937530972168) (lf 17062196791) (lf 17062196791)) (node (lf 104091) (lf 8597925945964564) (lf 104091) (lf 104091)) (lf 208137))) (node (node (node (lf 5509489161) (lf 213345) (lf 5509489161) (lf 5509489161)) (node (lf 8199099917) (lf 25012237366) (lf 8199099917) (lf 8199099917)) (node (lf 31329718981) (lf 8599298724896776) (lf 31329718981) (lf 31329718981)) (node (lf 62770855) (lf 9019453635322918) (lf 62770855) (lf 62770855))) (node (node (lf 27829026447) (lf 14044991363118) (lf 27829026447) (lf 27829026447)) (node (lf 5516420955310408722) (lf 7895482965728332) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 13040393745) (lf 16242520911884) (lf 13040393745) (lf 13040393745)) (node (lf 122601) (lf 8597655094587442) (lf 122601) (lf 122601))) (node (node (lf 24870465161) (lf 26881331216) (lf 24870465161) (lf 24870465161)) (node (lf 16255315497) (lf 16246161070122) (lf 16255315497) (lf 16255315497)) (node (lf 126681) (lf 7331287736023054) (lf 126681) (lf 126681)) (node (lf 65918651) (lf 9023579756747836) (lf 65918651) (lf 65918651))) (node (node (lf 5299825684777029154) (lf 27690310686) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 34275684015) (lf 6624850704607240) (lf 34275684015) (lf 34275684015)) (node (lf 49759) (lf 8314941286140964) (lf 49759) (lf 49759)) (lf 198949)))) (node (node (node (node (lf 75399) (lf 213303) (lf 75399) (lf 75399)) (node (lf 14107824677) (lf 44101672) (lf 14107824677) (lf 14107824677)) (node (lf 27567426181) (lf 8174200038640648) (lf 27567426181) (lf 27567426181)) (node (lf 118501) (lf 6627328363884580) (lf 118501) (lf 118501))) (node (node (lf 27022140041) (lf 203119) (lf 27022140041) (lf 27022140041)) (node (lf 6319525391) (lf 27697650746) (lf 6319525391) (lf 6319525391)) (node (lf 10891859525) (lf 16786641656844) (lf 10891859525) (lf 10891859525)) (node (lf 28628523) (lf 8389845784776742) (lf 28628523) (lf 28628523))) (node (node (lf 54862479) (lf 99964) (lf 54862479) (lf 54862479)) (node (lf 16020005) (lf 28364526604) (lf 16020005) (lf 16020005)) (node (lf 54893257) (lf 16795500060684) (lf 54893257) (lf 54893257)) (node (lf 8813030826419378) (lf 7331293373167672) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 49100435) (lf 17474107537424) (lf 49100435) (lf 49100435)) (node (lf 25685227179) (lf 16797531170872) (lf 25685227179) (lf 25685227179)) (node (lf 23368217) (lf 9023985899595790) (lf 23368217) (lf 23368217)) (node (lf 34291445439) (lf 9023170124238928) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 18094597) (lf 214345) (lf 18094597) (lf 18094597)) (node (lf 48583305) (lf 26888671276) (lf 48583305) (lf 48583305)) (node (lf 52792967) (lf 8597237140579336) (lf 52792967) (lf 52792967)) (node (lf 30724709) (lf 9020140561659940) (lf 30724709) (lf 30724709))) (node (node (lf 44906123) (lf 212349) (lf 44906123) (lf 44906123)) (node (lf 62742183) (lf 34143796296) (lf 62742183) (lf 62742183)) (node (lf 31867640517) (lf 16239836547084) (lf 31867640517) (lf 31867640517)) (node (lf 12815647313020972) (lf 6697972791801898) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 40184467) (lf 5921439209238544) (lf 40184467) (lf 40184467)) (node (lf 8470160935) (lf 14522665423892) (lf 8470160935) (lf 8470160935)) (node (lf 109141) (lf 6625951021549582) (lf 109141) (lf 109141)) (node (lf 31780407) (lf 9023166903013432) (lf 31780407) (lf 31780407))) (node (node (lf 25677344399) (lf 7893826718952472) (lf 25677344399) (lf 25677344399)) (node (lf 8809037429298330) (lf 17620557430852) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114397) (lf 8315763772384276) (lf 114397) (lf 114397)) (lf 199555))) (node (node (node (lf 43848327) (lf 212309) (lf 43848327) (lf 43848327)) (node (lf 25144678027) (lf 28499814446) (lf 25144678027) (lf 25144678027)) (node (lf 5912387943877872708) (lf 6909211901459464) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64342725) (lf 8390120394250276) (lf 64342725) (lf 64342725))) (node (node (lf 4865508142411944966) (lf 26212364312) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 89769) (lf 58781792) (lf 89769) (lf 89769)) (node (lf 32132404879) (lf 16378081334284) (lf 32132404879) (lf 32132404879)) (node (lf 62772943) (lf 8389846321647658) (lf 62772943) (lf 62772943))) (node (node (lf 48049811) (lf 23123220496) (lf 48049811) (lf 48049811)) (node (lf 33199842983) (lf 16797525927972) (lf 33199842983) (lf 33199842983)) (node (lf 8600133718083732) (lf 8315213211259918) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6777679273082794040) (lf 8177093236006972) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 91811) (lf 20433661976) (lf 91811) (lf 91811)) (node (lf 8470158879) (lf 16785836349448) (lf 8470158879) (lf 8470158879)) (node (lf 25475669) (lf 8599300335509524) (lf 25475669) (lf 25475669)) (lf 206093))) (node (node (node (lf 4757210232804084740) (lf 220075) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14645746213) (lf 27428165686) (lf 14645746213) (lf 14645746213)) (node (lf 8177645701663940) (lf 8600947992350728) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 119401) (lf 8597653483974694) (lf 119401) (lf 119401))) (node (node (lf 7259959083474570) (lf 51213370) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32664020627) (lf 15421648453716) (lf 32664020627) (lf 32664020627)) (node (lf 13040390673) (lf 13081949796364) (lf 13040390673) (lf 13040390673)) (node (lf 121577) (lf 8597929972496434) (lf 121577) (lf 121577))) (node (node (lf 29173822089) (lf 30102568976) (lf 29173822089) (lf 29173822089)) (node (lf 31748633) (lf 17622161227818) (lf 31748633) (lf 31748633)) (node (lf 108183) (lf 9020137608869902) (lf 108183) (lf 108183)) (node (lf 17346910781) (lf 8177093504442430) (lf 17346910781) (lf 17346910781))) (node (node (lf 24607806119) (lf 41482270) (lf 24607806119) (lf 24607806119)) (node (lf 17480431529134) (lf 5851894024521736) (lf 17480431529134) (lf 17480431529134)) (node (lf 115423) (lf 6274522567693348) (lf 115423) (lf 115423)) (lf 208165)))) (node (node (node (node (lf 83595) (lf 212283) (lf 83595) (lf 83595)) (node (lf 24874667685) (lf 7261747114709032) (lf 24874667685) (lf 24874667685)) (node (lf 28642216581) (lf 9018624975064072) (lf 28642216581) (lf 28642216581)) (node (lf 117411) (lf 8175440747327524) (lf 117411) (lf 117411))) (node (node (lf 7048438653193348) (lf 212339) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14910510607) (lf 48822330) (lf 14910510607) (lf 14910510607)) (node (lf 10891856397) (lf 16237689055244) (lf 10891856397) (lf 10891856397)) (node (lf 62248619) (lf 9023576803957798) (lf 62248619) (lf 62248619))) (node (node (lf 13380115) (lf 14045667956808) (lf 13380115) (lf 13380115)) (node (lf 30700069) (lf 29979867148) (lf 30700069) (lf 30700069)) (node (lf 54893201) (lf 16798721298444) (lf 54893201) (lf 54893201)) (node (lf 16808995413) (lf 8597930777802808) (lf 16808995413) (lf 16808995413))) (node (node (lf 49362068) (lf 7258858749180952) (lf 49362068) (lf 49362068)) (node (lf 33738290867) (lf 15971287879740) (lf 33738290867) (lf 33738290867)) (node (lf 56994457) (lf 7329639273875476) (lf 56994457) (lf 56994457)) (node (lf 9024756340341950) (lf 9023994757965904) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 39129733) (lf 216397) (lf 39129733) (lf 39129733)) (node (lf 87595) (lf 30109909036) (lf 87595) (lf 87595)) (node (lf 102985) (lf 8175436989231112) (lf 102985) (lf 102985)) (node (lf 28625477) (lf 7331840444631076) (lf 28625477) (lf 28625477))) (node (node (lf 10346570253) (lf 221565) (lf 10346570253) (lf 10346570253)) (node (lf 25681548967) (lf 53538892) (lf 25681548967) (lf 25681548967)) (node (lf 16247379040970) (lf 12666678561804) (lf 16247379040970) (lf 16247379040970)) (node (lf 62245581) (lf 8386822664648746) (lf 62245581) (lf 62245581))) (node (node (lf 55915157) (lf 5921851526102032) (lf 55915157) (lf 55915157)) (node (lf 24878343847) (lf 16246155302932) (lf 24878343847) (lf 24878343847)) (node (lf 6128983214411523092) (lf 8314800894396430) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66973415) (lf 8601366751665208) (lf 66973415) (lf 66973415))) (node (node (lf 15281266961550) (lf 27688737816) (lf 15281266961550) (lf 15281266961550)) (node (lf 32799291) (lf 16799283079276) (lf 32799291) (lf 32799291)) (node (lf 113307) (lf 6697694961102868) (lf 113307) (lf 113307)) (lf 203659))) (node (node (node (lf 52240007) (lf 221525) (lf 52240007) (lf 52240007)) (node (lf 8245948290520738) (lf 34136980526) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 28104298181) (lf 7331836686534664) (lf 28104298181) (lf 28104298181)) (node (lf 118375) (lf 9023988852385828) (lf 118375) (lf 118375))) (node (node (lf 21378702983) (lf 26213937182) (lf 21378702983) (lf 21378702983)) (node (lf 88721) (lf 66649208) (lf 88721) (lf 88721)) (node (lf 8389164252630158) (lf 16241715602444) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 66969263) (lf 9023577340828714) (lf 66969263) (lf 66969263))) (node (node (lf 6414433838244998) (lf 7189588442373136) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8668436978558102) (lf 14525086070822) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 61011) (lf 8597237945885710) (lf 61011) (lf 61011)) (node (lf 33356411) (lf 9021518172430396) (lf 33356411) (lf 33356411))) (node (node (lf 11842341913732) (lf 7892865451577374) (lf 11842341913732) (lf 11842341913732)) (node (lf 5733016294024305694) (lf 6624438387743752) (lf 5733016294024305694) (lf 5733016294024305694)) (node (lf 32815701) (lf 8601224480872468) (lf 32815701) (lf 32815701)) (lf 208143))) (node (node (node (lf 4758337233298133510) (lf 199017) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 49633963) (lf 47771702) (lf 49633963) (lf 49633963)) (node (lf 8177645701663880) (lf 9023572777425928) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12673603213496360) (lf 7331290957248550) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 2285640201) (lf 52528712) (lf 2285640201) (lf 2285640201)) (node (lf 16655124874386) (lf 14519709476872) (lf 16655124874386) (lf 16655124874386)) (node (lf 11828556983210000) (lf 16243057784844) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 131817) (lf 9020279879662642) (lf 131817) (lf 131817))) (node (node (lf 7612489329617032) (lf 7191375148781584) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 48589992) (lf 14526162962482) (lf 48589992) (lf 48589992)) (node (lf 102039) (lf 8176262428264462) (lf 102039) (lf 102039)) (node (lf 6849983639570135100) (lf 9023442586228798) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 8104935923207842) (lf 14589768017950) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 35395) (lf 6625950216243208) (lf 35395) (lf 35395)) (node (lf 115297) (lf 7330053738222628) (lf 115297) (lf 115297)) (lf 207143))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84bca9a398612b0ef980601a87fe323881e29b8e61847d1123f783be601806a31d9f62103842e61ea11614698d634b8d7280d892a62fa11e619a12719f86fd848c0c6101611f0ef980618886265f898de846c08e7f661170e983be601989680886161929866637867e844ce227d9510745091050cbc3320cb804d3e9d1663e9610f05697a53f5d00e3df8fd5842cd326364f6b3da80113dccf720045f6b38898dd3f3c7fe3218a72208496f0e89f69258c96e2588ba53e2cf8a3f361072e6897d0f2c3a232783c9840ccaa83fc3a20f260fb02f8b0583dc80221560f30318b0580dcd2e0e7815a251a03583bc0ba10060eb0599fa9839c3fa0ff802a31084c9838ccd663460df32c83c30e883c180de03612560db8218d71448c24e81b4f873e19121835d1623fc60d32619865833c3a20248cb60f260cb31e87fe01b89462088e4a35d60c724a81913dfcf7e3fe6053814984d830cd2e124606734d8d3a2e9604b0ce8ba5477d7a6635880262f897a25191dd0f3c3a232c8e220f3801e17e4f6f63789873888e510efc3a23dba06661e89865f8860e812863219083be619984e62598de103843a1178e220e78cb260a98d20f38cc6007a06e17e97a61c3872a19698b280e83de82da0bf3fd9166402607710e83a2155a0ba0f18c2e30ca07582ec016006840231084c1384c55612f43bf3dba05e62f83a20f08e120ef60b7056849e34c8d2e636a0b337498d580ec52a80e984d82bc31e1d9603b1498546150a03982ac3a20f360a78238fa180bc3a280b60a3200809232d884d827c8020248cb6214609b0e88c9e0f0608f4589005261cf6e0e8808a26198d632a83cd261d7a63db83a2261a04a6136077100949700a84c1261c4e6356808a3dba06661e83a20f38c9e32d8cb263498be63789463a6949625ec9862dd89793dbc3a2145851213e98d662597a6613a0763db98be2008cb60f28456117987a82397e2826a09e214a092825609f2a686366376097200a096215609b093860661960970138bda245897d824c02e21b828a2d288fd823d87a18c9895822cd76821c192820d11e3ebd0d63eb607f2cea07b2f58aa5811cfaa80fd1424164f6f5e9806e14598d62518c7e1ff851262584fa613a0760568d2e0e784ce0e8a03e0f28c3632c98de3bc8d76444911a3db8f7e401905a12688221c3871a29c986681197e180fd7a601b8516635894614484fa613815a13383a210e845e60a98d2331a07a3dba03d81ed8d65e98c7e1ff815a34b839e625900643c849a30a870e1c68e0e61985fe09382560cf60770568d2e0e784ce0e8801e014809202298be5f887fe31f89460648fa23ea8f6e3df9006416849a208870e1c68a72619a073637a06f38885fd819c4560e8a05e62fa0660f08e1302297e25e98052007801a1ff83a230c8c363198c9e32a8cb263498d6637894629c8822414905a3db8f7e3fc90f23ea8e12613a06b05684e60644e131308526158855e15598da5f0982a34a8cc2028839a30a83ea384865a17e9865819c456818c3a20ef605f0e8809232d83c5816d11a815d1423f9604f3548172131604b81297e2813987a11583c20ef8c3232c801a63784c618a864e619a0531cd9895813c63218386426259866637873632c8e2217f801e0f3604b02283be0f3845630d8cb261e98de18d861262598661cda04709385fd810cd3e362603f3e8819180ed7c2636816635284c180dcd7280cd006458911180bc72a17c85f60078c360f3602b2f18b363034fd70e780a214b83e107cd1863f541ef07b802a07c60273888e59808d80662586465f8601f1b786f24d853270eb83160c785fd4c8d32239293256d0e01e6d0864e717601f19286526e5601b0278cc60f860170eb9fca013824e0d060132b58ad20c6a00f05c8ba5802e00a6228e92621600b3a78e9a64060072b58ad2058a00305a8ba57ffd13a41c5ffb2fb8b422918c0d5f9c1be7fb57d35f497e618898155f4c62a18997d17fdc02e0059ff30a283417fbc3120dc5fb72fc9fb57fac39a0e5839e6f248df23788c22c15fe735384c17f8cede3b68c617f7c326013490333183e523dc9022b688f57f6c8022a68cae2155fd70e88cb60f3533f149819e4cf4d433518d422e95fd33868e517f3cb4a0bf533f4cd81a64cf5fcb0c5831a0135fc72d283017f0d0de342d17242b4d073428c1e3415fbf0c98175253c90a2535fbb2fd8b063cb8ba57edc86626f5fb33b58f417ebced638a85fd7eacd4a1325fa712e84c20c78d4e0c1cd522e942f30c18ae20bc509b226881a27f87634159166426475f1d88ba21d75fa334b8d6d7e7ccc234c8d9d7e6c2aa0c883817e5c59a1025f930ca83757e3c5ce19c5f8b04c88f97e1cb321b88ea97e0c2f60be81261bf5f7f4fa95ae0e392f12d3d3ea56b838a4e24ab32958ab22d38a7d7dec3120dd5f774e286d653f5f735f882ca61e5f6f3158c327dac08a0f35f6709385f97d8c3960ee5963658806a01797a1658d9620159801) (ReplayFast.packedGroup 6 0x3624683178848e62585ee19f982a19e98b219683be601839601e868261384d21a18fde45884933fc90061244687845a1351a0c3ae17b867e60a867a1788cd27da98b280e9462158a189178c48e62585ee19f982a19e98b233485e21a1868219683ae0ef98060e598d613b905a3f78fe645891423fc90063ea84925e9984e215905e62f897a2519471417e03a0ef98065e9806a62598d613b865a200808e417a0ea0a284ae05986f608d85c5417d8960efa05260148570ef98060eb8cd217b868219e85e219f982a12398d64168fde4588ff25e9806a0e5865a62584ee40198b2124984e3fa90d64178c821a1960e58484a647785425f0885629b882262f88020238a8a83e804d215c3be601839617b865a123989613b905a3f79162401867e60a867a62c8ff2124984e33484a60eb85e25e98fe64508faa4469126529892a25198be200808e215884a0138c9a82454a70ef980601a8396064800a529a16a0f954a70ef98063208c2235c51df0ef98060e585ee196848e62598d613b905a3f79162401867e60a867a62c8ff2124984e33484a212983ae1a085e25e9806a3fa90d64178fe64508faa1a191de834a0ea62f897a25194a583ac3be6018396023804e025a16e0fa8c9a33198d1834c3be601806a6358c826258a6e20898be814ca9a83a505b0ef9806834905a450912e12398960ef980613b85ee19f982a19e98b2845a139416c48e62583be60184ee32085ee33485e60e5960e584905a5e9806a0eea116192840e63498de325a14239698be29b88231ff89462084f6f80a8e55123c5ee19f982a19e98b2334870e0eb8f6e1cd984e14aa05212398d65e983be601839662c982a14aa0c2402916644a900e4508fe601a83ba85ac41a84ee176634448f0ef98060e597a601aa196123900e4508fe684e83b9814ccd27dae19e5e945ef33483be601a16a63585ee13b84da81445ef85a98d60ef980617ba1aa6378c8a334870e0e597a601a9f6a62587366138d2e056a1821265f6b17b9f69869e08e3f7616b334a1a60c7a16986ac3ae38885f9869c5ee866c3ae38a85f985ac5ee33483ae0ef9806583961285a892a25898be5e98c8e01ea196867a199868d0d6417619f0ef980613584ea814619b1c383ae0ef98060e581923ea8fa245091623f990060ee840e7da85fa6258c461cd872a61398b2123852614a83fe60a6197053815a054984e5f0850234fa19315784c185ac5ee85a851a6259f6b0eb83be601864a7da85f9863e0d63f7618b63698b20ef98065848dee37c85ae63498e27ec841a3c39435845c3be6018c760e5a115861c3ae30d85f9845c3ba845a17d85ac5ee0eb85fa859cc363138d8917bccd20ef980617ba166625873661384d65e945ef0ef824e80883be601824e5f8807233485ee00b870e0eb83963db87361ca984e62ca16a19498de85e98d6830a18340391423f983ba10386fd85fc41a60a617b3288e5185ac52614a982a11183f9852cd2e0568452823849583ac64a63755e73258e51334e16a0eb83be6018396852865a19e867e62c982a84c8cd26348c76331841a0ee8fde4588ff20f983de028852614a85465f0984e83a98d9334e14a1a186820eb960e584847257998de388a06e325824e396870a2f58b3e3348aa1579e14a19e86860eb83be60186525f8824e5e985fe38aa17a5798dee25e55e762f98b25848dde37b8dfe6368f4a63598e23c38ee625195e585ec472583961285061773778dee37f98da63598e23328d2a151a1733c38d9985bc3be60183965839612215885224a88de634841a240800a06497a585ac4ce859878e62561670ef980613a97a5124c52a1c584921238c2200283e935dcd2e35d616321b804d857c15a064615b1ff8a7220761570eb802e17e61530eb8c42313840a853c02e180614b0eb83be60185f617c8e2209398de19497e1851c02a00e840a311860184fe0d20ee61330ef9806834c06a5e960cb34a8d6d3ddd0063fc84921238c2200283e1114c15a0ef980662c839611484961238d2e1c5a1326354453114982a4028f763fd91124148fde0ef980601a98b2583961283498d634b8c827d8840e104841a61e98d284f98de189865283298665f898be850cc9a1bf870a1a086860ba8cd32378b063348d2184fd82a0ef98063f7806a3209f6210698d2104987a1038c961bf870a0a9a11e61986ca1888e7a5f8a0363968a9a62f611f3258985834c3be601839684798de328a13e7d88c1e0f7866e834613f0ef980684ec41a84dcdee634612b2ce8b05847c3be84d9805114cfde11f83be601806a84798d211498663db9f62103a12a62fa036635a13a637863e849987984ecc92261612b0e983be601a12a148a13a637a12661e863a5f8824e1e2a06d84eccd60e983be601863e61e867e16983fd84ac3be601a12a637a137192a133146989584acc9a2614f6f0ef98063198c8a3db445384798d233590520ef98061828622189987a5f898de1148c96348887e84a98be)) (q (ReplayFast.packedGroup 6 0x1efc55615ba10a61343df0f787be636856e60a8cc637798d11efc3da62c85260fb98660ef98065848cca330982a634855615a844e61397c2185860a625987a7dc86fe37b869663584da0df835e4f043df0f798d624087be63649030f698b214983ee61983be6018396158856e15e984e60a97c23dd866e028900e3df83e91efc3de63583da62c85260fb98660ef98060e58f6e459900a3dd984e15785565f0982a028866e0fa8ffa450904644ba17263887be1c3871262584fe1e347bf0fb98660f698b2155982a19b855e5f0852658489023c2835e1ef4f770e5871e136a0c13dbc3da62c852644a8f6e3dd4fe73118e513dbd12a14996123668f0a240cf662408c363db490380a8e610f7c3da62c85260fb98660ef98060e58dee6348902613871e0f7982a15b856a63697c2057849e402916644a83da62c852637c8f773668f0e63843df0f698b20fb986637b98d2240984e1c785260ef98060e5866e10683de3fd9166402a0b65e949030f698b214983ee61983be6018396157855615897c260a98da028866e1068df224098e23fe8f0e450912e36645f33138e510f6c5260ef98060e583da103855a613856615c857660a97c26368412028815e34c8cca61e85f2127900e4508ffa3dd45f30ef9806156984e17c84da63584d2625870e40145f33f9914240385f13f9c3da10385260ef98060e58ffa159857215d982a5f098da10480a2332987a3ddc3ea19686fd0f6c3da15998290f6c5260fb98660ef98060e5855a61397e26358c8234b84da3dd85ce3f991424038496001800a0eea18e0f64fe70e58fe63fe83ba00083d93ddc3be60184da32083963dd91623f7a13d5f8d7e2625855a61385260ef98060e590061c3857215d97c2636815e34c8cca3f5849d5f8c3ee61983be1859805401c51a1e3450f143878d114cca236243ef114987a0ef98060fb862e401872a625473f05b8ba51abc55a34f84bd17cc57684285f11a1c3ae85145f30ef98060e5852615c849605797c10fbd0067da83ee17c845261e94061ba94810fbd0061c398b217c845261e83ae0ef98060e5960e584840e1a1984e0fb982a80e8f764588fde18e863e18b97e2637989684c873e1ce83ba3238c8262f98d602389627f643ef114987a0eb83be60186ae0fb863a18fa0225f846af0ef98061a1984e40198b217c845261e961281486aa1ab946218b853a62598da1cf8de63cf948a1ee9f924f0605362c83ae814840a33798da14e9461814d8b202e97c214d94611a1d006114987a0ef98061cd8685525ccde35294961024e1334f8e11417c3ae38986ae8538405401c45261e83be417980517cc45261e83be6018396133a05213f851a61398d65e98c8234b806a05685f2634842e0ee8fde4589006126870e417c63a18f97e244898dd17ce0ea81484fe61397a605683be601806a14698d634b8c8217c84ce114987a0e5960e584905e1caa0d260a84120ee8fde3f9916245090063ea8496149a0e281c98be251819181ce0c681c60d30eb869e335844e15983fd417e05213f984e114987a0eb98b28349f7260a853641760eb81484fe61385f2114987a0eb8ade2c08e260bf824e17f9f661ca86ae8349829838c29e1a887e981ccc9a20088de211884e2cf808e0bf51230eb9121417e0fa5f0485734c853e057849517ce05217c8856613a10e83a45f3417982a17c80ba15aa0e2114987a0ef980681c868583ec56a335844e83b60e3114987a0eb83be601840e10ba0e21006073215984e5e9815a0ef980601a851a6358d2e320905e60a85f215a80ba133845261e83ae0e583ba3f79162401849a1c3a0fa62c853a6368cde102a0ee1aa85b681c961200e82560dd81e183ec856613851a6358d2e13383be60183965e9815a401849a1c39126417982a17c856a02e83ae1a783fa10287ee16d8c4632f8cde3c28602636803a365898a07a45f3417982a215984e0eb97c283e852614d853e62c98da1a78cde102802e84498961ca85f1844c45261e83be18b980583ec856613815e114987a0ef98061a1a0eb417982a215984e133845261e83be60183961469f7263597a6159869e3208d2e01a849640391423f983ba1b49499417c856613845261e905e834c3be60198b214a86867dcc4ce0ef98060e5851a635a14a5e9505f114987a0ef98060eba0521ca905e7dc824e81cc63e81c6053114987a0ef8686601602384498dd529c24e477c3ae17c505f61e83be601841216e9345416c15e14b8495334cbc62a94857114987a0ef980613f868718b98951a0c0c610045ef0a284932f58349123c1668644453123845212445e332b8e51124c3be8084453123989617b867e60a867a62c865a0ef98060e585e21a084ce140984e5e9852a12491621144683178848e6258cd20ef980658396121a098be1a1984e13496125838cd212385e21a098be1a1984e17b867e60a867a62c989619683be601839612491623f7a13284598d211ca1411a1cca61d5875a34f8962) (ReplayFast.packedGroup 6 0x3048c162b889c68868a1e28da202419947651c93c24618be2217890a7fb9086066899941ccbce8604eb32f3a1a922dcbce2fb9352501948287592ae037a29251b814633c88b663c8e0230548b71bca1d64aba29251b8cf22cc8bee3d894865228e6a3ac914a455917244e907222d9476287a02a51e8a562ef8e3e87462932f38bee2d08a4230361d72cc86f22f38bee7fe8a4e51ba02a33c947a295948638f8bbe3ada1d6452628f02189758a2c08604d62871dd83498a0c31289fc2b61f683832fe838189ec7927decbfa7de62772de8345862cbf6862626f21a8b0589ac81222c61af097a13f2f6834184bc86628688fd5ccc02e0a250ef243897d0decbfa0de4fc71c28fc543ae1ba3aa50af2fda2693f1d4064d494821bc947e3f197323d394863d98bb62fd90ae51e8a5e2f58e420e283924f092ae0c497e6124a2661dd90ea88c8e6e51982b61f8837543acbf647291ce3ae8ec62e9946a85d87d60aa837a05a804d42bcbf62ed86f22c98bde2958e3e0e2839242b93c24aba12e30190ea43b915a3aa8e6e51987e28435733520948650186f23d797322eda13e0e283924f092ae0c48a4a798a12e42b947a39084921dda272522a1ae89ba23186bceba3b1946a85d87d686b62732ed8ebe39aa23184bcb762f6a12e51c89ce51d50af38f838a4f083123d78bb62c990ae522a1d245c914a3aaa26f39b946689ac2b61f89f7942bce3e3d78bb63af8e6a88c8eaa1dd914a0d1917209790ae29f4ccf39f8ccd3f1d4064d494821bc947e51b8cf203a8fc651e94863d7838a0e493c24ab8bfa0c497e689981426228dfe61f62672f582860d04fc74d4940651b80ea5208cf21bc8b262958bae0998e4629f90ae45c914a3f18eae2b282d584fcbf684f9735898cb020be625f2fc88662c1625b190865270b62571099bd1838cbfa838625320388f128acbee28a508343b9081893d0ba45e624b217894e22c9f737dc9079891c3d674441bf06d81be0134a2b2f28a2a3036243292812a0bd8afe23f62332c88f5e88c623f1b78e6e3aa623b33c8eb588dc6ba3bf623345b8efd88bd14a3a8506f454906d460d1862f991823c5622b3b28be61e78e723c561832fba18184bcbfa2198a1a84b62271b78e6e3ac4f772fe87e23dd622387f906529eca5629e621f2fb8c11880c9c62faa1aa2878a36886946e51d947241981a2217890a461a201886e1aa287946e22d94753e0c0124358f81885c9162e94fcb2fd8fc9884c436606618b27189de27a94768629471883ce6639b8b060a99465882c2f2881c2f60a986fd84fcf5a5225837219a13d42ed0ee42e581363a98121069835880d08626661ff4619085831c3aa83148b733c8b2a039885e27688b5411c7d62fd90457e4cbfa7e446770f5867587eca167ed501b44e901945bceaa1aec6ba45b61f78738ea91aed17245246b71ad8b021ae61f33b18e4287bc77e3bf614f8538ea187ac27e0a98b3e0be61e72de8b7e1d961e32958e3e29f58db2fe98d93f2c7ca3f261df26981ed843cb7e2dba10d876c12a7f161d745ca1d342b826629f61cf3429149872dfca0d04107046810601361c73918ea981fca5e81f61c31c8902e40fd17240f61bf295881229d502b461902982ccbd682c610b84282f186ee0b645161b721790c346190c22b361b339d8e7e31861af2c08f3d81eca5e81e61ab2fb8a422d08c09867cb462fb8bce2938c0d865d192424d13a42461933908ea9862cdba219890e26c5f8f39b86da7e361832938c1585dcbfa1f59f9185cca662e9616f7f2834985aca2626f614f2b188b5852c0a604f4cd32978cd13f6d04e3f661472f28a3a30361431929c2940cd15240c613f36e89b184eced23b38c6184dca663b38e2d84ccbf63b587d63d2612f07289b52a9ca5e2a94a0f2f68a0e24389752a7ca5e2a7612343b90e9052cbf61f98dbe3d141470518016052611736a8db231861131b58671843c2b60dd610b041811a7f260eb0c483495f9c2b25f960e30c981b60dc58bf62f90ad831cd3e13060c3436a0b7461918182cc27e0d160732f98e721ed8f15814c27a09b804d80ec86623f602345c916d42cd0b23bf915245d5fdb42b9f7345c90697dad15242c58db1f182b67e458d745b98bf45c918960ac29e0be4ccf3338f392d9cb663bf57e343a90ee45657a70a98e821af56133af8efd411c29e7e4501f2fba0290eec07a0ee500b2ce8bd62a84ff303d8ff24588f8d3fecce63388b053f2ced63ddce823cf4c2731b8e9233e49030e98ce684846830e986fe1a68b0633986811efcc5631080ae10045df456850f43b8fc90f7ccae84b43db0fb98660ef860a601400f0fb98660ef98060038626637400f0f78c2200398da240a0b1003c3ee61983da62c8d3234a984e635800e1c387121439895003c5260ef98060e587be60a8c220fb98660f698b219b8d32613855e5f080a20fa8ff6459901e3fc91623e88d2a6358ca284c85023098d26177800e36297a624a8f6f0808185))) (q (q (ReplayFast.packedGroup 6 0x458882a45c621751e8bae2c394868859472883a0ca342914a5208e4a22d8b4a2c38f5e8ce86ea27a89ce3ad92ae51d8cee84b620f22d8b4a0bd829e4f0a20e292a345883cbae2c394823d78e3e883621751e948622d8b4a2eb8b0e47291ce2f68a2e5208f5e38fa20e8328d0a7da86ea45291763aa8eb687c8e6a33b946a52288fe458831e2fd8ed62b9a216814620f22d8b4a0bc82f61b38aee2bd8afe88388f23aa880e880633b3d7a3398d2c38e4f063470e392ad8d0cbda8c7633f0a882998cece3e2eb8b0e22d8c0685a90e209790d60bd82f22bb8af62bf86ce8838ea9832c25e83263372be89c18c9c7e20dd62531bb8ea9839cc2e894535387d8a7d22dc8b64ab935252183920e1947e4f08bce0c4a0e6271901e3058c0e51e8f4e3d88ae22c28bbe520948a0dd8e3e8cd60e722d92ae4d4839251f8bce8398b0a2cb8c0e290946d839d35222d92ae0e193c20c4839251f8bce521a29251b9482839947a4078b3628d8a1e8878e4251c94763d38f62217890a5228ebe39a86ee3aa914687fa0b6266a3263c560e74d488b64ab80e20e4947e52083864f08bbe38fa0e63058c0e3d38f622b8948a0dda3373af8e6a1e48f16462918e34290d629fa3330b28ea98cbce2a7d9632b8938ef58c9c19a1e483798b5e2d64646323265a1963c4631f0d083520c7878d8c6c1da7fb63172f38349839ca36287947251d8812217a0e629d63132c083758c3c2b67fb630b02383418c1cbbe099a0c98c0c2b63a087e21af62ff2e689818bece821f88f498bdc0a604e62f31f5a2ef3b58f3d8bacebe3c462e702189798b8cb623c454972cd94958b7cc628b6c91a36b89b143ccd2a31a8cfe35c90f244062d7424899d8b4cebe39a8f1181ce07286e9f858b3c32a0e062cb01f8139894cc463934d438948a7526bcd4226b89258b1c91625d62c32178999431ccfa43191018afc08621262bb1f987da1f3948a519a22a51a62b72038a757fec9122e942bb2f39ff90abc2ba0ab62b33af8ef58abdfc229d62ab2f6a1c98a9e19626562a341f90b5851cbae391a1458a7c9a28658f197dcc3120d048af22b9f72252629b0aa804d8a5ce6a896cebe3c562432b89fed88cd0d233e621b32b884d880e1ce29d4e6324389b1395ce6230d8e55875cbce30348b717088b5874c90a266618331d9f6185acbae3d78e3e851cc067f08a7d84dc31283ecbd60d0425b0aa8259839dfda22c60cb3928a7d3e0cf8243260bb3b28f15825cf5e38f9f857f5c0927f56093242899580dcc9a211601b21988ed7e9c07e0218aa17e5c2ba60dc0b22c154972f18c09461c08a2aa42af0ab804d45cc08e825509b1ff9099459cbb688c5163005a091454c3aa7e9514f2d2a241450c4e680d513f193a25944eca1660d51372fca1690eecc8e0ee4e130e98e11449c3aa839511731aa0c91abc3aa1ab505b0e69059208cc7e208510f0ea949543ec42680650f70eaa0b9413c3a67e543e30e683e10fac39a0fa44970e78495126c39e126449f0e7849d206c7fe206481f1ff881d2a0ca562a0499b2f8899929fca5629f4a772958a75301cbde3014f172f98f150d8cbea0d84f1b2f98f193c4cbe63c44f232f98f21268cbe226849972f88995267cbe226750434139041409d04e409401345080113e5d1423e550c745990c53dcd1663dc505745990553f8d1663f850f3459911541fd13a41f4f7b4548f79435d15245350234549021385d1723854fd345c8fd141ed17241e4b6b4618b6940ed18640e504b4129135434d04a44350a741290a5418d04a418430f435830d428d0d64284fbb4358fb93e6d0d63e64c2b4588c293dad1623da50cf4589125385d13e3854c2b43c8c29432d0fa30a50c743d8c292dad0ce2da4fd34348b692b3d0ca2b34f7b4318acd0c3cfd20c340133de801183bccc60f9c39a0f960771d284be31384ba00e85fd81bc3120a783753c7cbe63c75f8739b9f85333cbf6333604f2fba145402ca5e402505f338905d3f3c0763f348570e78855123c3aa123602b0e9a0ed5f9cbfa5f95fef2fe9fed7f9c3ae81b5fb30ea9fe57ebcbf67ec5fab0eb9fad619c3aa7ea48472008845214c8022144e2f2998e2d096ca6a09643c70e883c5101c3a6101440b0e9840912ec3aa12e4c172fb8c15303cbee3034c0b2fb8c09100c3a610043ff0e983fd0fec3a60fe4aaf2978aad2a8ca5e2a84aab2978aa9249c80a249484b2008849213c80221349b72fc89b5306cbee306487b2018879132c3aa13244bf0ea84bd131c3aa13144c30ea84c126ecbf226e49b32fc89b126fcbf226f49c32fc89c13d2cbf63d24f3b2fd8f393d0cbf63d058070ef98050fbc3ee61945ff0eb85fd180c3ae18045fb0eb85f917dc3ae17d5f670eb9f650dfcbfa0df43732fe83710ddcbfa0dd4f3f2fd8f3d3d1cbf63d14a2b2d08a297e6ce7684d50870e9a0f9419c3aa8134fc713ea075304cbfa7e6429b013a0520a682f522dd4063f18bee2f388b63d3948286a946e41c92ae) (ReplayFast.packedGroup 6 0x65b64a31399eb1927e49e9289d861379a0d928c4e213d999d927de8e75b84e667b649b00c803686c64976728e9e682649368284d6760648f13c9bf5922c6266f164871589c2335284bd66fc45a81859936649c2213684d666f5c2370884e665459937529bee13c9991785de169219c261909b31921c63e18e9b71785ddde6d886527055dd77759de27898e9a7855dd79219e123a59dd5921ce9e3a49ddd920ccaa0f0504f337904d91fcbc62cda21d91eda063a499f991dcf423d18e7e84e6473347a3b182ece6a82e646f2ec8c0591acc3e919cc5e39464632788c05076c1da074804d917c08a0248aa1916cbd62a764570c7834922ec80e22e6453388a179913ce5232b8aa1912ca4a34788fd86eceaa86e8f11911cafe0ac89b68a9c91e013488f22390c10d4cbd60a183513c8cd92217890a8a98f2106fe41e06f4acf26690922b3632f1daa32e1d744937f2849106fc1be7f7e41e0df837a0ac9fdd910e1b23d1433f0cf8b7e0d4643f3b18efd8aacef605fa2a990eccfe90dd0d23fb64333b2918190bc32a0de642b21d81c226d642731d9f6286383e1908cc4e396539f04b939d8f3ce6a8f3641f0c882aa0dd48b722d8819096c3220965f8f0c2877e3b19f8d906ceaa1ae8f05905ccfe03da4133e69109903c90a267640b2e68f418a6c2b28a664030718379870cbca9005f8f173879a8709f8d901cb162ca939986dcbe286d63c32f2a3c1291cb422918c19900ca3a3055f8f0a59f8d8ffc3162498ba58a8cbba204a2a17e3c79a7e363fb3d78bb645763bb39ba3c5783df3e783862672657338158fa94e7cd1e29288f5457ce428ee42bf09182bd3f0c0165cc4f8b0228eaf32ca0a92acc01a00e82892a0cb224e74887295888642a90be34290c23e2914a0b588923ab488b023a0f5221ca562ac8a8222282d63f08f8a430915e221488b22288a243091463ab60c38308c054e7cb162cc939d4e8cbae29f4b274e88b2657b63f732c8e598f3cf5a8fc61438f3a3f68509df18fdc61e1899c6d8f3dcbe8f39ee1460d18230163f32eb93518fbc24e0a263eb2c5a3e73918bba4d44a7b2048a7943ace423af90ea3c557e33aa97e230163e339093518f7ce227d963db1d99fb21d763d700684c18f4ca1e30563cf1859e25128c4a21da63cb2f683498f1cb1638f8bbe4d463c328d8c154ebd3a239293ad4e9ce4639093a589dcba289d63bf7e1a1ba88a63bb45ba1f18edcba22de83418ecc86628588fd8ebc1321bd82a67f163ab0c7947920dc8360a190098e9cdbe3d1518346090d98e8ce3e3aa639f1798e5d04ec01a04e639b059804d8e5cd4a16184c18e4cdf6302638f2dd8c098e2cdc28e1ca0a26e63832028ba58dfce42894637736f9fad221c8863ab636f20389758c7cdba26c62bb2b689b187bce4a5205f1b2c08381522e13a3ce548739a8ea9520cec687b50cb432a1a2206547b3b587654abcbda2e948b74188fed048c1224ab8f4e22d94772d193c1518cca621352af22d92ae09f946151cc326074837151bc87a2c1546304892ae2f1a31d4abc8b60488b464ab93c32f3a21d4abd2ae4f0948651ea36e51c8bba0488bce0c483420978e4a520947a52188b60488b468db92ae4f08bce0c48c0e0d08e4a09ea06e51c90aa82da2ba518a37651b884a2048a1e3d88de239594765228d927c663778a481214abd4868db947251ea37609788b60488b462f38c0e4ab8a1e51d52af3928bba4ab948329f8b1652052af24288b60488b462f38c0e27190aa87f8a4e29092ae51ba37b068a2c18ddc1222f3a31d8a8ca768a88959873ca768738ea18dccec62da636f04888b68dacb468d9cbca28d8c0d8d8cf7a463635f18f99798d6ccae211517f1c8904245f63573878e51048c12222d827e2f5a31d8d4c6da3aa634f3b58f498d2cafa23f634721989b18d0c2a20bd62ab2d8895551fc12a0bc546b28f897d283cb9e25f4123048947e5218f5e5204123048947e51a9486097946e51e8bae2c388b68aa8a7e34290de30189c627b89d627892ae51d947209e8bda283890e8cec852329897d8aace4a51e62870e0a23f07381d6013504f02e904d889ccf2889546b048946e51f947a2eb8b0e521a34251c89e22048c064378d0a51a614f0398cf2853621704982f1862c29e83897e6814546b3928a75519c5e638b51cf39ca259472ccb683d51730a79fed048c8b651f917204c940604a92ae51e8b0e521812209782e239294823958f5e85a86ea8628f667a1412352188b651f917204c940604a92ae51e8bae2c3812251c89ea5208f5e38f8c0643790e280890d688f946687c946a636a3490d1cb720d1412347291ce22d8122044a2a9832cb020c050e742490e545ce21634788b62d2947a521917283289c68ce9481883c29e0c060cb51c947a22d8b4a23f88665209476273a33945cd47a2c38bae521a20e8329f6a45d88b6392827a8858d1e47291ce2f68a2e45c91625208d5a7f28f5e8a18f05885e216501517309b88f6)) (q (ReplayFast.packedGroup 6 0x8cf669b695862667166977959e7a25199e97e0cade2c08e827e0669330c8c42348668f2b48aee0be62632b7a261881c2a2032547f2d2812a881947d97cde866e48a7279564a704aa5f2929668b23f88f2326a0f58f9c7d236fa34d871cb4a0bd82fa04c86fd40fcb168714fd3462903e1c84d432958bba3f441032c58e468f98eaa097914a0bd8d0a2bf8d4103fc0fe00081013a9cea62ae8eb59a1cdc28d166833c7a19690362038808eb58dcc30a8dc411b61aa676046a219049c2a604986f60c0660b2c5a60999fc2a204482f599ec27e0d0667709fa07999cc7ce7e4642330ca4213c1cbc22c88c06437a02238fa16a0978f0599bce8239d85f999acbc2204a1f5999cb32099a3e5998c37e0de8ae22df8c0d997e24e29d665b2b68c0d995c2b61f69f79994ca223038ada2b889b6993cb9e0dc4a7b2ee8a792f1c80e2f164eb13ca4e98f3cb228f349af2dd89ad851cb2285165030aa837151ac6429404b272a08b25385cbda51a4a5b2968e15976cbae97665d732ba5d5969c51a96964ff02aa4fd6f6cd4a6f65fbf2479fbd66fc08266f64072cca4058c9cbda8b163070ada32544ecb1a8c143bb2fd91390e5c3960ee4e131408e111abc5021ab482301b8821443c586443664b39a8f158a9c9be26e88768a9664739f8e7684ea1163d0612b297a12987dce3e87d8a75265c9d62178995990ca5e2f5a63f2e989af05a89ad45bce6a45b961198ec0b22318879984c8023168c3a2f5a61198dd22e3d7922598cde36672894678a64030c4a40198ae62a98c86361929c4198cde367b5863e718662f2de834998ade7672c862e7b565f33128c3a97c8d21989c8022028bda28f897542cce4a42c66232c38bbe38f8f5e42cd0b229f5ea77a99ed62519a053c1cbc23c187760cf661f462a0223bd586b2f59869986d18a80896112f1cb362f18a9d6f8c8023168c3a2cd8bc698458eb05fa2a1604d8ea604842610c9be1985c8023168c3a2cfa6133948a9d983cee22e9660b38fa329981e4b2437a02287c6603200880a26065ff39aa43197ede166e3860a6d15d2f11683c563ad8ea74b841672865f3292a5f1929c8022018b4a23e648f929a48d97dc3b270184ee66a65e71d38ba57e2cb4a20088063479f89493ce82979524349389ce2789241493d24e275923d61acb3e61a65f3200880604a8b4a23c65ef4898f5a48d631f20288068c765eb29281352a8cbd62a865e70a98b0546bc38a46b65e30e391a1977c2b61b1525f1ca85fd495d2062049211492d256492881249741bb06e891e26d65db2c38c058cacbbe8ca8a7d806ca1680665d72a688513becefa2d58f0585acb2285a64d70598d4a93565d32799561973d2ee0e19385972c38e49d54f326394f1971d42e5098e3e50c65b356c93ee0e2938d5a7d5be3649591594c4ba12f801a96c563f0e29345589d69e58f962613b9651970c3ae0ea876d96fcd5631850fb0e690f996ec0ae04d659b2e28b862fd8bfa1d9876e1a2a59996de43633e65b330c83c596bd6ee135965d96ac68a1fe65a71cb86ad968ccd60ff659f13c9785965cc9e965659b15f87f9965c46a964c0820f1569f5a784f213a9745963d0ce43f658b3fa8f9a03b56a703d8f9a3fa569f5a784f65a9658726392e5960e0a6215657f4f888124f5652b94a93f195ec7aa537514331f914195dc15a95ccd2e125656f52e95c2364959595ad5b20e393ed959ccde0ff656302e83f9957c7ba550655b52a81a24ae655734a8d71954c98e7e7654f52c8f5652f654b01f813d951c0ae100654302b83f994fccd6100653b07f809a03b65375cc818194ccfae060652f1ed879e4f4650b027a50994ac79a55065273378401948c5360578495947c09e0f9651b2298cfd575c9ea27489e657565173308cfd944c0a2152a509943c2d203b650b33283e150fd44650f89ce50e58674ed942a0e392914efc166619534f0f8933333f927f434900149bd26e4ef93320e4927d49bd34e0e2838e49b534f4d383864a96507337a029940c63218e9c6993fc2da0af64fb059858213064f701b881a811818593cc05e7d864ef34f850212364eb320a4de939e05a35c64e33308c7690ea4df01a9f61936c8da82864d716384c1934d0623e75b639349b621919c15934c61a1859b35933cb4681364cb21789d626664c70e29381930cdb621c89b17efc1d27ef62973d4a29592fc8e6326a4bb02188518a8cb128a864b72c789d6301424b092816201364b32c7a4af2ed8c0586ed192465909284889962ad8c05046cb3e04682820bd5ce709fa0f9546c08632688e6213536f4db93aa1b595194dbc6da1bb936d735ce6a86e5bdb15884c161ac27e2a8582f60b9c3e6f6841e602582f61a841210a982d61ad87e1059ce5607d86a10c841a607586b735841661a64ab01f8141929e4a671684d667d64a713784d2659648f75c99a213a9bfd701dc06923999a1369959923c4e69235c0767f9c621359d7966ad9aa13784ea70159ab66a84d2) (ReplayFast.packedGroup 6 0x4d6c19e0689359853c90a0688acd254cb1687342af25482ad599cf7e3ea507b3a087de9f7506b3548925253c9d22534f237a5894667d49538a489512b3c9d226649536bd938e8ac92762b385a66bd89524dd4bc7279890a8de49532798122254906a4528b2a390a14e16b93452b3daf649d93762798b2a9ff93722f38bea0d593560678bc64e48f629ea8fca4df81ee4d8890a217966639b82962b34bc76bd93762798b2a2f08e6a3af87ba3c88f164df918a2878d0a407a6ae4e0495341e817e359a2aa9cd895238c8bc64e067ff8a49af649d8bce4dd89e69d893923d8a7aa4df890a068885e266908a9f2a7fb91f93818acdaf60ae93762ca938e2f09af24e49efa39a93822048e3e29d90aa3429f6a82d914a45da2963a8a2b21ee8cf2048935616793458ddc7d23d8a375864c7d28dd4cd32cd8cd1858c806858600f39aa1916bddaf6803a7f70c7a315803e29280366a72f0916d803c6ee6bda00e6bc878a04887769a966cb3d88fc99a9cb320d59df62f08d663908f629068fca39ba6c9803c6ee6bd87761e281228038b320d59df69a98bc23598ebe39a8e429b7600f7be86ee9af8b329fd8e6a3aa914a342a5ce80367f79af95c2973a24e9d767f33298c9223b67ef11c8709553c81255367e33a087de3d263a73a087de8e967df3d8a3a59eacf628f466af38fa1bd9aace823ce65cf2f0916e56aa1be55b5af76bda5cd990cf6286a65cf1bb83569735af72f083560e19af69aba6aa990a1f19abdaf26bdc3566bda6aa9d8a6a56bdc5be6bd666709990b16bdc6ee0d59af6973e5ce77d5af70e181223599af66bc8e429d7a64345e90ba9ab8f6291f5af72f083566bd9efa9aaa7169a95af77bc9af6099a609973daf2803d5c27be8e6a99995a57beca4e4075ef33af8ec65505af754ca76256a5af33d89071684e00e4544ff343e809e3fc591b3e680f54dbce3e3bf410b042804d0abd38614382ae4db8b3253e95b239b8e429998eaa567914a2f5a0229d7a6ee0484b671868b650abd3869f7850e2cc831e56c8e420aba75656d8bf61f28e823f28ed68d3a3e63738de236e94b256381aa6468e567be9ef22509a11646c92a9909af66bc894264642af1e482ae3a08fca0fccde68d342af56c8e422f08b3256d916e1ee878652c81c31698121042c2ae0fc810a0708876032502342490b5143e7de56ca7e63908bc2973942a54d948245e917614390224358ea69f8825e19584329ea93859fac5be1e367e71df9535973c5c297353274c983419f8e7e20cf4fe730b8fe59f8c78e16fa5cd256c2ae25667df1bb93859f6de3e1919c496d8db6270b9dc61889b7945fd17e52067d73128c5a3a2a6b1983cc5a314880a98367d3202891e81453532c593519f3c2a61b167cb2fa830a3b189319f1c0a607867c31b186b639e85fd872c83699f8bd687256835ad96821889715872ce52317a1c949ed34a0399279472c09247267bf212808e0cf67bb022a0fd9edc08a9db67b309385fd9ebc3fa0ff80c23fe67ab2cc828e0b567a705c84c9256c86e84a49532548b5225667a32b78ae21b0679f2e883499e6ccb625b67972c5a1e19e4c08a0a2678f3b190b1045c86e04588f917ccc3217c678b0298135987cebe98767877999c4210c98819e0ce823d1661f987a2959dfcad62e963732faa3713c7c90a2738d9286e8f1d9dece6e1b6915d9ddcd3e12f6773273a46d9dbccaa82a66df9b78ea99dac6ea1e1a75e0ed917640886559d9c4a61da67632f0a7159d7cd661e18ef99d6ccb283f675739a90e99d4c3b619567072f0915d81fcbd681fa7059c6cca2393500b2f58ba5178ca5e2cea07e40288369c685e19d3cbf2219a1299d2c3b671a67471bba6659d0cbd6913e44e81e673f33c8bba204a2018d4ce6e2c8a3519cccb222eca7319c6ce7a317a7199c5ce429c594819c4e71245a673b1e991818ccce3e8cca1e19cdce3e8aa62b338f8d668ac4f073598f05255cd6605f89559a1ca169a16733391a2ad9cbc1ca7fb672b8eb947d9c9cebe4606723219a6899c7ce6e8d44d4302b813d24ce0223428bc22c58e3e29d893235062af27888128ab8c059c6c86689781ba0ab671745a87aa9c4e0b68a54ef72fd8ed6803876924cc9323bd62ab808907a2f08d668aa670f09f833d9c2c25e0cf67078288aad9c0ce329bfcb3e99d66fb3918a7d1c9c4821c966f709fa69e9bcdfa60bd66ef0c7878a0d266eb1ae8ea59b9c01600681e180ecb42284a0399b8c2760a1804d9b7c6ba3bd66db3448d1a84e66d74b7a6d34dda6cf0e193d59b2d3ce4d883864b266c71f48ed612866c339b8e6a54166bf3908e465695df74fb938e0e192f5128c31e1e284a1761c31a0d25d4b7529d8677d871a7a35d4b9af9d7a1c49d499afc71e1c59de99aec3864f766b71318c3282a66b32018a622c163ff00e8a6a8ff66af4bd927644e92e99aad3724f483864b666a74fc93920e192f9880cb1688066a315b85663d2669f61a8b3e886a6758cfcae2)))) (q (q (q (ReplayFast.packedGroup 6 0x2ad61cb2ed8b2254c95767e3a1f253d917a9caa017848a46255758bf61aa6fe2cfa1ca886811a89783520a9a805143ce6e5f8410b04293862cc810a128850e0c7957a8f2a13e1bb8e421dd825e62f959e2efa3e245b8e6639b95b60fc94f962fc50e0c7a26604284a255e8bda9bb812239086ee84f8a3e170870a50aa0628ca45e38a598be8d0410b0e2850e178825e39091aa2ed8b220c7810a4de8bda8f28a3e9bb877699793822ac8fc28d090b23429f6a3ae8ebe45291764e4a71e3be8bf64d88d5aa1287ca95e897a2e39152023a0161dc665f0488a3e390a266170870a4d1a0621baa32b0ed9c4a71383de37c8979042c25e3908bb62c8810a4e0a2ae8d0a1464dd90aa7da89c6273a0b645d937e9d781229bb8b760eea3464e48d8e8b4410b0978e4246a91a62ed8b220c78bd689982769bb81229d7917a45da1224358c069c789c627889ce4d893764df886606e810a9da9345178ce4246a8bb62c8831e88ea13e048937a9d7917a45da12242e90d630189c627889ce4dd937e9c793621788e564e08ab6203893e4e7870a4d186ea679628f2ef90b1840cbda2e7a28e7f24ac32e78349143c50e84093724e1937a1df8ec62c88ac24e0a32a99793752b0cac21baa7792b0d3722eda1f245d90d645a8bda3b1877e39091663a98abe8dc89062b0937633ca77b1709345840cb320e295363b1a7e6840959e999cbbe9996103143838a9f986ee55e85c21c2942a9d882869dea102361878e04883b670b677b28f8bda25f8b9e9faa3c99d8ca3e2f6a82d2b0ca322098975143c50e2c88bc22b0a84e4dca77a4d84ac31438b222f0a84e4dc830a9d8a1f24e4916a45e8e8207ca12230189e227393764df88660ee8dba2418b9a3d291368dc87920668ac20d8684f0e2850da12cd5a385665f38f8bb62c8a6223bf825e45ea65e84889c692c632b4dc93864de93823b18bb62f68a3238fa65e097a6228ca8776356a847283a3c9997cbda0cfa13e1dd8b9e25d8efe203a65d8e8cb168e86813870a81284f62272caa225553c53e1275547551954e552633b8ce8975a10ca3a407683f8208d71a0ec0ba07867ab9ea8dba2878b762de89b22be8f399e5c31e82c63432efa795880ccf23a961af28d901d20fce3e2ef8ea6880914a2038d0a25da7962e7a1ad041dce62cf827e61a831a0c5883e01381068d0683728f8979a0ccae62e9682f84f833e2e7a715a0ae7ea2f6834a7b8a8132e78df2385673f3a083f1996cbca281a65a398667b2f4a679256c836256a6e19c5c78e99acd8625f661f2ed97e32c897e195ecdbe9f864733d8a3c18c8ca4e3d88c19874c9ce874626f36ea821897d86a9a7827e02182f1853cb462f39fcf3818c0d664c7b695e593f1ba94195e9c8122ad42af0ab84a251fcb462f38c0e3819475455d4ea1b7941940ac6da4b24eb71b695012d9cf6251d4ab72c58bba29d48bb04ca47119cce8689b44a312894fa0a58e6e22e95b22f0921e4869fce0ab8e421b69f8e54d8ab63ad959e40fa3ea451914a07c902a808a75e048a6c652c819e1eb83622d986713adced62fd831e2d28a5e61a8bd609fa67620d8cae17c8e5286c8e228f98eb624a812282a8d8a684817e359999264f862265b4ab712894fa56c9f8e54d831e1b68e4239b82ae2f095b61ed90ea9878b16359915656744a30ab82a622e8b4a56c9fce07e8356390a14e54d84a23958ab63a08fca1f2a3e68d394b23788dba067958e07b89d26c34ab7128959e2c58e5622e82ae56c8e422f095b63d98e6a3afa3ae50a86ea87da6de2519a55128dfce22e82ae2d282a6853953656c8a5e61a827e99d8cae51fa356394942a3888e1a1baa25e56381a212895b62fd87ca8f997a61a086c9128c9d2242831e3908bc239a8ebe99a8ab6266a3224228d928aa94b2128812199ace429d5916e1e487761d9614f56c8e422f0a71652095b645a8bf63a0a1fe853959e295a372241890a0ee958d853ca5e84aa25e216a14e56348bb7f395622798b2a56c82ae39088ba50aa81253e8e6e1b69f8e3aaa66a54d914a567831e8aa91572f5827e0488eb71e2834d22ec9e62ca86ea0398cf29cf8eb6567915661a9ffe22e681356c8e425588b2a2f082ae24aa812567881229d9f6a45da75ea09c5ba04868233a0a81f1f2a34da04cbd62cf827e9a79fa6a045fcf7f392eda06c31e0d068173298845a04c2a61bd82fd9abcb4a09f883699f986a200a6ada03c6ea50a680b39ba4190fccfca1f283f1a01c78e16d86fd7f3d5b22f082ae3909fce097827e567a7967da9176a00e75e9ffc5be0485fcf56c914e3908bc25588b2a7f395360c79ce6567881229d9f6a45da75e048a23b1e2833d7f3cb2a390a1f29de917653e90d69cd942a1baa239286c866286a689128c7c2128547f0a981321bd9fcd453d47e347914d9cdc6f688566af7f29ce58dec6ce1b6a1da0a994f9872d86a2f58b3e09fa6769858cae8725ba777f9ba61889c7957cce4239195f1873cbd62cfa6f5) (ReplayFast.packedGroup 6 0x8e0c7ba8a5637b38ca6fe9af636f2eda1f18cccd0e318632b28fa7158c8ca628e062b34b789de556625f7049cb61399979894c9ee27592e588ec77a54f62032ed9611878c90e26e61db391a71d872cbae9be61732eb8a75858c90e282897d851cd1e23b610b243a385832de4279e84e275a6073243a685805c90e8e25f834159101280c90e280a3456bccbf2930993f3189fe285c58bf21c9135528d8d2722841674751632e78341456c8722c14f1f2ec8f1d453c27e0bc50eb4398c053c5df9a8454efb2b7a0c93ade6463cf4ea7329a0f53a8c31e9704ab71bb86ea4d149930ae89912abda1205b84c128ce06283382862ab4a1b83583e1264ca3a8f28b9e8ce4953023a5d5223d04a4004883097a261143c08a818435b0eb83aa1d74127022a759042c68a3cf4103042835a4e3810226495b1040c10a040950239b829614395a62c58a562fa8bae049956a9af8eb69c788825f8888e451412704281025408e6e14395a62c5835a4e3a6be3ad914e097a3f1040c10a143835a4e38a1a2d1812650c95a693395822ee8a4e8c895c239a810255a881233ca6be25441032ee82a604aa1da1b38101286c35a042938e14395b25698bae2c58a3255aa6be9cc95822f685c250c98be456a122286a4b6243959528cd5a62eb82a62c5922a48b812a2d28a4a87682f61b3a6be097827a09b8a7e851a3ce34295c24528bf63a98cee23f88f68ec91622b9886a85895967f289ce08d958205a8bda20a8ab5143c35a042938e1438bfe264e4ce24cc2ae560450f0d6810a4e395b22cf922a48b8bd6041a6769aba6f65608e3255aa25e0a98bb227886ce1439501042c93228c8109220cb162958ea2254914645690c28488882301410b2648b1638f8bbe24c835a0429af24e4a8123af825e982a1e23569f6a38591762e796121dda3c9264c9322648a339338109264c9320d69382a10810924cc35a0428932867937922cc85e27288b124cc10a2ff82ad221c7d27eb46770a587ae19d483f3298ca22a7483b390a71d0d6c38a0d695b220ea1c23d8835a0e295b220ea04e2cd95a628a956a2cc828e2fa95c239aa812097a6be1bb888520ec35a0e295b20b0a2b2560435b2cc8bea0428a4e20e8bca24c883e3af8e6a3c5a2960d686ee38f8bbe295a1f69b78eaa2038d5a45189722418b6920fe47228a8bca293956e1bb883e33c85c250d4933042883a91c8a4e4078b3256a8e6a1bb90ea1ee85b252b483b0e2810a293901e5288e3e20e9af228c8ebe81c8ef920ec38a0428a4e40794a238f8b320a38bea20ea6ca28c8ebe39a8f168a58f120d6a2523638bbe295914645290c22da8932216890626489b255c4f172ef8b3264f483b0e2810a293901e5288bbe2cc82c220e8ec66bc8a3239a87aa3c5993f462918e34290d68cc54a30ab95753c1cf3e3ce8dbe1fa4efb0ab94ed28cc2c26bd958520ee2b254a482f1e894bd128c7ba528429b27381aa90341f70e29379042c1f6128810a55e883a8de8a3204a8b4a487921a041959e2ef8b162f6883e33b88f623f880e20b882a2b98af221b886a87d829a7f28e6a24595b62ade13a2e9483b07d810a128957a486921e041959e38f95623be883a097a342342914a62f8ab53bec1f6558810a128957a1b3921e48681065678bda28f883e33c8ab7170942920ee10a84f43f30ed9c4907dcb22042835639083f22f6883a2ad825e09e8f060c7a6ee8f2812298987767e0a16a8d0a62227190be3429f6a3ae8ebe409914a45da71e3be8d5a25f8916243993e2d2812a08da0160a681f6478a57a48c601704a8bda0a891628768cee1b3883d64fc25e170993e27598be508593f64fa7525065f830c7a3ca1dd8bda9bb827a20e8e560488e42170942681886ea0eda27272f9c4a56a8de6a0886fd3c1c83a3958e4216fa82a1e181212adc3f284f831e9d84a1b84890ba3018a76271a36d20ecbda61aa6fe985810620ea4650fcce422c8810a2ad825e09f827a3c18a1a85aa3422718d0a7da914a45da71e8058b4a04aa68a2bf8afa87686ce8f39f8253b83f256160173909f8255598be170941d7e0ce42a004a1b3908bb62c89576805955e2d2812a286958a2739f81805ce422ed8b222789f8330190de808a80162fc6ea8804f073908bb63c1a3427da917687ca80254a4f072ed8b2254c957687c917a8488c0627189e2273955e5628b4a04aa7212adc10a453810a2c88e422ad98be295831e739a23a04887862ed8bea3c195567e094ee39b86da0a5a71e5f8a1f645188824305f833908bb69cd941e1ba8cf289c8ea6561915a3b59f821f2a1223d2a4b636e95713c1e23a04887863908bb62c8a75e8ab8f06359917a45d89ce42e90d6556a71e53aa73664fa41a9738e6636ea81d62fc31e739a23a0488bb655da75e453a01645e4ab704298be872a32a4538ab654a9f8e53b632b3908bb69cda72a2ad952a555941e87c8cf21baa6e92adca563908bb62c8a2ae549a1f29f2916a45e90de8dc90ba301892e)) (q (ReplayFast.packedGroup 5 0x487684f239a84da19d4ba52c8f5e52d65d397492eda18c9da563685f00a801a04f5def0b8833d6dce86277ba85e19286166dc6863a18a86671a862a7066867186864e70968636cc9b3a1879b45a17ddee6d986266e75def19486461889deda16c98e4c35c0700a801a04d59ab70199aa13d84e26536857057885606c8fba40468532e88381522cdba86c9489a13cc9a348684b2d08c099e3cbbe9e3665328e89928f2833e2e7808e25d4993a108991288ca22994411b2cfa6ae0418119a0cc27e84d682fa0b863a1889de1a0bdb921829b75972d33a9729385a0ae82aa0b9b4a1869c29a0bc6461859b75a0adc6e6e8862277c681f62a88a27aa681300b803a07a6807251a4e942cc77e42c661f3d7a61da00e0ce83f8c9e23e67e705984c9987ce4298767cb1f5832a8bb9fae2c0a4d60e067a745ea12297643cb02083c99bcc16612e42832cf82829bc677b38885f599acbda2438a0a99a676f026805607f80f59dacc6a331a5199d8cc7243e881a4158ff598fe63e7c6675335384c59cde7367099dee18b9ddd9cde73671a860a78f6737181861671267332fe83128c8672390697119bec27a0cf499f87fa0b626745530f5855121dc9b226e887607866b700a8401997c5061cda65e17f803a9ad5b376cd862a71266f70c4837951bcffa51b66eb35384bd9b7dbc67a1863a72f66cb2978a66397467739b86de19d668b3a08f49267c9a22678ac68b866873f28e821328d4e3ce6653072a6522dd8b7e26da67f2bf83712d7cb5e0d866773b58f39975cc963f98d213dcc68a975417b1ff8ff63ff90563dc8f9a206817a03d665f007801a1cd85061318c4e17f66470c785ed988c05631a8946985c8a2206660b142a76d975c59210f83f9973d1de17d802e31184096e3db7a6e3864a6cd4d5335484c18fecb228fe63f31b6a3f195ecdde3ce650355a8f5655b64c300a84c926bcb9e26b53a32c393a185ccb0e85c546739e946529ecb1229e61532d2a67d0c8c3229404687354a7a515fc69e15f874a1a1a15213244930d48491911c2aa91163f32c5a3f1892c9ca892509b01890998cde3363d164672448d55533c1a206794cd8f3cdba8f3634f3618a2e25f43db0f69879510c7d28d350b32ed8b0e42c52a34a880e25106463327896d3c0cebe3c0641b29a8a6617e63278c9a6e18f8d5be3d595b98f3cbf22438a0aa0c8e61872cb2287263b31bb86da4d8638b79588a279b6333345a33162ec1fe62e63871e894dd) (ReplayFast.packedGroup 3 0x3f4c5ce3f4a2291c9cec61e087253f6cf762e8a3052d7cbea42390963de8fda2d75ffb7fe8c61281ca06878689f0318401a26ce6e8fe68972998b0545fcec6173877e45f68932d1a1d5267c99e436688f1f1a06da22c2b67de41130a881127f168872ac8fc207a5f1b7c68f4996fc2b60dd50cb1ff90c94c0ced61e34fd73f590594a8ca622998b8e2e4a5bd49ed27a4a880ea037930149ed27a4e668833268851948cd2e948687f24e889a206687b2d18c19a1dc98e27c40c32b8869603046730a98b4a19c687314483c1a1bc15a126cd2e12640c324084060308b05a1ae636))) (q (ReplayFast.packedGroup 2 0x771dc2e1899dc5a2dc45e8266767013832e9d94daf36ba345a2cc05a31b88a229c881e7e08d01a29c2e2a29618f017a51e8639f61a2bc31e1d19a11a1cc456a1c68ab14499bda29c07e11b82269e246839eb86961a068a31cd85fd8b5cc8213ca4dd878cd92069a2d63c45097113a53d) (ReplayFast.packedGroup 0 0x1dc7771861218f9c19))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,14317174956040),(4,7154040715702963204),(48,2273100658110023945879),(63,9293627408785417),(64,19495186975),(65,7508384828437137),(66,4620675246245375655),(68,27026076295),(69,8177644760814215),(70,7507624616864913),(72,88108),(73,32927468181),(78,7047339142091398),(81,13766483845257),(82,17626476142239),(94,365434437400631317535345871876),(110,14321486209675),(111,6838846670840452),(112,89644),(118,3735817413582200452),(123,14179607584911),(124,211743),(125,14039199815711),(146,3500503850672786564),(150,23932512403),(160,15146913442949),(166,6020686059509407263),(171,8812358572575),(174,59085457),(175,6414433838246534),(188,24736245896),(193,4511883240118245018),(195,14253660459246602),(200,41756302),(203,6838640511356036),(207,96404),(209,28369302676),(212,55933061),(214,25550747299),(216,10066995192540174),(220,21381065870),(221,25543128214),(222,25543128206),(223,25543126158),(224,13078081645710),(229,20075359784997),(238,34279888073),(239,14315832778760),(240,30646816933),(241,15691170269828),(242,31316855433),(243,16860746438821),(246,14318382915592),(247,64326293),(248,10351220965264902),(249,10351222039006726),(250,10351222040579590),(251,14311925769224),(252,4401998446356093481),(254,12530342776454),(255,15829952975015),(256,15828877659782),(257,15829951401606),(258,15829952974470),(276,16868142848172),(291,31452124815),(292,14663336150150),(293,10492233332577802),(294,10492441101620746),(295,10492234943714826),(296,7048848671276575),(302,12805221734026),(303,16105367754923),(304,16103756617354),(305,16105367230090),(306,16105367754378),(323,23129574037),(340,5444222898795205134),(351,25682597543),(375,193305),(376,4477021452532756),(379,6625265192346756),(380,125675),(381,32529542323),(382,32528492178),(383,32529540754),(384,16655125669522),(412,8142873914863257),(413,10915477798539807),(416,4006810749442281639),(417,27295046827),(427,31859766443),(429,13081444705446),(430,195449),(457,5660923447027194394),(463,4511425704497862283),(471,13081982624938),(472,172869),(495,16172475043465),(518,11406618723912196),(519,11406619797654020),(520,22279762250253),(523,8948804627494431),(525,55939717),(526,13238136807403575),(527,16317309628629),(529,15696548434117),(530,14595962014340),(531,15695473642116),(532,15696547383940),(533,20493313791503),(541,2198916836731160961162),(542,15833181032070),(544,33200091669),(545,17626474051247),(546,15696548432533),(547,188199),(555,261619953289292855430646852),(556,5911824375046506504),(557,10315903189158404),(558,14871242822297),(567,4439755275991616150),(573,15970888681608),(576,26757124263),(585,16108059989642),(588,7186424673910815),(595,5984022706571452940),(596,32935873173),(597,3064414558519615314449),(598,1163753587530411975191178),(600,4511953607518947994),(603,30646815381),(606,31730014916),(609,64342195),(612,7931629568860804),(613,11759152459977801),(614,11757088458443790),(615,6363595015633018382),(616,11759150178274318),(619,8424348892370575),(620,16383207118022),(621,14321487285390),(622,16383207117966),(623,16383207115918),(624,16383071587470),(640,31998188233),(641,16385488820878),(643,16247379040923),(646,13693736313703942),(648,30253334161),(650,59087561),(652,8600133708107941),(657,34418823825),(662,14680282805364274),(669,11970670340647492),(670,23376050819604),(671,11970670340647444),(672,15421656855129),(679,16797136956100),(680,29046966420),(681,16797136956052),(682,16796599290004),(683,2310066204542032763051),(684,28494080651),(685,22588486201),(688,57775804),(691,6019593968912179726),(713,15421656838740),(723,30106267768),(727,3091958432413905595406),(729,66962073),(730,7444245549811274778),(753,11757019470249489),(769,12393708111573072),(770,17622442815696),(771,30256771280),(772,25543124622),(773,34418833616),(774,34418831568),(777,12675254495530024),(778,7011619336587609122),(819,17626477220583),(820,32808217236),(833,24755145314344),(834,213845),(848,7048441742037636),(852,13973452838538),(861,6561611423455139883),(875,16177048687817),(900,31858448039),(901,31729226897),(907,17212950832818),(917,125652),(920,16383207119558),(936,33603810979),(937,16315023723140),(939,32928516740),(940,67224265),(941,4620675243831819426),(957,2355930438870175134859),(958,33200091784),(960,6849983777409644604),(961,4620675246245637278),(964,13449243308649582),(965,4602273061315110050),(966,13449243308645438),(967,1182883607760434658351),(968,3753903960814033468),(974,17626477227246),(975,17626477227198),(976,17626477223102),(977,17626476174526),(978,17557085609150),(986,7009925527627107332),(987,9434636416717828),(988,6732950629850758),(989,17626477194911),(990,7588219999861902358),(991,203559),(992,276136600307031751799606276),(993,208749),(994,32928516757),(997,203529),(998,207625),(1001,201485),(1003,207629),(1006,207631),(1008,28494080647),(1009,44912293),(1010,34426681015),(1011,22280833894933),(1012,1182883746090186468890),(1013,1913118077396995599),(1014,34426678943),(1016,201509),(1017,125671),(1020,969752721797568008708),(1022,8142874722520726),(1025,62225082),(1026,8811377389573274),(1030,217903),(1031,59091664),(1032,174927),(1033,222005),(1034,12526303867408),(1036,215863),(1038,211771),(1039,13238136269744696),(1040,222011),(1041,34274623129),(1042,208751),(1043,32125832847),(1045,201541),(1046,10492233063878159),(1047,16998722261159),(1048,208709),(1049,27295045803),(1050,14183645927050),(1051,215881),(1052,67224209),(1054,34284596911),(1055,217933),(1056,219981),(1057,61165199),(1060,217935),(1061,31318429318),(1062,1804823127164985353),(1064,207697),(1065,208721),(1067,66940575),(1068,2310249452542391828),(1070,219989),(1072,7444104811786046486),(1073,567737355584182770225186),(1074,539329297475363698656260),(1075,199535),(1076,208745),(1077,215929),(1081,181071),(1082,11795573786062928),(1083,16247379041997),(1084,1025761566907089049640),(1085,6133923488812677),(1086,20217631100425),(1089,203625),(1091,16448427742887),(1093,12815647582245420),(1096,32932193941),(1097,6556823552086183),(1101,16383070511758),(1102,45666839065),(1103,12944000739861),(1104,7499696068109),(1107,28636689032),(1108,4006951485453719178),(1109,7049403942867001),(1110,4439684908055109270),(1111,1182847685961388684856),(1112,57775764),(1113,1155123526658519496760),(1115,605636534121101682309176),(1116,41759374),(1119,1182847508248787709466),(1120,605636479971047367548990),(1121,8599858836490885),(1131,13420730565151),(1138,28507736741),(1139,13449243309407287),(1143,25012299410),(1168,7262026318266961),(1170,4583130353959238725),(1171,4601497422166322841),(1173,14595960640069),(1175,16655798593170),(1179,7892865466310696),(1182,3826100923738925065),(1183,185127),(1192,4295746193206367394),(1195,8811376985609370),(1216,34291415724),(1224,14587887938064),(1225,32538453652),(1228,10386619027722280),(1231,3716535675418321423),(1235,970295055908914351622),(1236,1182775522676794748948),(1238,3717098623224259087),(1243,3507191623460580272700),(1255,27029230225),(1256,23380216818196),(1257,14588961942040),(1259,14588961679896),(1263,16448965138063),(1264,67224280),(1295,2069753493726794387496),(1296,17556546614959),(1304,16313948932740),(1305,17212682106551),(1306,16792828277269),(1307,1163753641891093769170054),(1308,27824827531),(1309,67224217),(1310,8985096865277082),(1311,115353),(1312,13378874294450235),(1313,6777926182836940856),(1314,2365785162033944954018),(1317,34418830032),(1320,2143575159334322085929),(1321,25012299413),(1331,7259953953513999),(1340,7260502514494479),(1350,31326309001),(1361,3826243864808688186),(1363,5372203513187933706),(1397,7895482424924689),(1401,64349417),(1404,15421648726624),(1412,6849983777411741756),(1417,16247776430125),(1423,11565298634783),(1428,6556273527836837),(1433,151309),(1440,9022547631876224),(1447,17482427457071),(1449,5280754788997532676),(1484,150285),(1513,11971017158466121),(1524,8596276683761160),(1528,1182775522677467684920),(1529,41755271),(1537,14311925762056),(1540,4295601049061874729),(1543,4185614698131509797),(1546,14868144796308),(1547,4185825808144715817),(1549,4439367835568378503),(1561,15415752859688),(1562,55937177),(1582,2364610771030647250445),(1583,16386294096526),(1589,196477),(1590,49114783),(1594,1071859707493717662225),(1606,7298367422059514884),(1615,566865534806481813436712090),(1624,13491064834053),(1636,12806283623967),(1642,8316453934619172),(1647,45173385),(1668,2309849960699147671194),(1724,566856016033880803338175642),(1725,4058596501544517145),(1741,4401998450651063844),(1744,8175715636800104),(1752,6627330270242872),(1756,16792832002196),(1763,4402140564700557332),(1769,4618383303241695294),(1782,32123213450),(1784,59091651),(1793,11565311006345),(1800,16448965138603),(1845,1182883750152165175352),(1849,55915673),(1867,15691169469060),(1874,4258096022131628091),(1889,57768075),(1905,6627330270227004),(1909,4620286972878451250),(1915,25281507977),(1917,21246320764),(1923,4620285322802036816),(1925,8597655107217458),(1961,4403830242407389756),(1980,34140125819),(1982,59091601),(1990,4602484093718705294),(2008,10280714513697284),(2009,32528492181),(2010,215893),(2011,31586339477),(2012,57753236),(2013,24467533881),(2014,49888918),(2015,30106263672),(2016,185157),(2017,13238136269205017),(2018,27028968089),(2019,8606190431775),(2020,25550470806),(2021,4439367835577029255),(2022,34289608370),(2023,12885122159762475),(2024,12815647311419435),(2025,15147331818117),(2026,34291410578),(2027,17626474052795),(2028,17271987721866),(2029,16383207117454),(2030,1206236493492571726492822),(2031,27827715723),(2032,181077),(2033,13837351070856),(2034,13353362459780),(2035,34553051352),(2036,64875236),(2037,51730597),(2038,174921),(2039,6838846670838916),(2040,8847113526539938),(2041,32932193938),(2042,22860613667),(2043,41757838),(2044,7755151098061956),(2045,15146779488391),(2046,310071218169265385156247110810),(2047,217929),(2048,4511425704485265035),(2049,17209454042763),(2050,4620283667886166536),(2051,6777926183375122488),(2052,17209454057099),(2053,27836898958),(2054,15971963998916),(2055,12527377609257),(2056,213885),(2057,32943220915),(2058,15828877659791),(2059,6733227524708517),(2060,187179),(2061,16040145817797),(2062,15973171958408),(2063,203589),(2064,16317171194027),(2065,166669),(2066,4511425016225936533),(2067,30255717009),(2068,6836921314907270),(2069,203557),(2070,187173),(2071,26486067365),(2072,23129574020),(2073,8354875116201114),(2074,9436912354597380),(2075,49888921),(2076,27836912303),(2077,13149490731179),(2078,32805857940),(2079,16796194261652),(2080,187149),(2081,12847524401648644),(2082,586580704477760980259844),(2083,199467),(2084,11759150178277958),(2085,6777820214174445081),(2086,31317905573),(2087,28506688165),(2088,27432946341),(2089,153357),(2090,30646815364),(2091,17205419931314),(2092,28637738137),(2093,211839),(2094,13449243308358715),(2095,153383),(2096,13484423646326864),(2097,16309915047562),(2098,2365441266812247371821),(2099,51728549),(2100,31322891943),(2101,199463),(2102,1007260601924973761540),(2103,32928518309),(2104,21380014731),(2105,64343764),(2106,57768095),(2107,10351428197436934),(2108,4439367835572841607),(2109,15696548432516),(2110,55915668),(2111,30645766788),(2112,3754221039612924550),(2113,17280321822925),(2114,31998188174),(2115,29712019103),(2116,5588619561848549910),(2117,8988677133927586),(2118,32936921749),(2119,64344755),(2120,220001),(2121,24877289639),(2122,8670639898856598),(2123,8177645567419016),(2124,17556546614943),(2125,55918228),(2126,8989294401258658),(2127,53818516),(2128,9023992086743168),(2129,7614145052117161),(2130,7048438654767748),(2131,67486361),(2132,27017947271),(2133,32528492167),(2134,5840788570236004868),(2135,9434640316897796),(2136,31733161677),(2137,32677140652),(2138,4406374609231892),(2139,7753918713498756),(2140,23380216818244),(2141,34274623126),(2142,64349421),(2143,1921456566119264700936),(2144,10281058111080964),(2145,30783661714),(2146,6836922121267857),(2147,942587290595264055817),(2148,34426681007),(2149,196431),(2150,33736451730),(2151,59060881),(2152,207685),(2153,153381),(2154,34418833609),(2155,59091661),(2156,8989020060222626),(2157,7444104398663094806),(2158,3534861210083680886346),(2159,6128983214411520585),(2160,34418825873),(2161,13837082635412),(2162,23380887906836),(2163,14664681468566),(2164,11758256690334734),(2165,59093200),(2166,13238136261880375),(2167,8423450695245967),(2168,605636479969877387927057),(2169,15212555105970),(2170,28636704409),(2171,13378874288155195),(2172,13378874295760955),(2173,605618015212231013468216),(2174,31998186126),(2175,211791),(2176,6849983777411744316),(2177,6977933679333511),(2178,14865995737224),(2179,14868144796296),(2180,2364142396675182580260),(2181,12667106699409),(2182,16863704746628),(2183,34418833624),(2184,171849),(2185,13238136257932841),(2186,26268053304887),(2187,7498501710496714840),(2188,14328299897014312),(2189,6795940444041689148),(2190,24997034541),(2191,3500961729889246852),(2192,56966798),(2193,2364575797764532493865),(2194,850138279326084241416),(2195,195413),(2196,14175565029961),(2197,1736990110541903317001),(2198,13449243309435966),(2199,4620001234596682276),(2200,33200091796),(2201,55915653),(2202,3026854291336740506632),(2203,34279880375),(2204,2292234987866716216),(2205,65894548),(2206,41757759),(2207,12599194104974),(2208,24607800974),(2209,917894696594268122326148),(2210,6942886612505222),(2211,2310249451334432788),(2212,115401),(2213,26267918594622),(2214,6836922120737924),(2215,605636479688402410175502),(2216,2093475991198667276),(2217,2198916836179791387780),(2218,3848456388406383237649),(2219,1182684710162629171785),(2220,7261743898468936),(2221,11976239840538709),(2222,16384415342282),(2223,14595962014345),(2224,11757088458445326),(2225,15146256009355),(2226,7047339814490758),(2227,13081841052814),(2228,13449243309437550),(2229,20080727443981),(2230,31595798214),(2231,2236207380934359090338),(2232,13449243307596875),(2233,16245767606917),(2234,13449243309436014),(2235,17626476149947),(2236,17626476148383),(2237,7047339143139972),(2238,17557083483807),(2239,17280321821380),(2240,17548210693279),(2241,34273574554),(2242,29579621509),(2243,48053902),(2244,33201667738),(2245,59078810),(2246,27824827527),(2247,34280152771),(2248,17209723291290),(2249,1968332465031415933574),(2250,7754676513895569),(2251,3429363253768696981),(2252,8530729728574626),(2253,4620674416381623438),(2254,3970641080187719812),(2255,3500503713500958852),(2256,23381431069204),(2257,16383207118025),(2258,8706511870202504),(2259,15145852572333),(2260,13238136269226551),(2261,65923812),(2262,16864779538629),(2263,9018486459494924),(2264,6903672856501586966),(2265,59093197),(2266,59087513),(2267,13378874295763515),(2268,7444350964144305695),(2269,34284598959),(2270,40170101),(2271,6777926045398511641),(2272,13449174320438815),(2273,6556808623185439),(2274,2365369490687534592009),(2275,17622441763019),(2276,17624054741208),(2277,16447085301386),(2278,3500820990655270020),(2279,8635867705732787),(2280,6777926045398510136),(2281,34426678959),(2282,17549017314994),(2283,27025822361),(2284,24467534393),(2285,128660),(2286,2310249382204698132),(2287,2310319755110411801),(2288,67224269),(2289,2310249386641485844),(2290,53835930),(2291,8989224334105242),(2292,34418833615),(2293,16103756617349),(2294,1755833985655236539530),(2295,32931145365),(2296,34125181025),(2297,34290103983),(2298,2310108438563418132),(2299,14592593963652),(2300,1182775522677465837076),(2301,32946890917),(2302,4406377430939192),(2303,4511848055745124499),(2304,25547325073),(2305,14595412521561),(2306,17626474059454),(2307,11759150178277902),(2308,185097),(2309,496791068624948602080260),(2310,55405747),(2311,49888915),(2312,64345812),(2313,496790094862269765913604),(2314,14321487258247),(2315,25550470798),(2316,605636407174237379394619),(2317,185125),(2318,10316250283544616),(2319,6849983638758520891),(2320,2365785303046307806370),(2321,1922197201079376878724),(2322,7613663605498504),(2323,16659698002580),(2324,64346803),(2325,57768123),(2326,32805857988),(2327,15147331832453),(2328,31317904021),(2329,8812479994763946),(2330,125603),(2331,12393708110520397),(2332,66962125),(2333,4620674419198098594),(2334,4403688947245676556),(2335,67224277),(2336,31854776485),(2337,32126884011),(2338,4620281192892877332),(2339,7331291516149805),(2340,4618312379886754341),(2341,4618313341031708684),(2342,17556679805063),(2343,8316593791073325),(2344,2180469415755275064845),(2345,13838831399569),(2346,7048439730082438),(2347,12393711870980176),(2348,12393711870976073),(2349,12393708111568457),(2350,15696547383945),(2351,31328406153),(2352,16105367754375),(2353,14588955633695),(2354,11758256689549838),(2355,30252806801),(2356,166665),(2357,32123213455),(2358,14389802781321),(2359,10280714513697293),(2360,2003297547340237325),(2361,10316525698324524),(2362,3842391033268749),(2363,62215823),(2364,10280714513697289),(2365,1804118820294498826),(2366,16103487917711),(2367,12528190827145),(2368,17481624502856),(2369,16447352950415),(2370,10351839440555529),(2371,4757809466641222660),(2372,20218434833935),(2373,12674015933009960),(2374,6488884845312495625),(2375,10351222039006729),(2376,10492441772709391),(2377,16447352950406),(2378,8949633572699703),(2379,12803062398519),(2380,14252696503849988),(2381,10312046829900804),(2382,4757210232670917124),(2383,16035036089990),(2384,12530342776457),(2385,15828877659785),(2386,7048439326118534),(2387,8952247061117486),(2388,6597182546201040399),(2389,12814753958238252),(2390,7259957178678799),(2391,8949620804181535),(2392,12530342776463),(2393,16448428265639),(2394,30106253329),(2395,17482441619567),(2396,10492439491008010),(2397,10492439491008013),(2398,17626477227241),(2399,7472852004801054),(2400,18500448966159),(2401,7257891174359055),(2402,5279627789579062276),(2403,188265),(2404,15691170269833),(2405,31317904009),(2406,7859059384738983),(2407,4620004871875349005),(2408,16036111405223),(2409,31859767979),(2410,8949980806598302),(2411,9022546548644389),(2412,30106267772),(2413,10317281478887464),(2414,5922471102452356),(2415,25549422234),(2416,17205151221402),(2417,28498258472),(2418,15414409109528),(2419,12806297312423),(2420,7895062595805773),(2421,32944525480),(2422,24206461151824),(2423,8668436978551967),(2424,26210255391),(2425,2309849960702910756523),(2426,3772092912580758660),(2427,34142487137),(2428,2365585663472347163192),(2429,16243074030117),(2430,4401999414895372308),(2431,605636461217432907840571),(2432,31733160643),(2433,1182847684518277583419),(2434,31854512772),(2435,4583483298533962906),(2436,56732355),(2437,5840366358307803652),(2438,6904026972940187708),(2439,4406377430949944),(2440,11407241090701833),(2441,53839505),(2442,8601229867436140),(2443,65894554),(2444,4258307129145063480),(2445,51184225),(2446,15833180768905),(2447,605631542721451687497252506),(2448,34284615881),(2449,6627532935079044),(2450,13449243308651070),(2451,27287956622),(2452,15491464001681),(2453,48062111),(2454,32002907853),(2455,16655527532197),(2456,15489849441934),(2457,2310249451334432793),(2458,54368941),(2459,34290362002),(2460,25144671894),(2461,17626476174523),(2462,28642194585),(2463,26751087758),(2464,605636407630808374082574),(2465,4620674413153048202),(2466,17557083487415),(2467,28368253588),(2468,31602348200),(2469,4620003023987448376),(2470,9023990731393548),(2471,14664681468548),(2472,17557085576871),(2473,605636534121101142554680),(2474,17626477223095),(2475,28641150105),(2476,16934844335766),(2477,15828877659787),(2478,14177439068689),(2479,55636597),(2480,34139075191),(2481,34274631341),(2482,64342227),(2483,13765120635409),(2484,13765141630993),(2485,13765141667912),(2486,8989294794986146),(2487,4620283671651352692),(2488,7507624615810182),(2489,11978433175173),(2490,17273598859435),(2491,57767597),(2492,12805221734031),(2493,49888910),(2494,49361541),(2495,64072345),(2496,55915125),(2497,1182847685960848930360),(2498,96277),(2499,55933081),(2500,26199199117886),(2501,7754883078388410),(2502,32946903764),(2503,13238136269221943),(2504,17620553760818),(2505,605636534014242895994942),(2506,13837216852113),(2507,27824827537),(2508,33612203679),(2509,8597930794109044),(2510,310085877745176252185081391),(2511,66942647),(2512,32537422484),(2513,4511930544069145),(2514,4402139183845497385),(2515,16933634019990),(2516,17273598334602),(2517,2310320030667013176),(2518,32927468164),(2519,13378874294442541),(2520,969825696179090625028),(2521,605380804738976608546262148),(2522,6489025786398395913),(2523,9293627406424585),(2524,12393708110519885),(2525,16311526185131),(2526,32932195507),(2527,8811240487490714),(2528,17626474052791),(2529,2180901626364667392041),(2530,5921439236297348),(2531,2310247114463016468),(2532,14590714915474),(2533,28637755033),(2534,26486065813),(2535,65910972),(2536,14936870577318),(2537,26199325977168),(2538,34426700495),(2539,4006810749039628455),(2540,32529540757),(2541,31854774933),(2542,30645766805),(2543,14595962014396),(2544,3429292678999256210),(2545,6132957785691273),(2546,9024747865200287),(2547,8668436978551961),(2548,7297136859622022),(2549,8952115276639382),(2550,4402140564692168725),(2551,17556543208623),(2552,17557083483823),(2553,16105367754383),(2554,49640593),(2555,61174424),(2556,8354461990884038),(2557,59078843),(2558,17622424922136),(2559,74284),(2560,3898195765886259332),(2561,3842390093744653),(2562,310076423753196707108646967),(2563,15415743135801),(2564,14179604701327),(2565,16315023724741),(2566,57767572),(2567,2364720687567690043964),(2568,34288006839),(2569,86572),(2570,9020142450190464),(2571,9019867568078885),(2572,55918233),(2573,31729223825),(2574,6133578140294794),(2575,9472100768192556),(2576,30254930577),(2577,16247379040956),(2578,17622442811593),(2579,16042559885449),(2580,17274131786894),(2581,1025201040685168336390),(2582,1903694651076352417807),(2583,13766481745545),(2584,7895468466278929),(2585,30110450222),(2586,58820225),(2587,10492441101620749),(2588,30651282085),(2589,6056748940984852495),(2590,34418827417),(2591,5840507096467247620),(2592,16040144767620),(2593,3826312442289660047),(2594,49901215),(2595,25146769049),(2596,59089049),(2597,8672084219759766),(2598,4406374602403895),(2599,15832234676391),(2600,16655527532178),(2601,24869412489),(2602,49629833),(2603,2051559161585110440107),(2604,1108916030425909963273),(2605,61167781)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34024,get4 s34024 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34024 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d08a42a1e91e704d88f13b8d1e646a91a2489920a3b8921e277939e48d9e1698190da82da0ba1e4a06d785de16468539f3b8921e46a91a278591aa479804200d829ea39a5f93b8cee246aa9a24684ee33b891e746a91a248991b6479838e7e2921d479d1b646a91a2a668f4e46aa60e46851ab2d491e6487a2263d891c648988020098c4a30e80364e78a46870a47e46a91fe34881424958cf203a98c1889d226479921e3b891b6825e94204051e7489920a479a5ee8a0a22e1c3a2268256283273a9a5889cbb2481831297d6097489923639a8eca97b8b22460879e1e9a281479cb52482922647991b698d8101479e22647fa4a646a91fe489a63647992122cea611479e62642b920647989ce82562274719226275922e98da4b243890d688990ae4796283479a2824766607200a5da61a92114e7ca4ea1e4b532d491a248288024e791fe981921e9cca9a798992059ccca4e48988023168c3a24a89ca48b901e48492563938e3e7c166079899206200939e47f8bb2275a605825e5da43890d6825922d88bc10246d61e33bfa02288b4b53489870e482a7322d4a1e27e28f4e983c38651d91a9878cbce2fb80262988036a37a60d7e2cbfe0ab92060e18a36a2491a92d4d22648d8e6a487a5ee48d8b527e29e152d4c9de3b291fea6a8b52878a9a5a6ac996a69c5ae4766147200880685167339cca9a248761472d08a4285169a33d8947646a81fa009804200da9a20e191b64f08ade2b8814a07a8371a68c386a37673348289de9cc9e167e291fe981d22e4898f5e98167332ed922d8abc2b60df5e170e491a96cdcb0e8ab446b11a9e1618486266cd65f72fe8a629cc59ab97d99a9705e736a679c16771699f9cd8636771604b0cda049a66c38e48763732f08a562048b128dc907642a894aa65cee629d67332f6a60d3b8c70e3148c5a3b88bce9cc65fb07a9fed8c8dffe22c605b2fb8bce0c7a321369cbfa0caa32111ade1697e860e1889c490f2c46a0f24b872e48b862c14d6f34a8c8235ba05a93c4da3655999613699dd308cda23088da557ee9968f895f9a65d5c23d795b5a64c512837698f6798e9e68f698b15aa029a61d04a405692b34aa929a60c22222980fda5fcc6e2288075a5ec946682694f32ca0259eac4fa74b675b118a7599e9cbb69e9a1ed876cb168766223a538341266c85e204890a22ca22226653a339293a19d5cf529d563db0c4a3c9844e3da1308c4e17e45cf1e78e721735f971ec8f1d40cdf967e981351afcf629ea45cf88a918e40c8292173a111179ce7a17986bd8fcce4639ba3f1a5dc29e99c680b2c58e3ea0269731f8a781917ce9e3a59b1d83ce45e3ab546f83c946da5bc55e9bc43070c18771a5ac16a9f15ccf73b9bce1899ccda59dbce1889ccda58c2a20c05ddf1739ddd763c1527636617018a615a57db8e609695b2e88375892c81289269571a2a565a54c07e0a2694f02388498d1ca168d1694b3258e4ea51cc463484a338378a31a50cf4e41c693f250a4e9a4ecbce305436b1ca85f506bc1ae3ee8ffd058c36a058a93721d81eda4cc56e949692f3308cfe43fa0d614c90f93efcfbe06c692b332898e06c8d9e3efd04a3ef615b2cf8a9d4ccc42633188a231f933243e407701da159a49c09e33184260f942df02a82de04d534f1068cc6028934da48d0623e780f949fccc649f691f11b82e21c25d2f0209d2d4c9e7b24c9691b0219461a45cc4e328878e3978bd60c7a065a44c93e08692fda43cd0290480f9a42c5f23624d077e08d05932e69e212638f15aa839284cb42284a38e8d1640b2ce81458b8e2ca0d0629f8c18ba28be6283071a281464e29a2c14ccf3338d21424c85e27689a1408cd928a7495724289552d8cf5a2c889d62d8a4ca87f909243691923018b569924b632c88e6a2d88b524604acf24290222b3499792d8d92436a1fe82da2e22656337902a3358cfe33e0c066af2f683128628341041c1069aba69d9bbcbda9bb69072f68ac226048cf2c188ce0c0661731ca6157d3c32a3b587d61da5d8f08581816f5dd8e6f584265285d8f0ec8432528527f0f8927e33e58ff63f9f4e2289f1d613dd8e228984da40c43271fc8a271f59630189961a3fdede760853274468fb1f981de3d28b9a2e889c22bf8381906e41a7d98e2a2e9631b0a8a3194d4ce461bb9351a3dc60a78668f300c803e07a68ef34b815a064a0a612568eb0bd846e0be517f29985fd1e6c79a45f68e71f9a06d500d2820ab92e14ffc16a07a53fb4ff940239293f94ffce4239193fd03ccc4e180400b00290623e780f1811e04606468e3228a4f5493cbf649368df0c491b646c9fc9a36c2a260d68d740a92f1a34c94693d53234c88e464ba48cb9af95ba39295a121ec8ca02c8879526d49e4f1879a52668cf0a9829e1fa68cb39a903da31cfca9ba9c223ce68c37909c6e1049d119f6e7da3a78e967b267db7b88e9a7b35b8f10a841e6f4513f6e3913e9f668bf11682f1705c64a70568bb187a735) (ReplayFast.packedGroup 6 0x396d60201784329788fee4348fea3e68c7697d96ca5ba96d63968dea5b84e5b97d96ca580805e31d84329788fea3e68fee43496ea5b58cc23818e595bac8a603d809a02796625ae8446a628cbe33f51174459601396d6ea2998a5e33f8c2622896e65b48cae3965117017a3925b78c8298996da10ca5e23fb8f8643491163798e065b896d6330a519445e6265b6a3925b785761338a5e2dc8ad25ba8c0a37a96e24458ee698366272dc8ad237f8e0230265e315d84ce9789f617f3c52615e856a5b8a50a5ae5493085962d15dd49215d8b722b49fcd57eca6229a83a602b804e2e58b8e04d822605d55db2978a6a0b8a951524c57637f96da524a63699c96d63d996de15d8de65b88d2a57ea6263228b922ba8f0a3d2a67a5768fde3fb90ce4348d962758cfd99ee5f65b28b922ba840e10684325ae96029a8868a9506673381857598dcdf215d63e30b88145524c57637c949157eccc237996e1576e2d658b54935b785762e38b7238196d658b897e13c894252445775baa63615d945f57ea3e256b457797d96ca98985762e48aea3cf8f3a5ba8dd237785c25b796da1658ee63a4945e10696b915dcb922ba8f3a3cf85765ba8ae62b485c63748dea377846e5b796d65b6960223f8ee63a488a657666372dc8ad2887546722894658e4cb722b48df28e466275b98a5e395660f39596e5981cb962dc834197dca6618b863a18f860a5b3966e5b996c69eca36e5b7962e13ca5ef1e28121979cb962dc8349497ca6629a925d8cecb8e2978b728ce8849978cc66322a6ca5b965cf2b4a77d1d8c81a1d889f194ecbda25f509f083909d851c206851509f24e909d941ccca944a4fb2238d9d929c98e912e5123ff8fba06c643b330805e10c88a6903e43a7d8640310ba4e98dfc63ea3d575f251975d8dbcca29b2631f2509765402ca5e40255fb57e8f5a3d495b18b4d13e1ca846986fcb1286f62832f6a3393cdcafa3cd89b1771ddc66879f0a2509f15889c89aa4449ab2fc8ae626a8ba5771ddc67cc893e6935dc724e894668c5b9f05981e16d1d9d688999dd51ac7ea9aa87f544fd13e6d1946a6ce863e6e75c177059dc69cd622724e99d1705e8ba7055b4744f946a18b86366d16203332a18d87de1c226860bf34c853282f61ef34c8532056a0bf942a0be12561c31d4a5e5865c05608680f5851c0a2851520b1129209427dff2226a03e427a875851c54a054a929164c69e164a5cd51ec32a51e60c32ed8b228309c495e9ce3e5e9481f228881d030cb02030609714fa855519c0629d843972ef946501ec07a0e56093015a539255cbc2255605b3a0a8c57fccc7ea1f5f5f3d7a36d6cdc6daa2649932f28991658cbb26cd4597165a9550dac67a0da4daf0339961246c91a36b40773218075712cf528b455e738695e526bcb8e26b5b0f020a75941ac17241a4d5305c8d5164de31e00958d3160a02a310a4f9519cb1687d53bf2cca37d3bdc3323bd539f3d5a2014abcbbe87b412f04ba449424cb9e99e4f133c4a19642452673b69465490c2ce03e52372f68bd683d48b7056a0450e5cc8e22d8395482c0aea4c51f30938a8a0238289166c59a94151ef3209f61476c73a5cca2d51cec06a250820606242571ce82567f951b77139c3e3a49c4946adc3e1099bcd468c62218a9cbd43ac1c69bc4de32fe8ba62bb8375371c3aa00680420599fdd369c3c28188c3200684c50c9e6f212e83260de4c4b64e994218499352d4cc8293c49572748955268c58e4ef49970ada7c11f3cdc6a3e41e74e79265012c2ae494402701280260d592264828c5a0108c3a00d87ce48b921e8169be23b58e4e484923638f8f5282582ae07991a248181a228da8926c391aa27691fd1f3d22698d8026040a5e1012cb5247b40272d491ee1f3899646d9be20ca80260128bce7fc499746d8bfa0a7899626887ce2d18da51f3c7ce48749a346d9046265d1b61f38b5247c8b662f38c4a0a78bfa2d1a6b23168e8a30383120a78bfa2d1a6b201080360dd83721f6869207a822a88347cf46d8b5247ba092489920a26887ce48d8e6a48b8bb69848ae22ce91fe265a6724764da7636a7d51f3d2263788c5a30e8e4e2ff89a23d9a092484922e38f8da647687ce900a06e7854de32689235369d20a3148c4a1498d923729f5d268c32a824880220187d63b58da62eaa1760de8ae22c0819a8bca1323638de237588ee4ab92262c889a249090e948fd8d284c49a3482924290389a2217923d824cb523d391ee97b9f8b8bc98d32c0a175439c9ce2ec8aba2b18c06439a091630c8022028a3a2f289754abced62fd880a298831e4ab539f38f9259495ce6a2c88eca3d6a739119c4669ee51ab0ae91a9479cb3a91651c738fa1e146ac802009880600d8b428518a424794ee32d2924d348dcb669384d676e4b5348288020098c4a30e80364898b5247191aa4688ee23d3939e47f813e34889da33c80e663498c2a1a8a3691f92554e7cee246a8b523d3a86a20080262018036)) (q (ReplayFast.packedGroup 6 0x2c0837d98dcade2b8a6358b3e2ce84c667b1f59fad99ccf463d08b02a14664f8bca2cf1f58b028b3663f1f5832a1dc6637a568f3d989c8a68a1660f1f5a42d1d9c76626c5f97279800d515ce727e547672e68b9e1d94eb75158eb5336cd4a3368dc997dc6321939485978c9c200965cb9f29f4d94cd5a63d795a15b1ced60ca8bfa1f5a2f25b19fad5b8c12a5b8651b3648f11911c792a226443910a44671784f665a644713b84f267e644368d9c9e13a9ec1608c41a608546f1a6869651b58bf1ee81aa40849ab02f8ae62e989aa4ff4db736d98bd895e2565ff63870eb83a26dc631f1069ce138bd8aa71b84327b349b76829eda1399d81072c1ca2898e2e8e1a31e7fb8afe26d8b9e2dd834290ac07e08d641713998818e4d45e4ee5b4fa599b4d8cecdba8ce63878ce83aa0e881ca16f85c23749fee0ad829e1bea2ba5b2c122368d6ca7588da21359c418cec1ca28989ba44d8b9e99f631f072804e911a64e90a62bb2ad9f75778d42e50a8f5a50d56cf5b39de270a863e789629f30da9455b3d6ce71386267a162870278cc69054e2f2028e2d899cb762df817588dc80620289b200961bf35588ed869cbba86f4e2f20189b600945eb3178e7a01385ea38b49b728989b5866e23e7f7612f12ea6f205b8371845e0f22a74cef0568cee8b553bba0b93ba6d2568b18496897f3e6de6e4db9218f86426d25b936e486527135b7f7919b7e1949c31735c082818591b3a082b61b1a29e166837d5dccffa951476b1d7a19a1da575f2dea79d5bacc2e310a4415b9cb9a3cc89c1410d04242f56e32d2a12d5b7c1be0c4a2652d5cb5673556db0a782f55b5ce6a38fa2368e856d36719c2a1359d515b3c60a1849cbd51ee5ca51e83920e193e5476c4f2476549b52696ce1e587ae4f456cf8e193cd5b2cda213984f26fc56c72baa63d5aec2b61f6a28551ee5ca4bb838a4a049a71f59479163c58e02989a608a966d5a1cc7e01b881959bc16607a56633778dea23f4f4b3d28de63cf562f31d84327d8560334c853212555fb10985323fcc0563fc55db814833d524c1260cf53ab68c8216638451f32a851e25b4b272e68b7a8ae8c0d2a0cb262a08b0e2c693a9516d8a662a8ee662754177a4941677c54573b38ed2845a441505c71e76053bb713860e70a524349098254e6c01e04f52434909d014d2cb3e91352a314b853e742524310c9bd145fca6a45f461b186975e5dc458b162a6f1445c8da8af4e5ba0f81951edd41651587b64ee459759f977e29c976510fc43e1654cef869a57118dca5e2b98ad23a9a81602188fd186c93e8c7457794c90110f9c3020a2405b15d96862998a6a01685125b383e611596ca18685fe18196c5186c63658085765a183e610e96ba027845e5b6805a103962e01585165b785122e58b922998a5e29a876e08585fa196a0ee3fd8ffe4158f9a98880f65b4887e82743e715d968601685122e58b922998a6a0f9861a17f85fa19e8769186c5765a1805a14496ce5b185765a1861a187966e04996e50f9c5765a1805a14596de14496ce0f996e63bc943215d96865b2863658083a239643e715d968601685122e58b72049834d016c5765a18cee837863658085765a18cee3e2966e016840e10e845611796ba5b296da0278cc644596d222892423e3a0d60f9865a19883ce5b1511715d9fd65a14cef18d85765a196e633b9116103843a115845e5ae96ca5b68c6e3a6a79a5b68cc6580809e5b480622288d0243f910a8358f9a0f986d603e511715d850e5a14cef15d96862e58b7244596ca33b96da327a8720d34cef59b85765a191165b2845681796d229c86362bb8ad20bd8ae62b4863633b88fa58096d22288a5e0b19399445c636580966e01685765a18a5e2bb8ad21b382ce0bf9116103843a11796ba5b6809e3318c6e3a6a8b25b4a09e21fa90d445c63658082ce15d96860e88a5e81796d229c934a396c41e10d96ba5b68c9e335911518dc5765a199be15d968611692a204996e639696ca14486365b352a315d96862e58b724a8966e39696ca15d9686020845a2979d2e965a05e32c96da5b496e629c8e9a51684225aea68e57e4e5b15d968666f85765a18e5a2e58b724a8c5120d34e5b0208a5e29a82e20a24d570218ea5324cc761068a633318cfd0d1cb960d1457797d96ca15d95da981497321f814515dcb8e2b98b722b4960239694925b58a62598820e15d8d563248c9a5b789725b488f224e889a4bf4d57396960235584165ae8cd60e9911737b8dde4a84d5715d94925b596022989662083809a2b98b8e26da5f65b28e5a11c9116017a5e24a792a63fa89d6646457716f8575298d4925b58e5a580805e42196ba105809e9788fea3e68a6207e80ee03d82c621f889a59b96d2023a339298d60239690865ae8416017a5e23f7a0d67f38fee3e18fea86894925b585761338b922e38a662988a5e2b98dee37796de5b889b23558c827fca556a3ca3325b4892a80d54933808e5b5b68e5a5249601) (ReplayFast.packedGroup 6 0x8289c6e10691d92c7c8962c74d6b377951a9659ede7aa9c6e01b8c7e13c830d24de6827b689367b3821e4bf88967aaa0a2021a4ca71b814613c85ba4ac49379a08dde5469ede7aa806e31f821e0c384ce13ca59671b430f065a082955415768297525d698aa0559eda37b8df61e59ece7af88a6086893616f85b22c79eaa828a8165189c6e0488bd600684d60c34b1f24f8c7293d493762a8df67af821a37b9ece2298dd27b797525d692fe24f90227aa8bd6828946271b8e2e006a4e24a584ce13585ae0c3d152760415762a812e2ff8e5a7af8e0237a9ece7b781562628a5207e85be08b9aee05482427aaa0a299c424331a8946a38415734a9ece3308c6a62a812e5d3975635a9eaa8289c6e38b84f22d4a4ea35ba4e23f78fea3fb8bb224da4b22c7889243390d243690e23658d9e33ea0b639a8ebe495a3823de8b6a09081560c34d6b34a8cc231a805625188a2988923a414a1a243290ce447910a3658d6a33f8cf639a8bb610d8e365f84e5b086894239692fe16f85c2523943a13c84e671b9d823f19d12109a8b67b34e5b250821a01588a62269ece7aa8dde8289ede71b8d2a13c8c82396479705681521e59d819a0c94224f9edaa469ea999cdc6e13c81218c3c9422519ebe2369ea9891e87a05160ef1069ecd576c66683b54e3143834d49edd821399a09128d3d6128956d04bc12e9fd9279536d4fa52c83d650a527ba44812e6369279531c87e294527ba44812e55e831e56b927a81ba0b2411879256795b62ee95b23afa296635936d49ed5ae53e93861b8a901408c94224fa8b1399c50e0cf479793b9aed120c7e636fa671052ca7249e412fa2b83128c5814a16ca8ae052812e0ad8fda9cb9fee52c95b654d958e3649ede2689d8216f848104bc12e170a94104bd7e67fb8ae22bf94b253894fa04ba24650a414b05285a655e92ee048817e682414ba2b814a1e594b256d957a54d92ee1e98eca399938640894c6558a92e03889e616e98aa7af8122a5b845a37d99a9408c19a56394da9a08ac640854c74bb8a165764e671e98eca0c4a0b256795ae2eea0ba462a0224db95b11e5e8ae052a30e1e5414ba2b814aa5c8dba4bb957a56389d2531414ba2ba8f2a39814a399938655e953653e95ae56c86e22cca705963e58e33d55db5369ebd314c3aa9f98c5257656e736e96e63ce62470fea245a3cd2ee54da8f2a5085ba9bca929a50d4fa52ca5628919429a3cdaee0809a098c4cb7e2de87e68c4668fa079ecd8c4e3123cf5553a3c9ea9547cd4e9f954e355e921a4879562124a7be9a347971fb9e921e594e252c54db0879a091e5d5525478796536693349d93760399345956e932956819e06a92e5a4cd2824f781a64f1692f051a79a62a692b1209d81a2be91251da29291fa7be7aaa8ae95f448352c84820486913a3193e5a43c5ae1bf68afa428386a43a8ae4bc690f0ab81024b8690b4de82ae4e2668f9a3959da40c70279068fb1359a09a3dd20a74468f3a5e9ed9a31d57a0ab95ada2ed37a0e192e1a2cdedaa059ea9a2bca4691fa7be7aa956655f88125684f032f08f01471ce6a3af91c5a27d53a04093d1a26d5ba04093eda1fc1024ce657f95f93d9a1dd38238f93895b5cebe54c96d654e68576729c2e1359d55a14d9caa0bdc2e13c9e35a02cebe8b767d7735a06202282f1461e0de461a061978d8d6473615b679a5e267746570ed86ea19560f32cf9fd683ca159893e24e5e967c3718860a77a679f7199a021359d7d64fcd668a84aa72cf993e2a9679b9e6929203a92dd9e6c0e203794199dfc2c21bb9f75538c7a61ec94e1533ca16533a74d9a0cd9227481a69a0676b38f8cf2878676306995159d6c3ca62a488f0f8888e366536b24e90994d9d3662049369863c4168634fd33b28fd18a9e2368a9673b31aa555646c7e26464cef1368ced427c062427481f31c881d476c15247660c33d7a0c11cec4f21ce663f1b3a99d030caee03061df109a7697fcced698f562f017962d5a1c9465a14f730189ff12e0c0ba3dc491b285891926bcb8226b457b15e822e877417b0158179233cb4a23367372efa8099ccc426a4b66671e2a8ad3f4c79e3f45af70b09af51cec1521ce534f31d934d978cca2a42655314fa551058cb9e0585bd70339bd5941c8a6a4062df2c6a6654d4c2664d450f333090f13a1ce86533593f3889349533cafa39ea2dd4fdc98e152a5050ccc332245993d4f2d4ce4f281a64fd515b2fc8e8645655172429515201c806202a5e19b7de3a755853e6b066b320989798b0e47e4ba5e47231813d772de4670c86267725ffb1ca94a5545c9ca8b04dcb1618dc940cca5e40c4c13a048c11531cdea7af41cb7f89ff906ec1ba072545353195160f594519a8d9aa04851877f59185266cb1227289999a3c8127aa48bb2d288b999fdeae716841a73f65bf2c18ffaa2747db1f6a5bd57dce4a57d65df130801a0f1619b029966d1f3ce821f8a5dd0dfc7e60dfa41e009a1990dfc7e61f381de))) (q (q (ReplayFast.packedGroup 6 0x112940610b9e4268287968268fa282388561259aee149853a355a561064c07a24a962e49e8fe9053dc6e3f39ece31d85460c39ede93b9aee0539d12106a5123fd8fe29379a09053dc6e7b38c7601e892a5d4975a38485568319a0a00a801a00e814e01a81923eaa0567d8840e38b842e10083fa7908ce219f869696fa82a0bba64549ecfae8574fcf37b830d151c30e36180790c3c30e15184ce66f8fcd151c30e1339ede7b69f8215192792f4c8a69cc454762a9eda01e892a3f19d12a2d9ece31a84261519a0a0158bd29c19aee07f81525994bd301584262f489668279ebe21f821a8a167075d4975a9655f830c38fcf7b69c6e280c4f2682454762a9f827aa430f7b79eda01e892a0c39ece9ce9112446a08e80f8a0215198aa9c19d123f39d82580815a6824fcf116a7aa13e8cb232d9ee27aa8fce1439ba19c1c08211697525d68fc602b9d822159aee089a98a15aa78a04fa5420a98b4a3fe45472809ede01e892a9ce911e3eb911a80f9106444a0d65d4975a9859eaa9c19d12109a1de43ea5127af8526a3f85466bb895e25984fa7a4a1c29bc670701e892a3f19d82682815a0158191280dede01e892a9ce911e3eb9c6e2809d82857da0a826c06a8574a0301e892a9ce911a8159c6e4478fae34a8a02744841a8b59a09280dc6e58b98aa01e892a11285569509a0a01aa4ea064842e0549e426bb867ea29a8290c3deda0c3a75a6829ede01e892a0158a0211784fa826430f7b69ede01e892a71b9a0a01a830e280dd8205681923e8a08e215a5726bb9086a3f430f01e9ede7b6830e62a9a0a80c9d122809aee851a705280c47608980a6157966e280813e380a2e580cc4763358556951525780ca5550c3dc6e3209ede68292560c39d11495c05e01e892a105a4f23fa8fae495430f71b805e320807a24a90866bb81fe0c367073809ebd599e51259981859a0cc6a9ce830e44780063eb818d904e0ce7aa61a3133a06124dc0a624d5f83a07a6167e0a51585bc05e94d962d820cc7ea3454c726294c5810cc763318c9243f91028358fe20f880027d84f7b904a515355c68a7a4458f1a68b05055cfee434a51504bdfd623d407b01e9eaa1638ca63dea1a201e9eaa1638ca66829c6e04b84ce135a042760412f01e9eaa3de951a7b381562369ebe1638d562f58086200812e31d9a0a01a87968208faa8159f621069d120e980ae85b608306089ea0644f7b01e9eaa3de858e1459fd53dec58e0559a0a62a887e9a0a0820868f799a0dc6e62a84d63749d827b7a4ee37b9aee7b38e2e31d8cc28c3e76e9048cfd820da0a1e59c6e01581823eaa05658b8dee7b3458f01e9eaa055887e6829eda16388e22368086546a30e820845a83360870568d2e6e88d72019a085820dece7b69ebe6829c6e99c9d125d4975a8209aee089844a15aa98a958a78a0a98ff999cc41a324a4368b5608313c806a31a8206476830e106a8f67b7458f7b6815601e9eaa682858e820a1971339fd5820c07a7aa9a0a055858e32d809248d98aa21f97525d6a0827af88d67b38c6a8659aee37a9ede9659d829cc9d1210ea0cd965c4fa1578166454619701e9eaa32d80926828056055887e7638faa3e5a76e103a0fd820c07a7aa9a0a055858e32d809262a805621f821a25081963ea8f9683f840e10ea1960279d11163dc6e13c887e1639ebe2359ece38b8dea9389edd163dc6e13c8c8262a805608689420c381967b78faa8159f623778e2d01ec58e01ea0827b6a4cb32aa1a31459d2d820c58e01e815621f9a0a8c3a0827af88ea7b3a1a213399bd868d686868911e9ce8dea7b7608382084ce1399d2e9659d8230c9ece1239aee811c15281160835a1a1a24478c7e206a55605681527b79d826bb975713ea4d5163da0a055807a1639eda71b87965d584d6760a4ee37b9aee7b38f7a811c2062c75757682815601e858e7b6879671b8c8e21f881a24f8f79571c576215481b01ba046206458f71b806e21fa30e5a184f286890624478fb2065819205681527609aee163948f0879ebd163c8ea1639ece9ce9edd01ec15601e948e37d8516203a8b623d548f01e98aa682806e055887e7b68c7e251968686890624428fb249584ce1399d823f19d125239ece298c426298548f327845e4bfc3c64acc08a0cf5257085819501ed8aa682815621f9c6e323807a7b6879648ece5a3decdf67af4e5b086893e93d407b71b98aa01b89465a184f201e906238b84163ec9d1276390866bb493708a813d055da0a055893637b8df61e59ece7afa91a7aa8b1e07e8156682893637d9ebe9a08dee7b38796374812e01b8b1e2258c7208189de2069aee571906293b8f7a3ec9d8271b84d606449370559a0a04b8bfe7b689367af82323808dea2949ece7b78d2a3de9c6e13c8e5a7aa80869329023a0981453dec45a020813e02c80a62708ac32dd8ac1396da0aa01842e1039e4235addee05149377b689c69a0893607e85be0899aee0548d6a7b38e0a4829d122c79eaa) (ReplayFast.packedGroup 6 0x12ac5ba16f8c5212aa6863cde5229aa44ab44983fa0ff84aa99d8c2e9264c533148f35490e13a4904f37223a8663f58f366a382026604f373cd841a7b1854a6b84c532238fd60cf8c5284e99820859825314c1669f180a601fa78a99e8c515bace52705458b162945d39fd00a3974d136b9991613c9a6d338c4f267b466f3448f3613c96e9162c12258988f291085220fa8d52382a086816a86619b85c244b8ade2be8e7e16289c28578a52346844a10288fa005802a130915230c9235162c52238b8d521628166338a67a9f1615f34489c2294887e3cda6725baded21529ae544bcf3a99da6e938bdfae9ba8f41338cfd604896269108522123a96e353831e99e900a9089f7e91e8e9208598a519bc52281681221718232223a62634691260ff8ce299d43eb1488526157855a15585a616b85b2048a4423468cc6223841a7189c6669b995a7148d2a0288f0e366912e3df83ea196866e70696ea5cc817e38b56eb3ef8f4200ea15d346cd1a74144071f785665ba84059a8dc5e1369d7584ee13a989c41a10997fd96dcc7610ca5b658b633761198a214f97bd84edc5e626841674056e77a698921099cf9240c9020ff8e7e5b955cf8218bf69e08f462b7a7ad544dd026f4842e7385453958a9728e34fbf864a7523d048f338088f216f85c216c85223548fbe7b49eb25149ae6517a866816854a9689d05514dc6267f812258985224218226123a96e741989e30c8d4e0c7833e105900a300888a512893e7a74fbf14888f216f812216c85c2380a7065738d1a3efa6265cca05a223a86655e94520f58f5e5444fbf38085be04895ce16c85223549626123a96e30c8d4e0c7833e4028c022228f2255e48f338085220ea88f2149855e1568556169812284e9ed27ac99fe6b99e8e7418206054898e0288f0e3ef8c2184ee236573a6265cca33691d8fd634595d523cc8f21484f37719854a69b4d1b66084f26f44d13680854a6454523148a6a123cce0288d83aa23c812235485c63468d1e344945e3f5a47684e8f3a3cd95d69a4deb2573dc5a13c99f523cc5ba23c99fe3809eb2543c21e3f548f30ea8e0288da706573950e9d6801602980be517a6923458d0e91da13a0588f3a0d28ade48d88f19a4ce023f581669a495d62b08875543e23698997323f5888ea19a76e0f5957a27789ee5728d16343a1fa84ea6aa543676f66082066a366273c889425469a02656979e645998234aa625573ce029c19c5a73fa866574a75a02995ce625675b0eaa23659b8166078a6923458d0e246948a5176693517a67a9a4a7e59c1e5a294f802a9a1945d3c8cf22250893a67c662710593f54a8d2a27429cc614f9a8d577deb675c853e14c9ade4219cfd4a8d5de4a885326ba55df75f854a6a855d757595ca27b89da57755d37ad854a6b7424305481fe0904cfb3318cf9573c416223423f08f8011572d5ca5738f5e57465bb2519981953d00a21465232de9d8512fc4ce12f650f7f5a905464cbfa46464fb8a69fed0e0e29a0e064e750a838e4ed64df00a84c1443e05a443407780f8075924d2fa904d2f63d492f18afd00a395615f1d68e2a1804dcb3528cde37260a7020a5b9223d42a50c8f5e50b4197332888d063c18e0018195826e3da07b60872ba8b923ce5f83833a905333ccce51757df01580f51f7c7de9e0443f059843d5d4e502558573356095863d59579599d79e627894662443170c58289523cd2a4fd540762997de18a986149ece763ce523b9e693453fae3563ce4fd74bd92f23d792ed3f3e54e52e4a47291a2bd38bcd664cb4e133308cca7404d572f69151213cc829398b511e5c87e213443f160a839053ccca93ea50901ec14e374807a24a9eda1e59ece31a9a0a3558e12103843e62a8e2e25e8cb6817a7aa9ee84ce8219d8110fce121038d5601e814e7b687967b39a0a24a805610984367449e421668fc610f9aee7609e92139a06a829a521384cd5601e814e7b687967b38c6a24a8e1262a920a11680827448cc637a897a32da05e9ea84ce7608d2e3f58d726bb911a08980a6441813e21f8cfd384deda1e59ece6828c6a0158e127448e2e7af8f6f086a62538bcdea0534e130539eda1e59ece6828d5610e859a3f19aee760815e07f82429044d571e59ece0539c6e3558e2e106a8f5355c07a0539eda682806a13c892a8b58fea3eb819637a948d1e5cdde0534547017a4f23fa8f9a027830f088a50d053c07a24a9ede0c3814e93298aa3f39ece1519d121099a0a1e580563559aee93ba8fe519a50a7aa8ff625a8fa67af821a0614d5701581fe59945473f39ece0c3814e93298aa145843a8179a0a7aaa81e1e58c7248e414f0c39c6e05385466bba4ee924454771b8fce7b38546744841a0c39ede01e892a9448ff63e99a0a1e5806a3db454771b814e92485460c3807a155a0c605ba3c9064c09a08381b1053dc6e01e892a3f39ece31d814e7608192744841a6828497826973293741930c3819262a9ede34c854601e892a)) (q (ReplayFast.packedGroup 6 0x6b79ae2106942a5249291065c5b20328df637b93164a8942a4a4949273f9c5a75c9eae0288c7649f8f5a7ad8d32065549327a89de507a10a508531716c80ca37d8dee99f94922639b52159924230093160cfa1fa8f854937429ec61069c6549ec2c25244c5349e8c51337ccde9ada395623cc2e30ca4de100467302080ae829867204f583710e9d2e30ba5455f7c54a34a81955d5cb5202796a55b9cf3a919a1b1341c8a2341a615574dd7292899f5572cb5290da1dd544cc6a0288e9e152927d538c2227ac5493017a58a2d4527b49e99f607f9add49ec21a083991502ac0aa60d51e78519ac1449d2f60399569444c09e5f743eb0fa9916082979d443c3c28188c328f55107088979d416cb7a8414fcf2dea2fd3dbcf5e53f4a0f2df8a0d372c41662a4d5723aa85d333d84662784e65e7495f879a455244dd5678d84da70b466f73f9d7214c9eb5162c6fe159457f15fa95e738457f15f84166e39c2d15fd7fe1049875032c66e032843a41644ab1a291e5032c66e01e852215580ca2f689123338dea12a85ba0488d52589945e821912e38b8d562b78b022be816e7ee44ab0328bda858866e01e852215589123338a3e3468a2e37a85c612a9de23f3a906257857e0218d4115fd1e6162868a15fa5aa44983fa0ffa59a0c487520058c2e9534d1b02e966d333c556858897e3828d521a18cde37285ba3f283fd19bc66e34684fa0328bda3338d520248981346c66e0328bda858807a3338d1a37a8a3e3dba865416df820324f6f82692a1346c97a024ccb6024a0fe16ea0a9333c0ca2f685a616ba05e2608b9e538466f0328bda19b8a2ea11466f01e80ca1488f6e2448bda3338dea28f905a16e8122346a86619ba456a5b505b01e85c612a905a7784ccf2f6a845244c3aa2f6a6023808dde25f897a2e6891235485ba333a33249e945d333cc9a3334f6f01e852203285ae16c85623db8e0a28b888e416d24235a85653dbcbda380a8453c8cfd633dccf627ba86133dd55a2779561159d5121599e321049c5d314d8965e782065ef47df5749cfd162cc527b19ae21539e8904bdb9633d40cb443807a0328dde37a812e482843a166a0ce1629eae0ef9eb267d9ade0909e95162c8f61f7858a5728cf77a688a6624458b23d8cf504bd10e01e80ca37a858a16e85c216b812204b9eb267d84e675c97569219ad66b7412f17085ba1168dde37a812d33dc7de6e595c904bc12e3db458b443807a0328dde37a9b3a13384fa16f858a0208f227ab9eb275c9cfe33d94927ae4cf73318d2e31a8e923b99fa2444911a82391064168cf66b7887e8524f233c8a0ce1f74f235cc8dba5b98fd51f7cf221f79e9d5b9d57a575c9de55c47df3c887dd514d88e5144f6f5178fd636e95d5162e0ce23d858a7788dba3db9eae0ef9eb275c99f67a58c722288f2250fc15a2064f6f50f9e9a7a799f273e989231a80563db458b16296e56cece66443543f6e5943d162c8f616295ca6e59b3a7ab5b97225889a6265b3b0ef842673f599b27989ea511510f01e80ca1488562352999a337945e44385ba95984023f2a4c1666c0ca01e85221589b3a01e80ca223999a37a8dde99f8522158945e36e9b9616f8122816833e91085660b887056e5cfd68669b539db9b520819b676b8841a69b5b53656841a67e599b14885626669b3b16e85c2048a4869358d126b5d45e36ea5ca95659bf9a89ec1666cdde490888d623d88e6a3852a6a8588f1508536731575f5779c1a1839b39577c60a18e9b65514dad673d852e75b45671599511501c54e14d9d7d479d1e671797fe10d9c2d479d1e610a842e62646e72ad86e64e251e778c843261d4f2f7b19d7614f9ae1240c20a084800d159c4221069c2d0fac20208597bd058da02666853e64540cb0fa807a159816210e85ba170890251785ba354845e38285c210e845a0e88bf638b912ea1a8ade2c08afa3cb91e627080ca29488fa02491ca7f29009479d12e115845aa5ba67a3cdcefa51e4903048a8663f5966605f88f3680998214c9999058c5660fa807a23c8162517458b5b9858a96e9d05058c5be13e83a22408e02327a23691da8665778162514a5a1058cfd6a1992a2058833e0d2808a087966648d8f2267f4903382a0862fd85be13e888ea198fd647995ce3cd9452950a7ae240a33629480de2d2937a2349405514d75e9aa54072fda7ae2408a522d2870698ca01e4e24f375148f3695851e73f5888e4a8833e0228126599a0ce7a9940624d91e6232566755e957e3d79581501c58a599821666048f339983e91f7c93e67f45670fa807a159945d162d6e659984267b0894667e456716985ae162856623c46033d0816e98b458b86487de16985ae01e85b22239406120947aa2d99be817a06261a801e022a2763ce8e76180a3f6162540715c88f33d0850e89d458b501858a1099eca6e5862a779458b7439b5218a9cd10fac07a23c85220fa858a12a945d314cc5210c98a25ef854e6234c537199a6e1539c51) (ReplayFast.packedGroup 6 0x2f3a24230349ff39a92ba4a0a38226fd18e43593bd065c19626f40d738182360359292a2493462f38c0e2b89fee0e193b5035ce063d38f623798dfe03582361dda2922f3a8924078c0e1698ada2b889be7fb8c7a0038c4224089fe2864c4331097c531ee55a5f297c62408155209c8265f14c4340782121694a1b4bc9566279957d27fe10a8d98b4624095662769591240ccf228686f24dd48275ee841a5ed48072098805065c9ba2b68b7630341575a794b503ad3de4fc8d924f140d70358e0637f8df23d88f4e1dd8156065a992143a05e33488f603a85a627f890250c942e50d94265068b2a296cbbe471490344980e6557956e240956527fc9fe971941a22988a27c149ff039843628640eb81788f6143a9923348bfe1dd81fa16c882603a89fe2969b0214f854a7678fc67474a5b817a9922969b166c79afe31e9369296e05e14f854a1538a5a3f196521cb9d15296ddaa4279d9103ac4362868cf203a938a2d1a209286d55e55b956655a8a072ef8e3e2c5916d27fd4b652f94ba52b89032ef8b16471482750b940a50d810236493b62889421065c4063798df237f8e06035815604885c6065882624089fe08383b64a449ff64884f26c549037c984f2688482769e9c8a65a9c9e263820e25092e628192e1065c52633089fe4a4890206585562968c762098a1a6c184f26474a1b229821a33f990a43f809e28648274a4943220981fe6899986359934e507887e8da9239296ca5a69d821a6414a5b20981fe659490324084d613699262099a2527fc432109890227f8826699855669849ff6ff85566f54903240882664184e669f490365984e67234827083898e22992e680e92dd201d43250b9436509a5c67128bbe986415705584073818235055c0d63818dfe3798f623d38776055a992143a05e33488f6169840620145a74a492f24bd92fa4ba92de39a8ebe2c48bbe9da415703585c60488e0637f8df23798f623d3815616988070889b09169cf4e3d88de637c8dfe38181221718902055d2924bc92f64be98127128e6a155918e43581567d09ca21369dad055c43610c8cf28e89cae4b792ea35988f620992e1035ce0637f8df23798f622ff84ce16985be13f85120358156101929227f9dae10c9c09176d01e4ba41576c69b0a64a9a8208684324a440d71338bfe20180d614f940a4ae820e07f996610c9a21035c0d64ae853231040d70359b020869921035cd320e78cc20559b066479a7631a8056056843233b962e96d91c250c9436938853a3f78e6a3afa296035a08e3da8c2a462849a1768e362964157229821a641843231d815658b4c432fb92924bc92ba4be8d924b9a03a26f92de2b68afe2be8ae633ca5be6a449ff310815e10189fe7249f2a85b9a2927fc09a27f997268e805e10c8c5322996a658b49ff05780567638fb23e190a627f9f427288c822508d2e35c49ff229a16e27f894272b4c436c69b0a64a9a82056821a85b48070658806310898e314994e66984322298161314c0567638fb242989fa27d88a62509da9310dbfe76792fe66848076ab9aaa6a9990e250a681101c20e07f9a29065c196668820e643419707f821a6a941634a5a1fa4a7407b01e80cb0328196058856a1018226112920a951a5423398df612aa97251744ab15a81ee8e3816a26c4407065816215a908603284063748806958888e12a945d201c0ca37d85c24418fd512ac4aa573466f27a9295101c196032851610ea481042ce82042412f04b8f21058c1960328162101866e02b844a482a4ca950a53e1718502223a8665179b523cb95ce10b868a9b7469730b8c41101c1960e9856e201866e02b844a101945d19bc1620328df63148fd5163c69616341631708196032949216f8dee16c812219b945ea19888e058988e1ab41636b581626d4983613584326a8a336501a5421a298916d9d50e55e4c433108d896d4db5271958373cba6de10d842e8cd98369e79b5369b853e6fd450b34f850a32aa5dd1f7c7de5e7550f54389e22739559207c062207584727489ea563549337480c94bfc15285b51074bf821e441531709491dd4bfd9f608598953c8deae62588a27a547df61184d65ff41970328dd2065458b006a609065d45e03281961ab8caa16246af93b880634f83aa86ca47699d86ad162c7de0328196517850237b85b2170a05a162888d1f7d2fe06580ca93b8806140945e34f83aa37d85ae354a86644b89ba1f78ade2bea1b29fc8f214bfc0ca06585021718dee4bf888d04ec02a04e52ff06580ca93b931652448f3145a48119be482032419719b80ca0658516170a48119bc0ca37d92fe16ba86623c866d4bfc0ca065851632a92fd543d562272958d065c196170950d6cecaee0bf404700880460a2550f06580ca16e85ae37d812292388f3a19950e23c5ad771799fa1359d75624dc5275b84d667b52a327a941d065c19622380ca37b9242159a8a60cf41974a88196a1954936d99a8d065c0ca37b8df616c81966a39a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x4b6878a4b9499b4dc937e1e293811f9c7e68c4a636887494b242885e27290c241d8949255cb2e95f93de4f888b27f6913924cd8ce5ec894663e4807106983d0aec0d641c80d64f08b3651d82ba1dda492432478b24289ca8dc42bb0359476035a47e05082ba56880d63ac95664e28b1a0388bce3daa3d256442bb0ae939207e81422ff938e3d4895635c42bb0ae80d691f81421e280d62f3a1aa2cc88063d495aa55b97a6038881242d9ffe22ca3d25664807050878a0358bce86a8b3255a80e220182028f48931201d5a60358bce2caa3d2565478b5618f5256042bb035a47e07e82ba1e281420358bfe1dd8eb22018f225708f0256a480707e82ba1e29af6050877626695a620193e1266ce6a07e82ba9d1878b05080d62ff958654a8e6a27f93c20c48ae22cd837655d879282e918e435942640f46f32cb80e2279a2690aec142035a47e1bc957e1e2a93a3ac95ba04889c65598d6605f82b91bcc0d691f81421e2a93a3ac812223289c61bc937a4e393824dd817e64f46f30358bcea4e89c691f88ca395878a048831e0508eb288881fa1dd838626689be05f8d661bc98da8ec870285649bf5618f52502499b07e9582569956a4fb80e2204803663242bb232a2a2568422b1c093be7a141c7035a47d050e3c2035c2ba071877603581428678f4e2ff8d724e2822a1e48f623d39efa2964933569956a565899a56046f34f692824f593e23fe93ed0aee14e07181420358f4e2ff8c4235c41c705080d63d3877607182ba933a04ea108a3a6308ae22c29382573938a4bf825e08a87924e38a5a8a3a1763b19371071c1420358f4e1dd8f6228da8924e2938e4e481c686b8b262889381071c9324ce41433d8814226f82ba0718f4e2ff8776293901e28a916e3c886f20ab8f2e5684a2b2d589bd1bccf221bc93e9050c9be28e82baa1080d663095ce01f82c23f085c205049bf07182c20358f4e2ff87763d88c4226f915e3c883864fa93624f68b32390a6a526fc0d60b08c423d881c63d3877686b90ca26f83864704a231dd8a0616b8ab526fc9be56f49ff0b08e3524ccbce28a8035071c2c20358f4e2ff8f6256e95c239a81c624c95823109efa9d195a5071cf6257095ba0b08bce0358f4e500a842a2695a628894ce56581c61bb94ba36489fd500c2c203592f63109401533c3125339fed177cbcea0642d70a48b320b585de9c755cf84f95ce2e780168a04c432f38c41573e13e2e7a102008a2812d5cb5603555070a986f60be54cf0d082aaa544c438a480352d5ca4e0898c4100dc3122d580368b84b570c4a2e204e801600c80a693e49ff2cc8e6a4d48e462d5422b9bd822a27f549301fa3ed509c6ee55f540b561a80a55d536b4da9275501d38e500c3864fb53bf8ec9f754dbd42e04093b54dac6ee4bc53631bb93e94d3cb4688352ffa1f93894a5cbbe4d44927249900948ee29a7de51c71ea87a64f14f233c895bd38dd57e38d93d9432d2fa43292f5470e80a4f850cb3af90c945bd57e04093d9457d4024bc5127a2e93d9420d08294a9505432d2ea8b79275240c9024a050836649081429e4d690b508394b93cd3fece4a63a483320c94cd3c0cf0255b4ec33b090c926fc9be4fc4f6b55f95665688b2a08089993cbcebe1dda2dd3c0ce3e5e98d0a7da914a45d9f8631e95066369ef126fc38604092f924cc9324fb46f3040a89a4f593e24f68ebe1bc480726f88ca1e4a88a20186e28ef96d654a8bba54c4b2b2eea249255e29239a87764e392764dd937a2ca8bc225581221e2937287c915e45a86da82d9362911a295255cd663c0916a45ea0b6420a29625587924df8a1e27f4e370aba8b92c9d3561ee8a59240c7aa4b648079df8a0653d46f38938c79035cf623d38e06035a89256e901e56895be3af87768b79389169cffaa6240d70358e0637c8f623d38bee1dda8922f385a60c489fe4078c0e1e485722b48a5a24085c216f81b60d08122454870a1438da21bc8805240c776a24901e27f8792296a29238d85ba24095aa5708bbe1e39352636a6c1240c7761e48a5a240878e2328e56636870226f86ee55a80e262149bf39a89be8a549034bd89024ba4a5b4e4938e4e089033afa2966358c79169ce06a248f623d3877616985c20aea1d6a26901e0408b0a4ed93f24f8890229645a72f38e06a2480d637985a607b901e3038b262b6a00626c81e22e79ff53c8d3f20ab958538de79a38d4d73a429339169ce063798f623d3877616b8d72407a2929e685a600383864f589da27993da99693dd38dc70a2ad88ca3959885334ccd25e64d7316b8e06a248f623d387764e4938e4d18e6a3af901e8a489024e0a8769018bbe8784cd3905984127fcbce7de8ae230340d73818de63d88f4e03585c216b89fd31ecbbe4db49ffa248c4227f92f24fa83864e249ff310a89227f8c7a4e483864fc4c7ba248c4227f8e6a8a481969568c7a0e193ee4f580ea4f78ebe3c44c7b4e393564dd937e3afa51927fd2f64be89fe49d4c43) (ReplayFast.packedGroup 6 0x37d8df270b9c3a71380d647dcc0252c51eb01784165d5425b907872a09651e357c91e2107969d478d88a1059c4d475dc0a13a99ad46fd1be134a8f946fdc6e1379979280ca0271b997a13d9cb5280d1be2809ed946fc4ee13a9a4d46edc8e13a9a2546bd1ae46e9dda18a9e7546ed1ae190860e78651af6ef9b6e1849b892dbcb6e2e28341469e0fa39551a37039cb2139997539fc16e30c8c4e39f518f7079c961849c393a8caf21144e5375a9e7a13999e9317e30a25e4c3b1359c4d2c9c0265f9a0e29b840230089221296e5da7f093a1264e5e24e740230088b2626491a61bb80222ff83a20eb922a91a8e420e291b22968f6648ca1421dda271264c0223178c3e2648c3a394a06e1e4a6fe483922a3a89232296d0ae2969b364784ea368ea29530ecb26008499300889922c9cf5e48a499346c80220408b251b2e6fe4ba41e39bb8121011dd3a14c9f5500fc2a61b240330a7827e424a1c68734023011919a486803e2d991a60e18b660358c5e0e8802230f83ae00c91b2a37a3061c096e9011d21a011998646c4047486802226480464808f4e30e403f486803e3d3804751d80d691f804500fd21a468923266180d600f8ea207892213aecdf614840473178c3e39780468e141e348a8eba0e88c3e0eba64a57da35646391a698fa6fe435a8ca483403f46c803e16c919a30e92020e1a36a469403f46c80d61fd803e040922100fd1d646c83aa0e8803e0e983ae00c919a078819e5149a721859ab9468d2320ea83ae48680d61e4875e47a879e1e987aa47891d699591b1316d1a29229b4930ec2ae488462f18b975d282de7a1829cb51dec7861de91f5202d0669ba9a7e12e48039b18121079c0260eaa399012c4ea70040270799be248781e6200986a7858a0a20281e6009880261aa6126f88ae29cb8049202c1e66f8a869079c0260798a1ea4e81e60098a1e379a235079c026202a86a0798a0a48b9226484920638f996247f83ba8d18f663638a0a079a86a3168c3a39380262009f2246b9f3e8308a1649251af200a86a3168c3a3939f2224f9a55079ca0aa1a925a49881e63168c3a39392526a491ba46b80262009f2224e88127cf8a1649151bba1a8c5a30e8e4e7d691af3d98e0664d4a0b00988022028a0a25dcbda25d404b012a22e46b91bd012d26201291b962dc89662d5a9337d8dd288d5a8354c95262049529527d49e95793d1041c3520415a7f4028ab1459c6ee390916569dc6ee8fe5a672c8a5fd68ecebe3918b0e2eb918a4638d0a80890d6872a5f63bf583760d90e168ac0d68c5479b0c28799688cbb69c959935f98491661cbce035a0e9653cbce035a65164fc8c62388b0533ec42233e592b63c841674d58e774a8416639592763685fd5ded6b65de843258654a36f594a285f9805289ca266d959236569c622509c59647c426652590f5ec997a10c9a41642e5ae5ad5907967965d63dd8f664184f669f58f713b84ea64958eb35487569734b5f2d79189635cfa61ce58cb0598d527ec8ba5630dfd6a0d58bf7f5a11560dd0d687657cb30c84c918bdb6218b86321819b314d4cbae4d455f72cc95f542ccec642c57c721789da62f55f71bba75520dc83682c55f373c983e10a9be9500d4024fe55ef57c95f657b57bb70594a644f410f043a9615ede7127d756d727ba4b15a9ca2e9ac569f1049819577c6ea80355cf72a9e6e10a98f1533dfa69e254bb2b68afe0c054272ec97e1502cbb22eb957520dc27e20d94094f0cec64f0540b8549fc9500c38e4c853c31dfa2dd4e6c0ca7b3531f77f871a76252c70329df1470ceee63d516f087821264b512f0ff83fa311a155010c04200a801a00e83591d9c8661d950cb17e9c150d6c35a9d950a700b939941ecafa84c4a27894a2b10aac6862e941bb289a72e2bf82aa06e476b84487692b5c7d62b5507767a8e9a695503f9f69e412b5d23e4299f4d071cad607147e79f287e51b9c40e1b94ffb106a041396c89a3964a073d48a0518bc62e5774d1b0159d8d337cc6a94545871618cdd160c5823464ff3110a0a5030caf6030499303589910ccc03e0cc4edf109a2850c1cede0c148b713988b52bce36ea4545eb31685e926acaf226a4f6b1098ff13cbc4168804f23077802688f40cb3d380c93c0cb02a338f3d38dc9e24b74c4366d84f27044b5f808939d288ca224e34b574b181de4c74b2b0e392d92c9c38e4664a5b0eb83aa7fc91e928ac7e281b4a230e492f527fd5b24fb838e4bd495727b89ea55547e7708a12e2c0912d1e2c7e28ab42bb035947908acdea41641c72b491529baa011050c7024ef8da1035c0d607190721f980d62f3a1aa0ae86be395947605089561c088ca4ef912677d822a27fa3761e249ff07ba55a6b3499b0e192dd255c7e60358bce86a82ba1af8e5651d81423f2907a07b88ca9569b2e4499df61e2e6d61e2899a4ce478b25583861e249574a080e225547e70ae86be2f380d651d93c21f98ae27fba8867dc49bf1eb8b5d1e2d2ea)) (q (ReplayFast.packedGroup 6 0x14385b20088bda28f80d63858c5e35481be310878e1f5945d133e7fe17085b237c8e16354878e0c4a13e143802249898da1bea2ba368435b13383592b5c4ce2b5480b13388096c1c4ce85951bb13391b93a8c4ce3a858cb13398c928cc4ce28c5187133918563ac4ce63a58c313398c162fc4ce62f41238d38121010c0420485b03133a7d51dac4ce1da41c713381c51f9c4ce1f945871338585443c4ce443588f133988d6bfc4ce9644fbf1338fbd399c4ce3995af3133a0f16aec4ce8315aaf1339cd56aac4ce9184aaf1338aad0c9c4ce0c95aa7133a96d634c4ce63450eb13390e9369c4ce369450f133850d2bcc4ce2bc445313384516a8c4ce74b5a93133a8b569fc4ce8375a73133a0594c0c4ce4c05a3b133a7c9684c4ce9ba59af99a8121664c4ce9bc4d531338d513abc4ce3ab59671339a1164dc4ce9ed575f133a775594c4ce59457571339c215cdc4ce935572b133a4813e2c4ce3e256f3133a07525bc4ce25b448f133848d5bac4ce817506713390655b9c4ce80b50f713390f50f3c4ce0f356df1339fb15b2c4ce7db45171458121146c51a04845131448121141c50604844fb13e8121140c50204844ff13f81210f0c4ce0f043c713383c5171c4ce17144bb13384b9361cd8604845a31688121362c4ce36244c713384c5130c4ce1304d833608121454c4ce454478f133878d16dc5b6048459f16781215aec0ca79056ab0b19b995a7c0ca760569300892255a2da4a68d8e9269355f778d8e9a7b055f3701948908bc22e6fb9c0e1849bf157bc4d627e55cf107a509534c0ca7b6402700996dd041c02604154cb009999120dc02620d41db00981d920cc02620c54bf00996e5464c026464548b009a4f90e0c0260e041cb00981c93a1c0263a14f170098f15514c0265ae4eb70098eb550cc0268cf5263009a6ad496c0268a652530099489492c0268cc411b0098119491c0266bc495b009895948ec0269b65233009a6e1092c0260924493009849106fc02606f522f0099fdd48ac0268625227009a051488c02686c521f0099fc9471c0267f84c630098c61348c0260088e562a6a325310cd2289784da31051bb0cfa7b6943516746f9d8266d84ea7044af739a8ebe1e191651fec7fa72784d276a47fb13b84e2700475710899491b4c42e106997d16ec5ba10ba31d16edbd21089c2d12be69246e84ee13d9965129d5ce129842e10c9889129e21271342bf1b486ea53f404f44f97ba7058af614887562b0a41a2f397ba705913e01385221d5874a0059f6631384a612b82be1fe85ba8ae8f665179e42713864a7a147fb148848e0de44af44f827a01344a75ee913e1489c167d98eda2c0874a3d2440b1488556102435b6f685210a8c4ee13d9955013d7ba44f9c16093a64644f9c167d9824e5ee84ae00980220a8804e0a78c4e3118c362c08af60cc8eda3138c360d68d890ccc0262f683310d6c0260d69d86129a26615c8df2374a6761fe44af00980225ee913e7059f663b6831e09382a201391c62f3852212981e612b913e7059f6631182a210297ba148874a0b68eda2c08f4a048921e17182363819211487c47a37f92135178a01471caf62bb8ba605c85210cbc0262bd8aee02d832e800804d20bd1c620b93f1483c78650c52072ad942d38bce2e5cd520347f96925ca86265bc51ff47f968a5aa51ff182863e5c251f75cd96b6182971538bd6b618f978d378c0d657b4b1f27e995265d861265549fb27e99e618999b927ec60a18f99c127dc02648e469772f84d669545bf6909caa1359db10d9e42e37883667e445377519bf21889b5908bc22e759860a753422f18f8626751419307e85be170812208b995614d9bf23688dee3748df670f9c4670e819269a82265fe88a657e9bcea62995604884de70b9c3e05696965a48b1e70d878e1a5831e1cc896114dd95608b85be04889f671084f670b872e1e3422f70c85be048995608b9bf247f8da214e8dd2711422f08b9a6a16f812216c96965a48d5227da96e1239c420c78c323138d4e13d900a70b87368128e5e11a422f08b9c3a70c85c216f89fa064422f70c85c216c85be381822e37a9c4e69a92027118e2e14d8f0e52f49fb14d920527dcdf637ca4ee70e9c4e69a8c023d3819247d9c4626389c606685b216f8d5226e9072563419316f81226fc819214f89f6711419327e9c46263819127ec5be04889f73748da1064d20e7138c026fc815e07e9c464848dee70f9f9e44c8fba428819227d89fa5fe892a21f8896a469c35484c5be5b2520f16f812237c8da1481c19a16f812216c89c635491f671189ba26392067138df27108e165308d66534520747d9c4626385b216f8d52271819a26e8f4e41c8c0253251f716f812216c8dd23799c22710995671384f647d9c2e1cb9c3147dc5c216c85be47d853714d92066fc51f7066835e47d5207150854e6f3858671151f71e489c647d520369a9bf214d91fd47dd1f699893c547fdbf216f812216c995636884de) (ReplayFast.packedGroup 6 0x2bc8519114c452146494b48783490ebc3ae3888c6119ccbe225242d71b882d50fdc3f619c4fbf36f8fbd28dcf0e604494f42da32242d907e42aa1fe2048bba25381fe54545db32a8c9e38241ab4f2931a4a181aa4b040eb03a994e28d85da03a994e91c92fa4bc8e6a4bda4924a580ea8da994e49d40eb66180e93c4d9ca78b821a61d4bcb37c852103ac0ea8f08a362f290ee373a65903aca3603aa89216b970d03ac0ea28da89250140eb4d58a36a24a3c291c935a4cf93f23d3933e3af8e6a07ea55a03a8f124f7533f21f81fa95683864cf535b4d58a36a2481fa91ca55a8a4a6ce4cf53578f08f4e91c93568a495654d5d5be56493ea52d8ebe5f1533f4e493564df93763d48ebe39aa5194cdd33e4d693355cbcd8625e570f8d98b426538b361c296af09c8e5605188ca5169885419c97e41999a95a3c896229984a13498011ccd6ea1cc545b9e6a931244c9125169bf213b9d61516c4d21389c41052c14678a987678f814a6de51c3516968e47099015a3ceea3bc98f959fd582279956957bc4ee65d554f08799e5507c0a60794c5f3548c5e21d4dd73758c15491dfb6429a2a533bccee26c5207287819547fc0e67e54dc32878dc21578195445e2ca0d34d5750689e6507490f2438d7e4914cef2b6a1d5057cd32057954d294d706183967d27ec5f213046e72b49b39169dce6395457b1189aad09cc6e6481422f1b389fa01aa63e57b851a8df860a18f846a47f84fe08b8d2e056968e6af827215e986e10aa5362d4457ba0980a6089807e182863e9e2a54a0b682e621f85a6736841299ca80670c9e02343a84d09cc60a18f80d600881fa0cd833a0878216782986e01f80a6445922609c82da0b9857a7888cee169a54a3558a5133bc40e1128cee14c9cd9445c60a18f81368b884761128a5321f9c3299c9cd909cc1fa34b829e0878216782986e0b9827210384121699cd909cc07ea01a4ea780892a44588da09c81da294568f146a37e080a7fe5a386ea4bc568f056806a3209c1d57bc60a18f86ce27e84f21979e193dbcf6e18f860a5c34f6f5ab86125a349fb27e9951197d5ee197861237c8dee5b39dd66ff465f57b9c1611a851a0ce83361e392025ab972e2e6865e7098f6e1f28df270f5c2757b86da37c96ce6ffdc160358df656b8c024634f6f70580d637c96ce53e8f6e540465f70996ae1dc9c7693ba6661979a860de85560d786b64f355ef705846a146833a0cd878e480863e18295ee5c39d4e93ba5a69999abe0de9dfa155835e1ad9cda19993cd5cbdc1614680d6480846a812930237c9bfd5a5d72e1899695725d5ee08b418b08781896b1dac608099d5724c0d620b945e3d98de27c0491f9f181ee247a34604e5c8f0ad9315712c69e44b5953654861265d4763225806e31c876170fc0d66ff476324f876170dd22299d5797189979570cc60a18f9e1170bca8e39555eb55d92ea27a89d257a5c2b84d8e55527c0d62fd945e3d996811e9d2da4be87a64ae482f20b949d708dcaa6ee86527d45c1f94d9f61649dc126d78652770436b0daa41e64985f9706c67e44b5c0f2cf8e55702dc0a9c8571345f9712702d6b218997896ebd17e480543309e9226a3694316e1ce269ec57175c596b6189978d6cfdb866cf9c961909c396e1dc0a6eb863e6e15c0b18e86527975c07035945d3fac0224888fe96ddc07e97aa4a9316cc5a70a9b767895b6b6da9c96707862a6cf5b6b6da9e0a1889bad700c6267975bff51796cd6ddc6526dd5b6b18986526da4f233c8948938de5d227a8e356fbd2225105be303594296f6c24e97b85fd6f5c0d655e5bbf03592ed500d2ea4f8838e5674de35008de16e5c55e156a6f56e3d7d25fd41f707d95796dbdd5e79984e66765b670ba83416d6dd521899dc1696da5a69a86226ad5b533d3a3a56ccc7769e35b2f3e28c416c6c27e4d25a3b8198ca636258bf8d58f055d4dd426fa8626737561304a823557ecbbe58454a33d78101498e19626052331e399ad464c286297923252280be46451639c092e941ace329bf940135dce329bf93f90aac7d63c982a9298cc6a2984aaf68e9f4d0c1c3062ab4c5f35284c12c9cc7e35d4ab71438341248d16226047335ca89790dbcc722288edd06fd9c6651862a695417703593be5178e51009c0220098bd60c483422c9836e0ad8ae25f9923273981b606e8bfa9ff98be16c817641a8922050883e362417740281761cc9a1106dc3125f980222fe8a3e2f6a13e06f923206d891605d900a1d1a715133c0d63d941bf00892620c4a13e2ac8a3e24a97e603581fa16ca7fe170850e1338c5e6ae8dee374878e99e98da1be83fa06f807e0238ab506fc022498878e63686fa99e831284f850e2ac892a0358bfa07e81be0a2948a1cc8a6a08989622add4a216f9b162ad9e8267a9cf275a988a8e295f9528c8f6778975260b94a294188965e8980213598496c5c5be1299b0a34197b260684d66175b0b7669a1e1359c85317c4ce0c4a13e9ff85c2))) (q (q (ReplayFast.packedGroup 6 0x45d90d66ef92f64bc8b2241f85ae4a441d74bd8ebe6ef877690492f23908b5e99241cf6ef87769048be60f992da3b281ce1ea830a3f492d62ed838a49c81d645a917a07ca0b6848a25a3c68aca2ae8abe363836292b8b6a066898e271890626e92d1073c3e64b292da1dda412173a22a3f4918a2d6a022073926a4a281d71dd834690f41cf90492da17392764b6a41288a919684887763f48b5a1e783e66ef80223c2829e81b91721fb852607781d60739226871847e4c6a4b64c1447f0669bbe5ed8b562d893090f9d2da6ef92f60f992f239a9a750f9d2f63c280d63d9878e1469bbe2eda41249d82a60f992ea39593222c392ae9e99f5a45e89c642e8a76203893a11f9f7a1e497b625e931111fdbbe03589025ed9f7d0f9d2766ef80d61dda83287a906a7df86ce89c43cb2c48a562f0a1b619c90aaa65434f3d3a9390d1d2ae45843032f78e721ec8f568d891cd0a2ca5e29aa791099cab60a28266297943e8278a5e2e38b7226095760c08b922ba8dea3818e023ce83460d38a5e56995aa3d495a10d3d782251976d0d1ca5e58d965a5928e9e56843031869642593893a591428b0a2a605099e606099828b64d8515099ca5e29a828a0d183020998ab6297943e8278a6629a8aea2bb8512a28925e17e805a1b184e610e96425879a7e29c96550c0c266297943e8278302a5385950c0ca5e29a828b022828a9798ab62bb8ad2a2a8301099cab609997265c1834e1448a521848f8a5df434f09997062dc8b965d083ca016834e2ad972613e8f8a18494e50f2d7425c18a5e50fa09e5d98b8e2dc89822e58b9211f871a1db9a81099cb8e2dc8a5e50fa09e2608ab62e58b92099843a3f1805a0f2876e5af83e604986c2126973a5bf86065c7449b10e81263f1805a2ad806e251849a5c696fa18497491b0ca5e50fa09e1b043e73f1805a10e83460f2c512143a9921399b79099c3ca0f982651b0d64258e96326f2871a55143e70228ab62978a6a2bb8ad20f943cb0998b8e2dc8a5e50fa09e260845a1438ab6a2a845a1b08126297943e8278b962e484fa016876e22d881620483ca12696326f2871a55243cb0498a5e50fa09e0f2944d126c15a81a8fa23eca08e3e1849a2c9871a3bc97091b0c126297943e827973a0f29521099cb722e598f62e38b72297943e82789826ce8ab61b98aea2bb86c2297943e8279a921b5971e58d960a59c972225188a209993951b5d3661b595fe542963157fc60e1989669542ca5e50fa09e5bf96065c0894622893954d9ca5e50fa09e5b0950a099860e4d996fd542ca5e50fa09e59d967a57f894622895095b0ca5e50fa09e590961e09993652ade5e611585122dc8b962ad56bf6fc9742139963958ae19614454e759584f65df543f6b58a5e472a1962e38b7204848b722d973a50f963922dcaea2bb86c25af973e3bc96c222d963253996295b0d6fe5b094e71c68662539573f5da88b659556bf58d88b65c755232ba8aee1b0976a5c796fe5b097623bc86623a69521513d73a5d2971a5cf963a5af89463a684225135bf313884de59348b701b894622d96856f2d63a3bc965550fcc7e251943d6ded61e595862a58c5ad72e58b726b5a8aa0d25ad76b5808a2b98ad223e845ea005ad72b98ad26b588fa6a49b3b14483456b5cb962dc98f7a2a834d4d6d35a13798f5667dad66fe84ea6675ad762484de6674c573158d89667d89266784d265750775ac96b62e9503f40f907613a91b746d9abe72f8e9e7295abf3a68e9672a5a6744f824e70553570329ee1475e79e47584de69951bf46f935670484ea5a75a671349971602d80a13498514ebc7824b653a74e993ad48be41e076922d4d6d35a6725a0f71c9a0e13a9e8d0d9cd520c98dc65b78365691de3613999c968fdd6213d999568dc8a29858062a485a232f39a2268a5263354858a4985a272f6a3ca688e4560c684b9044e6fa04446d316e86d213a84de63d84226f246d34d686d21d559bf93283c60bc59ab02a8135669de361089d05044c112252598b7b0989e10d9e3565bda261379da1252cbda25243c732a808a0f1595365499a613d9da9654c4e21379a35576c2a2a14404b6b5804a13795d963ddbf266584ea75558eb65b841266258036919ed213a9cad5f1dcb269284ea7b556a35d0964e13a96a1576c4d265a5407354a1c21cf47fb1fe99bd41dd07668f99da3a59a4141dd0763a4a98d3a3d5da50148af22b8e8e19c570f6c1a719577cd3e32a8d89427d9de6789912674979a42799d5576ca029108e9e0a8c2a267784ea7105407280a4429258e9ea0b53cb13899dd4d6d99613499554d5d1be66d503f40fa7da78c8e9278f473f3549a121cf84b9012c04a669533fa4d8a1e07b4d1363d8d114a5db0617e528786883c2007a185162c58a6ae515b64d833d39ec4325ac48332468a5e2cea74e4568e7a20c924a806449713584953d6cf5a69950ef3d59a2142dc75a63a507f3d495dd0dbc0620db4ea310895d92f8cea21464af3) (ReplayFast.packedGroup 6 0x17c86fe5ee44b30ea84b26fb43c307085ae0f047f3052a8923d9814aa1e85ae070803e1ab8a5215683aa3ad83c21ec47db1fc87d9294c6ae16b81c200f8a330f08521264ccf64eb92f520cd47651746af16b86fe37d8df2052a87a052875600f81c216b86ae3628d3e66f86c91abc03e1d581c216b8df25ae8df637487321b286ae5178832713414b16ba2ba1c181490f1dd6a1349c4d052ca3237d8dd237c899200f85b207085ae05283c615786ae34f8d8a03aa0165179e6267a9e826b4820696143c71b296ea6bf88f6516979a1379841052d6ba03a9496362970e34f86ca5ba9afe0f188f60524a33264803e07085ae149893a157855657696ea6bf8a0728c8a067389e3298c98765199e2928cd9de73a9aca799988279381fe0db4a0713d979a65f99da4cc99d1264c03e16c81c216b8dfe37b8dde380893a0ea855a1578eb657696ea6bf909e26484f67908f12924499379e9e5a620821a924493b24e9a3e13793c924eda4675543b313b83b215598e61fec43210698310ecc4ee13483b21fe843261549071578521240c0ca7168e0671b48fb33089de27ba58e36741f307c92f5122c5b216b942a4a489de27b848a508a07250648b700f8526158855e1559e3a6b09ce202893f649f8d2a78c8dee78d48330ed920d205d982680948e67f47db420a49d1f4da0e1f484f613b995d1f4cce271447c31489b9651e47b33d992111eacd564a4475716b82bd1b2d35aa1545d3003945a38d973262242bf0af942e1b694110bfc75665a403f16c82fe18085ae174803e16b86ca15b82711dcd3ce0e394f91b2c5b200f86ea133c0d67df403f00f86ca1dc85b20bf860207085ae13346cb15b831216b86c9003c146516800d1dcc1c200f831216b9a925ca8772157857205787da81b86f91dcd72a6a48772156a42e36947730c4a27e05791721be403f00f85b20bf860203587767df94021c68a0695a471b56d838e4fc46e772a9bea1099819122d2a250a403f16b81c20bf85b2180848a00f84cf035945e3d99c4e0ed85d100fc5ae1c2a6fe16b81c21c286fe00f878e61a8cae09f8bd60c787c22a9a3561dc403f16b870a09f855615685ae070870a2cf878e9d08736386803d122c1c216b848a13391862cf8709133c48a1b985ae07085b20bf80d67df940239184ce5ca9a7e035945e1c69f5a1399a55133c2fe13341bf06f84e67d69e1e18a9bc11e7dd526d7862a770471b232945e3d99dc11b9c1c216b83c230d850e6ab855a155a65e1b5c03e2b7a20a1c2460307392f900fc6fe00f8709122c1c216b80d616c9b0251e42ff16c81c216b8dbe4c0848a9f886021b982be1b58ade2c08afa1c69a925ba9aae14388fa0bf945a5e6471b070930236fa7e21b982be0ed860216b848a65546e716c85ae1b9460307085ae16c86020ed86e71749291180c6e6070930216b848a36f80d616c878e1f494427eb8ade2c08afa37c8dfe180944239d8ade1f4a7e21c6855e155a2ce69e9a6a6988422619471b0c787727d9a74239588ca46846e70668dbe07093029f885ae12280d616c878e8b387d25109fae2b78b022be8e0637c8dfe61983b61b986035ba9aae143860223e82fe5ab46e71b98202a3546e73689c4670e9c42155a1466f346d736f81c2510878d1b2c7da1be46032f58a31175dcba76f84d669445d3035a4e650a83924d1856f81b857245c452b4c08f41122cdbe4c0a7e21bf443710884365fb44873d383cf36f852215686023ef439b8958432106982505edbde7278426603415f3689b6e05e815e334a8aa0e6999613899c90e6c4e613d9d55057c17a0f38da20e6815e1399cc210e83c230ba98a0909a9d057d97e665843a69f850e0f0a1a2679993a30b8c36005801e18aa97e100a98a66e905215b991217fa08e678870e057439b05e83ce01887fe31a8da20e68cc60279332098a926196848a66584e234b852a12199ca67396e617499b9122c17a0f3842622886c229843cf36883ce13984f6756962a75543cf36899d2665962a1389a45098d00243488a2298417b3689d62677839e137815a78da8aa58a8cd279388a201587fe31c86ca79da9923e2840e10e9b8a73a809e0f38ff605e9056098881d0f3c09e331839ea4990fa196848a0f39dda174c5d21758f811b2c4de78d962a7938c7238c86ca14383c28689b8a46b8c2e30d8016007a97e17f9286414870e196a0d6823a92673a8402a62856e6b2815e79c46cb22887fe0e7840e10e9cea33186c23408e4638e881e414a0d630a848a43e46c3228910244290563e6a61605f911119cc45611c8cb918bcc369d0461b4cd9275181c6067d68e9a7d246073a78e967d145cf1e1a239165c62e6d8449b05181ee956945a5ef447f31e92e90f9d0ae51e436302a921d075c2a620ca69d073c1ce6ef81d649da5ee4bd8af64bc43474b9a4b64b741d707581ce6ef877690492824bda88e81b81f24b2879226441d76ef87764bd81f2075939d07cce3239286c9075c1d61ee92ba)) (ReplayFast.packedGroup 6 0xcbd5360e393d107cc69677041e34bd92ca07899860a88b6649d82924bc8b3239b92827e392da0cb92de1af80ea8dd92e695692e24ae885e26f9515078c1f251e8fd607c92764bb92ca4bc8e6e078935284d92e907cd2f207c92ee4bd92ca40a8e6e0788f5e2c89b363aa92da452831e80883b297ba75e84f92e10a8e4920a88bfe0f080ea45743c366182a10ecc1e20cf439b9be89490d1e79651e432f2f3a6410bfc32e091a1750a8c6020cf92f2078d2f646681e24ba8bd60a1827609f936a51e82fe4b6832e3d982a10cbced61f5a1760cba6f50bfce420bf92ed078c25e3f592f638fa342342914a078927651e9f860c492ca8c198da99592fa1e985e1078c25e4bda3427da9176342914a4bba16a3f58b227d7a3f24b692ca0d181e24b889ce38d92e68eba26e4a4907e4be43478fc92ca8d09f6a45d9f5e4b68d0a43790be4098e3e2ed878619595fa4a492fa8eba26e0d142ff1df9b3689c92ca0f992f90a8c28609d947a7e2860299141c3666814a27892a5003c5ae070800e00f8e65068c312514417f09f8e55052d44619b9439044d98603a8bfe052400f0448bce012855a003a7de3d88ade0a88c09003c11251f811216c998603a8bfe003814b924915d003c1120128dc2155855e15685622f385b266180ea00f81c216b814a084a1aa00381465168df634481a205f83b20f342133818df212b414b044804a370855e2f385b266180ea2ff803e07085ae052a1aa3d38df235c8d1206889d24f79af656441a355c81a24f6414b27181461ea814a47f89da55c414b55589d2556404b0448bce16c998603a803e07085ae1488bca37b8df651da1aa012a48e05287aa2868cf29b4414b044803e0708bca16c85ae2f3a1aa1488df69238dee01280ea1ea8a1a33c92dd044c03e16c81c205281121488df69238bca46f80ca300878695a92ed044c14a16c947a16c803e158855e0848df612c8dee0e685560ea81c20bf83c212283c6108820604444236bb84ea6a241134bb92e64bd89d627392de4b8833e20d81122328e560b8878617c43c30f09ebd0bfc5620e6803e032945e070888617342130e6855e00f85b20708a0234482fe3f5821212b42ff00f81c216c87c21089dee0e68a0215585ae38082a20bf9de1108c55a070803e1f485b2052839a280855615885ae10884ae38082a2924871a28d9de1108c03e0e681c228080ca1578d1216c8fd608382060ecd7aa13b97910e6c556157856200f85b20708e0637c8dfe12b84b21f08d12910848a0bf9dee0e698120ec898e05e92e613d820e5e442ff91095da16e842210b9bde13d82fd052c03e07085ae15b83120528df22f2855e89f84828ae95d9052c31200f814a1578522070803e0c4814a15c855e46f80ca66781de15a856e16c8dee3748df601291d6923848a1b48f0e120a3a6566a49227795b5120c5ae1c1414b120a27e05244b32b089b90f3da0a65699ee66099f66808df63808f0e910841a50d43c7690997a106998d0f0dc9a13a9a310a8cdf600f83ce070414b05299860f0414b07085ae0f184b2199814a37c86fa8ae82a1052c14a13183c1052c3c6052945e00f8a02070414b2bf8ae212c814a16c85ae37d8d7e9fc81461c1a2ba17446af2f69065199c4b200f85ae1bea2ba3d996b90f1c5ae070803e05283c60f044c77de85727fb44b315b83c10f1ccaa15b945e3d987068ae9b9683243c305283c632a85ae07083c230c803e4a1a1a2143801a131a27682b43c70f1814a00f81c212c8ca21ec44b305285ae00f8c361bf848769990c90f1c4b2121803e07083c61d586c90f1c4b212183c603a83c20528c6600f85b207085ae158855e1558dc21998df237b8ca21d5903e1ab92f256487da70e84ea67547db03a89d255f46af155803e78b856622d466757684ae1f48d1219986ae1ed9982656841220547b708184f2250a85a71946af6009d06718898e10487b5199c66613d82069619801199c66613b980263a898e1ed4667652997219994f112cc4860f180ea052803e07085ae5ba8caa32c8c9e1ab8de61f6855e1558dc212c87f220c99e66d199d664499de6788ef226395e120cc4f67939e666b2a04679647f378b99ca78e9e364799ce112cc5ae0f184b11f6c4b224e46af0f1a939121c3c616ba8921c143c70f18e0612145f37b298a61099d0d131c4c61f6448716b94761be43c72908e063808df60528c3630b803e16c81c216b8e8a17c8bee149815e157855657696ea0998a06020813e0518b4602a43c307085ae156a90e0f083c61218e02381815e17cd4768ae4487052803e07085ae1218c9e12c8911121c5ae12184b3a24a2b9121c15e07043c7156a90e0f081c200f85ae3d9945e0afa0c90f0c14a00f81c237c8df632a8756a4e945e0f196b9052c3c212c8e061ab814a00f81c2280848620c44b300f81c229483aa158855a1fc84b217c84c6488816e98b8f4917cca5215887f212c83c200f85ae))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(2,5857214441789854212),(3,175),(8,163),(9,28638002833),(12,14664542535321),(13,7754327135428745),(15,96943),(16,8809175004812844),(17,2365478983216533626411),(18,45962404),(19,4403829692132051095),(22,55399466),(29,27297354648085),(30,34418554940),(36,101029),(42,8670640303837831),(48,15830354054807),(50,30114120252),(53,115389),(58,115405),(60,16174089332370),(65,14662524023441),(66,9024756324331175),(67,14868147417735),(68,34150359056),(70,14659032001681),(72,15145852572204),(75,4186672297880359484),(78,13764334261897),(80,8316041617813549),(82,2069717321990042587176),(83,2003333144297623049),(85,17482441617519),(87,8319479472222253),(88,2198194040039263981584),(93,1211272814172553706287149),(94,2180900993045969785380),(95,64303765),(98,4830713963269592068),(99,18427031855117),(100,12666433466404),(101,16385489084046),(104,6450787785712772),(106,7259959083462671),(107,5315868105148994566),(109,27564261009),(110,54345361),(111,2365587070434913835563),(112,2069717321990042589736),(113,7755498996192813),(114,586208347920316431464219802),(115,25404964368),(117,3844364090919694980),(118,7294318956584580),(120,47783952),(121,11770663865476),(124,4620282709573429293),(125,15420583090207),(132,17686181486637),(138,33751423181),(139,8600266447286821),(143,3662869445675231742980),(144,3842321367702025),(146,5710539833281668),(149,32932980379),(150,13013121575059),(152,10386894300139017),(153,108197),(156,44118073),(162,28363272341),(168,66658320),(170,622594126294212876132236954),(174,25408647312),(175,47796281),(181,2310108297084282888),(183,6520674013221508),(191,4601425054104627844),(192,600895215327576359460374),(193,310022813746217650589648368685),(195,4758655063023684612),(197,14589372738180),(201,6697835918343725),(203,15418168734737),(204,4223477354690082443),(209,7895961878477968),(211,59089025),(214,8425308001735725),(216,2272956331812625126020),(217,7753641958915629),(218,16655529109151),(219,7224816312329),(223,17546997218948),(224,3428446532183594116),(229,2310249386641492024),(230,14112768209542),(235,16867739158707),(242,610340326489926018566166),(249,17553579389072),(250,12938356226065),(253,2134605538298818797705),(257,34532039816),(258,4259503397551294598),(269,2996169749553238564),(271,11773486375055),(276,16868142848189),(281,16042288302741),(282,16792295131284),(287,1796457216947869727356944),(289,8601642184305828),(291,31451848237),(292,28637742214),(293,3523665670982157),(294,974655562719084513665084),(296,8950597801250879),(297,4619861459183140905),(298,4294758823563436175),(299,8317830740090925),(302,12805221454893),(303,16105367754285),(304,16103756338221),(307,25408643192),(318,44911148),(319,49632812),(320,62215724),(321,25412061740),(322,16309914783909),(323,22591908397),(324,49629740),(325,62212652),(326,62224940),(327,31859231381),(328,31724754084),(330,9024754715032109),(333,3320923848338075690),(337,923798378502990613001),(345,4185967782859405353),(349,10523153062433796),(350,24873603629),(351,3393192273727485993),(352,14179207291023),(353,16446950297133),(354,16309914782253),(355,4006810751190003367),(356,13150431563407),(357,12944004434068),(358,32122162831),(359,45961772),(360,45949484),(361,64304281),(365,44376620),(367,4619860497108357165),(369,23397998637),(371,48790061),(373,4620071603340893229),(374,17624190001317),(375,59078292),(377,8562884265209494),(378,4512201337591106692),(384,34140921872),(385,4620287254183860281),(390,3717099051812925455),(395,30792592020),(397,8354667478227141),(407,8601298048469049),(412,8601235373519529),(421,4620282292421548587),(427,4258730510406731821),(431,66962127),(432,3331531247967499196937),(437,3429257080297040008),(441,2365368433783070544420),(444,5911718683953607185),(460,14321209920045),(462,9436913024114189),(463,4006951487064856109),(472,3699935834021901),(473,2198916836664596854450),(474,898987000796216178578477),(476,15417631861777),(478,25007258157),(482,34273574542),(483,49640493),(485,15695472822345),(486,2310249039547624991),(487,4620283260139798570),(492,8953078421211181),(493,151105931206306619591033930128909),(499,17548210687135),(500,8316593789500461),(503,3392699551301261832),(505,9024746120101421),(510,4257248014376391205),(512,34274631212),(513,2364178425472197347848),(514,2050945404157007309357),(517,1126103331276773178482188),(518,1804118820301838858),(519,22279225379337),(521,2142818482716334627848),(523,17479757282367),(531,1967304209571269129),(542,15833585258121),(547,30108877352),(555,21473136744260492940756701606198151190),(558,27835847321),(562,108661),(563,2273154701307704062614),(572,62214309),(574,567709685467934368226321),(576,7894240642234404),(577,16243075401871),(579,1121363095997003909121178),(582,61710025),(583,4293559804116409993),(584,16247378249876),(585,2310066204060467410058),(588,4620003017544997384),(589,7367300248048260),(595,3146758127747133114385),(597,14045642269201),(598,2272956225643853982346),(599,25550747314),(603,30644972077),(604,11565311005257),(605,27971130564),(612,2069753352024012126765),(613,3429292678999260818),(614,13763241590297),(616,32126883471),(617,17548748612767),(618,4511353887800238223),(619,32131618447),(621,4620002472352577581),(637,13078485603460),(638,16859670582317),(639,30106263676),(640,9023442327240749),(642,4620002196669388851),(643,31730014875),(644,17624188952265),(646,14045654610001),(648,20438906977),(649,7895482993025105),(650,34273574553),(652,8319205131243565),(657,4619617098108576393),(662,4512202603405332),(664,12673878486699529),(672,30120423513),(681,15146920260244),(683,9024748003343917),(688,104124),(691,12003310074077710),(693,17548748602925),(700,16868143119549),(711,16792295131148),(714,12801175483423),(724,10281332988987913),(731,114324),(736,13150294198927),(737,17281662946454),(754,34543326372),(756,2003299476452429321),(760,16868139702461),(772,7261060746520208),(776,25168269057070),(782,2364503669801210893837),(784,9023439911321645),(786,8597655102957580),(788,496596367879752055524356),(789,16317171189293),(790,9023990740887680),(791,1922196498010274337837),(792,16661580728482),(804,24753123380773),(819,4258024410770856456),(822,8953282166611115),(823,12674016471191592),(827,16385489084106),(829,15420864111121),(830,12674634408292903),(833,4229350414372873),(836,8316453123545614),(838,18422729284105),(840,16864242903686),(852,27291899437),(858,7049818553786505),(859,2237698376816675337),(860,7188490018144280),(861,21246568990),(864,62245420),(865,62233132),(866,16317982808109),(875,26349670917),(877,31058633358),(880,30253342379),(881,25546276491),(882,2364574742233366154789),(885,16455286765776),(888,14593937711221),(900,8175715895529020),(907,9023996785936512),(909,15420044124749),(916,4620002197474668589),(918,3524012750935049),(921,25277057581),(926,4619121208139731465),(927,4512235977458669195),(929,8706235918282402),(931,2365442815201385706029),(936,10351429409852934),(939,32926664749),(941,17626471431330),(942,28100875428),(944,302813285499478484182123524),(951,1895035233745506820),(952,8986473002528409),(957,4601426638418310795),(960,4620675238189413015),(965,8988814572872866),(968,6168419049739396),(971,2003120388528949769),(973,8705957806284936),(978,34291182782),(982,2292092597885238331),(986,1894048284620626441),(987,16797529622585),(988,22279761463817),(990,9331500584570920),(994,32926673453),(1011,33750620868),(1013,30102585872),(1018,9024755667162340),(1020,11498338459785),(1022,3699313057222181),(1026,17209721459866),(1032,13764334260780),(1036,595841901650059670799327369),(1039,2365586930389461561901),(1040,174907),(1046,33750622413),(1053,2365694595527439089700),(1054,17555462649503),(1060,28642219673),(1065,13766482534537),(1068,4512202603394580),(1069,3970815555442136621),(1081,4511792034520653),(1082,6556065617747501),(1083,2292234779155800126),(1084,2003440556874684456),(1085,6133854366403117),(1089,14318919776273),(1091,11980184308269),(1092,4758337235311401481),(1093,2032751353075138105990),(1097,14040019574860),(1099,12531015438503),(1103,16792833575060),(1108,4006951485453440045),(1110,31858969133),(1111,7188488944402448),(1113,9020141376438317),(1115,16786641691153),(1119,55407795),(1123,4402844254025588772),(1124,4439156516737329802),(1128,4403828452479752740),(1129,64304276),(1130,2143142813759340562441),(1131,8601229328984172),(1133,4620286972874781220),(1134,27564001837),(1135,4619580259896983597),(1136,4620287248282221064),(1137,17279518602914),(1142,3840668213714445),(1144,4618171372372295721),(1146,1966105741225107465),(1147,10281332988987908),(1148,14938614345877),(1149,9022548440860800),(1152,16795920589988),(1153,32002907790),(1154,62738057),(1155,22564592168),(1159,21783972996),(1160,17556679805090),(1161,11153129673862),(1162,11153936034449),(1163,14250475601540),(1164,27836906170),(1165,30659676804),(1166,17557216383650),(1167,34288006815),(1168,4185966545633048617),(1169,1125845419209259247800964),(1170,16661581501090),(1171,8986886527348377),(1172,4620674144597548706),(1173,10527769772464172),(1174,11153935504516),(1176,7754672751069741),(1177,32812922551),(1182,1413141041942435467782),(1189,8352739432932397),(1195,26130613840443),(1196,49367685),(1201,9022617697155122),(1215,10878116495384),(1216,34291415597),(1221,25012299415),(1223,2364612251669363194427),(1225,32538457267),(1231,2199222903657665207946),(1234,16659697185428),(1235,15486620086920),(1236,4511930547218969),(1237,9023996921178172),(1240,21221358617),(1243,11566116569128),(1254,9023172287451196),(1256,23381424777748),(1257,28494064152),(1258,9021511193108497),(1262,9019867572283520),(1263,47788089),(1264,8812892550681),(1277,3912760448536079),(1278,28495637022),(1279,7261954095783558),(1280,15421658439764),(1281,4006951487735944749),(1282,28507685469),(1285,2364612604068494342203),(1287,11770663867012),(1289,1182775522677464537656),(1292,1163753641889576836737674),(1301,2310318100881632815),(1302,13766483845129),(1303,66699393),(1306,4620498492369493150),(1307,2051487105161051336359),(1310,30106267792),(1314,11153933145220),(1315,3912966606966287),(1316,14592593963657),(1318,12806295993407),(1319,15349857208468),(1320,9981133111839),(1326,26757640840),(1327,1211282291473783522153634),(1329,7895689136741961),(1330,14662524026513),(1331,2033040464022664715913),(1332,9023447165360188),(1334,7893829690638375),(1336,4258729331405103625),(1345,14868013200020),(1347,15420864111181),(1348,1191818433308582235663),(1351,17273598858895),(1363,8597646763913233),(1364,4620003024524319292),(1393,1024588443654825448452),(1394,1007241916823841294857),(1395,10351840918523401),(1396,4258729339731867693),(1397,7262012463945745),(1399,16313941314093),(1401,64875241),(1402,4042698536637212753),(1403,4401291459441220108),(1404,1552450439530025652868),(1405,2180901768474534402108),(1408,10492576661261834),(1412,14320669106830),(1418,51739301),(1419,20080191621641),(1428,6556273392831021),(1432,16452998761608),(1433,30118314572),(1435,7259960828305030),(1439,14045649347089),(1441,22279759104525),(1442,4620287254183860236),(1443,927154763042372368759341),(1444,20574442630),(1445,8600335972069427),(1447,9022617695057962),(1448,8318036898535469),(1449,31731325641),(1450,4258022895184261641),(1454,9022617698727992),(1457,9024752302782111),(1458,31584496173),(1459,9023991549872256),(1460,4617960541015532589),(1461,12393711870972433),(1462,14864787777672),(1463,17271987442733),(1464,15970754441873),(1466,26485017133),(1468,13149490730541),(1476,9023995175848064),(1477,9023996784363648),(1482,31853726253),(1483,27971127340),(1485,32122936877),(1492,4620283259607121958),(1493,16448965137965),(1495,16311526184493),(1500,2051487102957728377993),(1502,4619864139242733609),(1509,6272179793827848),(1513,11971292707461705),(1521,4403829689430366253),(1522,15761770370698),(1527,2273727173298494982),(1536,4295743298371901485),(1538,2142890539893765986824),(1544,1700095637231528856072),(1549,24275186919991),(1553,15420832913937),(1555,1921998196476869644842),(1571,8069201392651821),(1572,3429362083093313581),(1581,2143249838917807275016),(1583,2365785585277196659870),(1584,16245354471981),(1586,2051559160552165547565),(1588,11773622951469),(1589,13834959535218189),(1599,2365478844541708590153),(1601,9023447015381541),(1602,9022546558124077),(1603,4619860081033368076),(1606,17548210688159),(1607,2996167610654005257),(1608,4258729338925774884),(1609,4620282709578678314),(1610,2365368431857845162533),(1613,31852931629),(1615,4439367422055885961),(1619,59087505),(1620,8319477575875117),(1624,4511584128113225),(1625,2309849960699147400237),(1627,4258728094459787821),(1633,115359),(1634,2180901768476545284137),(1636,12805221457453),(1639,3429362083093314093),(1641,2180108992963930257449),(1642,1163753641888475980567172),(1643,54368812),(1668,17273598858797),(1672,15487160899117),(1673,14112771364397),(1674,115354),(1677,1894190602793259526),(1678,2189946124224068662317),(1686,3320923433872158734),(1692,9024747328853549),(1695,32927468077),(1700,61164077),(1704,30644965933),(1705,25009397293),(1706,31316060717),(1707,22591902253),(1710,16309914768429),(1711,4619860079017226788),(1713,7331012858114065),(1724,15146916590125),(1725,7925296073555481),(1727,15690632598061),(1728,12666975629869),(1729,32677140525),(1730,4618593859713140781),(1731,32931924617),(1733,317474518921357862889674807341),(1734,32538471065),(1739,4620322430241800237),(1740,3409233519687530004),(1741,8606200395319),(1743,8599305179965520),(1747,3320923573460168742),(1748,34273582721),(1750,4620283260134511653),(1753,15147458704537),(1754,8599304374659152),(1757,7365099078881926),(1759,4402210933444738104),(1761,33200629397),(1763,4401787344439494664),(1764,9019865689030773),(1767,6133853018201734),(1771,16795921117348),(1781,27430010956),(1782,16655527520812),(1784,25411239976),(1792,4402844240843925029),(1793,66681473),(1794,9023995174799488),(1795,64336537),(1797,16792833582244),(1798,12737173868711),(1799,923131247139549877252),(1800,4620286970186236008),(1802,64306836),(1803,64336533),(1805,4620674420012316322),(1810,13149490729127),(1823,1921997983236976035849),(1827,25011502743),(1828,1201735415176410147929232),(1829,4401999415704836645),(1843,4401999415167971366),(1905,9023445019983949),(1906,4402210935327980600),(1911,4401999408429559863),(1912,17484855968296),(1937,3591808188923841668),(2018,34426680991),(2035,9023991546194048),(2046,13150835009173),(2060,31317642889),(2065,7226434788877),(2066,8811376984816277),(2080,3840053625231882),(2084,9291426235685385),(2085,2002345645007969798),(2095,2001149307240846345),(2107,2365369205355131981349),(2129,3912966606691853),(2139,1893062500639052809),(2147,1840990801943611913),(2149,51726893),(2153,23380213668425),(2159,1121344577336142238944393),(2166,25855734884919),(2171,2001149307240847881),(2173,2208392868297508214415),(2185,3681984076846471689),(2193,4619616822686195849),(2208,7473408101683332),(2215,32676090024),(2217,4294759441364491396),(2222,24471744569),(2223,17212810826906),(2224,17622422824976),(2228,8598137356765332),(2243,970295055908102478345),(2246,27824829063),(2254,34279866001),(2257,31998186697),(2267,64346835),(2276,4620638266843547796),(2294,53835935),(2300,4511927725485588),(2304,1967306206735518221),(2306,7649668580319369),(2307,970295055908645915140),(2308,19361234448),(2314,14313687686277),(2318,2003299476452690441),(2320,8319480007544877),(2322,524902932689793821971462),(2327,4403685786149745166),(2340,34129117712),(2345,524930602805904386298886),(2354,62212745),(2361,15415752806417),(2380,28488024660),(2382,31730014922),(2388,12885122160547343),(2390,14179607584783),(2405,7826077119236751),(2415,2272956331814239162006),(2427,49641004),(2429,6777926182829586965),(2430,3717099120264025222),(2433,108180),(2435,34274623118),(2437,22279223282185),(2451,17626460667534),(2457,4006951487470918827),(2460,3842321776658957),(2462,17626474051231),(2467,2365369490963500667452),(2508,2003299475244469769),(2509,1182847685273247051831),(2510,12814753959548972),(2517,4477021453319224),(2520,11757019470257681),(2537,4512202603405371),(2544,4258024964297357369),(2598,21244477564),(2599,12803067150394),(2607,12667109847700),(2608,2364576433708547995689),(2609,15420576808991),(2618,14866129955988),(2619,1966246616825076228),(2625,31729223868),(2631,48573065),(2633,20217633197577),(2637,2198916658883004014218),(2638,67224272),(2639,3842391704357389),(2642,16867600208040),(2650,7154405967208073),(2652,17626474049183),(2653,25144671897),(2656,9295900658642953),(2657,188203),(2658,30914203279),(2660,32932974757)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa182fe1e3851a42b94a60df80260c48a5e2fe803237f80d63ca82aa381a82614481e212099d66b182169e29879120c4820878b1d120c2862978bfa00883de2a3897a46499aa7ef88f628943f30fc87d600c8dfe636a42e48f93be373a5ee5cd815d0fcce5600c83129faa3064ef88ca67981e2381821e79743db08583d90e5cbda84f8b9e0c7a32909ac02204640330358f4e3d98bf609a83f209f8bd64d28ece0e58a2a00c439703583950fcc0d63d98f4e0fc8a2a0e543f303595b25698bae39595ba8de8f663d395021b68e6e5f88396411878e1b44397a2689fd0a5ce329bf88c90a0c5e208699c2650862265d426b0358f6609aa73e00880d63d9826a04688ca1ae8f4e1e382960a083f29ff83950fccbbe14680d61dd953656b82ae3b1a43e2c59bd68a3917a09790ba8ad86410e5c78e3d38b2a2ef8a562fa87763b1a43e0c2a7a645a917a0e38b6a27190ba85c880e24b972e4b8428303595a20409401046c2a6297827e2f5986a87a8b3e046924e0a086f60bd80b279142971e382a600880d64f993ea4f48bb62c8a1f245ea12292b89c60a593e2297a6fe09f8bd661a8b3e199924e3f982820bd81d698e42974fa80d64f98b222eda1f245ea12292b89c642e8d7629b90b285c825e203972e13693da9ca89ea120426b1ae80d63d98dfe3d3862a29b8e4a395826a1e386d21a8426b035877697b826a4f993ea4f386da39ba3f29cd83960978d5a359880e19093d909aced60c7a5ee2ef8e4a29580d61dd8bea0fc921656b94fa0ab8b161b68e6e20e82966f5a3ba9cd8396451914a2f6a3ce09a8d6235790c2808958e21788623b08efd0fce5ee3928b0e1be84ce0fc957e658a75e559917a5b8a1229dc95910fcca3e17087324db82be1bf83f11bec1021c6462b035862a0c786fa73993e256894a21c6c38e07846fb739959d18ac0d618a95364f995ae7e394f918acbb618aa6fe38c871a1be89c619987224f394ee52889ea07847230359b36a27832e078471b54e93ea1e694fd1becbb61dd8b2230190de438a022435a43e8d494dd1aec0d63d98bf63d3a06e42b90463c9878e00c8e5623286d21a8862a56746a303586a254d95ae53e92ae1aea1d91b4e8269ff82be1bf954e07846a39e9a5da54e9836537462b56895326cd94f500cc31200c900917ac456143456311b84210f9dbe258f93b5007c0d6007945e2fd83e61a8a7fe3808b1e3f5821e463822e158401f0f9801e37f802203591f65b38c967f483de9b2a356395986a8128a8e9ff947a464816a7fb82b64ef9ad267a820207843e7007a5ee37f94a6448a7b238a85ea38b83e697b91229bf833a0cd917e9ec8e2a2e99b865298022035a7fe51e9c8e0dc816a256a8268a745eb37f80d61be945d0f9c4fe0f945c700894920b994310f9c01e97b912237f8e2e45fa7b26e183e611d94920b686290f9e5ee007a7b29ff8dfe38a9b8652980d61b48f3e0f985c617a46d397b801e9ec851a9ff912237f8e2e38a917e6e1824e529833a0cd871a1c8875617187a60dca65626a8b0617a91f21b4a82609c45eba0985e91e9c5c603587f651e859e17a475703589969f394791c8d4a6035a0d21aa844e7de85ea49b471b97b801e9ff91225298dfe478a0d21aa804a7de9c911b4de867139d6a67aa69632284951b2c24e1caa66e3cf46c79ff82b9172caa6232401f37f86ca03586d211a85ca8e98e8297b801e14680221c68b7a2e6923a7ea875600b803a094a53e1b18f329ff8e020ae88766cf905a2a995e9007cdfe1b29fce03586d211a80220078e4697b85ca8e9a8661c68ed248e9faa223802e00e86ea94f84ca73b9d6614c8dde79f471b37f86fb377a6a9172e5ee37f85f638a86f9007ca6e37f86ca7f380d61b4846a172851a008877697b95ba232953a3b1871a4fa830a1e98b7a2e68ece3b49faa17d924a007a3a6559a882a1989821e896661c8904286947a703595ae37f9fce11a879e9aa8dda3009b3d1e7c5f63898f051c6e5ee37f86ca1b4846a1c6875737f80223b3923a7ea85f600ba3a6a5ca5261f3471b3dd85f61bece2695e46d337f86ca7019fcd1b2cdfe0358c961a889868e446a33258dfe8d595e695e466f0769489199cbd6424a715195c0d60f98701190cbda248448b468848a13584f276d462b233a29d17adfc60bca29e9ec40bf05a80be17a461f4878341183d9760819a8517cc63e18e99420819a5d178db8e5f4986e19497d9174c9aa0dc45c71a8931516ec05603b45b301b8c7e251a08916bde526e0862a77344c71318c4915ccf6e5a596f515bdace1899ab5158dc0277444eb8b485f611a44db4fe93da4f593e265893e5131c4c6670860e67944c7190862a66e41bf06f879d12cc8a233186c2340448b66c84da69244830a881e242b928107dc1f64f6442300385c50c1c72e1cd87420c1419300385c60ed81910f3c7929a294990f1c98e15294c10f0d99e62443b30ec97fe605861e5fd43b30ec986e19298610ecc61618998a5) (ReplayFast.packedGroup 6 0x11c036a478026651997a1949a5611b804900dc046a47804611b8036012c0221c28e560bb8a5e9d08bd67e9a0fa2db8e1a0d84047a2a8026011804a0c193ba01f8036a09817e068c022035947a9e295f102fc0a64ff404700d8256388804a6f691a500dc04a146a8aa0118306009803611ba91e1bf870a7088c5a19e867e81ba6fe00980d61e68de27df9f5a72f9d4233ca67100dc04a1468306a2a80220098e2e7f396ce01f80360b982da97b833609f97129ec94a66e18c4638a85c602a8b06812a7d298e80be245887a77183724b88de20879f3d00dc24e01f8022035947a8fb833697b8bd69ec94a66e19c8e00d8e2a06881cd072c17200981f1012c026a2a8172310990a0c1842211b804a2bc8ca23f983ae4ee8026a2a81720c1804a3108fe60088ca21e391c66428af22f883322f6a36e37d800e035807e0cd817e24381ca51e925a386803610d81cf174a129012c026a2a81720c18422112846e3108dd21758df6003804616f80d611484d61a58d326fa91b67268c6e14c92c223e94d5011e8aa05c80260e58dde11d830601280a60118086239813d011c172146a8aa380800e012908611d83060099dc60119dba7049dbe7329d9a31f8d2a955a806446841280f9d6a5a18822a29887e29ba94a6494047009851a771897a073804608792bd011c51a00984c6011815a34b83b5131df1e14c9d190edcc7e01ba0d9073df327ce9f0a7498532450404b05ca8aa0128172a2a83060098e020ed84c613f81ce76f9da68519cc913fc1720099ab26a29b126ca9a9a0568c82250925658044c702b9095073e8aa0c18e02080815a00981ce1319c9a7ce806a57144c734b89420f99cba320a83e1ce43e714f8856263a98630843b714681720099dba7d59b267cc853e215898e0819016073904a30843079ff8306a2a8172009839737b8c410c1e7fe0c1815a07ea8aa05c80261358c4216f822608c800e1708dd26a29c9a175853e954898e44c8fba06c80a26fa94aa36da5450c1c306a2a81720099dba5bb9c1214683b61148be20e585c206d817e0f9445305c80267049dc2649863ea479d690c1e8aa05c80263568c429ff428b073932a390875505cc17213f428301a9c1d090ce56579870a97586fe61a82a6230a12905cc24234f878e1cd874605c84528db8bda37d800e0c19aba162802a348949d090c78e05c803e0908eae00689f9090c78e1d08746354824200980d65178e562f5900a64187cd090cbf68af41730a0850605c8bda003926105cc282141852a05c8242a2f9b01090c28214195de1cd852a05c91ae81fa1961cb80260358fc613186b64ef85ae251866655d9f8a517a5f105cc52a0a085065779aaa5b2833a05c828a141a1961d187361cb8026035a8aa3f1848e1ad93be090945e0038bf60c1424379b9e5679e9ad267a82426224173008872e0a085065b2852a1d180260358296099a8aa3f1848e3be94ba8bba20651792265e3817114ac28214185ea0a0850615e87361cb8fc611586d50a0c02614a82823f29c0514ac0261cd8c5a0ce852a0a59cbe5e2873114ac52a1cd802631698da0ce97165b380d61c286ba2d3947a390978a16aa66514ac73600996ce1c08c5a702833a0a5873272f42830a0a5ee00980d6517a19215c428397b86fe1c087461cd872e00980d611ba6fe232945e170800e2fd852a8bb8fd63548dea2baa04a0a09b69244c7ea5269dca5299b7d1e9c0261e9462300999c665e862265148cf00987c2085987218897e91b4c0d62d386d251e48b70178c510f0d75e0f048872b7a34921dcada2b98681218e4124cb43170cf83160d2483737d8df25254833574996e13d84e266847f344388f205747db71f980515bc56e69a44cf1339f111f3e5ee00996b65aca66631047c365e821660647ab60f821685b47a71fa949a6e9479b03598651ddd81e1889b5610c97d505cc1728124757073932d1ccc0265c5a5ee9a684d66d6800e999400b6069c8665e9caa36b8216228a616002a4f506fc0265ca850e06f47231c8873262c43bf1c883be1ccdee62289eed1c8c72262b88a67ba472322698b51c6d3b24d087ba4d746fb0b492751b4c6ee4bf46bb035a5b118ac0d696c8e4a18a93e11a8e026095a0f9199c0d607d462b931959d15cc73615c86a1120c41674c40339608d19009c48200980321b1448337f80320038df2120862a19984220098f4e09c81924db46a31d18736354846a480a049199d10e09c815d18ac48200c8709178d84a13997a1133dd961399a19120c02600c848112ccc7212c448303583db1709479009c03200983da1c044373f08ab297e42ab0aa821e08897965e443f30e493450f6c0d642b8f650dfd84655e402703580263d942ff60b842e10d42ab08782225eb416b2589a39009c03200990ae4ef40270fc8bfa00883122f5802642ba1360a182fe0aa9f7a0de89f648b8ae22bf816a402878e146803237f80d6381a826416a78a23f8a2667583da07842ab00883f284d8bd6)) (q (ReplayFast.packedGroup 6 0x9788a222781be7049d5276c860a9fb9d6906fc9460568d2e81a85b23ea8fa280fa08e2089b32a1b402f009801205c816a05d8c4201681560028036617961a5859902606815a44883de01a8c8261c98ce24c802e206860a125852621f988a103a5d670b98f21a0841a1ea417705a817607c851105dc5120168012098850d016c16a00481560099f5a0168f8a144405b00d802605a98fa05c9dba056805a00482160559f5a3109cb60f784167c58c8e0a0416b0029005016c012055800a05c80265e19f5a74e91220859e1e016a9923109cb6182a16e79e82427d2405b009844610e8a09004c05a144801100bc51a00d8172009985e63e8932a3b4013016851a004815600d8172009802e05a9dc26409a563169f5a0568216320828210384161bf867e750416b035816a05d9c2a51e4177016a3b600280360098e562f58aa62cf862223386020bda20a1678f0105ac05a00d85b605a9c0e882416b016816a004402f016801200d80266069b4a1f082c600b927605ac5b61c2402f009805a146817270480361f0997a6d2806605681823e8a08e05d85260559cbe0028e562f58aa684d8b3e1e995068824013002878e146800a00d817200985127f393ba7f9802e0049b5e5fa9b4a6f099460158216072401300985124ee800a7f39fe608e802e05a803605c863a704997a606839e05680660b381be6a281fe0268d1a3ea8f9600480ee467840e47884a6168a53d06fc16a1448036009863a606997a05c9c124ee9fce09684a606f802614493ba0029fce7f9825209580360bc83761b141bf00993ba0029fce9de865a146859206f425b32586a105ac1560099e86016851205a41cb320815a0a0818247884a63e89096823852695c416b009851a79e9c4e32093ba05c9d6a67a815a00d988a1a8821632584a60a04157002878e05a8172009815675a863e1449c11055c16a00d8026055988a18f85126064157146816a38c800a00d802605585126e496ce47894a619681be8d799e906fc15a01582160608faa81581be74ea2d66fa41bf08580560608faa3e58f7e027a51e16e8c1e0b482827134157144816a38c800a0099b925b394a61a7a88a05541b7111a12505dd97a95d9cb505ac16a016851105ac05a9ff815605a8e3200d80260a58702195867a0a287c2189a69a085987105adf7a81b82b61c0415706d8155016c78e002c172009a5ee06f8c420028ca2072805a0b6805a009817205d81be97b8c420028ca20728156636870209f88c9055c0d6096405b97b817606f802605c8c420028ca20728c360c196ce7d998da0a586d1002c05a97b8176009817206f8c420ce831e008800a0728d8a00f8dee37d8dd22439c36175816a0c1863e6af815505ac05a06fa5ee00281ca05a82db06d98da0cc41b739082961ae405b06f802605ca5ee05d990a310833a0c78d3634ea06641d805a135965905ae5ee06f800a072802605c8c420358d8a05a842206d825b0a58b4d05ae5ee05d81be00281ca05c80263108dee16f8c6e37485d637d816a0ce803603585c21119f7e636836a702873278397527048bd2606416b97b817606f800a072802605c990a310833a0c780362998e0e3b692666c1816a37b8dd224a9b0a16f85d61ff8c72330825a1bf840e1119fea0b683338de8701096e5ee00981be05c81763109b0624a8dee299990a0ce831e3b6816a00d83066c5863e6af400b97b8176009817206f990a310833a0c780362bc8be28db892a37b85be85e8c463878e220cc816a5b49b0a31c825a0c19b1618286ee002425b05d817e70b825a39542db34190c634c985d096ce1a00880d646483da1c2417706f817697b81720099b5e6d284d665141bf05da5ee00d8172009a1966a481be6d797ea6ea9bba31c9946139815a6f08e5a37d9bb106fe5ee6a4a19600d8172009896e3e2851e14385ea30d8e52103843a06f825a07c826308582d9096c03600997b26909a1e695998e1848262a4999c61969f6506fd8fa7c59f4a6939d3a18184b105dc396395825e97b817200981760eb8362096834231685c206f43630ed8396097836297b8026108841211593be10dc8ca7a144130ed825e0d880261c09fcd0edd8da0eb43430c783426368bda4a543af05d8396097836297b83ae18a81c90ebc0d60f6972905dc396097836297b81720098c42865817619086ba18a83ad05de5ee097836205c80267e298da1c081750ebdf5a35986650e5cbd6097a8190d8e5ee0c7817200983623958a5e2f5986a6c69af22a98e1e5a0816a310436305c80260a59dc297b80360bc81ca69584e67d68caaa1c4337056805615da86d0c1c1720098e5267a9d6a64d8c390b6d62a05c802614484e67669a9276ca6224188f9e228840e10e911273241f300d8172009985e13998f9073d7b26438416421998d011e64e413a67900de8aa00d804600999ea05c997a18f863a1829a5665199c60939fe69148c4297b4047a478036009846e0119b0e8339a561c282ee2aa88c9) (ReplayFast.packedGroup 6 0x1e387d63cd402f004801e1448422115a8aa00980d61e3802e37aa67a3cda67500bc0122fd801e14493021e3831e00380266a48e0a36a8dba00b8fca108845610e840e58aa8aa0028172057897a4efa6fe00f8b7626b96c6232a55a133a45e5f3992e6a584b26c7403f0078266a2aa04a0bc402f007962a1448eae395801a25e8925007c012007800a00980d600b805a3a09b52a09a7fe1c28fd628a829600fa91e012a3b69aa8f3e37a8dba19e9b6a07b916d00fc01e00b805a00980d600280aa377a78219e8e022fda8260909b521c280be0a5a7fe3f5a8660aa803e74885327cd40ab00b801e035800aa09870a223805a0a59b5202f80aa042826a395410b63b848272940bf0a98e822fd802621d810a2e18b7a2e89b6502ac026007802e0168fca035800aa09870a28a8296223a7fe6d4a86605c802202f842610680aa605a6e607b8e5648c81d502fc01e00b80d6002a8261c2829622380be10c983a05f8e561dd8bd62a940bf007802e016a8261c282960089be60468e5502ac426106882614b97f1016e8261bf402f00780261e3831e3f28702169878e009801e3f287024c0829600b8f3a05c8dd2122402f00780261e38fca1c086fe00b8ade2c0a8e900fc17266c8216616402f007800a05c802603593021e38fca1b286fe1c0829605f82e212285c237d8fd60aa9a2e08598dd007c02e9ff802e0558142146801297b800a00980d600f801e22380be05a805a44b9c4a417a78208a8f3d016c0be02a800a035805a0048fd62fd8b1e0858296621822e60540bf01680aa9bf802e05c851a0508156004801e00fa5ee48c9bae008802604890a602f8e0a06894be92e8fcd068c02e016801e97b9bae055851a30b8c3632e884221e85fe24d846a45c81a102fc15600b8142016a5ee6eb851a004803e00780aa04890a69bf92322f68db237a972e9c5a2e698e80be214917230d85fe11a81a30b9924e0af8911048cbf62f6a5ee14680220098b4a28b81225cb8e0a4168d4620a88c63c092222c140ab00b805a146814205580120078bf697b9bae2f6802200981a20518a2e048972e3828d4620aa28a238922202a41a3055802e1468142004827200280d6223801e00f802605a947a068945a28b8e0a4168f7695941a300b805a007851a05580d6002888e9e1802661f988680281773b995b9050c00a035945e055805a00280d605d814211a8b1e00f879a51ea6fe2328fd67df821608086ea15b9886a5a81ee02983ba952414305d802e97b81a206d81423b39325050c02e97b817606881b6009a3a63a0805a055800a035a6aa3cf8dba71281ee3778dea2238fd605a81be05082967df916e1ba9ac506fc00a035805a3f5815622382ba6cf85ca18385f279a841a73b41b7009a3a605d805a00280d62de833a9aa82ba36e8dea0a581ee6cf916e3f541a3009879e2de81a105dc02e007802e97b8156016800a035800e2238fd6a19817611aa3022c7825e0af821e080856e958816a733814253683d69bfa53253fa16a54041770c48175068cbf6008802617d91de30d8c463138e2a494a3fd05ddc8e0088026646837217d91de30d8c463139252a04405b00ba7fe016416b0bf8169016c012016802e05d9c0e0164177009a5ee05f982a395862e898a1ea62f405b016815700ba825016c02e007851a00280d609c805a0048fe6395888e00396a6051947a05a81760ff405b00280d6517815632ba11a00b8272007800a0088026035800e3ad8fe6395888e261a8662a18a9206883fe05a94ce01641a31f89479055c02e09c801e00280d6055945e3f9888e05a947a05d800e0ff41770029b5280a878905ad82e05a98225fe416b10c91a9055ce560518b3a2a8814301f81a1016c17214d9a5a14b9b4d00dc00a00980d65178fca4ef402f00b80361e3800a05c8026035945e3f2814100dc02e05c878e0c79ce60a58e56122402f00280d6374802e5178ca20098bf62bc8fe900bcdd237d802e170878e0028026035945e3f58fca99d9fae39d872a1978b1e00d821e70e403705c84ea7fe9c9500bc00a00980d637480124c0a6aa22382be0644013701800b05c8026055801205a802e6959b2e0168036004802600b97b20559a560f79a1e018817e0029122671816a693820a08893aa64c851265e860a07399ea47ba7ee3fb9a4243488a23378dea694405b144802e00480260559a560f79a1e05f800a44899c605a9a4e596965e00d97b265e860a67a800e70ba7ee69088a247a998e111868100bc16a004815605c80260168176310802e06f83de7709cbe0568c8208583360a0840e10a84167a19d421bf81b61a29e261c79f0106fc02e0158026004817205a8176310805a09781560729dc27c8815a06f8216227a081072c02e0048176009817205a8c42002912205f81ca7669c86781815a1828216795a16e9fb9f0d072c02e009817205a8176310805a25181ca5a190623ec821606341cb009801205c816a05d8c4205f800a448802e015805a))) (q (q (ReplayFast.packedGroup 6 0x9f0a11a448875a259831e6594163002863e78d415700281fe7189e36152863a3da9b9a98a887e254414b0029e3671888da18ea62a2549b99030c00a0ea9ae667f815236380c67ac820626380c262781567b087627a780860589e3610b814a741844a05cd2464a74163002808603197425d1846e0b792464a7841a0039d065dc88e2350415700280c26279ae667f9eb2081898e01a815280c9d06028854a06c8fb63e981567a7893e061415705ca4bd030c00a6b99eb226399fe0818152363817e7b08156030887e05d800a37f80ea53441570029ae667f9eb208180c67a7897a889893e7ed930d030c00a7ac97425d18162103842a1059e367418556335a5a294f8dfe030869a0058156237a881058c00a6b9898e36380c60529d06113816105fcc763308432229a30d05bc09a150835e06b90f905ada22534415f028854a912414b028854a929412305a9e9d042c00a9c240c700285c205280c6003a7fe1008c2e04298d228c410b002814a17080c6003a5267b4810a05b90967b09e9e7ac81fa6b9898e1d899fd031c00a06a800a057989e0429e9e7ac889a05280ba6b980c60488dfe37988f67b491362639559048c00a048416b82891ca221a129042c00a052810a05b816a7b08c9a003909637f8016055a0f505bc00a06a416b002814a170816a6b9a7fe5ba98d2148416b002815e6279eb222999fe015814a17081fa026a7fe5ba9c62148843231d858603d8f7a7b4415f002814a0e985c204281fa02b800e9ff8226482909608c840267f9ae67b49ec27ac8c2e2639aa214890f61d89e9e124a0f5052c00a0429d06057989e0529e9e5469ec2170800e9ff822608c96ea6b99eb271885221068d5205a8de67b489ba263854a503416b00282325348156291414b0029d06057989e0529ec2089823267f9ae68119eb1052c00a741800a0529eb2057989e042800e37f822637799fe5349ae67b4893e06583c5057c00a17081fa05784161099c627b0a7fe37f8e0269f96ea53499fe7ac9ed67a78bfe24f8c86426415f00285c205a815e21f816e7a7817e7b088a67ac81ab29381a338194d105fc10a052817780d817337f815505bc00a07e836e2269ec20529eb105ac00a018805e05a415f002809e17081fa03d8f9e434815e7b0836e324816b7a7a0ce718415f0028dfe04841570029496534414b0028a4e37e94d1050dec20dba1967a7412341c94d1042c00a042a7fe148800e3548e15045c00a8f6410b630a7fd040cdd237c8f3903cc00a2b540d7070814a4a689ee512405b136810201695a102fc00a28040b300288a627185026569922718821a9ce89f2428911d02ac0623dca4d20c3405b56e8a6e7df88ca002a7fe17087860cf936e143a749012c00a03295ba7df87869ff403f00285220038d5200e803e3798e0666180aa34489ba956403f002803e00e842200385222f3804a380847230290b600b404b0028522003803a66180aa3448bce86a947601687d200f8a0203a9626910804a5a897c64548ef63a4813a92484a21c681aa0388a1e470967e12b40ab35481665cd933d012c00a00e804a2f3a1aa6619476148800e5898026354819a02a856204e911640f835a02c89c206a404b0028a023bb84f601295b902ac00a00e805a00f8a02003962614880aa012817668140ab0028bce13c9c6a5ff969a3b981fe4548ef6218405b002803e00e85221d39a29012c00a9108a0291e8e9257b968900fc00a00e800e1489756684803e661946900fc00a003852212f8c3200e83aa1f48eb6661882d00ec00a148800e00e87d200f975612e9992684816e1ec9f1a0f3403f002852200e803e1d6801209387b299b8f4900fc00a8ea87b100ec00a004825e148800e35484220ea962600e96de12e84c21d2874e30c802e11c8562910900a1ec89a61f29a260d29f7e51e94022228baa2c582ea48981163918a7e342914a00f8a024d58fd61e1a56900fc00a0ec8f4e084a1da0aa88a64b3403b0028012108800e589852200e803e01296f200b404b05b86f6202403f002803a9cf87b100ec00a00e800e148803e01284be1d4800a003852212f842200b844611c816e0068d520ea96261ec89a67e6900a02a86723c5805902ac00a148816634484220039a269ef947a22ea559016c00a0038d5240284be0ea8c624889c3633a8e06084886a21ca282289404b0028522003803a00f802e30c8d4e35284b61fb87ea002852205b800e354962640287e638186ae38185621088472006a0f623d800a108847291084461488166344803a006840e0ea8e06084a2a6264881681187b67a7403f1d280f212f403700296a213b84f6588402f0029c15009cb7e2e5831e1cf401f0079dba13d99b5007c4de1389a4d004c33e002c00a035945e00785121e380263f2803e004801e144802e00d85c26c0403f00784561bf403700785126a4817200d815d00bc01200785121709729004c01e144a8aa0088026035842211580124c0802e32a8dd23ad8f3a) (ReplayFast.packedGroup 6 0x7ac4003001800201a80c610e8421001c00a74180020318422002800201a800600c989e1178141001c00a00c989e00194e100cc00201a80c6018400300280067ac99fe087800a00c806a03197425d1806662780820009d061108ff2350a98a2d2856a0fda7ad000c00a01a8066627800203184fa116807275e406700280ce0199d06002806a13e806e75e4067002803267f8006000806a36380c613e843a421856aa629d7a4a3a562339853a12a9e8e0ad80661f88d924aa406700280067ac9ec2000806a36380c65d1929e1d88e62048403300299fe0019eb2000806a36380c66b9815226382060579d0600c989e026a09601d40330e880821108171001c00a01a80c600c84fa001989e018c45a1084007002806a00c8fc6741809e13e80020318422115845e78d9ec20b48062149855e15695ce6b99e8e3ff820a05b8f9a00180ed018c00a05584f900cc00a75e800a00c989e019800a018806a4ac803262783a203180d2741842267f833e015815a0608fa282388566b980ba0928e0668a94d1034c002031807314c800e4a3406f002800282f815a67f4063002806a00c989e00080c6115845e10e9e363849d060b4809e14c83e23ff8f9a01b927603b80fe453806221fa09e7a7406f002806708599fd00cc00a01a845a67f80c61088082000833e0499ed600c9ae624da8a623a95f650b4033002815a01a885608090123eb806d000c00a01a80c610380666b9803210899fe13e815275e88564048fae0009eb2080806f060818e01b892a9369e9d000c8564048fae054898e0818182000a09500cc00a01a807200c807713e9d7900cc00a0199ae601c989e00c99fd01cc40e0318421019c00a01a806662780723279086741841e78d846600440730028066627806a67f805610380c67b0998a1099d0615a8fc6a628b827069d7a30b9e8e77a875e752839e34c815a9ee853a4ad849e4749b9a034823e4034067002840e01a80c65d0974601d800a67f806a01c840e031842213e9d7a0569eb202080a604f9d0658090123eb80666699ec22399e9e01b893e0624067002a8a66e68066087818101cc00a67f800a103806a03197425d1842213e9d7a056807201dc56aa6283f69584073002806a10380c610884fa75e80a6020813e2369e9e23a9ec221f9d0666996026c3a8a64039ed601d9b9901ac00a0319c6201a80f601c80fa62780a61488166157811207a40fb0028432105814901cc00a03d806a03e8522053807200281573818169053c00a3328cc2052407300280f601c8e027b0414766181ed01cc00a01c989e718962e3fb90d231d806a148816603e80f603181463818a1e03a8a4233f9eda07a88a230980167a7a21a7b5414700281a203d41130028e0604440fb002890601a4073002806a01c80f9044ca1e53440730029c6201aa8a66e68072031856203d811221f88ea7b08c76330a40d044c00a11b80c635a40f7002806a7188d8e0319eb203d989e0298112051a8a611b814e1589b9a7b0807231d8cc28608fee4348cfe21f889604f80867a74147002840e71880c65d097460539ec21069d0615aa98a95887be339868a19f858e0bb852205185821d9a7e5053c00a148800a02980c6157966e37f94d2284a245052dec24219d05044c00a01a80f662780fb78d800a0299c629f0863a6e6807e09381e614840f70029eb201a9c6203380f6044908603e9d0678d857e1518c663238c8a7a79ed69f0863a3889b9a4489f662a6a39d044c00a7ac9ec231da43903ec00a7ac806a71880c64218472741841667f821a4a440f70029eb201a8d8e03180f603e81661578d52a4d99fe086811203380c61b386fa002934e37f94d103ec00a718806a4219d06105805e0319d7a03e82d2044de3611c842103ec5329428ffe3e68d3202780fa03b89da05340f70029c627ac806a36380c67b08c7633084322298cfe440910a4158f9a10880f675e8bd2741844678d82d2a6040f70029ec203197425d18166157848e6a98d5230c8c4e00fa9360ca98ca3978a6e2a4881e7a740c33d8811101ac00a6b99c6214880c2380800a1489c6203197425d19ec201a840e10b84321069e366279d06155a5469508e0633994d21638a42058406b00280f67a79ec23309c6231d99fe01a989e228a30d01ac00a7b08cc271899fe01a852203197425d1814a11285569508e0605594d278d8a42287946e058c2ee05141570028c760318422381a1827b68fee3a7a231052c00a7189ec267f806a0319d069448ff64008fe2434a1821588e060029e367189ec231d8e8e33e40f70029ec2031814a03d989e236846e35a40f70029c62031843203d8f8e3e4a0d63f8a51258b9d06111842103dc00a67f9c6210ca0925aa800a718843267f81fe026806a03d887e254800a71899fe07f8152031803e85b414b0029c627b099fe01a852278d842e052989e07f809a0559d06155863a6e6817603d887e05889527b541770029c6278d85225d097463e48fe258ba62a)) (q (ReplayFast.packedGroup 6 0x291b90a5c00a5a7428f002a68d0a2c00a2ab42830029d8509fc00a1da426b00284ad013c00a013426300292c5041c00a041425b00294c9095c00a2b040430028041032c00a03242530029105093c00a0fa424b002a441090c00a915423f002941508ec00a269422f002a90508ac00a98c421f002a5c1082c00a5894207002a48d080c00a8cb41f30028491075c00a85041cf00285ed072c00a6d041c300299f906fc00a74041b7002974906cc00a67c41af0029ad906ac00a78a41a30029ea9065c00a73e418f0029add062c00a7a8418700298a1060c00a7b1417f0029edd05dc00a71b4173002995905bc00a715416b0028521059c00a5ff41630029759057c00a5d3415b0028349055c00a62641530029ec9053c00a78c414b00299f5050c00a5e7413f002989504dc00a60941270029ae1048c00a6454113002876d03ec00a1d740f70029d8103bc00a5ef40d30029875031c00a68240c30029ebd02cc00a74440af00298a9028c00a7a4409b002a49e59487d1007c00a00789b5020c00a7ab9d9e1349c8901ec00a8f240737df902a1b6877101bc00a0e6406b1099a35019c0c20a886be01a8d5a2f3a1aa51f927666180ea2ff92e24bc92e64a0915e4b78b320a3806501acbce86a947e49d998603a8bfe0a886be00c92e24bd92f24b9928245792de2cc828e3bb80678b089ca242885e2958bba20488ad00ec0323c2800200e806601a80720028dfe3798e06108806e2409a6e71983e626380b26fd406f002842201e806e62897be6258d2a330898e365912a635979d01bc00a108843258b8fee434806e6ba9ade2298cdd01bc00a10c8422026808201b9eb5020c42258b8fde433843234a8cc23668d96069929101ec00a3209ae27b19eae34a99fa1ce8942a0f4073002803201e406f08388b501ac00e00e806e002806a01980323c280026f49a8e00280ca7448dfe3798e067409d0a73f8cc234a898e365912a635998101bcbf6950a5463a08c2e3118ce601b8f4a2de8b9201c9772163924e1aa802e40c8e4d01cc00a02b8072028a0e602040a32cfa40901cc07e0b9813501bc00a02b86b21a2869e165802e952a12a393406b01a800a0f4806600c80ca3c2800201b9c6e6bb807237a9ebe4769a0901bc00a0f480663c280023798e06028806e6ba9eb6476881501bc00a34a806e6b7a93e64540a30029a6e01b9c6501ac00a00c80ca01a80a2379800a00c80ca01a80a2019800238180c6106890269b9c668519959031c00a6b89ec67aba14667e40a3002a0ee71b406b002806600c80ca0008dfe3808dde7b79aee7afa14668240670028032003806601a80c60f4803a03280ee02980f637f856614880a20349b9d03dc00a0f49c6ea30841aa299ece6e886527b8a11ea0a40ef00283d24908dfe3729c6d031c00a0328de63779c6e106939901ac00a00e8032032806a1668de6744406b0028066003803a00c80ca01a8dfe148816602880c60029242159a7c6034e2fa1bf4067002800e00e803203280d2108806601a8e06002800214880a202580c7958a2fa10f40970029bd27429cfe03e998101ac00a744a56202ea9726e78521019c00a03480320328f0a000806a01989c63818e022409ede62a939a34a8b522138fde3fb892a43390d203194c62984067002806a034803a00c80ca00080ee37f8122044809601989025ff9c5e22980f5019c0fe0028c8234a83d23cb884e196892a019910649e40ef0029c6e7b780ee7af41230029c667ad9ec657298a1044c00a01a80d200380323c28002148966e26280b20358fde43380fe0319eb65729ec5031cd2a03140ff00298a2625979e03ecd2aa4f40d70028c828b5a4f25e740b300289025ff9c6602c9c5d01ac00a034803a00c80ca00080a601a890271b9c6627180d637f887e71780f764890f101ac00a02980d2003803a00c80ca000806a3819ede1489a0a34a966e93a8a16554808624d406b00280a6034800e3c2800201a9eb634a8cca14899f659ba2d62628fde4338d9501ac00a02980d2003803a00c8522059966e6e780d62468069035c13e8b980d503bcd2aa4f9a09034c00a003803a00c80ca0008dba3798dde37a859a71b80be4e69ebe74495ca62a80a659b8521031ccca36540a33b5951d020db7219f913d01dc00a9c340730029ede6bb9d1201bc0a25f7406b48f84c900ec00a00c80ca148800ea098d522808de6381803a26e89b26a9816641ea93500ec00aa09800e148803a07b8ad66a9403b0028032a09803a0038522354840e2fd806a12f9a1239f84b901ac00a34480320328a020848e06379803a00385223548bf60008ed69cf8026402a42283984c200a840a205a53a1ed4067002a2ba1c199ca738987678c9e2e109821a250929900ccbce9908b6666186be03a800277d9126359800a003a826126400791f93e1000c00603182a200280c600c99860009ed21af8dbe07ba55a6b9403300294d200280023799ed1001c00a0009ed237a800a67f821e) (ReplayFast.packedGroup 6 0x337a73244080f63f8825a0358335025c12603280aa9ff85c20258e0637d8a4a02f806e5ba83d1025c5c29ff81fa04980ca02a800a5ba80560d880ae02c80c205d88a6017cc760178edd015c5c29ff800a5ba81fa0038de637c816a084824a0828026015848e004815a30c808e48d4057000809631a80ee0ba88a60ce80563b7412702a86ce0038126293a7fe170907200296ea37c947e2f3a1d605a81c642d8299049c1260954123083821a04840ef04d818604f948e03b412704980aa381800a03a86ce21fa0a211e947e09c412704e80ea02a86ce003947e2f3998686a806e049a0a211e8331049c00e07b806602a800a0a3819637d8dea000818205180e2186812622881ad051c15654480ed02ac00e37b8e023778dfe02a800204e907204b8136061813e34a93f605180ed04bcdee37f9072380949603a800e04ba8261178d1e00f806e8d68066038813a51f998618681ee063889a06b412f3ac834902acdee0008dfe38080ca03080ae02c809e0c2a7fe17080c602f96ea02a812d0c2cdfe0328e02030822201942cb01d8e550a8ce5610d429b9e8a2b907dccc6106a42506fc3f250a418b07d8d6696c4183061818a2288181065c13606588a206f400b23d800a01b41e3292806d046cb42306407b1458979019c0660a6811a4bc83824a0919a0a892f64bb81e2361807a0048a0e09789c685a83a5046d2f20a68bda0e0928246682a24bd81e201992ee3f582424b68ec60c2878200392ba1e887260e2903a49d916a046847d0a6c3824a0829a4b882a20ed8bfe2738e364b981e221983ba2e38ee20b2429b4b8829a0edc0664bb429b4bc92f62f083824a082a23d78b2291b81e243690de3a0a1fe808a1f24b6a3e6a08a26e4ae8d8e0a692e50e9d2ea04682c90e0c38219681e10e0d2ca42b82a10d3c86601b42cb0e292750b0cb4201b40bba12806d00ac3a6005802a02e8381099c6921c1413b0b2826604e806605a8dc20fa413b04e82578a4806d04ec87e07e825609982ca287834e0b0813a66183b605a800e31743b707e887e0d382c240882550e8c1fa449434f28780ea2ff947e661834e35c42571af8a1e03a8bee2ff83a237082560ed947e2f383ea01999860fd83ee0f9938d0fbc06e03883ee27991250fbd80604f86160fb43f701b8a1a4e294b656f93ea038819e1ee960e5f098b226ba1f50fac2d29ff43e735c8f524e443b709588662d096610e8c2660b281690d2d47e51642672f383a200382660ed947e661a3d20d2a03a379891d0d2c2660ed9986003a6e651fa2f603aa0a201b99860e88a1e1af82420d242679ff82660ed83a20b28a1e17082265baa03a303806e2b6833e8b6848d099c3a2108845a80e8a1e0b283a20ed80ea108845a0998bee01ba0a2965833f002833e654889622985e263143b728792063798c150e8ca1e3758a1e3038ada0ed434b1fd882e1c842cb287a93a3738257287825633b42ab2f682aa2e780790aac102361897d040c102003807a2e28a0e271a19600982c9040c00e040807a0aa83120c7882e1fd8395040c07a04083e60e88b9e0d28e1600e43e704083aa0e8807a03a8df20b980ca0d2c31e1de410301e8ba20d28ca635e9222040434b003807a2e88b8a2e58b7e2838e0637a8f42501816a32d94bd05ec24a0d2817a13b87f905ec34a092817a13d991e5e443e32bfa5bd0f7cbd681e828246443d3032828d0b2c39a081425b10884f906ec8f601b413304c806d068c0ca068406f0f49562559806e4f5838e4b794a255a406f0f4956247e806e557a83209693760e492dd01bd5660b2956e39a83d2558a50201b92de06e83de4d4937506ec11655583d206e950d01bc3d255882ca940956e55991fa0e493760f7895633da31a01b43df81b87920f495622eb8e6a2c8a4323019526438a88e435a1da53a42cb0f495620b292de0e49376411952655990ae53a9b3655a42cb0f4811655582ca8ce950d0b2d0ae55a811655591fa096955e55994ea39b83d25588f5e38fa16a509825e1b382ca455a2164dd43d351f93760f4955666193d65599af63d38bce0e18c1629392dd0f4d9864f5947e4dd994e26641d345ca31a7dc81d2489437f0f4837d0f6dd362289d190f4c64a1919bc50dfdcbe05d864e6d243670df89ea57543272ac801109fe41e0c983668438dc60ca827d0f1cc3e315406b02780690f0c02200a801a2ac861d0edc25626c43b32de8ba205643af15382f10e7da4e6c981fe63e412f06884f67c5400b002812d0e6c00a3ae439700283c10c5c00a0c543770028e650d4c00a0d443730028ccd0dbc00a4d5436b00296b90d8c00a4e6435b00284850d2c00a490434700283b10d0c00a44f421300282110cfc00a20c433b00288150cdc00a240433300284990c3c00a1ec43070029b710bfc00a0d142f700291bd0bcc00a60042ef0029ded0bac00a34442e700291650b8c00a1f442df00287dd0b6c00a83a42d30029a210b3c00a25742c700291590aec00a2f242ab)))) (q (q (q (ReplayFast.packedGroup 6 0x17958e36e80562b78afa39d8efa898810e7d9811e9f4826e044941e270405f51e8f4e5178fca864802626281ee0b280726b3405b170803b3d3945e3f295b253ea192a198356009888e012803a00fc002019403b19d9036406902e34287ae0d58fca07e819e154947a0bf8d8e5678056220a341009c03a56c8002019838e5178f4e009a192000801e99e823a1f5a2f236e8c1299b403b032803a1e1a82500ed45e3d380263f286fd009c0ca173945e009a8261bf8a2a1c240372d2806d007c01e4fb402f032877e54d8f5e54e401f00793e9009c00201980ca27f877e0cb401f3d793e5000c5c29ff801e37c8dfe381802600082ba6ab803d000c0029ff800e170910d000c01e3798e06003a7fe3548df237f802600b822626e824a09aa83600e82d200d8002017818a225961201b40379ff801e37c8dfe381802600b82260ba826aa0d8de600e803604a818a0bc898e4f7958e0e2937d00dc01e37c8026a0da7fe1e1950e560402f092826a00288f601b88a62258095009c01e37c800e9ff85c25ba810205a820a354802e1238c323538026004900a222402f9ff801e37c85c25ba820a05a81023818de600e800e0ba807e00b82e2026808601680360eb409b101801d01fc01e381800e9ff8df217096ea05a820a040803a0028002021803735480260ec82d2402818a584884900bc01e37ca7fe17096ea05a820a0408e0600e800e00d940601f8c3232b84c212f801a1d2830600b8a96212961208d826664f868e93f407f5ba820a05a80365018b7e2de8d5248d900a006808e12e84c21d2a4220c1406b0ff868a1a7802d016c35e4f1401f00e800e9ff85c2007805a1fd882e003809a3748dee37d83961768069016e7fe170805a01f837605a40975e884f6631407f016800e9ff801e41c85c2443830d016c01e41c945e01f8d3e9ff8df60039aba0258d8a328848e170850a0ea907200e81d61d6809e0419612016409f34f8d8a0278bd60c9409f804883e0f040972f681028b1407f17088f29ff9072007945e0bd406b5ba9afe0ef81b9015e6761fa8f45007d072003a7fe170801e0af86fe0159a921fc401f3f29a72173801d015c2be1bf836a064920d007c00a032801e93282e500fc8f60cf806d00ee7fe1708012143803a01582da2f580129ff85c205a83aa43a848e48a98da313a4221c1835900ec01266181169ff85c200e972a48a803d015c0565f985c20039fee0ad83fa2c091720ec8012661a7fe01a8e063809b7637a8f3a14380be05e9de101ad1720c880120c4a42a073405737d823637d8dee17082260b697e604580127fb91722f5a4aa2b88afe86f403f37d8df29ff803e08983220c4801201f81cd00fc00a08d878693b82e60818c0256c403b0f1a7fd00cc3da60f400b00e803e00c8056000800a3808e0609280be0328a4201b88a2017c1b213c816d002c03a015803e00c800a37f80be04b80c9015c032015403b00c803a015cdf637b800900ec0326a4800a015803e0178a4e2908066108806e0398456038819600e822a053806a06a405f00c9a920028dea3818002015803e032809e03581a20d880c602c817e1b08cdd015c43a0dd403f00f82de0b1837100fc03e37b803e00c8df6002403f00c803e37f8e06002403f050800213c816602b80ca00f845e41c842100fc0ae0328032002803e293842100fc00202b80ca05084f20598fc6103803d00cc05e00080c2108840e015803205084f2059843a00fc45604980d100cc05e036809601580c2108840e019805e03d8d52040803204e812e03b8f4e00f8b4229088fe3368e0900fc03e006808e17784b903dc55e09340970308095015c05e01580db8658169015c0ca0308422103806601780020038d5201580be3818de608480da13c80ee03f40db05c821a0594057103843a115845e01580d903bc0660318dfe3818de601581c205288a6048806e8d18581036c03a0da40c303080ca17096ea040800e017816a02f8dfe03b80da05e805503bc5c25ba805e003816a354820a00983b240240c301780c1036d0f6623a0f5030c5c25ba816a00382d102ac08e00440970858065017c00e37d8df20408dee18d805ea05809647282e63ac80c9017cdf637b8df2017800e20d80ca0d880c605880c202b88a6086806e01988862ce85c20f888fd028ca2e01b40573818056028405f017806e02a80ca0d880ae22980c102ad072028409f032836202b842602c405f21f800a02781fa9ff85c241c96ea032836205d80ae01780b1027c11a027403f8289462886803d025cea60069ab900ec09600e80a30948065027c06603280ae08880c100ec09604980ca02a86ce00389c63818df637a836202b80b2000817e0278cc631a803aa09847a0358cde9cc90fe03da0d69478ea219880a25bc8261035c87e0f48102828403b0008c6a33180ca02b809e057806610880d622a80da22480ee0cd803a35b81f6863866a50a830250d40ef03284fa0a5a1ee03140d71088c6a03280ae) (ReplayFast.packedGroup 6 0xbc02651f9986000802e013c38600f4043a258c61006c03e0068dba026807e01780420154003016804e3d380022f380ba51f99864ce8b2e91f806300993da00f93e22ee881204393fa29d405b00f8386009803e0138f4e0008bce02e947e4de8bc64228d0a4e3938a5e9a7f9013c04e000803b51f813a00e803d013c002661813a4f7400b1e1800900ac02a4f9404b2738bb22428d92439a1ba8ba8f1e1ee93ed00cc8ca658402b0098002a314027028800e00f812200a8062009845a00a806203a8002051402700f80ea0008102048802600a81ba012804e0cf843a3748df2016803263f89ee14c94b1009c0ea000802a37b8dfe00980a20188c41028c02a0aa972d009c02a00f845e0488025015c056044409f1798111010c042044409b03c811101ee976044406ba238111019c802044405f3b58111015e17698380b604b4053069819e4f740471df95b900ac02a0058d8608b402b37d80ea381800202f80ea00081020288e023818df6011800a01584f669097b22289a1d009c09201e40170098096005401b48f8111005c05e0198016a0981bea0ca4e5005c0160178066a09a4e5005c02603980920058c3632b801a00a8002052402b047a7b200887c67d9401b009801632b8c3237d800e017806600080da024801a0e6a826381a7e600a874a008a06e1c2834100ac002075401b0c48c2ea098dea381809a0e7801a100806a00a401b006998e69499321528ff9006e6729389d3d005c02603b80a237d800e017806600080e6036809283d8016006805237aa826381812e029809a8608fee4348c920278c7633f8cc27d5409f31a8cfe3378cbe1009d3d026da8a60681fe65e40872f582d9017c086000802603980d603680c2024800e381840e0174087000802603980da0248e06026405f129977a017977639e9615019c026019405f163a7ad009c03e0098df6003805e021809203e8169021c05e0038df6009809205a81062f58115017c02602780aa03f4027021896a2598e020038deaa098e06009815a2e8831e0c49469009c09266b892a000815a05a8ba20c783120c6805e00984ca04a82ee7bf9e4a71e9a167bd8d26900411730c828213241071e5835204140a76909b2207f98f1021cbce51f80a602140fb03f810600697c9021c08600440a7381a47d022c0a604b407f1f58111017c12601740739ae937d013c1ba01f8071008c3120de80fa04480220509f7a0ac82b6091a06e07981de0b3827e022a3de93b804ea09870503ec0220ea998600081427de82b20ad82462bf870e9bd81e607780fa07c93160228116908814b38181d503ec1de9f94023661800203e81427de80227ef925a02282b903edf7a0ad8312080931603e8111050c312050837903ec0fa08f41430039f7a0ac824681b8312050803d051c2ba0b9414304b801a07340fb05080f9045c68604541434c787161c49d51047c1ca0549bb61919ca5046d046044408f6368111021c08e0c5405f009946a021404b017804a06e411726889b103ec0fa044c14e54e81120528f4e0008fda4f48142046411354e8116537829239b953e05195362f3811e3d380ba03a813a54a952e044a47e54c411f051953654f811654e94de1b88e6e66193d20ab952a0e1811e004901e097a3c654c41470518115053c14e54f411b046a93902ec09602e414f54e95423d4814b0528bfe66180ea4f482ae54a414b0459536051c39200f41430e181174dc811651f9535045d3722ff803e0cb81420459529050d53e2ff800200f832ea0c9532042c9ea97690de342810a4e840f703b834e03d413f8c6969104dc6a638985f904bc1fa07a412b07e8971049c1fa07b412307e8421019c1e2019411f28e8065046ca4e019411320483c9043cb12253410721f884503fc87e212406f23f806d03dc8ee01b40ef285806d039c8d601b40db236806d035c8be01b40d3347806d032cd0e01b40c7345806d030c8d201b40b32ce806d02bc86e01b409f2f58241016c05a638409b1b9992a10c8805025ca4201b408768598ba6be40830e18d7101fd84e22588a661240737679d922269851018c00e0408d5225d405f002808223d806e61384d21f6405b7cb88a27c240577d298fa2289f15012c00a01280562269c821349d91015d80a002404b5a38009011c232018403b0e1937d00bcbfe35c40270f3882d007d57656a959e53d958a51594ad000c01e000945e3d3804a7e2802d007d5ba000c01e009800e00e80460008f5e3d3945e2888fda7e2a83245c950254fa8124778e568de86da777404700e801e3d7802600880025178f4e36e8a220a781d28c694722de92268988f3900ec01e3d7800227f401f007802e56c401f00e93e656c8f4e517828a3b5832a08787d63ad8d823f28046015801e22380260328eee53e9cea1b795ad015c01e223945e3d3a192a198fca0f594f9007c03a3d3945e007828aa09403b00e8f4e5178fca56c80ca3ba8356864a8663b58026486805a019947a067831e)) (q (ReplayFast.packedGroup 5 0xbd38e009801a4e28e6a0078b0a2b88012003803e4de89ea89e90ed007c01e00b803a390938d00ec01e4e2402f007938a007938e009801a39a80122c8802e2f5801e003800200f8bb63af937a27aa46e460a61e43787921b393be80880220ad9482027a44d00bc026007801a3c280063d98012000803e3958a8200e90e243593a60db937a4e393824e289ea97d8a59007c026003803e004801aa0c940a81b8792011804201a8e563c280063d9800200b82a21bf801e0df84625b6401f009800e00f8012006a832502a06e1e48046010807a01a9172066825e007402f009800e00f8012006a832502a06e1e48046010807a01a9172066829e1b386320be801f00b801d011c00ea0c8e560068f0a0018f66232836d010c026011877e3d689ea560403b00980062a08012502800200f8c0627a9379007c0260068f0a0048006000803e0d9801e296a5da95b899e565402f0a7947204f401b009802e4e4938e004803e4de89ea2ec800e000938a2c88e4230190de808a2aa5208066006402f00b95c2009800ea0c8012000803e28a958254088ca56e89ea39b86da509402f0098002003a83200b95aa004803e042958500bc026004800ea0c940a81b829e2fe8006000803e046802e39588ca06d836e90f8f2a45ea1225b580362c1834e0d9a4ae9e98b22568402f003877e04640130019386003800656b803a0048036883982a04ca80e00b4013009a832001959e486957a45c803e2048012097827a09b8a7a076810e563403b1b3801200bc026a0c80065678b1655e8bba4869172066800200f825e09e826e0768e468fa958e29f8ac62b3400f00b800600a803e0e393ee01d802600e90e243590de34293da00093e22c393ea4fe97a68d0a172097880e003883a4f3400f009803600e90da87f803e4f6800e4f191b200082a601093de014804a87493f2216a60649340432fc80f603b834e03180ca8b68e86010403b009803e4f689ea000a5da01d93e100bc0064e1803e0e39339001c0260008bfe661947e35c802600f947e6618bfe000808266193ea2cc800600b99860b08b3601840072f38006303402f661813a00e93dd001c02651f998600f83a251f998604e803e01c998600f80960018bc69d8800e4f14007009947e6618bfe00080060138d71001c02e423906e025885e51f998600f933a4fc86f23d8800500bd08e41b90d6025885e51f9986000803e00b933a2cb80e21bc88b24f8880e2cda45a38c93ea4d89485) (ReplayFast.packedGroup 3 0x56795b200393c2023800600a400b001801248695b2003803e2f5801e00680ce03880de02c942a2a780d2002801601b80ae07c401f004800e00186ee56b401b001801256c800e000801a097801e9168b0a56b802a39080220b5879253ea7561f895b5007c01a2a282760a18bd60018012486800e00f83864f9802202483de0a0813619b948a3c8808a0d1401b2f580060049f7200a401300f8392003c026003801200ba83250280020078b0a00f803627b8c06436a0b6006a06e1e480323d6806a8a590e2435a6be9c7950100cc026004800e00ba832000801e00d95a200c957d))) (q (ReplayFast.packedGroup 1 0x3e00383920018002567808600a400329b8e560038006004800a5678b1a56c800244e8d0a452801653e883a56b40170008006004800a) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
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
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z639:=zl 12 0 [13,14,8,4,28] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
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
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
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
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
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
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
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
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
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
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  intro h16 h26 h32 h70 h78 h88 h90 h96 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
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
  have good : Claims4 f s34024 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z985,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z985,Z985⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,17,33] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u16 Z2455 16),(zp false [17,20,51] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z167,(zb 51 1 (by decide)),Z167,Z167⟩,⟨(R u88 Z1125 88),(R (R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1889,(zp false [3,57,63] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2652,(zp false [18,29,51] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [31,37] [16] 1 0 (by decide)) u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1306,(zp false [3,20] [40] 1 0 (by decide)),Z1306,Z1306⟩,⟨Z2076,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨(R u120 (R u88 Z2885 88) 120),(zp false [24,33,57] [] 0 0 (by decide)),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R Z616 u80 80),(zp true [7,35,41] [] 0 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(zp false [24,51] [40] 1 0 (by decide)),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,39,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3182,(zp false [30,57,63] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 28 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1018,(zp true [19,35,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1776,(zp false [3,20,27] [] 0 0 (by decide)),Z1776,Z1776⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z191,(m.conC 2 (by decide)),Z191,Z191⟩,⟨Z1165,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1165,Z1165⟩,⟨Z1959,(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),Z1959,Z1959⟩,⟨bk113.2.2.2.1.1,(zp false [18,57,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.1.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk1.2.2.2.1.2.2,bk1.2.2.2.1.2.2⟩,⟨(R u26 Z1323 26),(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u120 Z2092 120),(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u26 Z2959 26),(zp false [27,29,63] [] 0 0 (by decide)),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1500,(zp false [29,53] [40] 1 0 (by decide)),Z1500,Z1500⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3261,(zp false [51,53,54] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 37 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1044,(R (R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1044,Z1044⟩,⟨Z1838,(zp false [3,27,53] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 62 0 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1186,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1186,Z1186⟩,⟨(R Z1994 u70 70),(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2773 120),(zp false [20,29,63] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z500,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u32 32) u96 96),Z500,Z500⟩,⟨Z1389,(zp false [9,63] [46] 0 1 (by decide)),Z1389,Z1389⟩,⟨Z2179,(zp false [6,17,54] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨bk107.2.2.2.2.2.1,(zp false [27,54,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z776,(R (R (zp true [11,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z776,Z776⟩,⟨Z1528,(zp false [53,63] [40] 1 0 (by decide)),Z1528,Z1528⟩,⟨bk109.2.1.1.2.1,(zp false [9,27,33] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1091,(zp true [22,37,38] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1866,(zp false [3,33,51] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,20,27] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z333,(R (R (zp true [19,31] [32] 0 0 (by decide)) u32 32) u96 96),Z333,Z333⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2048,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨(R u120 Z2823 120),(zp false [20,57,63] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z565,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z565,Z565⟩,⟨Z1410,(zp false [18,33] [40] 1 0 (by decide)),Z1410,Z1410⟩,⟨bk43.1.2.2.1.1,(zp false [6,27,29] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk45.2.2.2.1.2.2,(zp false [29,51,53] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨(R Z931 u90 90),(R (R (zp true [14,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1609,(zp false [3,6,39] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,53,63] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z991,Z991⟩,⟨Z1742,(zp false [3,17,54] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R Z2484 u80 80),(zp false [17,20,63] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z176,(zb 53 0 (by decide)),Z176,Z176⟩,⟨(R u88 Z1132 88),(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2661 120),(zp false [18,29,63] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [31,41] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u26 Z1311 26),(zp false [3,39] [46] 0 1 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2080,(R (zp false [5,30,57] [] 0 0 (by decide)) u70 70),Z2080,Z2080⟩,⟨bk49.2.2.2.1.1,(zp false [24,51,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1467,(zp false [24,63] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,39,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3232,(zp false [33,53,57] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z35,(zb 33 0 (by decide)),Z35,Z35⟩,⟨Z1024,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1024,Z1024⟩,⟨Z1781,(zp false [3,20,51] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,29,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(m.conC 8 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R Z1173 u24 24),(zp true [28,47,62] [] 0 0 (by decide)),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1966,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),Z1966,Z1966⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,24,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [37,47] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1327 26),(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2097,(R (zp false [5,54,63] [] 0 0 (by decide)) u70 70),Z2097,Z2097⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [27,33,57] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u32 32) u96 96),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1507,(zp false [29,63] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨bk45.1.2.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3265,(zp false [51,57,63] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 38 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1064,(zp true [21,37,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1847,(zp false [3,29,33] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.1.2.2.1.1,(zp false [17,39,54] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 62 3 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1191,(R (R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1191,Z1191⟩,⟨Z2008,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z2008,Z2008⟩,⟨Z2807,(zp false [20,33,51] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u32 32) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1393,(zp false [17,27] [40] 1 0 (by decide)),Z1393,Z1393⟩,⟨Z2198,(zp false [6,18,51] [] 0 0 (by decide)),Z2198,Z2198⟩,⟨Z3063,(zp false [29,30,63] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [11,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1572,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1572,Z1572⟩,⟨bk109.1.2.2.1.1,(zp false [9,27,63] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z147,(zb 44 1 (by decide)),Z147,Z147⟩,⟨Z1100,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1100,Z1100⟩,⟨Z1874,(zp false [3,39,51] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z341,(zp true [22,28] [32] 0 0 (by decide)),Z341,Z341⟩,⟨(R u26 Z1257 26),(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2053,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2053,Z2053⟩,⟨(R u120 (R u88 Z2870 88) 120),(zp false [24,27,39] [] 0 0 (by decide)),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [7,26,38] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u26 Z1415 26),(zp false [20,33] [40] 1 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,27,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [29,53,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z936,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z936,Z936⟩,⟨Z1613,(zp false [3,9,17] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk109.2.1.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 25 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z998,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z998,Z998⟩,⟨Z1756,(zp false [3,18,27] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z182,(zb 53 5 (by decide)),Z182,Z182⟩,⟨(R Z1146 u70 70),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨bk109.1.2.1.1.1,(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R Z2678 u124 124),(zp false [18,39,57] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z371 16),(R (R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u96 96) u124 124),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1315 26),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2084,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2084,Z2084⟩,⟨bk113.2.2.2.1.2.1,(zp false [24,54,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1489,(zp false [27,51] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,51,63] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3237,(zp false [33,57,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1029,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z1029,Z1029⟩,⟨bk43.1.1.2.2.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨(R u113 Z2521 113),(zp false [17,29,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u88 Z1178 88),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1975,(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨Z2752,(zp false [20,27,53] [] 0 0 (by decide)),Z2752,Z2752⟩⟩,⟨⟨(R u26 Z469 26),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1362,(zp false [6,20] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,17,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(zp false [27,39,63] [] 0 0 (by decide)),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z750,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z750,Z750⟩,⟨Z1514,(zp false [33,51] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u120 (zu 63 1 [62,55,47] (by decide)) 120)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 39 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1070,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1070,Z1070⟩,⟨Z1853,(zp false [3,29,54] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z309,(R (R (zp true [7,31] [32] 0 1 (by decide)) u32 32) u96 96),Z309,Z309⟩,⟨(R u88 Z1230 88),(R (R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2021,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),Z2021,Z2021⟩,⟨(R Z2811 u56 56),(zp false [20,39,53] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,19,41] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1398,(zp false [17,53] [40] 1 0 (by decide)),Z1398,Z1398⟩,⟨Z2203,(zp false [6,20,29] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z3073,(zp false [29,33,54] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1586,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z1586,Z1586⟩,⟨bk109.2.1.2.1.1,(zp false [9,29,63] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 47 2 (by decide)),Z159,Z159⟩,⟨Z1104,(zp true [26,28,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1878,(zp false [3,39,63] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,27,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z347,(R (R (zp true [26,31] [16] 1 0 (by decide)) u32 32) u96 96),Z347,Z347⟩,⟨Z1292,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),Z1292,Z1292⟩,⟨Z2060,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨(R u120 Z2874 120),(zp false [24,27,63] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z605,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z605,Z605⟩,⟨Z1423,(zp false [20,54] [40] 1 0 (by decide)),Z1423,Z1423⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,29,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3153 u126 126),(zp false [29,57,63] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z959,(R (R (zp true [14,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z959,Z959⟩,⟨Z1617,(zp false [3,9,39] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,18,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 26 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1005,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1005,Z1005⟩,⟨Z1771,(zp false [3,18,53] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,27,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z187,(zb 54 4 (by decide)),Z187,Z187⟩,⟨Z1161,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1161,Z1161⟩,⟨Z1949,(R (zp false [5,6,63] [] 0 0 (by decide)) u70 70),Z1949,Z1949⟩,⟨bk49.2.2.1.2.1,(zp false [18,51,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u88 Z398 88),(R (R (zp true [31,62] [16] 1 0 (by decide)) u32 32) u96 96),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u26 Z1319 26),(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2088,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),Z2088,Z2088⟩,⟨Z2946,(zp false [27,29,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,14,19] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1496,(zp false [27,63] [40] 0 0 (by decide)),Z1496,Z1496⟩,⟨bk43.2.2.1.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3252,(zp false [39,53,63] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 35 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u88 Z1033 88),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,24,63] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 7 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u88 Z1182 88),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1990,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z1990,Z1990⟩,⟨(R Z2757 u56 56),(zp false [20,29,39] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z489,(zp true [7,11,26] [] 0 0 (by decide)),Z489,Z489⟩,⟨Z1383,(zp false [9,27] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨Z2175,(zp false [6,17,30] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk43.2.2.2.2.2.1,(zp false [27,53,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1518,(zp false [39,53] [40] 1 0 (by decide)),Z1518,Z1518⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1083,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1083,Z1083⟩,⟨Z1859,(zp false [3,30,39] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z323,(R (R (zp true [14,31] [16] 1 0 (by decide)) u32 32) u96 96),Z323,Z323⟩,⟨(R u120 (R u88 Z1237 88) 120),(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z2043,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2043,Z2043⟩,⟨(R u120 Z2818 120),(zp false [20,51,63] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,21,37] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1403,(zp false [17,63] [40] 1 0 (by decide)),Z1403,Z1403⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,20,63] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3077,(zp false [29,39,53] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z883,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z883,Z883⟩,⟨Z1590,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),Z1590,Z1590⟩,⟨bk45.2.2.1.1.1,(zp false [9,39,63] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 48 0 (by decide)),Z163,Z163⟩,⟨Z1114,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1114,Z1114⟩,⟨Z1885,(zp false [3,51,63] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2648,(zp false [18,27,63] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z351,(zp true [28,47] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R Z1301 u90 90),(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2072 u56 56),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 (R u88 Z2881 88) 120),(zp false [24,29,63] [] 0 0 (by decide)),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1433,(zp false [24,27] [40] 1 0 (by decide)),Z1433,Z1433⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,30,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3176,(zp false [30,39,57] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z970,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z970,Z970⟩,⟨(R Z1621 u96 96),(zp false [3,17,20] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,20,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z986,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u32 32) u96 96),Z986,Z986⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,17,39] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2456,(zp false [17,20,53] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨Z172,(zb 51 2 (by decide)),Z172,Z172⟩,⟨Z1126,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1126,Z1126⟩,⟨Z1890,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),Z1890,Z1890⟩,⟨(R Z2653 u56 56),(zp false [18,29,53] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z357,(R (R (zp true [31,37] [32] 0 1 (by decide)) u32 32) u96 96),Z357,Z357⟩,⟨(R u26 Z1308 26),(zp false [3,24] [40] 1 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2077,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),Z2077,Z2077⟩,⟨(R u120 (R u88 Z2886 88) 120),(zp false [24,33,63] [] 0 0 (by decide)),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),(zp false [24,53] [40] 1 0 (by decide)),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u107 Z2241 107),(zp false [6,39,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3184,(zp false [33,39,57] [] 0 0 (by decide)),Z3184,Z3184⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 30 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u88 Z1020 88),(zp true [19,35,47] [] 0 0 (by decide)),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1778,(zp false [3,20,29] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.2.2.1,(zp false [17,27,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z192,(zb 59 0 (by decide)),Z192,Z192⟩,⟨Z1166,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1166,Z1166⟩,⟨Z1962,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),Z1962,Z1962⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,24,27] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [35,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1324 26),(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2093,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),Z2093,Z2093⟩,⟨(R u26 Z2962 26),(zp false [27,30,57] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (zp true [11,19,31] [] 0 0 (by decide)) u32 32) u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1501,(zp false [29,53] [46] 0 1 (by decide)),Z1501,Z1501⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,17,57] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3262,(zp false [51,53,57] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1045,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1045,Z1045⟩,⟨Z1840,(zp false [3,27,57] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,33,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z269 u14 14),(m.conC 6 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1187,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u32 32) u96 96),Z1187,Z1187⟩,⟨(R Z1995 u70 70),(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2776 120),(zp false [20,30,53] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1390,(zp false [17,20] [40] 1 0 (by decide)),Z1390,Z1390⟩,⟨Z2195,(zp false [6,17,57] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨bk107.2.2.1.2.2.1,(zp false [27,57,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u26 Z1537 26),(zp false [53,63] [46] 0 1 (by decide)),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,27,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1093,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1093,Z1093⟩,⟨Z1867,(zp false [3,33,53] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z334,(R (R (zp true [19,31] [32] 0 1 (by decide)) u32 32) u96 96),Z334,Z334⟩,⟨(R (R u88 Z1248 88) u96 96),(zp true [35,37,38] [] 0 0 (by decide)),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z2049,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨Z2833,(zp false [24,27,29] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1411,(zp false [20,24] [40] 1 0 (by decide)),Z1411,Z1411⟩,⟨bk43.1.2.1.2.2.2,(zp false [6,27,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [29,51,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z932,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z932,Z932⟩,⟨Z1610,(zp false [3,6,51] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk109.2.2.1.1.1,(zp false [9,57,63] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z992,(zp true [19,26,38] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1746,(zp false [3,17,57] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨(R Z2485 u80 80),(zp false [17,24,27] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z177,(zb 53 1 (by decide)),Z177,Z177⟩,⟨(R u88 Z1134 88),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2666 120),(zp false [18,30,51] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1312 26),(zp false [3,63] [40] 1 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u120 Z2081 120),(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2916,(zp false [24,51,63] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,38,47] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1468,(zp false [24,63] [46] 0 1 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,51,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3234,(zp false [33,53,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u88 Z1026 88),(zp true [19,38,62] [] 0 0 (by decide)),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1782,(zp false [3,20,53] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 59 3 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨(R u88 Z1175 88),(R (R (zp true [31,35,37] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1967,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z1967,Z1967⟩,⟨Z2731,(zp false [20,27,29] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [37,62] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1333 26),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [27,33,63] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z724,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z724,Z724⟩,⟨Z1509,(zp false [29,63] [46] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.2.1.1.1.1,(zp false [9,18,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3267,(zp false [53,54,63] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,(zb 38 5 (by decide)),Z88,Z88⟩,⟨Z1065,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1065,Z1065⟩,⟨Z1849,(zp false [3,29,39] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 62 4 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1192,(R (R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1192,Z1192⟩,⟨Z2017,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z2017,Z2017⟩,⟨(R Z2808 u56 56),(zp false [20,33,57] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,19,35] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1394,(zp false [17,27] [46] 0 1 (by decide)),Z1394,Z1394⟩,⟨Z2199,(zp false [6,18,57] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨Z3065,(zp false [29,33,39] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,35,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1583,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),Z1583,Z1583⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z148,(m.conC 4 (by decide)),Z148,Z148⟩,⟨Z1101,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1101,Z1101⟩,⟨Z1875,(zp false [3,39,53] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.1,(zp false [18,24,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z343,(R (R (zp true [22,31] [16] 1 0 (by decide)) u32 32) u96 96),Z343,Z343⟩,⟨(R u26 Z1258 26),(zp true [35,38,47] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2054,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z2054,Z2054⟩,⟨(R u120 Z2871 120),(zp false [24,27,51] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z589,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z589,Z589⟩,⟨(R u26 Z1416 26),(zp false [20,39] [40] 1 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.1.2.2.2.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.1,(zp false [29,53,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z941,(R (R (zp true [14,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z941,Z941⟩,⟨Z1614,(zp false [3,9,18] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,18,39] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 25 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z999,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z999,Z999⟩,⟨Z1768,(zp false [3,18,29] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z184,(zb 54 0 (by decide)),Z184,Z184⟩,⟨Z1148,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1148,Z1148⟩,⟨Z1939,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),Z1939,Z1939⟩,⟨Z2681,(zp false [18,39,63] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u96 96) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u26 Z1316 26),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u120 Z2085 120),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨bk113.2.2.2.2.1.2,(zp false [24,57,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1490,(zp false [27,53] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,53,63] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3241,(zp false [39,51,53] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 35 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1030,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1030,Z1030⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2522,(zp false [17,29,54] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u88 Z1179 88),(R (R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1980,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),Z1980,Z1980⟩,⟨Z2754,(zp false [20,27,57] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1365,(zp false [6,63] [40] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,17,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2999,(zp false [27,51,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z761,(zp true [11,26,35] [] 0 0 (by decide)),Z761,Z761⟩,⟨Z1515,(zp false [33,53] [40] 1 0 (by decide)),Z1515,Z1515⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (R (R (zl 63 1 [62,61,59,47,31] (by decide)) u96 96) u124 124) u126 126)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 39 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1076,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1076,Z1076⟩,⟨Z1856,(zp false [3,29,57] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.1.2.2.2.1,(zp false [17,51,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z310,(R (R (zp true [11,31] [16] 1 0 (by decide)) u32 32) u96 96),Z310,Z310⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2032,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z2032,Z2032⟩,⟨(R Z2812 u56 56),(zp false [20,39,63] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,19,47] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1399,(zp false [17,53] [46] 0 1 (by decide)),Z1399,Z1399⟩,⟨Z2204,(zp false [6,20,39] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z3074,(zp false [29,33,57] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1587,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1587,Z1587⟩,⟨(R u109 Z2328 109),(zp false [9,30,63] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 47 3 (by decide)),Z160,Z160⟩,⟨Z1105,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨Z1879,(zp false [3,51,53] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,27,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z348,(R (R (zp true [26,31] [32] 0 1 (by decide)) u32 32) u96 96),Z348,Z348⟩,⟨Z1293,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1293,Z1293⟩,⟨Z2062,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2062,Z2062⟩,⟨(R u120 (R u88 Z2875 88) 120),(zp false [24,29,51] [] 0 0 (by decide)),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z606,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z606,Z606⟩,⟨(R u26 Z1427 26),(zp false [20,57] [40] 1 0 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3169,(zp false [30,33,39] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z960,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z960,Z960⟩,⟨Z1618,(zp false [3,9,57] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,18,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 26 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1009,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1009,Z1009⟩,⟨Z1772,(zp false [3,18,54] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,27,33] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z188,(zb 54 5 (by decide)),Z188,Z188⟩,⟨Z1162,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1162,Z1162⟩,⟨Z1953,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),Z1953,Z1953⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,51,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (zp true [31,62] [32] 0 1 (by decide)) u32 32) u96 96),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1320 26),(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u120 Z2089 120),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2947,(zp false [27,29,53] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R u78 Z703 78),(zp true [11,14,22] [] 0 0 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1497,(zp false [27,63] [46] 0 1 (by decide)),Z1497,Z1497⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,17,27] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3255,(zp false [39,54,57] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u88 Z1034 88),(R (R (zp true [21,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 61 2 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u88 Z1183 88),(R (R (zp true [31,37,41] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1991 u70 70),(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2759,(zp false [20,29,51] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u32 32) u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1385,(zp false [9,33] [40] 1 0 (by decide)),Z1385,Z1385⟩,⟨Z2176,(zp false [6,17,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.1.1,(zp false [27,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [11,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1519,(zp false [51,63] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.2.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 41 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1088,(R (R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1088,Z1088⟩,⟨Z1862,(zp false [3,30,51] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.1.2.1.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z328,(R (R (zp true [14,31] [32] 0 1 (by decide)) u32 32) u96 96),Z328,Z328⟩,⟨(R u88 Z1239 88),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2044,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨(R u120 Z2819 120),(zp false [20,53,57] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,22,28] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1407,(zp false [17,63] [46] 0 1 (by decide)),Z1407,Z1407⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,24,27] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3078,(zp false [29,39,54] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨(R u26 Z894 26),(R (R (zp true [14,19,31] [] 0 0 (by decide)) u32 32) u96 96),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1591,(zp false [3,6,17] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk45.2.2.1.1.2.2,(zp false [9,51,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 48 1 (by decide)),Z164,Z164⟩,⟨Z1115,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1115,Z1115⟩,⟨Z1886,(zp false [3,53,57] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R Z2649 u56 56),(zp false [18,29,30] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z352,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z352,Z352⟩,⟨(R Z1302 u90 90),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2073 u56 56),(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u120 (R u88 Z2882 88) 120),(zp false [24,30,53] [] 0 0 (by decide)),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1447,(zp false [24,27] [46] 0 1 (by decide)),Z1447,Z1447⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,30,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3179,(zp false [30,51,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z971,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z971,Z971⟩,⟨(R Z1622 u96 96),(zp false [3,17,24] [] 0 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,20,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 20 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z988,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u32 32) u96 96),Z988,Z988⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,17,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2482,(zp false [17,20,54] [] 0 0 (by decide)),Z2482,Z2482⟩⟩,⟨⟨Z173,(zb 51 4 (by decide)),Z173,Z173⟩,⟨Z1128,(zp true [26,35,37] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2654 u56 56),(zp false [18,29,54] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [31,38] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u26 Z1309 26),(zp false [3,27] [40] 1 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u120 Z2078 120),(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2887 120),(zp false [24,39,57] [] 0 0 (by decide)),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(zp false [24,57] [40] 1 0 (by decide)),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨Z2242,(zp false [6,39,54] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3211,(zp false [33,39,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u88 Z1021 88),(zp true [19,37,47] [] 0 0 (by decide)),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1779,(zp false [3,20,33] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,27,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z193,(zb 59 1 (by decide)),Z193,Z193⟩,⟨Z1167,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1167,Z1167⟩,⟨Z1964,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [35,62] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1325 26),(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u120 Z2094 120),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u26 Z2965 26),(zp false [27,30,63] [] 0 0 (by decide)),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(zp true [11,19,41] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1503,(zp false [29,57] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,17,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3263,(zp false [51,53,63] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1046,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1046,Z1046⟩,⟨Z1841,(zp false [3,27,63] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z270,(zb 62 1 (by decide)),Z270,Z270⟩,⟨Z1188,(R (R (zp true [31,38,41] [] 0 0 (by decide)) u32 32) u96 96),Z1188,Z1188⟩,⟨Z1996,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),Z1996,Z1996⟩,⟨(R Z2785 u126 126),(zp false [20,30,63] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1391,(zp false [17,24] [40] 1 0 (by decide)),Z1391,Z1391⟩,⟨Z2196,(zp false [6,17,63] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨(R Z3047 u124 124),(zp false [29,30,51] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u78 Z1553 78),(zp false [57,63] [40] 1 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk109.2.1.1.1.2,(zp false [9,27,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 42 3 (by decide)),Z139,Z139⟩,⟨Z1094,(zp true [22,38,47] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1870,(zp false [3,33,57] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk49.2.1.1.1.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z335,(R (R (zp true [21,31] [16] 1 0 (by decide)) u32 32) u96 96),Z335,Z335⟩,⟨Z1254,(zp true [35,37,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2050,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨Z2839,(zp false [24,27,30] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1412,(zp false [20,27] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,27,53] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [29,51,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1611,(zp false [3,6,54] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 22 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z993,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z993,Z993⟩,⟨Z1754,(zp false [3,17,63] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R Z2486 u80 80),(zp false [17,24,29] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z178,(zb 53 2 (by decide)),Z178,Z178⟩,⟨(R u88 Z1136 88),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2667 120),(zp false [18,33,63] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z366,(R (R (zp true [31,47] [16] 1 0 (by decide)) u32 32) u96 96),Z366,Z366⟩,⟨(R u26 Z1313 26),(zp false [3,63] [46] 0 1 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2082,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨bk113.2.2.2.1.2.2,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1471,(zp false [27,29] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.1.1,(zp false [6,51,54] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3235,(zp false [33,54,57] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 33 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u88 Z1027 88),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1784,(zp false [3,20,57] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 59 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u88 Z1176 88),(R (R (zp true [31,35,38] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1969,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1969,Z1969⟩,⟨Z2734,(zp false [20,27,33] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z455,(zp true [41,47] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1360,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [6,9,27] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [27,39,53] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u16 Z727 16),(zp true [11,22,38] [] 0 0 (by decide)),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1510,(zp false [29,63] [46] 0 1 (by decide)),Z1510,Z1510⟩,⟨bk45.1.2.2.1.2.2,(zp false [9,20,27] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3270,(zp false [53,57,63] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 39 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1067,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u32 32) u96 96),Z1067,Z1067⟩,⟨Z1850,(zp false [3,29,51] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z300,(R (R (zp true [7,31] [16] 1 0 (by decide)) u32 32) u96 96),Z300,Z300⟩,⟨Z1193,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u32 32) u96 96),Z1193,Z1193⟩,⟨Z2018,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2018,Z2018⟩,⟨(R Z2809 u56 56),(zp false [20,33,63] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,19,37] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1395,(zp false [17,29] [40] 1 0 (by decide)),Z1395,Z1395⟩,⟨Z2201,(zp false [6,18,63] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3067,(zp false [29,33,51] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,35,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1584,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1584,Z1584⟩,⟨bk109.1.2.1.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z154,(zb 47 0 (by decide)),Z154,Z154⟩,⟨Z1102,(zp true [22,47,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1876,(zp false [3,39,54] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.1,(zp false [18,24,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z344,(R (R (zp true [22,31] [32] 0 1 (by decide)) u32 32) u96 96),Z344,Z344⟩,⟨Z1273,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1273,Z1273⟩,⟨Z2056,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2056,Z2056⟩,⟨(R u120 Z2872 120),(zp false [24,27,53] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z593,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z593,Z593⟩,⟨(R u26 Z1417 26),(zp false [20,51] [40] 1 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,29,33] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [29,53,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z957,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z957,Z957⟩,⟨Z1615,(zp false [3,9,24] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,18,51] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 26 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1003,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1003,Z1003⟩,⟨Z1769,(zp false [3,18,39] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R u49 Z2505 49),(zp false [17,24,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,(zb 54 1 (by decide)),Z185,Z185⟩,⟨Z1159,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1159,Z1159⟩,⟨Z1943,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,51,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z386,(R (R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u96 96) u126 126),Z386,Z386⟩,⟨(R u26 Z1317 26),(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2086,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),Z2086,Z2086⟩,⟨bk113.2.2.2.2.2.2,(zp false [27,29,33] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1493,(zp false [27,57] [40] 1 0 (by decide)),Z1493,Z1493⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,54,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3244,(zp false [39,51,54] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 35 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1031,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1031,Z1031⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,24,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 61 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u88 Z1180 88),(R (R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1981,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,⟨(R Z2755 u56 56),(zp false [20,27,63] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u26 Z479 26),(zp true [7,11,14] [] 0 0 (by decide)),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1368,(zp false [9,18] [40] 1 0 (by decide)),Z1368,Z1368⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,17,27] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.2.1.2,(zp false [27,51,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z764,(zp true [11,26,37] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1516,(zp false [33,57] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨(R u45 Z2312 45),(zp false [9,24,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1077,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1077,Z1077⟩,⟨Z1857,(zp false [3,29,63] [] 0 0 (by decide)),Z1857,Z1857⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,51,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z320,(R (R (zp true [11,31] [32] 0 1 (by decide)) u32 32) u96 96),Z320,Z320⟩,⟨(R u88 Z1233 88),(R (R (zp true [31,41,62] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2035,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2035,Z2035⟩,⟨(R u120 Z2815 120),(zp false [20,51,53] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,19,62] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1400,(zp false [17,57] [40] 1 0 (by decide)),Z1400,Z1400⟩,⟨Z2205,(zp false [6,20,51] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3075,(zp false [29,33,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1588,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z1588,Z1588⟩,⟨Z2329,(zp false [9,33,63] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 47 4 (by decide)),Z161,Z161⟩,⟨Z1112,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z1112,Z1112⟩,⟨Z1882,(zp false [3,51,54] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2626,(zp false [18,27,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z349,(R (R (zp true [28,31] [16] 1 0 (by decide)) u32 32) u96 96),Z349,Z349⟩,⟨Z1296,(zp true [38,41,47] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2064,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z2064,Z2064⟩,⟨(R u120 (R u88 Z2876 88) 120),(zp false [24,29,53] [] 0 0 (by decide)),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z607,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z607,Z607⟩,⟨(R u26 Z1428 26),(zp false [20,63] [40] 1 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3171,(zp false [30,33,51] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z962,(R (R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z962,Z962⟩,⟨(R Z1619 u96 96),(zp false [3,9,63] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,18,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 28 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u88 Z1016 88),(zp true [19,35,37] [] 0 0 (by decide)),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1774,(zp false [3,18,57] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z189,(m.conC 9 (by decide)),Z189,Z189⟩,⟨Z1163,(R (R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1163,Z1163⟩,⟨Z1955,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,53,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z406,(zp true [35,37] [16] 0 0 (by decide)),Z406,Z406⟩,⟨(R u26 Z1321 26),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2090,(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),Z2090,Z2090⟩,⟨(R u26 Z2950 26),(zp false [27,29,54] [] 0 0 (by decide)),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [11,14,31] [] 0 0 (by decide)) u32 32) u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1498,(zp false [29,33] [40] 1 0 (by decide)),Z1498,Z1498⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3258,(zp false [39,54,63] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1039,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1039,Z1039⟩,⟨Z1833,(zp false [3,27,39] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.1.2.2.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z251,(zb 61 4 (by decide)),Z251,Z251⟩,⟨(R u88 Z1184 88),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1992 u70 70),(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2763 120),(zp false [20,29,53] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,11,41] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1387,(zp false [9,51] [40] 1 0 (by decide)),Z1387,Z1387⟩,⟨Z2177,(zp false [6,17,51] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.1.2.2.2,(zp false [27,53,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u26 Z1524 26),(zp false [51,63] [46] 0 1 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk109.2.1.1.1.1,(zp false [9,27,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1089,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1089,Z1089⟩,⟨Z1863,(zp false [3,30,63] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2574,(zp false [17,54,63] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z330,(zp true [14,47] [32] 0 1 (by decide)),Z330,Z330⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u96 96) u124 124) u126 126),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2046,(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),Z2046,Z2046⟩,⟨(R u120 Z2821 120),(zp false [20,53,63] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1408,(zp false [18,20] [40] 1 0 (by decide)),Z1408,Z1408⟩,⟨bk43.2.1.1.1.1,(zp false [6,24,30] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3105,(zp false [29,39,57] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z906,(zp true [14,19,38] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1592,(zp false [3,6,18] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk45.2.1.2.2.1,(zp false [9,51,63] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 48 4 (by decide)),Z165,Z165⟩,⟨(R u88 Z1122 88),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1887,(zp false [3,53,63] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2650 u56 56),(zp false [18,29,33] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z353,(R (R (zp true [31,35] [16] 1 0 (by decide)) u32 32) u96 96),Z353,Z353⟩,⟨(R Z1304 u90 90),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2074 u56 56),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 Z2883 120),(zp false [24,30,57] [] 0 0 (by decide)),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u32 32) u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1460 u90 90) u96 96),(zp false [24,29] [40] 1 0 (by decide)),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,30,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3180,(zp false [30,53,57] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z983,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z983,Z983⟩,⟨(R Z1623 u96 96),(zp false [3,17,27] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,20,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z989,(zp true [19,22,38] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1731,(zp false [3,17,53] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2483 u80 80),(zp false [17,20,57] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z175,(zb 51 5 (by decide)),Z175,Z175⟩,⟨Z1130,(zp true [26,37,38] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2660 120),(zp false [18,29,57] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z360,(R (R (zp true [31,41] [16] 1 0 (by decide)) u32 32) u96 96),Z360,Z360⟩,⟨(R u26 Z1310 26),(zp false [3,39] [40] 1 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2079,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z2079,Z2079⟩,⟨Z2893,(zp false [24,39,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z639 u14 14),(zp true [7,37,38] [] 0 0 (by decide)),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1466,(zp false [24,57] [46] 0 1 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,39,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3220,(zp false [33,51,63] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 11 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1022 88),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1780,(zp false [3,20,39] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.1.1,(zp false [17,27,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z194,(zb 59 2 (by decide)),Z194,Z194⟩,⟨Z1168,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z1168,Z1168⟩,⟨Z1965,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z1965,Z1965⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,24,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [37,38] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1326 26),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u120 Z2095 120),(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [27,33,53] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(zp true [11,19,47] [] 0 0 (by decide)),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1506,(zp false [29,63] [40] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.2.2.2.2,(zp false [9,18,27] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3264,(zp false [51,54,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 38 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1063,(zp true [21,35,37] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1843,(zp false [3,29,30] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z271 u14 14),(zb 62 2 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1190,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u96 96),Z1190,Z1190⟩,⟨Z2006,(R (zp false [5,18,63] [] 0 0 (by decide)) u70 70),Z2006,Z2006⟩,⟨Z2787,(zp false [20,33,39] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,19,22] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1392,(zp false [17,24] [46] 0 1 (by decide)),Z1392,Z1392⟩,⟨Z2197,(zp false [6,18,29] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3057,(zp false [29,30,53] [] 0 0 (by decide)),Z3057,Z3057⟩⟩,⟨⟨(R u16 Z786 16),(R (R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(zp false [57,63] [46] 0 1 (by decide)),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,27,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 44 0 (by decide)),Z141,Z141⟩,⟨Z1095,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1095,Z1095⟩,⟨Z1873,(zp false [3,33,63] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.2.1.2.2,(zp false [18,24,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z340,(R (R (zp true [21,31] [32] 0 1 (by decide)) u32 32) u96 96),Z340,Z340⟩,⟨(R u26 Z1255 26),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2051,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z2051,Z2051⟩,⟨(R u120 Z2868 120),(zp false [24,27,33] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z579,(zp true [7,26,35] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1413,(zp false [20,29] [40] 1 0 (by decide)),Z1413,Z1413⟩,⟨(R u43 Z2225 43),(zp false [6,27,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.2.2.2.2,(zp false [29,51,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z934 u90 90),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u32 32) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1612,(zp false [3,6,57] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [17,18,27] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 24 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z997,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z997,Z997⟩,⟨Z1755,(zp false [3,18,24] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,24,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z181,(zb 53 4 (by decide)),Z181,Z181⟩,⟨Z1139,(zp true [26,47,62] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2673 120),(zp false [18,39,51] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u96 96),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1314 26),(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u120 Z2083 120),(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk113.2.2.2.2.1.1,(zp false [24,53,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1477,(zp false [27,33] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3236,(zp false [33,54,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u88 Z1028 88),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,20,63] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 59 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u88 Z1177 88),(R (R (zp true [31,35,41] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1970,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z1970,Z1970⟩,⟨Z2743,(zp false [20,27,51] [] 0 0 (by decide)),Z2743,Z2743⟩⟩,⟨⟨Z459,(zp true [41,62] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1361,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),Z1361,Z1361⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,9,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [27,39,57] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1513,(zp false [33,39] [40] 1 0 (by decide)),Z1513,Z1513⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,20,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3276,(zp false [54,57,63] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 39 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1068,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1068,Z1068⟩,⟨Z1852,(zp false [3,29,53] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z308,(R (R (zp true [7,31] [32] 0 0 (by decide)) u32 32) u96 96),Z308,Z308⟩,⟨(R u88 Z1228 88),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2020,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2020,Z2020⟩,⟨(R Z2810 u56 56),(zp false [20,39,51] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,19,38] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1397,(zp false [17,29] [46] 0 1 (by decide)),Z1397,Z1397⟩,⟨Z2202,(zp false [6,20,27] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z3070,(zp false [29,33,53] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,41,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1585,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1585,Z1585⟩,⟨bk109.1.2.1.1.2,(zp false [9,29,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 47 1 (by decide)),Z158,Z158⟩,⟨Z1103,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u96 96),Z1103,Z1103⟩,⟨Z1877,(zp false [3,39,57] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,24,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z346,(zp true [22,37] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1280,(zp true [37,38,47] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2058,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2058,Z2058⟩,⟨(R u120 (R u88 Z2873 88) 120),(zp false [24,27,57] [] 0 0 (by decide)),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z599,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u32 32) u96 96),Z599,Z599⟩,⟨Z1422,(zp false [20,53] [40] 1 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.1.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [29,54,63] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z958,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z958,Z958⟩,⟨Z1616,(zp false [3,9,29] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,18,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 26 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1004,(R (R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1004,Z1004⟩,⟨Z1770,(zp false [3,18,51] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.1.1.2.1,(zp false [17,27,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z186,(zb 54 2 (by decide)),Z186,Z186⟩,⟨Z1160,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u96 96),Z1160,Z1160⟩,⟨Z1944,(R (zp false [5,6,57] [] 0 0 (by decide)) u70 70),Z1944,Z1944⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,51,54] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u88 Z389 88),(R (R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u96 96) u126 126),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u26 Z1318 26),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u120 Z2087 120),(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2942,(zp false [27,29,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1494,(zp false [27,57] [46] 0 1 (by decide)),Z1494,Z1494⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,57,63] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3250,(zp false [39,51,63] [] 0 0 (by decide)),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 35 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u88 Z1032 88),(R (R (zp true [21,31,35] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.1,(zp false [17,29,63] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 61 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u88 Z1181 88),(R (R (zp true [31,35,62] [] 0 0 (by decide)) u32 32) u96 96),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1986,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z1986,Z1986⟩,⟨(R Z2756 u56 56),(zp false [20,29,30] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,11,19] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1371,(zp false [9,20] [40] 1 0 (by decide)),Z1371,Z1371⟩,⟨Z2155,(zp false [6,17,29] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨bk43.2.2.2.1.2.1,(zp false [27,51,63] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z767,(zp true [11,26,47] [] 0 0 (by decide)),Z767,Z767⟩,⟨Z1517,(zp false [33,63] [40] 1 0 (by decide)),Z1517,Z1517⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,24,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1082,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u32 32) u96 96),Z1082,Z1082⟩,⟨Z1858,(zp false [3,30,33] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.1.1.1,(zp false [17,53,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z321,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z321,Z321⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z2038,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),Z2038,Z2038⟩,⟨(R u120 Z2816 120),(zp false [20,51,54] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u32 32) u96 96),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1401,(zp false [17,57] [46] 0 1 (by decide)),Z1401,Z1401⟩,⟨Z2206,(zp false [6,20,53] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z3076,(zp false [29,39,51] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1589,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),Z1589,Z1589⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z162,(m.conC 10 (by decide)),Z162,Z162⟩,⟨Z1113,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u32 32) u96 96),Z1113,Z1113⟩,⟨Z1884,(zp false [3,51,57] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2628,(zp false [18,27,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z350,(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u96 96),Z350,Z350⟩,⟨Z1299,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z1299,Z1299⟩,⟨Z2067,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2067,Z2067⟩,⟨(R u120 (R u88 Z2879 88) 120),(zp false [24,29,57] [] 0 0 (by decide)),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z611,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z611,Z611⟩,⟨(R u26 Z1429 26),(zp false [20,63] [46] 0 1 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.1.2.2.1.1,(zp false [6,29,63] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3173,(zp false [30,39,51] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z967,(R (R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z967,Z967⟩,⟨(R Z1620 u96 96),(zp false [3,17,18] [] 0 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,20,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 28 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1017,(zp true [19,35,38] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1775,(zp false [3,18,63] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z190,(zb 56 1 (by decide)),Z190,Z190⟩,⟨Z1164,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u96 96) u126 126),Z1164,Z1164⟩,⟨Z1956,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),Z1956,Z1956⟩,⟨bk113.2.2.1.1.1,(zp false [18,54,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,37] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u26 Z1322 26),(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u120 Z2091 120),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2958,(zp false [27,29,57] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(zp true [11,14,38] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1499,(zp false [29,51] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨bk107.2.1.2.1.1,(zp false [9,17,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3260,(zp false [39,57,63] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1042,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u32 32) u96 96),Z1042,Z1042⟩,⟨Z1837,(zp false [3,27,51] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,33,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z263,(zb 61 5 (by decide)),Z263,Z263⟩,⟨Z1185,(R (R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),Z1185,Z1185⟩,⟨(R Z1993 u70 70),(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2772 120),(zp false [20,29,54] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,14,19] [] 0 0 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1388,(zp false [9,53] [40] 1 0 (by decide)),Z1388,Z1388⟩,⟨Z2178,(zp false [6,17,53] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.2.2.2,(zp false [27,54,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [11,31,38] [] 0 0 (by decide)) u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1526 26),(zp false [53,57] [40] 1 0 (by decide)),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨bk109.1.2.2.1.2,(zp false [9,27,30] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 41 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1090,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u32 32) u96 96),Z1090,Z1090⟩,⟨Z1864,(zp false [3,33,39] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2575,(zp false [17,57,63] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z331,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z331,Z331⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2047,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2047,Z2047⟩,⟨(R u120 Z2822 120),(zp false [20,54,63] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z559,(zp true [7,22,37] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1409,(zp false [18,29] [40] 1 0 (by decide)),Z1409,Z1409⟩,⟨bk43.1.2.2.1.2.2,(zp false [6,24,57] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [29,39,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z930 u90 90),(zp true [14,19,47] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1598,(zp false [3,6,29] [] 0 0 (by decide)),Z1598,Z1598⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 6 5 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 51 0 (by decide)),Z166,Z166⟩,⟨(R u88 Z1123 88),(R (R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u96 96) u124 124),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1888,(zp false [3,54,63] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2651 u56 56),(zp false [18,29,39] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z354,(R (R (zp true [31,35] [32] 0 1 (by decide)) u32 32) u96 96),Z354,Z354⟩,⟨(R Z1305 u90 90),(zp false [3,9] [40] 1 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2075 u56 56),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 (R u88 Z2884 88) 120),(zp false [24,30,63] [] 0 0 (by decide)),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z615,(zp true [7,35,37] [] 0 0 (by decide)),Z615,Z615⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(zp false [24,33] [40] 1 0 (by decide)),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,33,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3181,(zp false [30,53,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z984,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z984,Z984⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,17,29] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2435,(zp false [17,20,39] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 18 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
