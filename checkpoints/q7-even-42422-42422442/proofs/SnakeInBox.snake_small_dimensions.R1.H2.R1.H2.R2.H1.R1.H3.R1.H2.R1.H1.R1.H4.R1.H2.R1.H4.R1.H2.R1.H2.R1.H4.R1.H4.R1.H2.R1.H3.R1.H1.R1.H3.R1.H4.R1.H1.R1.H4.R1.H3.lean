import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s15537 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112161729544268) (lf 155653) (lf 155653)) (lf 12819259563) (lf 68727329169461) (lf 927848738507571264)) (node (node (lf 13892837519) (lf 918839882737614912) (lf 13892837519) (lf 13892837519)) (lf 13893214411) (lf 3383707) (lf 7084360451406527102992)) (node (node (lf 1368227) (lf 8781587005880947834894) (lf 1368227) (lf 1368227)) (lf 2056413) (lf 3318163) (lf 100062001020952)) (node (lf 1581229) (lf 13282160193960349040680) (lf 113262784528408) (lf 9372026940224896368670))) (node (node (node (lf 4630585349) (lf 819754093865517108) (lf 4630585349) (lf 4630585349)) (lf 1432179870104207390) (lf 8523849851) (lf 112163273048140)) (node (node (lf 3556974613) (lf 1080976068271833164) (lf 3556974613) (lf 3556974613)) (lf 100949364644900102929465414) (lf 3195173) (lf 9298023783451228373008)) (node (node (lf 88859811120682653817520134) (lf 855777398426681386) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16980353229) (lf 3195245) (lf 138546787287064)) (node (lf 12282405043) (lf 13429788191944845590604) (lf 89620801552414) (lf 9371756729744811786280))) (node (node (node (lf 40133852274697) (lf 1144013269855010868) (lf 40133852274697) (lf 40133852274697)) (lf 12819292319) (lf 1153060609606975708) (lf 1135039060579942512)) (node (node (lf 1261038683667218452) (lf 17181179987) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 62128917192781) (lf 3277113) (lf 1134993975837704216)) (node (node (lf 1342130965958639626) (lf 1153035866970128452) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1925349) (lf 3359103) (lf 918828892587393054)) (node (lf 7852171285) (lf 9298240007367613317292) (lf 105564659540032) (lf 9298239969427482083368))) (node (node (node (lf 112711552868493) (lf 9298086854736732602422) (lf 112711552868493) (lf 112711552868493)) (lf 97926681079912863791333380) (lf 17249067201) (lf 711647911599128592)) (node (node (lf 10551960982613777367054) (lf 8560226073697495678984) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12544308438262509879364) (lf 3408201) (lf 138550008840216)) (node (lf 1958059) (lf 7852564517) (lf 1080971122617221136) (lf 8855256897381701435422)) (node (lf 34638307680295) (lf 9372026984762366017742) (lf 107214463991860) (lf 100067101638710)))) (node (node (node (node (lf 1106053) (lf 11543511124) (lf 1106053) (lf 1106053)) (lf 137451705548954) (lf 16443662517) (lf 1080971125838446656)) (node (node (lf 44531361898509) (lf 8855365002464456196160) (lf 44531361898509) (lf 44531361898509)) (lf 59929625468997) (lf 3408153) (lf 8855247882485865283600)) (node (node (lf 10773348927599102173218) (lf 855771900063236116) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 2056347) (lf 3473761) (lf 105557948629016)) (node (lf 1384593) (lf 16175145129) (lf 138551552344088) (lf 864785697729937448))) (node (node (node (lf 4630683653) (lf 864790089333997620) (lf 4630683653) (lf 4630683653)) (lf 17114341567) (lf 16980599027) (lf 113262784577614)) (node (node (lf 5704687637) (lf 138546787385428) (lf 5704687637) (lf 5704687637)) (lf 130855844045002) (lf 3227943) (lf 1134986279256752144)) (node (node (lf 15503646887) (lf 17181179960) (lf 15503646887) (lf 15503646887)) (lf 778271) (lf 3457393) (lf 139646433230872)) (node (lf 3825639475) (lf 139104127639725) (lf 1134993975837745182) (lf 7527136365566029725736))) (node (node (node (lf 92368171745412) (lf 9298239976024551850036) (lf 92368171745412) (lf 92368171745412)) (lf 4362592313) (lf 2089087) (lf 94567663861776)) (node (node (lf 253979) (lf 720657313366704136) (lf 253979) (lf 253979)) (lf 53331750363153) (lf 3211583) (lf 92364614205464)) (node (lf 1925291) (lf 1990851) (lf 3539327) (lf 1135001674701570078)) (node (lf 134702322458773) (lf 69826572574799) (lf 13087637588) (lf 98967589814324))) (node (node (node (lf 918828891648401546) (lf 1144014369366638646) (lf 918828891648401546) (lf 918828891648401546)) (lf 125357547602052) (lf 17248952513) (lf 7084306408210998558736)) (node (node (lf 104464276209806) (lf 1153035862943596552) (lf 104464276209806) (lf 104464276209806)) (lf 974919) (lf 3359055) (lf 98960878764056)) (node (lf 1564815) (lf 15638241477) (lf 11544059928) (lf 864777995511398430)) (node (lf 12752183474) (lf 1657386792527921232) (lf 878307492667850806) (lf 105564659580992)))) (node (node (node (node (lf 1597573) (lf 131952938975328) (lf 1597573) (lf 1597573)) (lf 1024065) (lf 16443547829) (lf 113262784528456)) (node (node (lf 1225023080250834952) (lf 1080969471202164800) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 100344827939109294114947084) (lf 3522845) (lf 819734302656217104)) (node (node (lf 99517413499013) (lf 140748226986004) (lf 99517413499013) (lf 99517413499013)) (lf 8389402717) (lf 3162467) (lf 1080969471201902616)) (node (lf 1974417) (lf 8255299691) (lf 878300893987373086) (lf 94569274966056))) (node (node (node (lf 11074183301) (lf 8855301945472603127860) (lf 11074183301) (lf 11074183301)) (lf 17114341567) (lf 17114816747) (lf 10939531348)) (node (node (lf 12080816260) (lf 1144052852273938516) (lf 12080816260) (lf 12080816260)) (lf 44535523156041) (lf 3244331) (lf 756691601501437976)) (node (node (lf 57728185999397) (lf 1071971071261786192) (lf 57728185999397) (lf 57728185999397)) (lf 193520556818512) (lf 3195253) (lf 774711505487986718)) (node (lf 3825639461) (lf 132507057627309) (lf 107213658587176) (lf 8855301938875533361192))) (node (node (node (lf 2885787659) (lf 864791190456238134) (lf 2885787659) (lf 2885787659)) (lf 140750441922720) (lf 14093884494345342271550) (lf 79170474541072)) (node (node (lf 1302683) (lf 140748226887688) (lf 1302683) (lf 1302683)) (lf 114912858316945) (lf 3440961) (lf 100067101294616)) (node (lf 130303739125925) (lf 7315726437) (lf 878288798419763216) (lf 810734799982854174)) (node (lf 134152566636692) (lf 140203907735787) (lf 138550009159804) (lf 98967590010932))) (node (node (node (lf 17043571204103) (lf 9298239977124063477814) (lf 17043571204103) (lf 17043571204103)) (lf 57729259987013) (lf 3219847) (lf 94567664254992)) (node (node (lf 12886220958) (lf 1153012773467504652) (lf 12886220958) (lf 12886220958)) (lf 761931) (lf 3391829) (lf 98962489376792)) (node (lf 11476983951) (lf 16443547813) (lf 107214463729688) (lf 918821191039942686)) (node (lf 35737953558569) (lf 8255348851) (lf 107214598209590) (lf 1080969475228827712)))) (node (node (node (node (lf 1335443) (lf 1144046258291196016) (lf 1335443) (lf 1335443)) (lf 35738356211743) (lf 8523800631) (lf 138551552344136)) (node (node (lf 3422724115) (lf 9372026958916594040896) (lf 3422724115) (lf 3422724115)) (lf 8707800064226900869260) (lf 3473695) (lf 864770298124697616)) (node (node (lf 8412526040113556504708) (lf 140747420925972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 761941) (lf 3211625) (lf 112155823800344)) (node (lf 16174817425) (lf 9224444023324234301610) (lf 878307491057238046) (lf 1144008874627416104))) (node (node (node (lf 1122313) (lf 9298086853637220974644) (lf 1122313) (lf 1122313)) (lf 17114325175) (lf 8389566573) (lf 139651063988308)) (node (node (lf 3691192343) (lf 9372081028500401651824) (lf 3691192343) (lf 3691192343)) (lf 62128917192783) (lf 3227955) (lf 864777994168942616)) (node (node (lf 15637749925) (lf 1153052357497307172) (lf 15637749925) (lf 15637749925)) (lf 876647) (lf 3187075) (lf 810742501530304542)) (node (lf 64325255864357) (lf 9298240007368016167116) (lf 1135014319756378152) (lf 92365419872296))) (node (node (node (lf 1155085) (lf 918834385179476022) (lf 1155085) (lf 1155085)) (lf 1663171) (lf 140754603065534) (lf 774706006990241808)) (node (node (lf 1302559) (lf 7674647250169005228040) (lf 1302559) (lf 1302559)) (lf 1080978823360118928) (lf 3178821) (lf 113261241024536)) (node (lf 1062944631225090188) (lf 7852630117) (lf 878307490117713936) (lf 7084369466302363254814)) (node (lf 34638441930791) (lf 16175194319) (lf 864790095440904244) (lf 864791195556511798))) (node (node (node (lf 10671497359) (lf 105558754000960) (lf 10671497359) (lf 10671497359)) (lf 12101532526851584983048) (lf 3293443) (lf 1080958478233501712)) (node (node (lf 319523) (lf 1153035863212032012) (lf 319523) (lf 319523)) (lf 614427) (lf 3359063) (lf 864791188308672536)) (node (lf 16040419471) (lf 6912794663) (lf 105564055535640) (lf 1144001175227105310)) (node (lf 35737953542169) (lf 137455330025650) (lf 1135014320695902262) (lf 131952938975304))))) (node (node (node (node (node (lf 90119) (lf 113261241073742) (lf 90119) (lf 90119)) (lf 104465551409306) (lf 13724936101522781798452) (lf 105564055699520)) (node (node (lf 7600770206283894702214) (lf 918839883542921280) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15772262603) (lf 3375377) (lf 7600869285471334072336)) (node (node (lf 1400995) (lf 1153035863346249742) (lf 1400995) (lf 1400995)) (lf 1810587) (lf 3375457) (lf 1080963973643681816)) (node (lf 1417361) (lf 13282128667113555558440) (lf 13086916632) (lf 9372080983420424912926))) (node (node (node (lf 2483134469) (lf 819754094670823476) (lf 2483134469) (lf 2483134469)) (lf 12953575607) (lf 8523833459) (lf 1080976073842098252)) (node (node (lf 5704458261) (lf 1135019264605585484) (lf 5704458261) (lf 5704458261)) (lf 100948774286038799349235726) (lf 3227941) (lf 9371810759746200797200)) (node (node (lf 10847144912192639614982) (lf 140748898172970) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 794719) (lf 3162479) (lf 139646433132568)) (node (lf 133602945179827) (lf 139104396091627) (lf 107212987596830) (lf 7084369471799921393704))) (node (node (node (lf 40134926016521) (lf 1080962874132398132) (lf 40134926016521) (lf 40134926016521)) (lf 17114325175) (lf 1153060609606910172) (lf 1144046259834699888)) (node (node (lf 1261038683667218440) (lf 140753461166163) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 53331750395921) (lf 3326265) (lf 1144001175226662936)) (node (node (lf 1342130965958639626) (lf 1153051260938453072) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1876163) (lf 3383707) (lf 94568603877406)) (node (lf 64324987297813) (lf 1957999) (lf 11543314467) (lf 9372080988917983051816))) (node (node (node (lf 112711552835717) (lf 100062001266742) (lf 112711552835717) (lf 112711552835717)) (lf 97926681115943859833552900) (lf 17249050865) (lf 711647912404434960)) (node (node (lf 104464343359642) (lf 8707800026287440527368) (lf 104464343359642) (lf 104464343359642)) (lf 12544200348022960848916) (lf 3424585) (lf 139649520484376)) (node (lf 1564839) (lf 6778560549) (lf 1135014318145765392) (lf 9297978755151535980574)) (node (lf 93696104730989123407855638) (lf 1974385) (lf 107214464090164) (lf 1080963977670688822)))) (node (node (node (node (lf 1138821) (lf 131952938975316) (lf 1138821) (lf 1138821)) (lf 137450900242586) (lf 139104664576181) (lf 1135012670153392192)) (node (node (lf 10035389073414974177288) (lf 1080969471202066496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 59928551661581) (lf 3424537) (lf 9297969740255699828752)) (node (node (lf 10773348921001831055364) (lf 936836693356052500) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 137453719077018) (lf 3490145) (lf 927847081589604376)) (node (lf 1974441) (lf 1080992019110461608) (lf 139651063988248) (lf 94569274867752))) (node (node (node (lf 4630814725) (lf 7600923348458071916596) (lf 4630814725) (lf 4630814725)) (lf 106115691372703) (lf 16980599019) (lf 113262784675918)) (node (node (lf 10000416900) (lf 139646433230932) (lf 10000416900) (lf 10000416900)) (lf 114363102478478) (lf 3260711) (lf 1143993478645710864)) (node (node (lf 1384489) (lf 1071961175657136190) (lf 1384489) (lf 1384489)) (lf 1585320401457348688) (lf 3482023) (lf 1135039055815114776)) (node (lf 31339638579237) (lf 139104396091621) (lf 1134993975838007326) (lf 7600923341861002149928))) (node (node (node (lf 92368641532038) (lf 9372080995515052818484) (lf 92368641532038) (lf 92368641532038)) (lf 175926223028280) (lf 14093884496544902529118) (lf 810727101253746704)) (node (node (lf 221203) (lf 7674512142180183867400) (lf 221203) (lf 221203)) (lf 62127843385361) (lf 3244351) (lf 92365419511832)) (node (lf 11611234469) (lf 1597603) (lf 112163272884259) (lf 1144008873956327454)) (node (lf 99517749035156) (lf 69826438324303) (lf 11544060000) (lf 918833291573428276))) (node (node (node (lf 918828891648401540) (lf 1080963973644025910) (lf 918828891648401540) (lf 918828891648401540)) (lf 1026932878448541828) (lf 1157564759124345024) (lf 810742500590780432)) (node (node (lf 106113677910161) (lf 720657313635139596) (lf 106113677910161) (lf 106113677910161)) (lf 581655) (lf 3440975) (lf 918833285130780696)) (node (lf 1958079) (lf 15638241445) (lf 13087637528) (lf 864777996316704798)) (node (lf 12282380454) (lf 132507192107241) (lf 107214598111286) (lf 927847087897952320)))) (node (node (node (node (lf 1597575) (lf 138550008840288) (lf 1597575) (lf 1597575)) (lf 1024053) (lf 139104664461493) (lf 13086916680)) (node (node (lf 114909770817679) (lf 1135012667535917120) (lf 114909770817679) (lf 114909770817679)) (lf 100344827939109294114897932) (lf 3359007) (lf 819734303461523472)) (node (node (lf 6641602578041397330052) (lf 1153011674492731412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 794717) (lf 3195235) (lf 1135012667535654936)) (node (lf 16174817453) (lf 7449960491) (lf 819744752982736926) (lf 94569275064360))) (node (node (node (lf 13221798021) (lf 9371810779537410097204) (lf 13221798021) (lf 13221798021)) (lf 140200686117023) (lf 2089211) (lf 13087014996)) (node (node (lf 1677910035) (lf 1135039055815114848) (lf 1677910035) (lf 1677910035)) (lf 53331750412365) (lf 3260715) (lf 94568603435032)) (node (node (lf 11342766245) (lf 140751448309840) (lf 11342766245) (lf 11342766245)) (lf 843877) (lf 3277173) (lf 6715371534432717832222)) (node (lf 3825639445) (lf 139104127590605) (lf 918841537642201128) (lf 9371810772940340330536))) (node (node (node (lf 5033271307) (lf 8855301946572114755638) (lf 5033271307) (lf 5033271307)) (lf 1597507) (lf 115457101795695841518534718) (lf 79171279847440)) (node (node (lf 1269907) (lf 7674584199774221926408) (lf 1269907) (lf 1269907)) (lf 132505178595473) (lf 3506497) (lf 105564659515416)) (node (lf 11611185293) (lf 7852597349) (lf 107213927612432) (lf 810734800788160542)) (node (lf 1499191) (lf 140203907735783) (lf 138551552737404) (lf 1080962878159061044))) (node (node (node (lf 43432789811215) (lf 9372026953419035902006) (lf 43432789811215) (lf 43432789811215)) (lf 40136939708425) (lf 3227907) (lf 927836090902626320)) (node (node (lf 105563922088080) (lf 140746884055052) (lf 105563922088080) (lf 105563922088080)) (lf 1007709) (lf 3424597) (lf 1080962874132037656)) (node (lf 16040419495) (lf 15369543845) (lf 100059182293016) (lf 86867861733406)) (node (lf 35737953558553) (lf 7852679219) (lf 107214598307894) (lf 1135012670757371968)))) (node (node (node (node (lf 1597587) (lf 1144052855360962684) (lf 1597587) (lf 1597587)) (lf 69823350956087) (lf 17248985321) (lf 139651063988296)) (node (node (lf 10403094675) (lf 131948912214088) (lf 10403094675) (lf 10403094675)) (lf 8707854107422429315212) (lf 3490079) (lf 864770298930003984)) (node (node (lf 10846928731713944436742) (lf 1153052356423565332) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 8389369933) (lf 3260777) (lf 1135020364117164056)) (node (lf 11289650596080848748562) (lf 1941613) (lf 107212987498526) (lf 7084360464600666636328))) (node (node (node (lf 13745036271623) (lf 98962489638964) (lf 13745036271623) (lf 13745036271623)) (lf 1564831) (lf 14020088513050675347548) (lf 131954482479200)) (node (node (lf 2080563219) (lf 936823494854443016) (lf 2080563219) (lf 2080563219)) (lf 53331750412305) (lf 3277107) (lf 86867055984664)) (node (node (lf 1400875) (lf 1153029269497610302) (lf 1400875) (lf 1400875)) (lf 942183) (lf 3219847) (lf 819749700785061918)) (node (lf 64325255864341) (lf 9298240007368016167084) (lf 100067101294627) (lf 1080956277062533160))) (node (node (node (lf 1140957195) (lf 918834385984782390) (lf 1140957195) (lf 1140957195)) (lf 1613893) (lf 140204511707326) (lf 6641539514444890226704)) (node (node (lf 10551960965571011592206) (lf 936823494652919816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 131955422773392) (lf 3260741) (lf 11543412760)) (node (lf 1400999) (lf 7315693637) (lf 107212047974416) (lf 7527091324072197799966)) (node (lf 65425170178103) (lf 17114718443) (lf 878307492533633076) (lf 100067101442102))) (node (node (node (lf 13892722831) (lf 105559559307328) (lf 13892722831) (lf 13892722831)) (lf 12101532530700077023240) (lf 3326211) (lf 1135001673762045968)) (node (node (lf 352291) (lf 720657313769357326) (lf 352291) (lf 352291)) (lf 1007643) (lf 3424599) (lf 918834384642424856)) (node (lf 12819161231) (lf 15638257831) (lf 107215269134360) (lf 1080950779504492574)) (node (lf 31339638497305) (lf 2007157) (lf 1144021519950659638) (lf 138550008840264))))) (node (node (node (node (node (lf 155655) (lf 113261241172046) (lf 155655) (lf 155655)) (lf 137451705614506) (lf 13724936101521842143284) (lf 107215269298240)) (node (node (lf 1187857) (lf 8855355995265201438784) (lf 1187857) (lf 1187857)) (lf 1679437) (lf 3522833) (lf 810727103401459728)) (node (node (lf 1466531) (lf 738678309751390228) (lf 1466531) (lf 1466531)) (lf 2056395) (lf 3408225) (lf 1135007169977434136)) (node (lf 1974445) (lf 16175145191) (lf 13087014936) (lf 810742502201393192))) (node (node (node (lf 4630618117) (lf 9297978767246163886132) (lf 4630618117) (lf 4630618117)) (lf 1581247) (lf 8523833451) (lf 1135019269370642508)) (node (node (lf 46732801155093) (lf 1144026463994544204) (lf 46732801155093) (lf 46732801155093)) (lf 100949364644900102929465358) (lf 3162407) (lf 9298086833846011674640)) (node (node (lf 12282306727) (lf 104464342564920) (lf 12282306727) (lf 12282306727)) (lf 778319) (lf 3285391) (lf 131948912312344)) (node (lf 8929043885775664726162) (lf 132507057873069) (lf 107212987695134) (lf 819747496795750440))) (node (node (node (lf 40134926082057) (lf 1135006070466150452) (lf 40134926082057) (lf 40134926082057)) (lf 17114325151) (lf 1139548161054703836) (lf 1144052856904466556)) (node (node (lf 1261038683667202056) (lf 7674476113383164837896) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 62127843418129) (lf 3178813) (lf 94569274605592)) (node (node (lf 1342130965958639626) (lf 1153052360450097232) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1892547) (lf 3441023) (lf 94568603975710)) (node (lf 99517816152213) (lf 69826572574827) (lf 112163273670732) (lf 819754099771097140))) (node (node (node (lf 774698310208405636) (lf 1080963973643927606) (lf 774698310208405636) (lf 774698310208405636)) (lf 125358017388738) (lf 17249050817) (lf 9297870661063897497616)) (node (node (lf 855771900802187406) (lf 8781587002582412951560) (lf 855771900802187406) (lf 855771900802187406)) (lf 12544308438262509879316) (lf 3457353) (lf 819754091852234776)) (node (lf 1368207) (lf 15906709733) (lf 1144021517400522768) (lf 9371765731446508404766)) (node (lf 93696104730989123407757334) (lf 62129856946281) (lf 1080971125033140276) (lf 1135007173199233078)))) (node (node (node (node (lf 1204357) (lf 138550008840276) (lf 1204357) (lf 1204357)) (lf 532533) (lf 16980549861) (lf 1135014321366990912)) (node (node (lf 1225023080250851340) (lf 1135012667535818816) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 100344827939109294114947140) (lf 3522841) (lf 9371756716550672252944)) (node (node (lf 10773348927598900822020) (lf 1071944682177413140) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 6510321749) (lf 3514795) (lf 105558753935384)) (node (lf 1581201) (lf 1925227) (lf 94568940027934) (lf 918828893258481704))) (node (node (node (lf 11074084997) (lf 864790090139303988) (lf 11074084997) (lf 11074084997)) (lf 140200686117047) (lf 2072827) (lf 1135020368882270286)) (node (node (lf 12080816274) (lf 1135039055815114836) (lf 12080816274) (lf 12080816274)) (lf 1071971074416656526) (lf 3162411) (lf 9298239956233342550032)) (node (node (lf 31338833174565) (lf 140750240350270) (lf 31338833174565) (lf 31338833174565)) (lf 1585320401457348688) (lf 3506545) (lf 1144046255204073496)) (node (lf 3557187621) (lf 139104396091597) (lf 1135014319085289502) (lf 864783493069537320))) (node (node (node (lf 92368641532036) (lf 864791188845625398) (lf 92368641532036) (lf 92368641532036)) (lf 12953575585) (lf 14093884496544902398014) (lf 819734300642705424)) (node (node (lf 221195) (lf 1153002877594271752) (lf 221195) (lf 221195)) (lf 62128917192721) (lf 3350935) (lf 1134999473395925016)) (node (lf 11611234445) (lf 8929278100447367282850) (lf 138551552344099) (lf 6715425577628246376478)) (node (lf 134152566751396) (lf 69826438291535) (lf 13087637600) (lf 927840490828185652))) (node (node (node (lf 1171471) (lf 1135007169977778230) (lf 1171471) (lf 1171471)) (lf 5302198343) (lf 3162371) (lf 819749699845537808)) (node (node (lf 105563922088080) (lf 936836692819181580) (lf 105563922088080) (lf 105563922088080)) (lf 974871) (lf 3457359) (lf 927840484519739416)) (node (lf 1958031) (lf 16443613413) (lf 98959536447512) (lf 8855301933377975222302)) (node (lf 12752183462) (lf 16175177961) (lf 918841538581725238) (lf 105564659679296)))) (node (node (node (node (lf 1204363) (lf 139649520484448) (lf 1204363) (lf 1204363)) (lf 173731159212084) (lf 1135041812513980596) (lf 13087014984)) (node (node (lf 10805715085) (lf 1144019866924875840) (lf 10805715085) (lf 10805715085)) (lf 130305886822541) (lf 3408159) (lf 8855256889685120040976)) (node (node (lf 8412490009117514285188) (lf 855765297222058004) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6241820749) (lf 3309923) (lf 1144019866924613656)) (node (lf 12953395345) (lf 16040960235) (lf 878301993499017246) (lf 1080958479844114472))) (node (node (node (lf 2617368583) (lf 918833285667848244) (lf 2617368583) (lf 2617368583)) (lf 1564855) (lf 2072701) (lf 131954482479188)) (node (node (lf 2080579607) (lf 1144046255204073568) (lf 2080579607) (lf 2080579607)) (lf 44535523155985) (lf 3162419) (lf 810734797835190296)) (node (node (lf 92919941079177) (lf 140753461575790) (lf 92919941079177) (lf 92919941079177)) (lf 876645) (lf 3252619) (lf 7084306415907579953182)) (node (lf 7852204085) (lf 139104127590573) (lf 107213658685480) (lf 927833887852838952))) (node (node (node (lf 2885804043) (lf 9298023804341949300790) (lf 2885804043) (lf 2885804043)) (lf 565315) (lf 140754603163886) (lf 1134986279256260624)) (node (node (lf 172045) (lf 7674593206973476683784) (lf 172045) (lf 172045)) (lf 132505178579089) (lf 3522881) (lf 11543314456)) (node (lf 15906218149) (lf 7047258181) (lf 878300893047848976) (lf 8855247890182446678046)) (node (lf 34638441930803) (lf 140203907735759) (lf 139651064365182) (lf 1135006073687605300))) (node (node (node (lf 9731956875) (lf 9372080996614564446262) (lf 9731956875) (lf 9731956875)) (lf 44535120437257) (lf 3252619) (lf 94567664353296)) (node (node (lf 12886220944) (lf 1153025967607234572) (lf 12886220944) (lf 12886220944)) (lf 761883) (lf 3473749) (lf 1135006070465789976)) (node (lf 12819193999) (lf 7047274535) (lf 100060054863896) (lf 1080950779504394270)) (node (lf 31339772715033) (lf 16443662515) (lf 1080963973643681827) (lf 1144019870012129344)))) (node (node (node (node (lf 7158066364012550996100) (lf 7084369478396991160372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 69823350956063) (lf 17181868264) (lf 927853686511222860)) (node (node (lf 12013707411) (lf 927853679062138956) (lf 12013707411) (lf 12013707411)) (lf 8707854109071898083468) (lf 3522847) (lf 864770299735310352)) (node (node (lf 10847144912192706764834) (lf 90170691354660) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 761933) (lf 3342697) (lf 6443139096)) (node (lf 11289920813158069854242) (lf 68727060930637) (lf 918841536971112478) (lf 810740297540993064))) (node (node (node (lf 13745036271621) (lf 1080962874132299828) (lf 13745036271621) (lf 13745036271621)) (lf 2089151) (lf 9445872513900345131228) (lf 138551552344160)) (node (node (lf 3691241495) (lf 936823495659749384) (lf 3691241495) (lf 3691241495)) (lf 62127843434513) (lf 3359031) (lf 86867861291032)) (node (node (lf 163830118498314) (lf 8560226103384309628990) (lf 163830118498314) (lf 163830118498314)) (lf 942187) (lf 3391869) (lf 864785697058848798)) (node (lf 3557072917) (lf 8855504637150434525356) (lf 107214598930486) (lf 1134999473396285480))) (node (node (node (lf 1140957189) (lf 8855355989767643299894) (lf 1140957189) (lf 1140957189)) (lf 46734412161093) (lf 17249067261) (lf 6715326490739862650896)) (node (node (lf 10551960982613777399830) (lf 7674701293364533772296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 696403) (lf 3342661) (lf 11543511064)) (node (lf 1564843) (lf 7315693605) (lf 918841536031588368) (lf 819741999237611550)) (node (lf 31339772698647) (lf 17114718439) (lf 918841538447507508) (lf 918834391085056054))) (node (node (node (lf 10671480971) (lf 1135012667535720512) (lf 10671480971) (lf 10671480971)) (lf 12101532530700077006856) (lf 3449251) (lf 1144008873016803344)) (node (node (lf 417827) (lf 936836692953399310) (lf 417827) (lf 417827)) (lf 104576584825608356753915930) (lf 3490135) (lf 927841584031383576)) (node (lf 16040583335) (lf 130857454854310) (lf 13086818328) (lf 1134993975838244894)) (node (lf 35737953443865) (lf 68727329415253) (lf 107215269199936) (lf 139649520484424))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135020367338766414) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 137451705614490) (lf 16980549875) (lf 107215269396544)) (node (node (lf 9346855575561) (lf 927847082797678656) (lf 9346855575561) (lf 9346855575561)) (lf 42336231399437) (lf 3375385) (lf 810727104206766096)) (node (node (lf 10773132748219717271556) (lf 87970862792724) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1663131) (lf 3440993) (lf 1144014369366392856)) (node (lf 1581225) (lf 16175145189) (lf 131954482479128) (lf 819749701456150568))) (node (node (node (lf 2483200005) (lf 9371765743541136310324) (lf 2483200005) (lf 2483200005)) (lf 12953575583) (lf 17114833147) (lf 1144026468625399884)) (node (node (lf 5704425477) (lf 131948912312404) (lf 5704425477) (lf 5704425477)) (lf 100949364644900102929432590) (lf 3211559) (lf 79171280338960)) (node (node (lf 127005875314855) (lf 134151156957240) (lf 127005875314855) (lf 127005875314855)) (lf 1040479) (lf 3375473) (lf 138546787385368)) (node (lf 1482805) (lf 139104127639757) (lf 1080971123556745246) (lf 864783492264230952))) (node (node (node (lf 79174032212100) (lf 1144013269855109172) (lf 79174032212100) (lf 79174032212100)) (lf 1581121) (lf 1153060609204256988) (lf 711647907975200784)) (node (node (lf 1269787) (lf 7674485120582419595272) (lf 1269787) (lf 1269787)) (lf 62128917192777) (lf 3277117) (lf 864783491727163416)) (node (lf 1417387) (lf 1925315) (lf 3506559) (lf 1080958479173025822)) (node (lf 134702322573477) (lf 69826572574823) (lf 113262785298510) (lf 864790096044884020))) (node (node (node (lf 918813498284261508) (lf 1135007169977679926) (lf 918813498284261508) (lf 918813498284261508)) (lf 1026932878448541828) (lf 141304224686273) (lf 774711504548462608)) (node (node (lf 104464343359630) (lf 9002947931467330224136) (lf 104464343359630) (lf 104464343359630)) (lf 778263) (lf 3391821) (lf 864790088797028376)) (node (lf 1958055) (lf 16443580645) (lf 107212987154456) (lf 864777994706092062)) (node (lf 104465887019174) (lf 1657386792662171728) (lf 1144021519816441908) (lf 1144014372453990454)))) (node (node (node (node (lf 1335429) (lf 139649520484436) (lf 1335429) (lf 1335429)) (lf 8389140533) (lf 16980549813) (lf 1144021520621748288)) (node (node (lf 1225023080250851336) (lf 1144019866924777536) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 100344237589254090412032012) (lf 3391773) (lf 7084369458605781860368)) (node (node (lf 125906229469349) (lf 1098966279941685268) (lf 125906229469349) (lf 125906229469349)) (lf 6510321741) (lf 3539297) (lf 105559559241752)) (node (lf 1974465) (lf 7315742763) (lf 107213927727134) (lf 927836092513239080))) (node (node (node (lf 11074117765) (lf 864790090944610356) (lf 11074117765) (lf 11074117765)) (lf 12953575583) (lf 17114816755) (lf 1144027568137027662)) (node (node (lf 98966046916740) (lf 1144046255204073556) (lf 98966046916740) (lf 98966046916740)) (lf 1712209) (lf 3195179) (lf 9372080975723843518480)) (node (node (lf 57728185999399) (lf 1062963872007028816) (lf 57728185999399) (lf 57728185999399)) (lf 193520556818524) (lf 3178869) (lf 1144052852273938456)) (node (lf 64324987412517) (lf 139104396091565) (lf 1144021518340046878) (lf 864783493874843688))) (node (node (node (lf 1138699) (lf 864791189650931766) (lf 1138699) (lf 1138699)) (lf 17248559265) (lf 14093884496544365527102) (lf 864770297587499024)) (node (node (lf 10671579283) (lf 936836692550746120) (lf 10671579283) (lf 10671579283)) (lf 132505178595533) (lf 3375425) (lf 98967589650456)) (node (lf 15906218155) (lf 1876069) (lf 107212047581200) (lf 7084360459103108497438)) (node (lf 134152566751380) (lf 13503584176538450182222) (lf 131954482970736) (lf 98967589912628))) (node (node (node (lf 17043571204107) (lf 1144014369366736950) (lf 17043571204107) (lf 17043571204107)) (lf 98531217785703672605851654) (lf 3187075) (lf 864785696119324688)) (node (node (lf 10805821584) (lf 1062937482385784844) (lf 10805821584) (lf 10805821584)) (lf 12618104422855913029654) (lf 3375445) (lf 98961684070424)) (node (lf 12819194023) (lf 15906676901) (lf 98960543219736) (lf 9298023791147809767454)) (node (lf 31339772813337) (lf 17248952557) (lf 927848737836482614) (lf 105564659777600)))) (node (node (node (node (lf 1597579) (lf 1135039059036438640) (lf 1597579) (lf 1597579)) (lf 1564735) (lf 8523800679) (lf 131954482479176)) (node (node (lf 7674566190327676371080) (lf 9298239982621621616704) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8707854109071898132676) (lf 3440927) (lf 9297978747454954586128)) (node (node (lf 8412526037914533249156) (lf 882786895388934164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8389369941) (lf 3178857) (lf 138546787188760)) (node (lf 16174817449) (lf 15906726059) (lf 864780749256523806) (lf 1135001675372658728))) (node (node (node (lf 11208302727) (lf 927840484922605620) (lf 11208302727) (lf 11208302727)) (lf 12819292319) (lf 8389615733) (lf 138551552344148)) (node (node (lf 1677910023) (lf 1144052852273938528) (lf 1677910023) (lf 1677910023)) (lf 53331750412361) (lf 3195187) (lf 819741997224149016)) (node (node (lf 15637749927) (lf 140748494667812) (lf 15637749927) (lf 15637749927)) (lf 942181) (lf 3449251) (lf 756691604454309918)) (node (lf 31339638464533) (lf 139104127393965) (lf 1080971124227833896) (lf 9298086847040151207976))) (node (node (node (lf 5033517067) (lf 1080963973643829302) (lf 5033517067) (lf 5033517067)) (lf 1614019) (lf 140754603163838) (lf 1143993478645219344)) (node (node (lf 1279072873453092876) (lf 7674611221371986198536) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 114912791199888) (lf 3547567) (lf 112161729380376)) (node (lf 15906218125) (lf 7047258149) (lf 878301992559493136) (lf 9297969747952281223198)) (node (lf 31339772796967) (lf 17114734831) (lf 878301994975412276) (lf 1144013272942362676))) (node (node (node (lf 9731956871) (lf 927847081589669952) (lf 9731956871) (lf 9731956871)) (lf 12101532530700077023300) (lf 3285391) (lf 94567664451600)) (node (node (lf 303139) (lf 7674728317161321299980) (lf 303139) (lf 303139)) (lf 1007691) (lf 3539285) (lf 1144013269854748696)) (node (lf 16040583339) (lf 7449927719) (lf 107214597963800) (lf 1134993975838146590)) (node (lf 35737953542185) (lf 16846315699) (lf 1080963973643788342) (lf 11543511112)))) (node (node (node (node (lf 1089541) (lf 7600878312461798129716) (lf 1089541) (lf 1089541)) (lf 69823216672799) (lf 2056315) (lf 112163272949836)) (node (node (lf 1220629) (lf 112156629172300) (lf 1220629) (lf 1220629)) (lf 43435743043599) (lf 3178789) (lf 8855301925681393827856)) (node (node (lf 10847144904496058220550) (lf 140748495519780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1024093) (lf 3178861) (lf 131948912214040)) (node (lf 92487031301390908245950482) (lf 13429734148749317144652) (lf 927848736225869854) (lf 8855247895680004816936))) (node (node (node (lf 22541666230281) (lf 1135006070466052148) (lf 22541666230281) (lf 22541666230281)) (lf 17114325151) (lf 1153060609606975724) (lf 139651063988320)) (node (node (lf 1261021641035644936) (lf 140746615840776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 53331750395977) (lf 3178809) (lf 1080950779503951896)) (node (node (lf 163834346430498) (lf 1153049060707205182) (lf 163834346430498) (lf 163834346430498)) (lf 106994141370981130044981282) (lf 3416479) (lf 94568603779102)) (node (lf 7852171301) (lf 9298240007368015970476) (lf 105564659515427) (lf 1144006672785244200))) (node (node (node (lf 5167521805) (lf 8855364996966898057270) (lf 5167521805) (lf 5167521805)) (lf 55531042086981) (lf 17249067249) (lf 7084261372214724771856)) (node (node (lf 10551960982613777399822) (lf 7674728314962298044424) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 64327135043605) (lf 3342663) (lf 131952938975256)) (node (lf 1400975) (lf 7852564549) (lf 927848735286345744) (lf 819742000042917918)) (node (lf 65424767508519) (lf 17114718415) (lf 927848737702264884) (lf 100067101540406))) (node (node (node (lf 10671480967) (lf 1144019866924679232) (lf 10671480967) (lf 10671480967)) (lf 5302231115) (lf 3547567) (lf 6715425569931664982032)) (node (node (lf 1351843) (lf 8707800029585975410702) (lf 1351843) (lf 1351843)) (lf 1810635) (lf 3359067) (lf 100061195714584)) (node (lf 1417385) (lf 1908841) (lf 112163272884248) (lf 1144001175227203614)) (node (lf 11511056563710617616424) (lf 68727329300565) (lf 918841539252813888) (lf 112161729445964))))))
set_option maxRecDepth 524288 in
private def p15537 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23540148113020d00a625884750972040446a84af08e2129c24f800511a6008c46e81a7000a234c07b802911ce045c0858333023a074c0f088d9020a0fd44a3896e822f00144698113825a236a080c49f02760014469802300b2237408081c511c20dec08988d903aa077408581d711be045c471812b07da0d941c54117800a234c24f8023021604ac28f84d9071e045c09083e311ce0d9c1c541d7800a05641bd8101000a234c0eb81bf11cd075e1b48257034e0fd40eb41dd834e0014469834f06ba0d841b188e311ce237c1fa825703af0ea420a41d586f6040400288d301ee0434083834f06ba0d841b1812b11c6239c46f83f504ae0d341d2838a8227127c00288d3004603dc089810d066e07260ce81c783aa236a0e2c49f000a234c0118357021606a609888da833f0fd44a341758006050207dc0fb027905a61c988e4829711b400340f981f2047408f81e1006a23740ba88c6828703e40ec811d02360ddc01a88e502f2231a09cc29504d504ce23f848c825f10fc1808446822f0e3c07d8051051625dc1cf403381fe00cc1b9811682430d6412a80250516098c20083a0822706a446d409988ea12a2027c38f027d00be470841b11d100a60da88da800b236c00288cb0366026401480fb024100a600288cb0296026409983c111be04bc47382df06be03fc014800b009e04541b788e302b6235c1c78145095a11bc2978439080900a6002814b013204cc1e088df025e239c07f8113005e04541b788e311960b7c1af802904aa10e4202853308ee136c13188cf050a02540334113800a044a097c09902660014465814b01fe0dc40cf412182b6235a04cc0051196050c09088e706e2235407c80051196052c46d80ff022a04640958139038e238446c83750132075c0cd84b708e2129c08e412191aa00140a580ff038a0484470813906d6045401781128243052c46d81d911ba03e41ba812f024210d421c88e311d20dbc1f783bb071a0e5c46b8169118e01544ba84a708e212bc0a0412186a600144658269080a14bc23784a511b60d4c00288cb025e0dd4090838304d21014299847709b60e040ef81dd03b20724133827111bd099e12b803306e6099a138c005119609a40a588db025e0d4c45e88bb04aa00a4138826305de13e427d848108fa140c275854506b6238c144832b10110d6e291851107c60dd41a980f9117a0dbc1de838d072a0e5c19f88e511ae0fc44ba844d079e09fc151429d82d2231a0e4c00511960a140e488df04aa00a4131412186a60014465851908e21484298840508060b7c19e88df04ae00cc1b9826b050a04841d088e282430a5409041c5800a232c0e2826985be09a20e2c8d5038a09a646f81c984ae00cc1b98268838b071409c88e106ea236c1a9812b03920f8c1c085190a3611c423b85310982101410881fe839300144658029038a04e44708375029604ac07c81c904aa0d4c26c85170a5e098c1c08405050a0e7421a84b4838b0014465814b11b60f0446f825506be00a416f81c511c20dd4097829d080a10d41ad84a508de136428b826307020a141f1839d096b0d04471435b91b604bc1ba80f902390a76097837501f214bc0e4c46f094a04720e2c0051196052c07f836b033f04540a1c02f02430354462411392f22312087c539095903f61cb83bc800b052c46d80ff00620014471836f022a046409581330272069c0e281c911aa238446c88e701f20dd40eb83f3023a067400ac4a70a7612da002c0310296236c07f8015034e07140e488d911ce10e407e83f306b2043c08a836b11c2100c297846f094a12d400288d5033a07540b188dc800b03f409781d70009043e1f980fd0242236a00ac10f118a00c40a580ff022606240328015015d043e14e814311ae00c40a588db034e07140e488d911ce10e407e83f306b2043c1e08121825604cc09c88d511c2075c201852f08de129425a8005824200140cf410f91b201641cd814b11b603fc46f82990516043c08a813311aa075c0f587dc821f052c46d836b021e23843c6812f02b623520a1c05102860a7602c80310296236c07f811906e60dc446f88e705160d6a14cc29d05fe0a621adc39b087206d43ea87cb06420a720a5c0ff02a623144bd835b11be0dcc0a5817f022d052e0aa88e302a623140a588d700a225e40a1c1a7071e03ec0e281c911b2239c1ac843907e6050c256846f0a5e100a1adc153118a052c46b805102aa238c1c780fb06b60a2c4be8143095a11bc28f83a101aa10e446581c911cd25f60a988c502aa238c145835b0296235c4bd8051071e03ec07f817f022e0dc44738439074225de4bb851e92f700c44bcc0d5119525de23784ad02850f0607f803306e604521dfc53509450d061df8341078125d607d8035023d25ce24189718a86124a4b7c8d3037a232a272c52b09c904861ba812092db14144b5c53f09e125a618980d7065a259e247853f0a090a3e13f828e85cf0bb4173844c92cb10b44b1c14704112586216844492bf10cc22d895d82f208224adc4930a86121a4acc44d040b126c286854684070814184820292af033c07443a7874e0ecc1a643b5865203244a943a987520ed41a6495581a2038a4a9c219129d2546191830d065d253e05e80dc929b0c3c161828e92970c8c1668330929303ec09f4947813a0692085c0f70215) (q (ReplayFast.packedGroup 6 0x1e407a41d389a61434285832e82fb1e240028799064e074c3c3821b0d8a07cc492823b0e620ed4249849b0a861434281854702f9074e3c480050f320c9c3c9831302361cc410e80c90d8a072619780b50a1e03740e3c4d7093907160d0823503d106de068823702ed06be1848440835b0c4c19780c10357141c0d4c5370915067e102811e833b10b4220419b899e134c2a1850d0926142c06e82f5065d05f608f879305e60cba00ac0150a8105be11d8954829305242494005800a013c3c4400582de00120bdc433047e116a0bbc07901d1050e286850a800b0404002821102861e5a0bac95b018100163c987910f161b140028323061a0b74190878d01460afc12e82e312da0caa0b7c45d00090136122804b87ae1162004c04b00120132017c387005d05ae1ed83dd069905a61eb845482af117c203840d084e055a0b1c1a1040505860d0820682af11540a6c3d107a60d32035c32700d505262a1850280d70cbc28185430926150403540f985ba03e20a2c50b0a1a134a091c30d024505061128250827f10844a8811f027b140c09dc5430a8104e604380d682031e4416e83fb0f261b1418680a3020104de19083ad088504c61068784825b06840f44129864e106410d844c820f02a40834123814a041a090c50312a1047e1938419043e113208ec12902920d3208dc23712a9045e29f853c822709f4278853f09c1043e05186c4821714dc27941098632041e16e810185ca25b44a840f985ca030404cc4f10a7e1222035c0dd05da1132034c23d08ad014624985430a060cba027c43308c208a422b403589e214fc24a402f870a00ae1a6843107a21152014c407081a0d32013c53f091d008e24980158a86133a002c2110f2d000e21984568003000c46c800111ce0fcc00288d3035e009c46e80f7002a235c01488d502ca008c4638055028a12c429a84b9039100a600a88d70006236400088e707e6001446981af004e237407b81e1033a12ec29284ab096600ac463816d11ca0e4c1bb80288057015401a81210289005600188d90002239c1f9800511a606bc01388dd01ee057c0ad8161118e235447281e1006a0ddc0ce80150245000600288d3005600041ab802e8057009c46e800311b2001446980f70672008c46a81e1005623940b0816d11ae231c01a8123094e14ec257810a8057001446980f70046235419c800311b2009c46e81e10726235c0af88c7006a048c253853b096e0cf40d6819c8047056c0b3816911ad000601388dd0006236400081c7000a234c07b802311ca05840b3816d11ae2354463803500aa051425885350952044c08d40238676000c46c800511a603dc1bb88d502b6059446b88c700aa05142588535097206740d588da8003008c471802b00022392015c02711ba000c46c800511a603dc0b0816702da235c46a88c7009e078401a84b10132048a000c02311c60014469802b0a76128425784b7009e235c00188d9004e23740ad88d503c2001446981ad01ee066c000810c809f03dc027402b91d200ac20d88e08057146401188e307ca001446981a90701008e015800311b2001446981ad004e237407b810d093e14e425284ad027e008c46b88d502be078408e88c6805305d40914027804e000c46c800511a603dc02888d502de05f40bd88d711ca231c08f84b10a6a128c01440518006236400288d3035a014446b8005021e234a028c00311b205dc472837701f2129429c849f0006236400288d3005306b408040038052000c46d800511a6080446b81b102720402014c003004f236c00288d3025a058c46a400b80d2002c035402382b6042c46b40038046237400188db004e00a412487d90f1207d4369402991ba000c46d81a1005209243e3402991b600140d888d2804f237400188db000a234c07b812b0052235c08488d503b2014429c849f022e06840d8800511a603dc0138106822f236c12487d8821304ac01488d711b6041400288d301ee04dc4708357024a059c4728393027e12c429a84a30212069c0db81b91196067c473402991b6001446981b10276129429c849f0201008e467824f11d1000e46d800511a603dc0d8800311ae053c0a688e300462312001c8db000a234c0d8802911aa04b4001810f821e0a72014c8db000a234c0d880f7022e04c4470816502c6231c46e8055049204f42568539098a00a410a88c502ae238c21c88e90836239a08bc8db000a234c0d88101093e14e42568167022d047e1c981408203001446980f70201043e01a80f702d6047c19983390212043c0a0416b81ee129425385390a76127c2578109066a0502001c00511a604b407b88dd03b206c40018539093e04060848101020e0d74473802b11c5057629284c68287109c220414180aa0502011c35d0046043424f8539094a04ee00288d302b6057446a88dd025a050a001c4a5095a000a085c00511a603dc08541218672048a087c10f093d042e0858121027904e624f8539095a001446980f702d605a409f412180aa23940b688c6823b00d40914003827e04f419c80030245045e472810b87262522013c00511a6007c01388cb013a02ba015c36d000a234c00f802b0046237c46282570271040607b8361037e0422028c4ad094a04fc09e83390006047a014c051000a234c07b813d093e0014469802301ee12c423a84b90202) (ReplayFast.packedGroup 6 0x25ac1e781a905ca1fa402080bf04f60fbc1bf846b021509f613e873c8227097418a811305c50bbe19380b908320bbc2a3844a86570fa433782c90fd10aa61ec82a8862f1274256413f8da602d40d383e3062e0c7c09583fb07fe1fa41c4841d08be1fbc3fa832d065604fc28381ff0fb20f3c0d484c308ee09ec238813d082e0e0216fc6d307d219bc02087e884fb0904071409981320b9213dc27d04f60b7c11444ad8476038a255c317014a100417244a9860a0a6a1bec12706f9042e085840505c9129e122800289470b9405f83fb05d6128c20e44a58842112a251c37f04f511f6120847c87f3068c1fc44a185ee112a24fc9710276047e08f838c855b0f7c156449d87d203d224dc38108a21462249c0b50192036a248c3d905590b864b682e0891f0c4c1f580c90a0625c406d448d85c625ac282832c89170e741f3448585f20a8a240c32d12da0b9223fc39f08d911de10b84768133026405f447d824a07b223dc42708a911e613f82a088ef049423ac1a103cd052e0a584be87d3062418f437383ea0dca198c37f07d106b619181ac83370c8c0cd41d38646074a194c32312d100be22f802e83bb0c8c0ee40df8652037a130c3230661043612a826081ef03dc08642a3864a0a8a172c2dd05c90b8616e82e0889b0c9c22640db8652036a070c32901c1113e193844e88970c9c2254453864e114a153c325054d0a8619282a0854b0c9415242ef8a1a0bba223c535088d114629d845088e714fc27342fd8a860bf2137c4cd04dd11c6266851c88df133426e433f8a720cfa0a5c53902950cfe288833e88db145419f44518a260cfa17ec4ff05f90bbe27e82ee84df137c137400788f6001a223c473000d10fe05e80dd86520372196c323065910f6193845088630ca44a9411981fe0462132c25704c9069608281a4885708dc19b436b884e0daa025c2170095106e160839d12850dce05c832b8646030c0d5832a865f0c8c0fa8372863f1fb416e80510fe60c7c00287e90da61fbc051804506460cbc28285070a7e14dc278848b05ca031405f840103ea02d43e387d90e7a105611b812c880f03240cf440587f610721f8c45f00d310cc034417d864605f21f7c0b503be1cf21f5c323065d0f4e19480b501b9005600a824a87a310ac214834c879f14dc271438f88c60e3c20e43c1835603121ddc4d7092106be18181ae8753011433843a58a860c9c2a0844c82d3118c213816886d3103c20e42e385ba0b8a19dc20d0d9d0cd605180f880470ca40114177863a0cd2028c177000a0da402886dd03fa02d41d284930a86121c19d43a581920ca41da80dd0fc2087414e8814867709a44044051800a05dc1b4820d0652014414e833b0fae1b8c20781a103fa02d40e7809f03590cee106821d072a0714367405182ee0da421683a500a20cec1b58217072a1b6a19dc6e30fce08641ca405182ee0da41d280c9000a0c4c194842d07520dac10b805106521f6c368804503fa02d419d80c28753032419486e30fce07f405a80a302ea254a1d2c31301920ca410e832f072a140c36885430926254a1d0c0ff03990146028895286d305dc0648329085a00143f783130da602d419783950a06141c10b85430a6e124c24583a106d21f640fd812d0f8d00c601880aa87430ca41c6894f0fea085c1b5429d88ba0a7208ac1cd022a073a1cfc0070a0211e21cac3130192072619481c8872708343e9438f87d604ba1c6c329043e253a08ac03102290e2e26b84848707150c274437b885a103c2204161885a05821bbc52b0a510dd619083ad08790dce05c81ac82ef05dc1b8c42d047a0daa1b6c42d047e0dae22e845686d3030405187ec82ef05dc1ab874a86c708dc1a74177800a05dc1ab874506c61cec11a820d025a1ce21b1c32703e21acc05c81ad01461d0a1adc42d06b303440b8820886af08ec1a7435383e2092a1a7c0d103ab25540ea80e882ef10b4002873d01a205dc11d82070da607d40fd87d903421f1a0bbc0d1085a08ec104817702e30cdc0b881ec82ef034400287ef06260c9c3ec86d3017205dc07a866f01ca00fc04080c30fd6122c15d85370a0e0caa19ec463026d0cee4ad80dc867308e4068895f066d0c26193830882e7080c0b981e6866f0344074433580be035a199c281061504f61918311084204f2184c95901b90a7611c800280470374011824a852b150c25e428b8a8613e41774145828a092a08fc2fb023d0a2626b84d484e314ac276426b8082030a134c0a30181067e194821f033d099e02f88ee827b113409e832e84c725740bd41df847e2552098c1a1039d043e1bd838a8203010400040058f260014098824f03bd00160ef800501de06340984005820210741bf8313000a1e64193832f0a0e14dc271848b03be04c407586670d8a1e443c5810f00820b2413d822985d602fa0efc7930d8a077c39880b5026200143cc832706260cbc28385370916063433387910f16028c100c041017d077e3c98131000a1e641938313065e140c2a1854103be11a423287950f2e1084100811b0f0d08061938419089a112c10b83c90f1e03440f0c08101c9077e098822f04a1067e210819f129d0776164832c83af089c4aa41318f1204c43c386c503e602e40028799064e1e4c0d680a30f2105f6189832e826305f40788789046e07a40d0813083ab))) (q (q (ReplayFast.packedGroup 6 0x1f4a0f3c0a30632079c1c68747045b03ac33c813d0ff1079e05c80a30632125424b897112d606a428182e3017e0cb413a87f883a306a4283895081d3031c010802f01d207442e685cb02ae20520e8c0c702c200bc051831903a203ac143867d027a1ff20e8c0c7005e008425680e9903209341b5402f8042031c01780e9031e1b7a074c18f01d104f602081dd0592128a074c811102e084c3e980e9082e1f8a074c0a306322544282896b05c6141c0d48503064e0b7405c841903a20a2a017c0c708ee058401080c706ca028c18c81e701d2204c2e885d310361fec116845708b210bc1ea802f100e107415b83fb090103a60748951077614144b5813d0956013c01287d686cb00841b280c687770364256436583ce03a4051804f0fce0cbc1acc1970009079e027881882c3031c23280c70042058423488170426105c3e941618042031c0b084690dbd05860b0832701460c6416e846910221f8c4a880b90832140c2828507051625ac0d482e303a302fc13987f882c311a423088188273061c0024099816a0324051831901320b9427784f712e20eec09c80da821b00fc0b0403581ba00d41724021818e00840e8810c823b088c0d0803103ce080c20584130239043640483130db60f8c1f5850312e204ec027810d085a088c1ac81e8821b1f7c05c8445021a1f3c05081ef03590436232840f07dd001e086846f000d09be1b2812e83a3031c01081d104de059611581ed02ca10aa137c0c703a20c641f180ef04de1b743a280a3016a0ff41fd840f01f21f440cac1fb032a00121fec465021d09be063831912a214144b5826f05ca028c05484170d9d09be063846507c60fec087c41d044604bc0f68365032a043a0e8c31903d2074436e87e1014602e413783fb081e11e407c426f87c611941f741d188ca0c641f189510a0a25ac1fe82e5013e028c05486cf081e0744097836f04dd0ff623283e307f60fbe137812f073f0d9420e428784660daa137c42d01a2089c0ce8209025e0c8407e41e9831a03ba074c04f10290096115812c8043109c0638021101a20243a1817d01d6140c33a82cd004a013c215880f00da04ac0408802804b20240be8503027620343ef804f01a2089c40784210832112c1e480e91005008621380c700421b7437086b3004a1b4411581e90342084c367402592a2140c09d804f01a2089c37184210832112c1e480e90db1008621380c7004200943a28813045607a40d0825584261f42012c0c7014605f42828507035204f4075822b03d207b412a867b004a03140d084710fa90956063817d0a0a04f44b58503095608ac0f4804f08560684036866b0fae0b3409580810f9904f64b587490956105c39c4021884e031c010874510261f8407580a3009e03441138815084219dc05c813d090e02fc02087f6827b106409d844b07922014074c08101d1008605180c702fa141c0d483ef00421f9433d80b900a702fc012c0410ff50086063804f0632028c0be850512d60b941fe82e306be0954013850302760c8c16e802101ae009421c843705fa014c143813d0b7619b43f3826f05da02cc05b844b073e0f1c1e2846c827b028c18c817d0a0a25ac171802505ca0d7c12a850906ee141c0d4850306460b7405c80bf08aa0b3402083e70ffa170c08683c7078a0cfc26c40218632028c0be850512d60b941fe82e306be0954281813b05f600842dd866d0fce09bc176813d08960f1c1e2845109920882137c0a302fa141c0d480bf00821f6a010c0cd01960bec051831902fa14144b582e304aa141c0d4850302760c8c16e80b9017e008422a804100761ff42e180070832112c14583c7079209ba22ac67d08aa19c21f7c319014605f4282896b05c6141c0d4850306460b7404280eb07de1cec05f804f0e961cfc22ac41904e60a2a213c0d901de063406343ed88ce103c1c7c3ed025d055e233842702ae0e3c22a44bb835202fa251c5050a0e25ac1e781a9094512e60f780c0896f254425ac49f0a050fb61f6841c895f096418544ad833203ba254c50f0716023a24ec30d065912460a4895088f307bc3e84477809e1b8a238c12503f600120e6c40f006105860928004806306840b081cf039a026c0184445901e1f7c08f8742882f088c096413f80e604fc15242f985f20a421ffc07301b50fbe05c80b50cda03ac39d4373807e0dca1c6c0c907190fa606480dc87b7259c1f543d980e623f21c0c43308b50cc60a1832c865709b423c407f8712107203ec07d00fe0072167c06d059e0a04248431f8952111218bc14906590b7e22e847a84fb017c47b427b84e214220ffc2b308f1052e1cd8330827f0be406d412b82760e0c21083c908960ba4153402987ba0f6c014410b804e035a063c7ed0fde04fc06386d301460c4c1f4866f063e118c1c4810b0a0e07743f440c78da6028c3f783e90cde1fc4166827b018e0ca402e805b0da6028c18983e90cde0984282896b05ca141c0d4831f025617042df87e9008202fc06280b9016602dc0da814b03fd09ee36987ef01460fa433787f1059a098428381a9093a1fa402080bf017202d413e87d8827f1b4c05187ef06261fcc13d832b04c214144b584ab05ca1f1c18b80d10e7a0b7c09f43178da60fa433787e9008204fc18b873c84f71b4c05187ef06260fa4337849d0fe20b3413085050a0e) (ReplayFast.packedGroup 6 0x12141d883d30d561a4435381c908a219821e9c3b10d4e0dac10b83d30cc20e54328444f81a2113a1fec3af08c60ff2242c20d0d0a09bc33a445181a219d4227c23b12c90f4e068823f0866258c33a43b184221aa21cfc1350a050c6e208839e8383070448381b5121d07060d981c1124d0a661d88298820f07cc08342e9810a010422841e1845e0782152c3c90269098e064829282670c6c13f82b3073a04cc196420581a210cc1314135870604ec1524049843a1084227820507a500de01b81350091079620c81e4854f14b40a18260854b0a9c15282e90941109e15d82fb0a060982133c00b04cd037e10e813b12e2037a17dc38312e2128a175c2eb0a060bea1ccc311084d0a0e1418398880708741e4819a87df086410e886885f70aec13042f187be0dea09fc07305760fbc19682170a06116c4b88383078604fa173c49f05e1038615d82ea81bf037c07082fb05cd0fbe15d832d05d6140a1bdc23d0701066e4b8813b089e10f417d83ee827b087426784d3033604ec0a1813d05cd09e6216846504f10cfe0d580be867b10b419e4137885a04da19ac33f08050c2621e82e90669030e01f80c285eb0b341b941c9816a087c20c836703920bd418441f588ca0dea061c1f501850bae1c1897100e6038406f82eb090912b641b82b9107903fe08280fe89330b3415d885e827f126415d813e894701cc09f849985d60a9a24bc22501f90f6e06d813f05ea0e0c178c503065909c624c897104e2140c17843a586260f6c1d242e581460b92248c25d0c41123610686f083ff09b41308503070607fa245c20d108d12060c1805084df06841374479841a1bca23ac1050206080a14dc213105900ce019829a88af02d405e87048047086405e8022867f0cfc297408d811a037a195c23d08d908e6219845682e708e40d08173070109be11a826e85630ac4195446f86220faa22bc3d708ad11b60a38300882708e41c0434d8826102c1a6428f856a0a3a233c3c3070103f6216820912ca03f2047c483011d0496092831488b3134412544578486116a046c973011911560bf80c688a7087410c886e82d7104c205816a88a30024468437f84ba2502170c2bf04ba0b8419641cb85860dfa07fc0ff03950c5611a8474803b164c2ca801c848308ec07240e78482039a04fc315013d0e5e1898366808b02e4022414f872e053a222c30d0901110e2108128885f0c34246433587920cd422744278842087403542a1856e09b4150440d81a210b4190830a854709fc151423184620daa200c46507fb103c09743f78ba60fd62e2839d0b9d0fbe17680dc815b0b5405643bd885a110a01ac319006902b612b825901590eb612b825906420eb414d40c5818a037201ac0a9019200d20a7c14f07790f562ff825d0c090f46162848a8777049411a81ec83930bcc17d81c8812b025407943ab84fe10841b743a9840a114a1d2c0c90626035a116c22f045906b605081fb03590a8e13682b7054508b6075822c87470204215439b87ea06921c7c2b706590dbe15c83c906de112c174832d04f60a821b7c3310a8d05461cb836f02a20ef20ecc8f103b223d21c3c0b902250e1602f809085e30a94178832c86ff0c3c1964375861e0b041964367896a0faa1b2c217072904ce099850486b30c44196410b892a017c18e810a866b0bdc150430186020c0c104407780be23d203ac07500ee0072072c0d101c90a5e18189648527124421f413788ce04da071c0cf01c50a462008108850f02d407c4279876e110a13ac0b901f109be0a3820284cb0f2421e424d87ee0692116c07901c908a602f88ea82af028c064815683cf084c3bb41d1814224420d1c0a31221065e18c80b9066905d606483d282c30ebc0974157817a05d421f40c183a203020a4c0b502ea0f4a09ec2f307d504ce2398290821f0d9c13740e981d20cb2083c0b90181027e12e82e280ab015407d402f844a258a010c0c7004200bc04f40f9814206b204fc18f1015011605084b8805f00840638161005e011404f86de81d30e94281409f813e0fec36e8319081e041c367409f86321b7407486d1025e0eac1d183ad0dae2544282896b013e03e4171409f8ad615a404f80a90d9e073c0d1834d070a1072074c0e90dc6043c1fd8491071a1acc07586490266103c3674133863202a4172896b0a0a0cb4161842d026e1b5a087c0e90dc60c64097839b075a1b5c4a885030a0a25c4239838d0d6603ac32482c300be0a4c07cc25d0da903a62b4856b02ad03160a4849c808b00bc0b080c7008a03a2058c03f0189011607c80a306321fdc022840d081e1f44006842d026e065c4008265000a09740fd8916808b172c2e6841d06fe0e241c28387000a0f4402283751002097417184f509ee1394099822904f102b619083ad052d0036058800d015903e6051831901f202d409e80a30632043c075838f07f60b9427b8133018a065c002803f0751043e05183190e7e043c1fd82e509ee04cc062804506b1043e2c7858d083a0dfc1c48385070e00141e8804506ea043c3a040f981460c6407c813d895a03ac1f6813d03f60d6209ec66b027a1f2207cc0a3063203e41fd838e832b0b0c02f83288227028c0d6410f857e044a074c0e9005e058401080c71022028c18c822d1022079c3f180a3063203bc3a380b5021e0fec20780f9032a)) (q (ReplayFast.packedGroup 6 0x32412f85fb065a140c4b8843102870634307401d812600ac03c80110036005c00985af003a106414c85990616050c0cc85a682870f242528547028605f2185c5af00f200441a3801b068a16b42d18465064202b40fa83e10b4e164405783c905df02a448d40938056013c034845d012616b410885988533159c05c81f30226168a049c06908ba013c049829905de084430242ef8532004400d80ab12a214144b582110af6084c04485db02630fec09842998c1a162431b81db872a02d4060c2490225024e0b3804f00f201a422e845f01260cb428189710182076c1da831483b70c942f485fd0af6181405e826d05ba044c0ed828a836f08f4219825908da0c2a060c0c9072a10fc2bb409385720adc30b402b88b203ac0158433047e03040db829901250a860f98112853305f428381a905320cac2b5429f8146041a14cc299020e0cac2de429981460cac2e4409388da031a015c02b01d6059c12c840d00f20d1c1a283e108d60a642bd860d0c1e18240be842105720f24281836f128a230c09a829f01260bbc21585e88533096420680eb08d60a64108864105720f240be89450a06024c1c1813b0c3210ac15085f905ee04a214cc259081a0844322402b84ae0a6407580c704ae0a6412c840d042200ac2c44315842217e2138c0b500e60aec13883da861310cc060823f08d90ad615a83d8860317941e485e685630aec15c856084f70dd413d82b085f7124431941498572127428383cf0a0a11cc186826d04fe09740a481fe85330b54030829885f301042fe42c9808200fc2d8427380f20d1c1a283e307920f8416c894484c3028c31c425f856e186a110c31707d1059e18983190c6502961e4890c809b117c0264079814a18bc2c080790c0218ac0be80cb0a0e167c0d480d10c52028c08385ef046e0752052c62b0b0202942cf81670c5a073e1b2836a814b10cc060823f0149059e03c82110c01030606884ae814b0c040a385c680f301e40f4816680f3030405285ef039e177c314825900f218ac2af80a90c220b24217825d081a18720b3c0c108ca029417185ee8183073c0b340a58c56073c2ef85810c52029405c81ef018107de230823304a101e60758078839f013c31786290022006c2c080ab0c56028c193831905ba05f408485030a0a141c1fd896b0352073c06c81a10bde106405c828b017e09cc30841678c5a084c2ef410b8192042c1f4414b881e052a0a6c0a1120d04561d08114828b097c23f412185720f2411040e9881603a2086c08901b20d7c19a40e79026014e07386e1021a1d2405a80530fca105c3ea81ad0271039e370810d0e920e5410b80530fca031c06580e710360f0c1ef81f7100e059c213867a821b014c3f2823702361b8418984150faa028409080eb03da043423883c0821b19ec02987e5021a1b82090c0530fca1b8406383390299014e40980530e921b840e4881b009e031c10c81f304c1014e029812101d6031c40986e103e602e4089880c82431164029c6e1102619ec05c817d0a0e06a440680a300a5039e10e84131035012e0738120805700ac22f804b0056117c4098395094e1d22015c81b102600ac0a687e5043605140be414d9036204c12380cb06c61d22015c1f303fa1f94002802b08fa1d22015c5d10ba607cc3f281fd000a07e43ea802b1036032c409402b8712117c03f8409082200ac0a6837c85db04ec1c183c9057a0c220b3c2ed08b21d2414387d505f2206c027837b018e08643f2816706290be622c8749043a072406384170fc90bb6176874905f2206c10e802085f3013c07842ed81d60d3a130c0c710260dec1eb881707be201c15c814504c107de0f987e5077604b400281f70fa90b960068910813f028c04f419783e6065a171c22304a100ae2088409005508a6050822884b702e4061419b85860dca047c07305f6023a07cc1f901f1039e10e819a80f301e40734157843207cc0ab4221873e12720b7c081107103a621483f881b70c841db83bc81b3028c17140cb843a0e5205bc0eb08b100f6250803c81130c64172403d800e00f434a4007800e1c0c435831304c214144b582e510c900ee06a8090800f1c0c34a84bf0076001c3b088650e0602d405180bf0352141c130886a8077001c3b080c90e0602d434a803b10ca028c05f8487091225c401380db0112016e18c80a301ad001e00384bd0d2a21ac0408498807b21ac1648856800f21ac3818865014612f403680d90d2a17dc2fa849d085e143c1af838b05f22174003805900ba016c3f1803d016703d40b7403d8e06127428381a9014610bc12d831907f617dc2fa8247063e21c40278873084200ec05f82ed016602dc07484470996088201dc4bf0e05001e0458329007a010401d80cb019a001a17cc7030d2a219424e850508e6028c18c82f908721f8c2278870851f0c7402f828e897f010442b44bd897a214c1138336897b091c25cc0f504810e660648398896b103c22844a388ca050216fc14707c900a601482de8943060c3f1445980f2090220ec1a908b10c7e19083b7063d0f960688433047e08221d7c3af08c60ef217cc05f05f20ca21e0c3c107d509de04380be82971194200814b0839008e064802282930a341f28276806b02d406480a9029206d401a445186420edc4b043d3873a202a1d8c3b10d36060433a43b18ca2) (ReplayFast.packedGroup 6 0xd1c1dc82d90026005c041807905760194049846b0836240c03985a680830b640098017010601e400e8047009e0134039859d0b4e16bc02085ac809b0d0c1a383b9057623fc0c083f6808f119416c8013002e020c03c801d0576013c02380730b4e09cc2d740478576240a000c00700f2011c068804d0002063c029842d01a2089c10482070692006c1a180fd080205c40d240538c8a1894320827f061e0dbc20f802f00a500060038079003a0aec00085ff061e0cb42828473051e0f542fe4001800e013403c801d0576004400b831300ce022400082d9014a0cb428180770c4617b410d82ec80ef0aec03b40a58022005c03382bb0c4e01de02f80f511d900060038001009a01dc22785d480ef000400380890626007403c82bb065a140c09d8077014a106410d843c80ef00040448076814b113c2de407788c6004400b800700ce01e400e82bb00ee17b402f82d711f101de03c83cb079a001c189801d05760cb428782890a0604ec2318011002e019c10d812906a6108c052854b047601da052c46307c6001c05685b304760e2405240ad88c60f8c003825700f2007415d80ad07120b5c2d8837f0b6902b611d80a48003001c00e804d008e01e415d82530c8a1534312827f061e0cb428185050a1e0e0c09d84730512024c1f180010bf2106410d8129087a0d4c2118425079a16e411d8389015a0b5c49e40ad89360d541a8828c814b095c129893b127e0d5424d40938c8a11ac1398640809b011c03c804d06da05ec3208625078609ec30c4047886a0d0c1a3804707720b6403c801d0576024c49783f503020c2404bc46b1265024e02382d900f2007415d8011002e03d402780670126188c313824f04e5024e15d805f049e23e2032c62308d609cc3134047831e011c0c280c6808f01e400e831105760cb42818383000204ec0268047088606142de4047830a1752000c079003a0aec0088013085601b416b804707760004164857f054615f200ec55d003a15840c780790ab201942a880930ac60e641f8856481270acc1d8849d0a0625c41da85570aa608d414b83ae80cb01e402685650ab20acc187832d0a0604ec0328563089e154a044c0f502350196221820f0aae10542aa401d80f21574159834706860f8c16c801d0ac60ee41ce80410aca013c07a892e80830c3c1d5401d80f2157415983b106e21594139801d08ca156200ec3c90096154c2278550800f01e400e800700821544044856307620c34049855900ca0ac42b0832d0a06100c1b8856480cb0c840088017075a0ebc0324093803a02242b183b1064201e40088347068a0d0c027813708ca07d40ce8565056215841f080db0aaa0fec1e48119088a06f449c4089803a0224108855881130c4400e80410aa201e41a38345009e159420385570112140c0c783e10ac21544008801b01de02ac0564089803a01e41c7855a8083007403c8259081a158c2a780410ab211bc2818505027625ac044855509560ec2044c04f0aca108420a85570072063c2b0404184b210342a7856308de1414283896b035201042ab80b903e609a41d84041890a105425585548057063c079400780f20aec00e8259000e160c24e8503027600ac2068589008203d4027858b0842084c2b884150aee00e4044404184b210342c4849d0a0604ec03c811b0aee090403680410b161084094812b0af602260c78586808303440db856a805701e415d8583093a140c4b88011003602ac00e80170026020c2b380ef00e6038406488fb042e0ffc05480bd0ae204b42bb4007803a00440098047005601e415d8007023603d423e82c90002063c16d400780f20aec0b3832d0022006c055801d0026011c12c802b081a001c1f182db008202240808612811302e428381a90a0a25ac281813b0146022410081070c3217f421b804f0072186a020c5eb0be2010405188ca800f004400d80ab0026011c15d8093000e17ac2f8804101462334464846901e9024e15d8167065a141c0d4850512d6140c05c83250126028c309863504da0104135804d04c207cc20c8605051611a445f40938172030c10081070c2e184c2d885fd01120e2423484048057007403c816705760cb428189710022006c05580ef0026011c01580b501920ffa015c59b0b460104015403987921064225402b8146232200ec02b003a0634078401d8022024c00d80ab014a059c00e8079068e0d1401c82af05aa0cb41f085030a0a25ac04b80ad0b0e18d405a80cb0226028c0448609036a243420b8300815b0f24201890d015a160c2bd80a9082e15c2056c0a30142181420b85e0812f162c31c8395016a03040a140398022024c00d80ab014a01e41a3834503220f840be85050a0e009c0d480390572242c49883c904c2162a01cc5870c6a032405a805b0146123c05f805900da00e404b40a58056024c03c8011003602b42b385a30156028c05282d50b360adc48540a58b5e01e41a3834507c202942d340ad805603c40158093003a004400d830b0ace168c0558213014604240988590803b00740498079068e0d140cc8299072e17e405683e104bd0a6606485fb0c8a18e414982190c1e119406d85d484bf0e5c01e825f079217a402585f084bf004400d803d0bf20f24232832103ea17c405782ef0bad066600e80c902ce024c03c8199033e0e640c685e88333)))) (q (q (ReplayFast.packedGroup 6 0x1b409e82c30396143c1c5808b007e024c23e87bc8127046c07583b1085601b4161805f0396143c1c5808b007e063c1d1811b01d60ec402f83bb0f6a04cc3dd400f801e1c8435d812b001e1c8420b8092801f050c07e800f023205f4281813b12e2047c05f400f809e003a07ec143082e03f20a1c773027a218c45480c9033e013c455413d9152084c093883a826f0bfc1828440826b00fc1c2413181420802095c6ff009e101c391412784de2022092c44f101103a61428005017b0604404400388c2000a053c21101cd01de19884d2808321a41cc88668063083441e40178426039a007c181101d001605e800506c6001402080bd001e03c403b8031014e005c0b9846b125204940fe87be814f08e44478211116100c6018801680ef02f40028041001e01dc03cc20d042220fa03bc29b111900c606582110eed003e0568363064201dc0d080e9081e003c4b0845100620ecc10b80a7072a168c1d3407781e20a740068079111e01dc420407980f2032c03b875080f320b43b48127014207ec03c87ad03120ec2094c20d0ea1049e41682870ed1030e15c8134817b049c02080050252009405e804f018502f608d842b01d60e8c1d8806d08fa02f42378503031e084c41e8837095a04aa05ec313107e1ef405081fb017904a600284170082049c07ec0fd0252079c050807904260ec40c487bc8187030c4584129835a02d40f34127800a011c08ac22b06b5011e111846503d20942020c00502021c3406c826f0db500160238115000a0104427821110cd01061ab817d0a0625c40938041025205f42818971076a1152020c041025308443b4404182fa141c0d4850312e20ed43d6825b00820ec2093c777076a2232002c005017f06043ef4005822a02fc0c3817d0a0e06a4068822d0762096c0c08004817f0454093817d0a0e06a402780bf030e1efa05fc25b017d049e0e4811983021d0a08ac72102020844386410183021b6a07ec1810f9d0386390809384261bba023c0ad008e024c0704015843607cc00a409381fa024c20784510fbd024e080811501260db42078451101d024e0be850312e20ed421687790b42168c3a18093076e11440a3816b05060d3208ac101111e0db40e78768820305f42878289039204040f9821b049504061ab876881fb12d436d40e1808e038407e884f01ff083441040fd82fa141c0d4850312e2011441683b50ea2113c3e740e181b21c3206dc44f0db5036610686ee808f011c05640d780422552023c4a3048e011c01040c384262102060c2310e4502fe0c683b0817b00fc1e04015802a092c17981d2815b1ffc0568181110102b605e80ad0ee2113c3ff40ad913e02b445280cb0e3102b638c80ad1146073c44f40ad815a216444f83f111420dec1ef889d05720d642818971076902f610888a2815b083c41a826f0ffd005609481f3002902ae216820a8033096400082d30551003e0078019015603fa053c115024e07aa052c0a5037206ec48940a59232070c49b409387ba0dea015c0b50055022616684a91295021e101824d0411020e041891d037a241a041c1b103662412019c3070606054c0194079816a05f424783a50a0e021c25d407783f20532033c0a901421c32032c18101cd01760da81b30211014e11f820480930c3c0cd4047864209e201bc30f05c100b6016803680570c4c110401d8632017405380d6802f09bc063400782f20f92000c001000e18fc11e8001000e18fc1b5863d009e084430340078002001c3038079002e0f240154017800200742d280170842011c2f982130bc609bc2e64047843e10641d4838c802f00040038607003a18cc31e85a50192059c2c280b5002e037401a84950bc625ac0fa80d906420bec30a401788ca169410f85f303d20b8a003c001000e005c2f94007800200742d28047043a01e411a892d00920f2431d8463000d01260238001003a169410e82350b0a24b40648449068e0d14495804907c2118c31e4047803a091c0784017800200742d28079071a071c2a484430c7a08741c68419041a071c2f185490b9a0ff400b401d80020074108863d089e173200ec001003a181a015c18f0c75007600081810b99005e132863a800f084431e40018002001c009c0d108b208ec07581d4800f00040038079002e007400986230056189c023818d0bfd011e1e4804b0c3d00ae03c86230572013c1b885ff0c4a0d6428189710b8a0ed42f6826f04261772009c001002e011c009807906e20dec1e1804d073a00aa026c18301cd011e009807905660dec1e181ff0c2d004e00e80470c86004c0c686088027087409e8587002606242db404780f200740c682b3061e0cb428180410806060c2ea40418306031a015c2b3054e0f9a00ec1830b1d005e0c88000802707f41254001800e00040208013002e020c00e807905ae0aec0238073005623f2023c2570022005c2ce85a30b360974033827c808301e400e804100e616742d385a30292166a020c04700820b640098017010601e400e82bb068e0d14029890308ba0f8448083c90b5e013431340538b4e188c026c0f30569011e02082d90026005c0418079003a0aec1a383430772011c219804d11fe014c2d38623061e04fa029c2bb00a60bac213821708cd014e2ce839d0b59013615d80730b3a169c2d6837b07860a9c1e840478686) (q (ReplayFast.packedGroup 6 0x8e026802b004605a41f78036805701340494005802a03ac0038005005601040188047853a01ac06580d8806300ac094400581d60054003802b01260c4c002812900620b04196850312e20ed407f40418056024a01bc39501b100ae025802b006e0c4c002805500820fbc02340418eba1dd43bc87370582086c0204055806e00ac002831300aa0fbc1ca87230e3e1bfc16082e680ab05fc3a1402b848e03c40158036808f0c4c1ca81d30dfe0d4c364404180ee0d4a015c00506d6085c22e8313008e0cb4281897100561d7408e86ba805700ac1da86fe806f049c1b8877310c60fbc455849f099e0d4c3dc817f10110056003801500f209bc053401581d6001c01b821100de112400a80c9043a115c06e81c70a92112404580550081005600a80c080df08441f888b0806f03ac0038036802b08443608763002a1e0a035c72300d62102011c75d0ea2008c35d406b816a03e2020c0410eb900de1088777115200dc43388ad06260b0418b83b480ab110c00a872080a30aac0004037800a22a200ec00100e9001e0038051048e007423180f1009a00340d18055041a1bc43748037067a1baa028c00700a2007202fc08112ad0146123844f0316014202ac3fb00fe0584028404d848e0ff4231840f00fe0142011c1f904e900760038185014d001e00e804d000e008c10684791086076c3aa4023889e0e4a003c0b9003a013400380b3017e012c01e80e104361c9413186be803b02e4003802300be01ac24689510a0a009c28182cd010a091c07a80ad046a083435a86f70ade15b436780c9043a037c0628147003a01c403780bb1242111c2588054815b02b410686b5072e1b92035c05f004602e40038085048e03d400680a300d625440ed850703520a7c05882351212092448340b1841a1d32035c0a3001a021412380f500d608d4484848b043a03a2035c0ad041a036c411405f804602e40268007010a091c07a844f0476046c02f89510a0e06a419d820d053e1f1202fc00d091a028c1068909108e086c411402381720134003810d0046012e11a81cc8047103c18c80ad0046254416685030a0a009c23980b101fa1b442ba85730d6e1144064821d009601ac06f80c50df600741e283c705ee108c038806f0176017c0a2894c81fb254428782890632041c10d836702fe0d4c35840b192a2143c1c5840f01b6076c080845102fe1d6c09a8732804702b420780fd0e021af436e802302fe02c207ec0a301b61d7c0808453016a1144085885a815b03f4056410d817202ce0428247016503a6106875281730134106800701d6043405c8235039a192c32d81db0d0d02e605c865301d2195a05cc0b90cba076c34940b98172055c0f981130cc5043612381890901041e36e84b70d6502b639486c3015a1c1a080c73b03b61f8207ec0fd10de076c3b240fd82ae07cc3bf83870ec903ae123835681d3193425b864681b7086c14f81f3083902f6068823b12c50136003804d017a091c2358211048e03d406d826f01cd036e00689110152028c37a40bf8f021cb40ed88b4817b013400380db042202fc05e87050ec6076c43640bd843602f4064815705261c9a06dc24701ea11ac10880bf01b6090411d808102da24b449a821b0792218206dc8b301d21caa05fc72f116e22e443a86af129606ac14f40bd8832086c193831905ba16a42d586c10172065c14f81f3090e1224106829502760a2c4b581e503c6113421e837907e60e4408640b18e0207c436540ad81920402034c0a90521001e0838007023202c4034824306d6104c1e183df017a02fc213871b015a1b6205fc6c104261ad413786b2817b1954109864904de192a058c107000e04640348243022901a618c843300d20dec22e83df01fa0fac2818971017a02c435b813f0df902c618c83eb0a0625c41da80b0817b19341da8646800f041c0348007017e11740b980bd03b6036a070c0eb02ae00f205fc45d014602fc0be81db01c102fe22e80bf08ba030208ec1f31251001e219824701ea091422d800701c904661b6821105be039a08ac36b01f9041e1b8804c8203086414940fd84221c9a026c211009903ae3bd80e9807a02e415040e18a0e06a408382110ec5036e10682110ead0306108877c817f055c108886c817b083410888448163084436040ad842609bc3764093841a20ea045c2111151011e16082bf1135003e0fd80b08017063c007800b0e3e036c005871d01d202b4160800f01820c7435d832d0a06127c02386fe8093100418d814e8017022c0be850f0716003c0248227085a034410480e9015a113c116800b0762017c161811501a208b41d88227030e057c0ad809101ca00fc12788f303b21e92045c00f024a01260c780e9015a01240c683b1058603bc0be850f0716003c118808b0126003405e4093812605f42848377029502f607480ad0762017c0c081870122002c01f82290f39024e3ba803d072e22ba024c8a7009220ec050800d0ee6003c11888ab044a022c431821f03de2452045c047001d01263b9800f046222ac07480ad0092218c24f8527031a0ec4162814a809318cc318811c801f040405e808b001e024c43380d101d202b411683b10092061c3de4093831e003c068822d03020ec407480ad048e0d041e9802104cd022e007802501c203a400780ad023603ac1d8805f0856) (ReplayFast.packedGroup 6 0xc428404d80061a7201ec0d10156082411b839a806b00940158005006a000c3b68711016a20c4445805d022500d60028035009a1db401581c5007a0724388404d800600aa005c4b5001500ce019800a80932594005404780c6002a022c1850015010e1db800a808300940088040807301840054035800a2262015c025005500a600280250ed900060008028803b009400285d90206041400e85970426182c06880aa803b001400e80250bb215e401a8602805b05fc005401d8206041410b8202803711440054019804a001441840118306002a000c025005a000400c82d10696004400d801c8033001400c402f889e002a00cc075003218242ff860505821274282896b0af6027c2fe401d803a011a00cc019005b009401680050af500b6012802f005a00140518604805f00142ac402d804a001417c807502ce000c00a8598804b06040054023828e002a010c1590015007e11a816280170014063804f000a031c005801f00460014063846500f2050200fc00500420014063800b102a075c00280c70e8a00943f0840701ce0fb400f4025800a105c063402384aa039a00ec07b0039005605a833f07d5004e05a81308017002c2328013010a000c07781408017002c00a806900c9005600a80130016254400b80250302002c0098951082e140c4b880170da20e3423b40178a0e06a428280270a0625c406480a3016a124c13b805a802b000c00a81810e7100560c7841703020c4c0098003002a1d1c39d82f50271005600186b28027004c2328023031a005c0058003062600b40548014805b1194027868d06ce19fc07782e28027063400b81810025008e00580170006063432d80a90426199423280030029005e0c6804f002e105c0468397030219b200fc40f0112100423281f5035e043c1908496802f000c0c08658802b003407789108027005c3354003803e00540098023000a000c03b401f8006015a009c015005a008c009800301ea007c017817d0a0e06a40228005001a0744109846310a900be01680230026001400180f5003e00bc389846300ce0b92017c213004500b60028003004600b400980c7003e03d400681d1089e11aa016c013000a000c07a864f0e2a1c444a58503048201b4040804d0e15008e001801301ea077c00f8003000a004c07a86810dce05f42818833002a008c41885070352207412d818b0f35008e120806d01020134415401586c6000e0018015089e089c00280d6802b063c011817d0a0e06a40178045014200b4068822f0a06004c00f8039001e039c0a3804310ea00f4043895700da020400a8860808710ac1d1806d08fa1f043e180150f6d00e635786ad0d2e01c4215402f805a004c00f868b031e05f4425802f0a0604ec42480e7104a034411780bd028e107c043803902de255a017c17d0a0610ac1d1806d107201340178848805b063c1098165004605f428381a9005a007c281804304b601240c387a0809308bc011801f011605f4281813b0a0e06a412d8049030e1e7a024c421007206043e6404381a208bc01e87c5028e021c4ab806d01020122016c21301a208bc0be85030276004c00f868d0d1210843358147005a19fc043803912ae0204341402d88560e8c03680150d05008e001822701a2007c002802308ca10b4005800d041200b4054810912220fec0df802108a204bc489816102a100b600f802583021b3a011c023004a00b4395802f8326039a016c0130caa1cbc00f894b0a0604ec0738705044e03440a3802f010e107c4ab803901021c6a012c2130046007c37b86f5004a063c37940258842007c37280130c96089c068894b0a061b3c09d81470072021c02f86ec8047009403e8213044e07b400f800b001a02a408483fb01261cac234807f014a008c01686cd00862332049c00b004a084c397842b00da04841d1871a80fb009400982130ca90096005801f004a064c3674025803e10ac03683a3004901de0be8507035201141b68076800708cc00140778426215202bc00500ae113c0634057800a007c37382130e2501264138015103d009637986f702421bb2011c6e904261c5a00fc049089e012416f8049030a009403b80f502fa141408b85030092069c1898323000a11ac460823b004602f40a3824108ea107c491807d003e044448f809301f6033402b82fc812712c425983bf02ba03dc10a835d06c210ea03bc183009300140638025831e06040128005004207da012c181009201dc0be85070352009420a803d04b604e2024c025016e060433c402580920092044c46506d100ce0aa8032804b01dc0128181045e04e401f808900da0cda012c0b7004a02360c0867c804b0604012407d8102000403e4025816e05f4281813b045e0094073866d084200e4339808b81020cda038c06d002a01c203bc18100ee1b7a024c465009101de05b81810c921b8c4a5850300ee01e6002802080ef034411780e503c201b402686d88093103c09b822701a210b4104840d009101d6002860680e700143b5407181021a9201bc005014600da037c0050edd01ae002865e80ab00143b34051800a1a62026c2bd0549012e05a848e808f09640284041800a1a7a01bc0670dcd00c600287b0805700144484023819e075200ac3c90185001e039808c800b0054002800701d600c40158023009a011a018c04d0251))) (q (q (ReplayFast.packedGroup 5 0xec00a40018082000401a802103bd0006020802b000200140328311006a00a421982f1027e01d2004c085001100860428020804b00140304019800a01ba008c00500b50006000845d00690006000812f008600440208035004a11ec0388083008e24ca000c0350002103c00c4001834e0002025c1c500950136002804f0099005e00e8005002d0076008801c809b0014028404787be0b62018c067008d007600e800500990076002801d00f2017c02981cf00d5007602f801d01460ec200ec0770062084c0e2801c8063017c03c807b065e00c2029c053010d0096002807e802f009400b4067804a019a026c0250099013e012804e80e700940394037804a00da035c02500d5021e01284b8810700940794081804a03c203fc025110901f6012888280f700943474079804a1a7203bc0250d4101d6012888880df0094385406d804a221a034c0250e190196012889680c700943874061804a1be202dc0250e290166012882e80af00943734055804a11aa028c0250eb1012e012874e808f009435c403d804a225201cc02510a1006e002801a806300b4009401b804a1c2401c801b00aa0c4c018887f06ce21340e28829050e017443c403186e20094384802510fa006c02a8213105200c443f8407038a2132018c0250072006c02a8395042e0e041e183df006209c4008805080730094002887a8063009402b4021804a03d2009c005004a1b1c012806300c2004c3d4803905e2009439a80c900d2008401280a1032a00f2009c02500c21cd4031817d072a141c10b81a90f4e00c41b58069025a1e6c009803c806300e402380250062018c0308735009601b43d382c7050203c402c82d10cd20ba4178846a80b300941568096808f009401c80610e6a018c167804a807300943d580610e6a018c18980c90072009401ec0110cd100e605a82bb062e0ffa010c1c50f35006e012800310f5001e005842d008e010c010803900b20094190801b01a608241998217007a01bc003403d80860084012802f0129001e0418019000a1a043a7882b00ca0324003401b80360fec0238043004200e4012803d01da020c02d80050d021d3c04c882c807b10b401e40478036010c0108075008e103c0574075813602740554071858a0b0c015406f8476038a034c6c70e6a1ecc3d781c90f45019e001870e802f224c001806f062621f40ee8713002e2232032c82b057a1a02031c0050f5d01361d8869d00c61a0402f812307f60134079800d0381018e34e830d0d4607143478367009a197a030c0030f5d017e01280050c9d016e00286e6803b00943404001803a000200cc0450031015e0028876809f) (ReplayFast.packedGroup 3 0x72000c007000600b40098045000205f4287838b0a0e06a418980050016007416682f50122005406a804d001e012a003c01b000e01cc004801d004200b4009803f008a23440ef80548013007401680088037001c0178072801700fc00e4007808a001c00e80010596006a003c01f008a000400e802d0026005406480050046002c02c80a1001e121c2448971004e05d40bb821700fa01240198006801700740168013007e00140e2803906e2002c01e807d093e120c1c2401f803a00b4009803f008a000400a8005002e084c0118059003e00e4203803d06f60bc41e1806d057a023a00ac17d0a1e0e2c18982cd007e)) (q (ReplayFast.packedGroup 1 0x174483400386e20014000800900b6018c018837b05e20f0c00180188013000400280630062005c1098057072e07140124007800200140344003884e) (ReplayFast.packedGroup 0 0x38001000a018c01880670102000c0088397004a07140068057006e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15537 : (runProg 6 (evenMask 217) (s15537,get4 s15537 0) p15537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h64 h78 h87 h88 h92 h93 h108 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15537 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5483 u22 22) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u93 Z1503 93),Z2965,Z4564⟩,⟨⟨(R u87 Z346 87),(R Z5762 u106 106),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u109 Z1918 109),Z3341,Z4828⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7160,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2316 109),Z3756,(R (R Z4997 u76 76) u112 112)⟩,⟨(R u88 (R u87 Z1229 87) 88),(R Z2650 u60 60),(R Z4096 u76 76),Z5309⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5592 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1593 u23 23) u29 29),(R u45 Z3108 45),(R Z4632 u112 112)⟩,⟨⟨(R u14 Z471 14),(R Z5824 u106 106),(R u14 Z471 14),(R u14 Z471 14)⟩,Z2017,Z3489,Z4866⟩,⟨⟨Z960,(R Z7324 u16 16),Z960,Z960⟩,(R u109 Z2363 109),Z3811,(R (R Z5045 u76 76) u106 106)⟩,⟨(R u93 Z1281 93),(R Z2759 u22 22),(R Z4230 u106 106),Z5351⟩⟩,⟨⟨⟨Z159,(R Z5642 u106 106),Z159,Z159⟩,(R u87 Z1615 87),(R Z3207 u94 94),Z4716⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z6289 u16 16) u64 64),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z2063,Z3585,(R Z4935 u76 76)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z7822 u64 64),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u113 Z2507 113),Z3880,(R Z5214 u22 22)⟩,⟨(R u30 Z1326 30),Z2786,(R Z4331 u22 22),Z5413⟩⟩,⟨⟨⟨Z289,Z5691,Z289,Z289⟩,Z1754,(R u124 Z3297 124),(R Z4778 u106 106)⟩,⟨⟨(R Z749 u16 16),Z6869,(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z2176 u44 44),Z3653,(R (R Z4964 u22 22) u76 76)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R u49 Z2531 49),Z4036,Z5254⟩,⟨Z1371,Z2834,(R Z4448 u106 106),(R (R Z5449 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5494 u22 22) u106 106) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u93 Z1516 93) u94 94),(R u124 Z2976 124),Z4576⟩,⟨⟨Z357,Z5770,Z357,Z357⟩,Z1960,Z3433,Z4834⟩,⟨⟨(R Z905 u22 22),(R Z7180 u16 16),(R Z905 u22 22),(R Z905 u22 22)⟩,(R u109 Z2327 109),Z3761,(R (R Z5012 u76 76) u100 100)⟩,⟨(R u88 (R u87 Z1233 87) 88),(R u124 Z2672 124),(R Z4116 u76 76),(R Z5317 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5608 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1602 93),(R u109 Z3137 109),(R Z4652 u106 106)⟩,⟨⟨(R u14 Z478 14),(R (R Z5855 u106 106) u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R Z2043 u99 99) u111 111),Z3501,(R Z4892 u106 106)⟩,⟨⟨(R u87 Z980 87),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u87 Z980 87),(R u87 Z980 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3829,(R (R Z5050 u76 76) u112 112)⟩,⟨(R u30 Z1308 30),Z2769,Z4245,Z5374⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5648,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u30 Z1626 30),Z3211,(R (R Z4736 u22 22) u76 76)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z6748 u16 16),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z2067,Z3608,(R (R Z4946 u76 76) u106 106)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R u113 Z2518 113),Z3886,(R Z5220 u22 22)⟩,⟨Z1353,Z2795,(R (R Z4348 u22 22) u106 106),(R (R Z5434 u22 22) u100 100)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R Z5697 u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,(R (R Z1781 u100 100) u106 106),(R u124 Z3308 124),Z4789⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R Z6873 u64 64),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,(R u43 Z2222 43),Z3680,(R (R Z4982 u76 76) u100 100)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R u113 Z2551 113),(R (R Z4062 u22 22) u76 76),(R Z5271 u106 106)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R Z2866 u24 24) u64 64),Z4476,(R (R Z5464 u22 22) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5499 u22 22) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u30 (R u14 Z1535 14) 30),(R u124 Z2987 124),(R Z4596 u100 100)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5779 u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1967,Z3458,(R Z4843 u106 106)⟩,⟨⟨Z926,(R (R Z7187 u16 16) u64 64),Z926,Z926⟩,(R u45 Z2332 45),Z3765,(R Z5017 u76 76)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R u49 Z2692 49),Z4204,(R (R Z5321 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5613,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u87 Z1607 87),(R u109 Z3145 109),(R (R Z4674 u106 106) u112 112)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z5862 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,Z2050,Z3521,(R Z4921 u76 76)⟩,⟨⟨Z1004,(R Z7385 u16 16),Z1004,Z1004⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3843,(R Z5193 u22 22)⟩,⟨(R u30 Z1318 30),Z2776,(R Z4280 u100 100),Z5378⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5667 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1674 u92 92) u94 94),(R Z3236 u64 64),(R (R Z4745 u76 76) u106 106)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6778 u16 16) u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2079,Z3616,(R (R Z4954 u22 22) u76 76)⟩,⟨Z1128,(R u49 Z2523 49),Z3984,(R Z5241 u106 106)⟩,⟨(R (R Z1359 u92 92) u94 94),Z2815,(R Z4362 u22 22),(R (R Z5438 u22 22) u112 112)⟩⟩,⟨⟨⟨Z305,Z5703,Z305,Z305⟩,Z1840,Z3320,(R (R Z4804 u22 22) u100 100)⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R Z6958 u64 64),(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z826 u76 76) u78 78) u112 112)⟩,(R u45 Z2299 45),Z3708,(R (R Z4986 u76 76) u112 112)⟩,⟨(R u87 Z1186 87),(R u113 Z2557 113),(R Z4072 u76 76),(R Z5286 u106 106)⟩,⟨Z1418,(R u49 Z2898 49),(R Z4492 u106 106),(R Z5469 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5505 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1578,(R u43 Z3018 43),(R Z4616 u100 100)⟩,⟨⟨(R u1 Z414 1),Z5785,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1992,Z3464,(R Z4859 u100 100)⟩,⟨⟨Z934,(R (R Z7256 u64 64) u92 92),Z934,Z934⟩,(R u45 (R u14 Z2336 14) 45),Z3794,(R (R Z5030 u76 76) u106 106)⟩,⟨(R u88 Z1247 88),Z2731,Z4216,(R Z5326 u22 22)⟩⟩,⟨⟨⟨Z141,Z5636,Z141,Z141⟩,(R u93 Z1611 93),(R u30 Z3176 30),(R Z4692 u106 106)⟩,⟨⟨(R u43 Z522 43),Z5871,(R u43 Z522 43),(R u43 Z522 43)⟩,Z2057,Z3557,(R Z4927 u76 76)⟩,⟨⟨(R u88 Z1028 88),(R Z7487 u64 64),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u49 Z2495 49),Z3866,(R Z5209 u22 22)⟩,⟨Z1322,Z2781,Z4308,(R (R Z5403 u106 106) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z5681 u106 106),Z247,Z247⟩,(R u113 (R u65 Z1723 65) 113),(R (R Z3262 u111 111) u123 123),(R Z4769 u22 22)⟩,⟨⟨Z724,Z6833,Z724,Z724⟩,(R Z2099 u112 112),Z3632,(R (R Z4959 u22 22) u76 76)⟩,⟨(R Z1146 u94 94),(R u49 Z2527 49),Z4012,Z5248⟩,⟨Z1365,(R u87 Z2823 87),Z4430,(R Z5444 u22 22)⟩⟩,⟨⟨⟨(R u87 Z334 87),(R (R Z5755 u100 100) u106 106),(R u87 Z334 87),(R u87 Z334 87)⟩,(R Z1861 u44 44),Z3325,(R Z4809 u22 22)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7026 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 Z2310 45),Z3716,(R Z4992 u76 76)⟩,⟨(R u87 Z1190 87),(R u49 Z2591 49),(R Z4082 u76 76),(R Z5302 u106 106)⟩,⟨Z1425,(R (R Z2942 u105 105) u123 123),Z4508,(R (R Z5477 u22 22) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5488 u22 22) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R u93 Z1513 93) u94 94),(R Z2968 u60 60),(R Z4566 u106 106)⟩,⟨⟨Z348,(R Z5763 u112 112),Z348,Z348⟩,(R u109 Z1924 109),Z3392,Z4831⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7162 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2317 109),Z3758,(R Z4998 u76 76)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z2652 u60 60),(R (R Z4100 u76 76) u106 106),Z5312⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5593 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u93 Z1599 93),(R u45 Z3117 45),Z4636⟩,⟨⟨(R u14 Z472 14),(R Z5826 u106 106),(R u14 Z472 14),(R u14 Z472 14)⟩,Z2018,Z3491,Z4867⟩,⟨⟨(R Z962 u23 23),(R (R Z7331 u16 16) u64 64),(R Z962 u23 23),(R Z962 u23 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3818,(R (R Z5046 u76 76) u106 106)⟩,⟨Z1284,Z2762,(R Z4232 u106 106),Z5353⟩⟩,⟨⟨⟨Z160,(R Z5643 u112 112),Z160,Z160⟩,(R u87 Z1616 87),(R Z3208 u94 94),Z4720⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z6705 u64 64),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z2064,Z3587,(R Z4936 u76 76)⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z7839 u64 64),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,(R u113 Z2509 113),Z3881,(R (R Z5216 u22 22) u106 106)⟩,⟨Z1327,Z2787,(R (R Z4333 u22 22) u100 100),Z5417⟩⟩,⟨⟨⟨Z292,(R (R Z5693 u106 106) u112 112),Z292,Z292⟩,Z1756,(R u124 Z3301 124),(R Z4779 u112 112)⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z6870,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,(R Z2177 u44 44),Z3654,(R (R Z4965 u22 22) u76 76)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R u49 Z2532 49),Z4044,Z5256⟩,⟨Z1383,Z2840,(R Z4452 u112 112),(R Z5450 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5495 u22 22) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u93 Z1517 93) u94 94),Z2979,Z4582⟩,⟨⟨(R Z375 u16 16),(R Z5775 u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1962,Z3434,Z4836⟩,⟨⟨(R Z906 u22 22),(R Z7182 u16 16),(R Z906 u22 22),(R Z906 u22 22)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3762,(R Z5014 u76 76)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z2677 u100 100),(R Z4120 u76 76),(R (R Z5318 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5610,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1604,(R u109 Z3139 109),(R Z4656 u112 112)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5856 u106 106) u112 112),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R (R Z2044 u99 99) u111 111),Z3503,(R Z4893 u106 106)⟩,⟨⟨Z989,(R Z7374 u16 16),Z989,Z989⟩,(R (R Z2456 u44 44) u64 64),Z3830,(R Z5052 u76 76)⟩,⟨Z1309,Z2771,Z4247,Z5375⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5652,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z3232 u64 64),(R Z4738 u76 76)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z6758,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,Z2068,Z3609,(R (R Z4947 u76 76) u112 112)⟩,⟨(R u88 Z1122 88),(R u113 Z2520 113),Z3942,(R Z5221 u22 22)⟩,⟨(R (R Z1354 u92 92) u94 94),Z2801,(R (R Z4350 u22 22) u112 112),(R Z5435 u22 22)⟩⟩,⟨⟨⟨(R Z299 u78 78),(R Z5698 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,(R Z1782 u106 106),(R Z3314 u112 112),(R Z4800 u22 22)⟩,⟨⟨Z811,(R Z6901 u16 16),Z811,Z811⟩,(R u43 Z2223 43),Z3683,(R Z4983 u76 76)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R u113 Z2552 113),(R (R Z4064 u22 22) u76 76),(R Z5272 u112 112)⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),Z2867,(R Z4480 u100 100),(R Z5466 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5501 u22 22) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u30 (R u14 Z1538 14) 30),Z2990,(R (R Z4600 u100 100) u106 106)⟩,⟨⟨Z388,(R Z5781 u112 112),Z388,Z388⟩,Z1969,Z3460,(R Z4844 u112 112)⟩,⟨⟨Z930,(R Z7201 u64 64),Z930,Z930⟩,(R u45 (R u14 Z2333 14) 45),Z3767,(R Z5019 u76 76)⟩,⟨(R u88 Z1242 88),(R u49 Z2694 49),Z4206,(R (R Z5322 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5616,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1608,(R u109 (R u93 Z3147 93) 109),(R (R Z4676 u106 106) u112 112)⟩,⟨⟨(R u43 Z516 43),(R Z5864 u112 112),(R u43 Z516 43),(R u43 Z516 43)⟩,Z2051,Z3522,(R (R Z4922 u22 22) u76 76)⟩,⟨⟨(R u88 Z1016 88),(R (R Z7387 u16 16) u64 64),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u49 Z2490 49),Z3847,Z5196⟩,⟨(R u30 Z1319 30),Z2777,Z4284,Z5381⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5668,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1678,Z3237,(R (R Z4746 u76 76) u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6787,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2085,Z3618,(R (R Z4956 u22 22) u76 76)⟩,⟨(R u88 Z1133 88),(R u49 Z2524 49),(R Z3992 u22 22),(R Z5242 u112 112)⟩,⟨Z1360,Z2818,(R Z4364 u22 22),(R Z5439 u22 22)⟩⟩,⟨⟨⟨Z309,Z5704,Z309,Z309⟩,Z1841,Z3321,(R Z4806 u22 22)⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R (R Z7000 u64 64) u92 92),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,(R u45 Z2300 45),Z3710,(R Z4987 u76 76)⟩,⟨(R u87 Z1187 87),(R u113 Z2558 113),(R Z4073 u76 76),(R (R Z5298 u106 106) u112 112)⟩,⟨Z1419,(R u49 Z2902 49),(R Z4496 u112 112),(R Z5471 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5508 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1579,(R u124 Z3089 124),(R Z4620 u100 100)⟩,⟨⟨(R u65 Z437 65),(R (R Z5803 u100 100) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1994,Z3465,(R Z4862 u106 106)⟩,⟨⟨(R Z957 u23 23),(R Z7291 u64 64),(R Z957 u23 23),(R Z957 u23 23)⟩,(R u45 Z2337 45),Z3797,(R Z5040 u76 76)⟩,⟨(R Z1275 u29 29),Z2734,(R Z4220 u100 100),Z5342⟩⟩,⟨⟨⟨Z146,(R (R Z5638 u106 106) u112 112),Z146,Z146⟩,(R u93 (R u87 Z1612 87) 93),(R Z3179 u64 64),(R Z4696 u112 112)⟩,⟨⟨(R u43 Z525 43),Z6005,(R u43 Z525 43),(R u43 Z525 43)⟩,Z2058,Z3559,(R (R Z4931 u76 76) u106 106)⟩,⟨⟨Z1042,(R Z7802 u64 64),Z1042,Z1042⟩,(R u49 Z2496 49),Z3868,(R Z5210 u22 22)⟩,⟨Z1323,Z2782,(R Z4321 u22 22),(R Z5404 u106 106)⟩⟩,⟨⟨⟨(R u14 Z249 14),(R Z5682 u112 112),(R u14 Z249 14),(R u14 Z249 14)⟩,Z1731,(R (R Z3263 u111 111) u123 123),Z4771⟩,⟨⟨(R Z746 u16 16),(R Z6842 u92 92),(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R Z2100 u100 100) u112 112),Z3637,(R (R (R Z4960 u22 22) u76 76) u106 106)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R u49 Z2528 49),(R Z4016 u100 100),Z5250⟩,⟨Z1367,(R u87 Z2828 87),Z4432,(R (R Z5445 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u87 Z336 87),(R (R Z5756 u100 100) u112 112),(R u87 Z336 87),(R u87 Z336 87)⟩,(R Z1862 u44 44),Z3327,(R Z4811 u22 22)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7037 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u45 Z2311 45),Z3719,(R Z4994 u76 76)⟩,⟨(R u87 Z1191 87),(R u113 Z2605 113),(R Z4084 u76 76),(R Z5303 u112 112)⟩,⟨Z1427,Z2946,Z4512,(R (R Z5479 u22 22) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5489 u22 22) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u93 Z1514 93) u94 94),(R Z2972 u60 60),(R Z4568 u106 106)⟩,⟨⟨Z353,Z5764,Z353,Z353⟩,Z1943,Z3399,(R Z4832 u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7173 u16 16),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2325 109),Z3759,(R Z5000 u76 76)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R u124 Z2659 124),(R (R Z4104 u76 76) u112 112),(R Z5314 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5596,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 (R u87 Z1600 87) 93),(R u45 Z3119 45),Z4644⟩,⟨⟨Z475,(R Z5827 u106 106),Z475,Z475⟩,Z2020,Z3498,Z4887⟩,⟨⟨(R u87 Z967 87),(R (R Z7354 u16 16) u92 92),(R u87 Z967 87),(R u87 Z967 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3823,(R (R Z5047 u76 76) u112 112)⟩,⟨Z1304,Z2764,(R Z4236 u112 112),(R Z5357 u106 106)⟩⟩,⟨⟨⟨Z161,(R Z5645 u112 112),Z161,Z161⟩,(R u87 Z1618 87),(R Z3209 u94 94),Z4732⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z6725,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z2065,Z3598,(R (R Z4937 u22 22) u76 76)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R Z7841 u64 64),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,(R u113 Z2513 113),Z3883,(R (R Z5217 u22 22) u112 112)⟩,⟨Z1341,Z2789,(R Z4340 u22 22),(R Z5431 u22 22)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5694 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,(R (R Z1778 u100 100) u106 106),(R u124 Z3303 124),Z4782⟩,⟨⟨(R Z774 u111 111),Z6871,(R Z774 u111 111),(R Z774 u111 111)⟩,(R Z2178 u44 44),Z3656,(R Z4979 u76 76)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R u113 Z2549 113),Z4048,Z5257⟩,⟨Z1385,Z2841,Z4456,(R Z5452 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5497 u22 22) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u30 (R u14 Z1531 14) 30),(R u124 Z2983 124),Z4584⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5777 u106 106),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,Z1964,Z3439,Z4837⟩,⟨⟨(R Z908 u22 22),(R Z7185 u16 16),(R Z908 u22 22),(R Z908 u22 22)⟩,(R u45 Z2330 45),Z3763,(R (R Z5015 u76 76) u106 106)⟩,⟨(R u88 (R u87 Z1235 87) 88),Z2681,(R Z4194 u22 22),(R Z5319 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5611 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1605,(R u109 (R u93 Z3141 93) 109),Z4668⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z5858 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,(R Z2046 u111 111),Z3517,Z4899⟩,⟨⟨Z991,(R (R Z7376 u16 16) u64 64),Z991,Z991⟩,(R (R Z2457 u16 16) u44 44),Z3831,(R Z5053 u76 76)⟩,⟨(R u30 Z1312 30),Z2774,Z4248,(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5663 u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u88 Z1659 88),(R Z3234 u64 64),(R Z4739 u76 76)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z6763 u64 64),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,Z2069,Z3613,(R Z4950 u76 76)⟩,⟨(R u88 Z1124 88),(R u113 Z2521 113),Z3966,Z5235⟩,⟨(R (R Z1355 u92 92) u94 94),Z2804,(R (R Z4352 u22 22) u112 112),(R Z5436 u22 22)⟩⟩,⟨⟨⟨Z300,(R Z5700 u112 112),Z300,Z300⟩,(R u43 Z1789 43),Z3317,(R Z4801 u22 22)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z6926 u16 16),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,(R u43 Z2224 43),Z3684,(R Z4984 u76 76)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R u113 Z2553 113),(R Z4069 u76 76),Z5273⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R u88 Z2879 88),Z4484,(R (R Z5467 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5502 u22 22) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u30 (R (R Z1541 u22 22) u29 29) 30),(R Z2997 u106 106),(R (R Z4604 u100 100) u112 112)⟩,⟨⟨(R u88 Z393 88),(R Z5782 u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,Z1988,Z3462,Z4845⟩,⟨⟨Z932,(R Z7249 u92 92),Z932,Z932⟩,(R u45 Z2334 45),Z3773,(R Z5020 u76 76)⟩,⟨(R u88 Z1244 88),(R u113 Z2708 113),Z4208,(R Z5323 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5626 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 (R u87 Z1609 87) 93),Z3158,(R Z4680 u106 106)⟩,⟨⟨(R u43 Z519 43),(R Z5865 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,Z2053,Z3553,(R Z4924 u76 76)⟩,⟨⟨Z1018,(R (R Z7396 u16 16) u64 64),Z1018,Z1018⟩,(R u49 Z2491 49),Z3854,Z5198⟩,⟨(R u30 Z1320 30),Z2778,(R Z4292 u106 106),(R Z5397 u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5670,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z3258 u111 111) u123 123),(R Z4749 u76 76)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z6800,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,Z2091,Z3619,(R (R (R Z4957 u22 22) u76 76) u100 100)⟩,⟨(R u88 Z1134 88),(R u49 Z2525 49),Z4000,Z5243⟩,⟨Z1361,Z2821,(R Z4368 u22 22),(R Z5441 u22 22)⟩⟩,⟨⟨⟨(R u87 Z329 87),Z5707,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1850,Z3322,(R (R Z4807 u22 22) u106 106)⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u112 112),(R Z7015 u64 64),(R (R (R Z829 u76 76) u78 78) u112 112),(R (R (R Z829 u76 76) u78 78) u112 112)⟩,(R u45 Z2301 45),Z3712,(R Z4989 u76 76)⟩,⟨(R u87 Z1188 87),(R u49 Z2579 49),(R Z4075 u76 76),(R Z5299 u106 106)⟩,⟨Z1421,(R u113 Z2928 113),Z4497,(R Z5472 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5588,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1582,(R u124 (R (R Z3100 u92 92) u123 123) 124),Z4624⟩,⟨⟨(R u65 Z440 65),(R Z5817 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1995,Z3467,(R Z4863 u112 112)⟩,⟨⟨(R Z958 u23 23),(R (R Z7297 u16 16) u92 92),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u45 (R u14 Z2338 14) 45),Z3800,(R (R (R Z5042 u76 76) u106 106) u112 112)⟩,⟨(R Z1276 u29 29),Z2748,Z4224,(R Z5346 u106 106)⟩⟩,⟨⟨⟨Z152,(R Z5639 u106 106),Z152,Z152⟩,(R u93 (R u87 Z1613 87) 93),Z3205,(R Z4704 u112 112)⟩,⟨⟨(R u43 Z531 43),Z6007,(R u43 Z531 43),(R u43 Z531 43)⟩,Z2059,Z3572,(R (R Z4932 u76 76) u112 112)⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z7803,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,(R u49 Z2499 49),Z3874,(R Z5212 u22 22)⟩,⟨(R u30 Z1324 30),Z2783,(R Z4324 u22 22),(R Z5406 u106 106)⟩⟩,⟨⟨⟨(R u14 Z258 14),Z5683,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1742,(R u124 Z3291 124),Z4772⟩,⟨⟨(R Z747 u16 16),Z6857,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u45 (R u43 Z2103 43) 45),Z3641,(R (R (R Z4961 u22 22) u76 76) u112 112)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R u49 Z2529 49),Z4020,(R Z5252 u106 106)⟩,⟨Z1368,(R u87 Z2831 87),Z4440,(R Z5446 u22 22)⟩⟩,⟨⟨⟨(R u87 Z340 87),(R Z5759 u100 100),(R u87 Z340 87),(R u87 Z340 87)⟩,(R Z1863 u44 44),Z3333,(R Z4812 u22 22)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7062 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u45 Z2312 45),Z3722,(R Z4995 u76 76)⟩,⟨(R u87 Z1192 87),(R (R Z2626 u99 99) u123 123),(R (R Z4088 u76 76) u100 100),(R Z5305 u112 112)⟩,⟨Z1430,Z2952,(R Z4556 u100 100),(R (R Z5480 u22 22) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5492 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R u93 Z1515 93) u94 94),(R u124 Z2973 124),(R Z4572 u112 112)⟩,⟨⟨Z354,(R Z5769 u112 112),Z354,Z354⟩,Z1950,Z3432,(R Z4833 u112 112)⟩,⟨⟨(R Z904 u22 22),(R (R Z7178 u16 16) u92 92),(R Z904 u22 22),(R Z904 u22 22)⟩,(R u109 Z2326 109),Z3760,(R Z5001 u76 76)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R u124 Z2665 124),(R Z4108 u76 76),(R Z5315 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5597,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1601 93),(R u109 Z3134 109),Z4648⟩,⟨⟨(R u14 Z477 14),(R (R Z5853 u106 106) u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,Z2021,Z3500,(R (R Z4889 u106 106) u112 112)⟩,⟨⟨Z971,(R (R Z7360 u16 16) u92 92),Z971,Z971⟩,(R u45 (R u43 Z2394 43) 45),Z3826,(R (R Z5049 u76 76) u112 112)⟩,⟨Z1307,Z2768,Z4240,(R Z5373 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5646 u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1625,(R Z3210 u94 94),(R Z4734 u76 76)⟩,⟨⟨Z618,Z6742,Z618,Z618⟩,Z2066,Z3602,(R Z4942 u76 76)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R u113 Z2516 113),Z3885,(R Z5218 u22 22)⟩,⟨Z1342,Z2792,(R Z4344 u22 22),(R Z5433 u22 22)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z5696 u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,(R Z1780 u100 100),Z3305,(R Z4784 u22 22)⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z6872,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,(R u43 Z2221 43),Z3672,(R Z4981 u76 76)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R u113 Z2550 113),(R Z4056 u76 76),(R Z5268 u100 100)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z2864 u24 24) u64 64),Z4468,(R Z5453 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5498 u22 22) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u30 Z1532 30),(R u124 Z2985 124),Z4588⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5778 u106 106),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1965,Z3452,Z4839⟩,⟨⟨Z924,(R Z7186 u16 16),Z924,Z924⟩,(R u45 Z2331 45),Z3764,(R (R Z5016 u76 76) u112 112)⟩,⟨(R u88 (R u87 Z1236 87) 88),(R u49 Z2688 49),(R Z4196 u22 22),(R Z5320 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5612 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u87 Z1606 87),(R u109 Z3143 109),Z4672⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5859 u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z2049,Z3519,Z4903⟩,⟨⟨Z998,(R Z7384 u16 16),Z998,Z998⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3842,(R Z5056 u76 76)⟩,⟨Z1316,Z2775,Z4252,(R Z5377 u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5666 u106 106),Z194,Z194⟩,(R u88 Z1671 88),(R Z3235 u64 64),(R Z4741 u76 76)⟩,⟨⟨(R u109 Z657 109),(R Z6773 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2078,Z3614,(R (R Z4953 u22 22) u76 76)⟩,⟨(R u88 Z1125 88),Z2522,(R Z3976 u76 76),Z5237⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z2813 u23 23),(R Z4356 u22 22),(R (R Z5437 u22 22) u106 106)⟩⟩,⟨⟨⟨Z302,(R Z5701 u112 112),Z302,Z302⟩,Z1807,Z3318,(R Z4803 u22 22)⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R Z6928 u16 16),(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,(R (R u43 Z2225 43) u44 44),Z3707,(R (R Z4985 u76 76) u106 106)⟩,⟨(R u87 Z1185 87),(R u113 Z2555 113),(R Z4071 u76 76),Z5275⟩,⟨Z1416,(R u88 Z2881 88),Z4488,(R (R Z5468 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5504 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1572,(R u43 Z3016 43),(R Z4608 u100 100)⟩,⟨⟨Z401,Z5784,Z401,Z401⟩,Z1990,Z3463,Z4847⟩,⟨⟨Z933,(R Z7250 u92 92),Z933,Z933⟩,(R u45 Z2335 45),Z3793,(R (R Z5027 u76 76) u100 100)⟩,⟨(R u88 Z1245 88),(R u113 Z2714 113),Z4214,(R Z5325 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5632 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1610 93),(R u30 Z3165 30),(R Z4688 u106 106)⟩,⟨⟨(R u43 Z521 43),(R Z5868 u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,Z2054,Z3555,(R Z4925 u76 76)⟩,⟨⟨(R u88 Z1022 88),(R (R Z7452 u64 64) u92 92),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u49 Z2492 49),Z3861,(R Z5202 u106 106)⟩,⟨Z1321,Z2780,Z4300,Z5401⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5676 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u113 (R u65 Z1714 65) 113),(R (R Z3260 u111 111) u123 123),(R Z4750 u76 76)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z6812,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,(R (R Z2097 u100 100) u112 112),Z3620,(R (R Z4958 u22 22) u76 76)⟩,⟨(R u88 Z1137 88),(R u49 Z2526 49),Z4004,Z5245⟩,⟨Z1362,(R u87 Z2822 87),Z4424,(R Z5442 u22 22)⟩⟩,⟨⟨⟨(R u87 Z332 87),(R Z5754 u100 100),(R u87 Z332 87),(R u87 Z332 87)⟩,(R Z1858 u44 44),Z3324,(R (R Z4808 u22 22) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7016,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z2309 45),Z3715,(R Z4990 u76 76)⟩,⟨(R u87 Z1189 87),(R u49 Z2588 49),(R Z4076 u76 76),(R Z5301 u106 106)⟩,⟨Z1424,(R u113 Z2937 113),Z4499,(R (R (R Z5476 u22 22) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5591,Z35,Z35⟩,Z1591,Z3105,(R Z4628 u106 106)⟩,⟨⟨Z459,(R (R Z5823 u106 106) u112 112),Z459,Z459⟩,Z2009,Z3488,Z4864⟩,⟨⟨(R Z959 u23 23),(R (R Z7306 u16 16) u64 64),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u45 (R u14 Z2339 14) 45),Z3810,(R (R Z5043 u76 76) u106 106)⟩,⟨Z1278,(R Z2757 u22 22),Z4228,Z5348⟩⟩,⟨⟨⟨Z158,(R Z5641 u106 106),Z158,Z158⟩,(R u93 Z1614 93),(R Z3206 u94 94),(R Z4708 u112 112)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z6025 u64 64),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z2060,Z3581,(R Z4933 u76 76)⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z7811 u64 64),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,(R u49 Z2505 49),Z3875,(R (R Z5213 u22 22) u100 100)⟩,⟨(R u30 Z1325 30),Z2784,(R Z4329 u22 22),(R Z5407 u106 106)⟩⟩,⟨⟨⟨(R u14 Z262 14),Z5689,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1748,(R u124 Z3295 124),Z4774⟩,⟨⟨(R Z748 u16 16),Z6863,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2175,Z3651,(R (R Z4962 u22 22) u76 76)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R u49 Z2530 49),Z4024,(R Z5253 u112 112)⟩,⟨Z1369,(R u87 Z2833 87),Z4444,(R (R Z5448 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u87 Z343 87),(R Z5760 u100 100),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u45 Z1892 45),Z3339,Z4826⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7159,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2315 109),Z3733,(R (R Z4996 u76 76) u106 106)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z2628,(R Z4092 u76 76),(R Z5306 u112 112)⟩,⟨(R Z1435 u60 60),Z2963,Z4560,(R (R Z5482 u22 22) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15537 ok15537)
