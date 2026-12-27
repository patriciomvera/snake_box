import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s33526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018049) (lf 1071964470836232240) (lf 57349)) (node (lf 1297053187236364304) (lf 1080976073842098252) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 1581246) (lf 1116998271308333086) (lf 1581246) (lf 1581246)) (node (lf 2089183) (lf 765686706665242632) (lf 2089183) (lf 2089183))) (node (node (lf 92919001325703) (lf 3227961) (lf 9445777915210640457808) (lf 92919001325703)) (node (lf 127554691580068) (lf 927847086018904080) (lf 127554691580068) (lf 127554691580068)) (node (lf 128106595131529) (lf 927847088032170030) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 76973062160396) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113810124955783) (lf 3408241) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288719377) (lf 1116998270905679896) (lf 3288719377) (lf 3288719377)) (node (lf 53331750412365) (lf 113262583349326) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 1098959680723976212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230218758660702340) (lf 878300893987373086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 139650862661660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 122606686961702) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 91263492096038) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597587) (lf 3244301) (lf 97863783120946) (lf 1597587)) (node (lf 1026919682362613922) (lf 864774701002719248) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 117111747322053) (lf 8855392005370522796062) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 882780298319200264) (lf 1892547) (lf 1892547))) (node (node (lf 7379454317793767399558) (lf 3375437) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7315218469) (lf 9372062961325334003728) (lf 7315218469) (lf 7315218469)) (node (lf 15772278987) (lf 900825490670551092) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579047833768) (lf 9445804899425009385484) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44533509398543) (lf 3359103) (lf 44533509398543) (lf 44533509398543)) (node (lf 100617462112403) (lf 9372062965723380514840) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858317001) (lf 8855365006862502707272) (lf 114912858317001) (lf 114912858317001)) (node (lf 111225898279995991998988336) (lf 8781415881189735350308) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 136347495694364) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385241) (lf 116012436029488) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 801734195516145706) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 1153049056546455608) (lf 10000375941)) (node (lf 127005875364007) (lf 1116971880478375952) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893181639) (lf 810740298346299432) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 666609714423037964) (lf 7852564549) (lf 7852564549))) (node (node (lf 1946296333) (lf 3539285) (lf 1946296333) (lf 1946296333)) (node (lf 34637904994347) (lf 6641539518842936737816) (lf 34637904994347) (lf 34637904994347)) (node (lf 112713566560397) (lf 9150666023434607001652) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 1152999578522845198) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724123619464) (lf 878288798956634136) (lf 79724123619464) (lf 79724123619464)) (node (lf 29140480991253) (lf 918826688060915740) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 1144030862041153620) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 1044925280483213348) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579275) (lf 98966986031156) (lf 10671579275) (lf 10671579275)) (node (lf 11946770586) (lf 864786796570329118) (lf 11946770586) (lf 11946770586)) (node (lf 1007709) (lf 7248437308) (lf 1007709) (lf 1007709)) (node (lf 17181868252) (lf 1044928579018129450) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 127550597431356) (lf 11208351879)) (node (lf 57727112241161) (lf 864783497095872528) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 918826689403387944) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 8781397853597086302220) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 3260771) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904807) (lf 7822203197156533583896) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929432590) (lf 1116992771199860790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 9002776801278559600660) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29139004497941) (lf 107214597963804) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 105565196288028) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 116008409333780) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114389) (lf 9445669804630327558180) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014032031887) (lf 12885688387) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372703) (lf 9150395795362336374814) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920077649821850) (lf 639585917098639368) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 1153061708849987774) (lf 127550328602672) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 127550597431344) (lf 1138821)) (node (lf 319523) (lf 116561319559252) (lf 319523) (lf 319523)) (node (lf 17181450430) (lf 8855337962174994251806) (lf 17181450430) (lf 17181450430)) (node (lf 843877) (lf 765686710691774472) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3326269) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 1116998270368808976) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 1116998272382074926) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 76973062193164) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 918817893310365720) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434569) (lf 116561118232660) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 1098959680724369428) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691192343) (lf 107215269904414) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322663) (lf 1080973869248479260) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728663) (lf 1153037514224697382) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 91266713321510) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 1098976173398786098) (lf 1409359877)) (node (lf 1368103) (lf 684626314640162832) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1116979577060327454) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 1071931485487333384) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3490125) (lf 9597722763) (lf 9597722763)) (node (lf 4094042149) (lf 810731499300290584) (lf 4094042149) (lf 4094042149)) (node (lf 59928820162629) (lf 1080969475765698612) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 747675610717143054) (lf 7449960491) (lf 7449960491))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 819741997224149020) (lf 12282388627) (lf 12282388627)) (node (lf 114912858284177) (lf 1144024264971386952) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192074449) (lf 882795691481890852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825410057) (lf 107213658783784) (lf 3825410057) (lf 3825410057)) (node (lf 66524279021593) (lf 6641584558137745408030) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901705) (lf 14966161456) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283625) (lf 1044928579018031146) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 104460852903996) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 6641539514444890226704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893165191) (lf 819747497601056808) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 9445399575458545303564) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167620109) (lf 3490135) (lf 5167620109) (lf 5167620109)) (node (lf 26941189316623) (lf 7526983234382605828120) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 918839889314283574) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332567834670) (lf 738671706507608084) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 114358941237384) (lf 107215269855256) (lf 114358941237384) (lf 114358941237384)) (node (lf 33538930286613) (lf 1080956277062172700) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 1117024657037197408) (lf 1728659) (lf 1728659)) (node (lf 64329148440629) (lf 855774093315112996) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 4093878299) (lf 918841538581725238) (lf 4093878299) (lf 4093878299)) (node (lf 1564735) (lf 7822203200455068467230) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 130856044576828) (lf 614427) (lf 614427)) (node (lf 1999068) (lf 1153014971685634090) (lf 1999068) (lf 1999068)))) (node (node (node (lf 7305658333200028598407) (lf 3244337) (lf 130849266565180) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 6715398548333900709904) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 954855486422417448) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 8781415867995595816972) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 3228009) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746027) (lf 864791194214252568) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405666967695) (lf 954873085050912840) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 1153002877057630228) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83417800140907063963435012) (lf 13087801372) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152566751396) (lf 954863182198259740) (lf 134152566751396) (lf 134152566751396)) (node (lf 9003002018649834406036) (lf 116009482977316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641074869) (lf 1098968476817391652) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 999903581552427150) (lf 131954281152579) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117023) (lf 7600878300367170224158) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321693) (lf 666607518889443336) (lf 6510321693) (lf 6510321693)) (node (lf 2105473) (lf 104457765879856) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 140746079174704) (lf 1138823)) (node (lf 1368227) (lf 139651063988320) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 8855355976573503766558) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1044909887320358920) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (node (lf 15771984011) (lf 9150503874056812068880) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443769480) (lf 927837187193028654) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 7674728317161321299980) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 8855392002071987912728) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418185) (lf 131954281152608) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 747687702123823140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 954852741804097566) (lf 10268893319) (lf 10268893319)) (node (lf 1107986125593821334) (lf 113256140750876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 116009886122026) (lf 2023623) (lf 2023623)) (node (lf 70926621122665) (lf 1044926379994873894) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 127550328635448) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 711647907975233552) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7822338331541218279556) (lf 9372062969021915398174) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 936823496532164616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3457359) (lf 10403045515) (lf 10403045515)) (node (lf 7315365937) (lf 918817891967795224) (lf 7315365937) (lf 7315365937)) (node (lf 100344827939109294114947140) (lf 8855337974269622157364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857655943338) (lf 78069352562702) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5435957257) (lf 107212047613968) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 1080950779503951900) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 1117004865827766348) (lf 132505178579089) (lf 132505178579089)) (node (lf 140753663541480) (lf 1098968476816900132) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 972861642219094152) (lf 107215270035502) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511308765289616048152) (lf 7527028273677414498334) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885013) (lf 116010422992946) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315284712) (lf 801734195918815274) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 107759387836476) (lf 2617319431)) (node (lf 31338833174565) (lf 7526983229984559317008) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 927847087629516840) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 8560027917512914272268) (lf 15369543845) (lf 15369543845))) (node (node (lf 79174300680324) (lf 3375457) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026184060943) (lf 8855148807692109463576) (lf 61026184060943) (lf 61026184060943)) (node (lf 990906280989769868) (lf 1080969475899916342) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 110621361574202983892762670) (lf 738671709997269012) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10134659219) (lf 107212585041944) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 105564793585692) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 116007603929096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 64328208916533) (lf 90167201726500) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 33537050976269) (lf 112163072270412) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216607263) (lf 9371729702649489375262) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810643) (lf 1071972723750453328) (lf 1810643) (lf 1810643)) (node (lf 115457138711704186634616894) (lf 1071950177185398826) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 79790579942186610048679940) (lf 3277107) (lf 1153055653616320572) (lf 79790579942186610048679940)) (node (lf 57728186064937) (lf 9150368766067990708240) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147973) (lf 9150666016837537234984) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 882782497342357516) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96216999387271) (lf 3195245) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 9150404799263056248856) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 1144024269400817736) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017710) (lf 801722104780570644) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136283283) (lf 13087014940) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 1144014369366392860) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 116009483075620) (lf 974937) (lf 974937)) (node (lf 9150688575524852891828) (lf 765703200144965670) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6509813789) (lf 139650862964862) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 9150404802561591132190) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 738665109706276872) (lf 14832804045) (lf 14832804045)) (node (lf 70926621089889) (lf 7248248880) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1204363) (lf 3227913) (lf 936846584397103154) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 5829855753602429288464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505183301) (lf 8855364983772758523934) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876163) (lf 1044909887320424456) (lf 1876163) (lf 1876163))) (node (node (lf 6198790635083801870468) (lf 3342661) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288686605) (lf 1116971880478933008) (lf 3288686605) (lf 3288686605)) (node (lf 7181295691) (lf 1116988373153349678) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063176) (lf 9445777877827245113356) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140973577) (lf 3506553) (lf 1140973577) (lf 1140973577)) (node (lf 11289650596080848748562) (lf 1116976278525444120) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 62128917192777) (lf 1144046259633373296) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 765702099828031524) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546503) (lf 1080971123556745246) (lf 10671546503) (lf 10671546503)) (node (lf 31339772813337) (lf 1080980466318344220) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 14160461872) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 1153012772662378534) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 140746078781496) (lf 9463472261)) (node (lf 96218610196615) (lf 918813493921284112) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 8855220874082240544808) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 639588120148426764) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3375445) (lf 13624500363) (lf 13624500363)) (node (lf 7315169293) (lf 1116976278524887064) (lf 7315169293) (lf 7315169293)) (node (lf 100344827939107644646129676) (lf 954862083492184116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 936826793187835918) (lf 7584194637) (lf 7584194637))) (node (node (lf 79724190736521) (lf 105564056190992) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864371) (lf 810740295393411100) (lf 64325255864371) (lf 64325255864371)) (node (lf 8855378520966094717072) (lf 1117005965339394126) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1990771) (lf 7674647265562168016932) (lf 1990771) (lf 1990771))) (node (node (lf 118757524668552) (lf 1080971124630487086) (lf 118757524668552) (lf 118757524668552)) (node (lf 12013887643) (lf 9150341752166807830558) (lf 12013887643) (lf 12013887643)) (node (lf 16711884953) (lf 127558314950712) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410180968664) (lf 93465736577066) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 1044949469739221052) (lf 10134560903)) (node (lf 26940786663433) (lf 8855148803294062952464) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 1116998271979421736) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 747674507715854348) (lf 16040927463) (lf 16040927463))) (node (node (lf 112159649513604) (lf 3490145) (lf 112159649513604) (lf 112159649513604)) (node (lf 61027123585063) (lf 756688306724732952) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028331806735) (lf 918834385984782390) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735783) (lf 6567806583544469602324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 107212987154460) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 95663954444316) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 1153037512211431432) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641320629) (lf 855774096402137124) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 4228112407) (lf 116561118781524) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 7527082316872943042590) (lf 12953575599) (lf 12953575599)) (node (lf 1826971) (lf 5460866824533992112136) (lf 1826971) (lf 1826971)) (node (lf 141304358953199) (lf 97860561813552) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 79791760605869320014209028) (lf 3424567) (lf 9445777908613570691140) (lf 79791760605869320014209028)) (node (lf 128104447402149) (lf 819734303461523472) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311039013061) (lf 864791195690647598) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205487591464) (lf 1071933684510490636) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 113811198713999) (lf 3244399) (lf 113811198713999) (lf 113811198713999)) (node (lf 1071952929991475342) (lf 927847086555775000) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092566125265038) (lf 1080976073640771660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372022478413690945710) (lf 1098959680723943444) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136283269) (lf 756694358199435294) (lf 117110136283269) (lf 117110136283269)) (node (lf 65425170178103) (lf 116561118134300) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511432038938879508502) (lf 116009483468836) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 91266713255974) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946361873) (lf 954873085252239432) (lf 1946361873) (lf 1946361873)) (node (lf 140200551833775) (lf 927847086958428190) (lf 140200551833775) (lf 140200551833775)) (node (lf 778319) (lf 747672308692598792) (lf 778319) (lf 778319)) (node (lf 141304358969585) (lf 104460852903984) (lf 141304358969585) (lf 141304358969585)))))) (node (node (node (node (node (lf 155653) (lf 17248952513) (lf 1044949469739221040) (lf 155653)) (node (lf 1297089471254298640) (lf 1144026468625399884) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 17181450430) (lf 1144019869072605214) (lf 17181450430) (lf 17181450430)) (node (lf 1826975) (lf 765686707202113544) (lf 1826975) (lf 1826975))) (node (node (lf 110511187370119) (lf 3277113) (lf 1071971067906326608) (lf 110511187370119)) (node (lf 1044928033423917192) (lf 954868683783176208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668971721) (lf 954868685796442158) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915945) (lf 882782497342455820) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113811198828687) (lf 3441009) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703087) (lf 1144019868669952024) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 1080977173152399438) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 1153002877057728532) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087049461892) (lf 819744752982736926) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 927851479636181020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 122606687027238) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 882796790993584166) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 1098976173398392882) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 7526956208386795044880) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 112713432342661) (lf 9150539910550412492830) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 936823494652952584) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793767399556) (lf 3391821) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4093992973) (lf 711652306021744664) (lf 4093992973) (lf 4093992973)) (node (lf 13893197963) (lf 927847088434823220) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 738668407435853838) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (node (lf 133602945179827) (lf 756691601501437980) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178595533) (lf 954873078608461896) (lf 132505178595533) (lf 132505178595533)) (node (lf 111225898279995991730552880) (lf 90163711967268) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1677893641) (lf 105564391890984) (lf 1677893641) (lf 1677893641)) (node (lf 31339638497305) (lf 1117024657037197340) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 127557509644336) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955257345633878072) (lf 93462246850602) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 11074117765) (lf 3277089) (lf 134148204101688) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 1143993478645252112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503794375) (lf 8855247895680004816936) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 666609714691473420) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 3359063) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349391) (lf 6715326495137909162008) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301381) (lf 9372026952319524274228) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856700463) (lf 1071934784022609934) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936828446616682632) (lf 878297595049787416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412517) (lf 927833887449874460) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 9150666041026793046100) (lf 1745107) (lf 1745107)) (node (lf 1108019665060905138) (lf 90167201693732) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1302683) (lf 107214464090164) (lf 1302683) (lf 1302683)) (node (lf 104465551409306) (lf 7379481342685233922078) (lf 104465551409306) (lf 104465551409306)) (node (lf 1007699) (lf 14160855100) (lf 1007699) (lf 1007699)) (node (lf 2097396) (lf 93465736609834) (lf 2097396) (lf 2097396)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 1071984262045827132) (lf 13355835527)) (node (lf 31339370061861) (lf 7527028265980833103888) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874249) (lf 8855355982071061905448) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 765688905688498188) (lf 16040911047) (lf 16040911047))) (node (node (lf 81604190059559036492267526) (lf 3309923) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 783709904489005080) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 1144014369366736950) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507191861423) (lf 81367887380500) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46731190542357) (lf 12885188636) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 98962489376796) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 1071972719723921428) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114357) (lf 1044925280752042020) (lf 16712114357) (lf 16712114357))) (node (node (lf 999886538786652302) (lf 13087801440) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117047) (lf 9371756724247253647390) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 639585917903945736) (lf 1810525) (lf 1810525)) (node (lf 1153061708313116862) (lf 7248216112) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1071984262045827120) (lf 1204357)) (node (lf 352291) (lf 131954482479200) (lf 352291) (lf 352291)) (node (lf 2097345) (lf 9150485867354883948574) (lf 2097345) (lf 2097345)) (node (lf 942181) (lf 74770549178376) (lf 942181) (lf 942181))) (node (node (lf 110510650499205) (lf 3162431) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994736874783047434250) (lf 1144019868133081104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7969930299079227113608) (lf 1144019870146347054) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 1071933684510588940) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7600842271574581174410) (lf 3342709) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3288670225) (lf 8855355973274968883224) (lf 3288670225) (lf 3288670225)) (node (lf 62128917192783) (lf 1080980471687282772) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084202545) (lf 9445804903823055896596) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 3691241495) (lf 900827138461597726) (lf 3691241495) (lf 3691241495)) (node (lf 855784546461073558) (lf 954875276826345500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827015) (lf 116009885630506) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 855775192826740774) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 104457765879864) (lf 2483101701)) (node (lf 30239724216359) (lf 8855121781696298680336) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 1144001175227203614) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 1152996279987961864) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3359055) (lf 10403029131) (lf 10403029131)) (node (lf 3288637453) (lf 819738698689249304) (lf 3288637453) (lf 3288637453)) (node (lf 44535388872717) (lf 1116998272784728116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 765690006005432334) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 16308953267) (lf 105563719712796) (lf 16308953267) (lf 16308953267)) (node (lf 132505178595473) (lf 8855365009061525962828) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419363537) (lf 936838887815643172) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84122774184073) (lf 1080971124227833896) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511025036863824265240) (lf 6715371534432717832222) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973286937) (lf 130856044576816) (lf 5973286937) (lf 5973286937)) (node (lf 141303956283609) (lf 93465736511530) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 1153025966801928252) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 6715326490739862650896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777927) (lf 9371765736944066543656) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 6272631652368769122316) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000833945388945089052676) (lf 3359067) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61026184060967) (lf 7600770210677578252312) (lf 61026184060967) (lf 61026184060967)) (node (lf 990906280989769924) (lf 927847088569040950) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110620845065368920025317422) (lf 738671706776043540) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114358941221000) (lf 900827138058944536) (lf 114358941221000) (lf 114358941221000)) (node (lf 64325524332597) (lf 1116985074618007580) (lf 64325524332597) (lf 64325524332597)) (node (lf 1744981) (lf 1144046255204073568) (lf 1744981) (lf 1744981)) (node (lf 66528306045013) (lf 882795691481989156) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1946329101) (lf 107214598307894) (lf 1946329101) (lf 1946329101)) (node (lf 34638307647519) (lf 783713203023888414) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007643) (lf 140751649374268) (lf 1007643) (lf 1007643)) (node (lf 2089087) (lf 882798992701292586) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3309873) (lf 134148204101692) (lf 1122313)) (node (lf 57728185999397) (lf 864786795630805008) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527523827993837576) (lf 1080956277062631464) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 801717702841729036) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 3260777) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 7822239225953552613400) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 109964048465992) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452463) (lf 801722101290909716) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840614172431630340) (lf 109964249595932) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134152566751380) (lf 100062001020956) (lf 134152566751380) (lf 134152566751380)) (node (lf 9002984002601856041108) (lf 122606552743972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547861) (lf 1153011673151143972) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140077751713934) (lf 131954483134576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 7822239229252087496734) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (node (lf 70927023808625) (lf 107756703416368) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1099009158747635760) (lf 1204359)) (node (lf 1400995) (lf 1144046259834699888) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 9150503881753393463326) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 74774038839304) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 3195205) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053937981793255562) (lf 9150512881256066826256) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8560262142083443753096) (lf 8855364992568851546158) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 882782500026875916) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9346855575561) (lf 3424633) (lf 9346855575561) (lf 9346855575561)) (node (lf 11216124826914795094032) (lf 9150539907251877609496) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535388905489) (lf 136352327729248) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695729) (lf 7674593222366639472676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282175639) (lf 954870333990141982) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220062870) (lf 1080977167783411740) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1630359) (lf 116010422517808) (lf 1630359) (lf 1630359)) (node (lf 70926621122617) (lf 91266713354278) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 7248248888) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 756683904920027152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 6715398561528040243240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 6124958620587021942796) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3490127) (lf 11476787339) (lf 11476787339)) (node (lf 7315267597) (lf 954846689523630104) (lf 7315267597) (lf 7315267597)) (node (lf 100344237589254090412032012) (lf 9150485879449511854132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 936826793187803150) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44533509398537) (lf 734173610343907344) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538930286643) (lf 1116979577059786780) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178546321) (lf 1144026463994642508) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507124957392) (lf 1153011673150652452) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118757524684948) (lf 900827139535339566) (lf 118757524684948) (lf 118757524684948)) (node (lf 12819259563) (lf 7600815249972386922526) (lf 12819259563) (lf 12819259563)) (node (lf 14564368537) (lf 14160461880) (lf 14564368537) (lf 14564368537)) (node (lf 1153058410315284696) (lf 801734199408476202) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 1071964470836232252) (lf 2617368583)) (node (lf 22542605918217) (lf 7600770206279531741200) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 954868685393788968) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 738667311950757900) (lf 7449944167) (lf 7449944167))) (node (node (lf 918813498284261508) (lf 3408225) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 25841409253391) (lf 9150296712871999160344) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 1116998272918945846) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735787) (lf 9002749779680795328532) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 1080971123154092056) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 900815587817930780) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 122604673695752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724918087124272316468) (lf 1071946878650122276) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 85837127663780156267462668) (lf 112163273834572) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1432213954964668462) (lf 6715425577628246376478) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1810635) (lf 130856044576876) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186097745982) (lf 1098971775352274986) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 79791760605864921497911300) (lf 3391797) (lf 9445669818923978719294) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 864790094165737488) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035271) (lf 9372026945722454507560) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 936825693676109836) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113809185431687) (lf 3342701) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458745999) (lf 9371765728147973521432) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 927853686309896268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 81367887446036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190661) (lf 131954482479132) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 109964048269340) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 122606552842276) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 91263223595046) (lf 2023543) (lf 2023543))) (node (node (lf 2080579601) (lf 139651064529022) (lf 2080579601) (lf 2080579601)) (node (lf 17114325167) (lf 9371765731446508404766) (lf 17114325167) (lf 17114325167)) (node (lf 1810645) (lf 8560027915313891016712) (lf 1810645) (lf 1810645)) (node (lf 17249067257) (lf 130849266171952) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1335435) (lf 3260681) (lf 97863783088178) (lf 1335435)) (node (lf 99517145063557) (lf 6198790635077291409424) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681079912863791333380) (lf 9150512888952648220702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 74774038904840) (lf 1876131) (lf 1876131))) (node (node (lf 7379382255801213173892) (lf 3408201) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315267627) (lf 1143993478645809168) (lf 7315267627) (lf 7315267627)) (node (lf 13893214411) (lf 1144009971320225838) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063144) (lf 1071933684510982156) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 26939175854089) (lf 3187075) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031301390908245950482) (lf 1143997876692320280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 1144050657679884408) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084153393) (lf 765702100633337892) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12282224791) (lf 1116982328389730334) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136309) (lf 1117009263874179100) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288981) (lf 14965768240) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955258445950943288) (lf 7674728331454972461094) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 1044939574134423608) (lf 10000343173)) (node (lf 127005338443943) (lf 954842291477118992) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302198343) (lf 9371729708147047514152) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 8781289767206029213708) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315365901) (lf 1143997876691763224) (lf 7315365901) (lf 7315365901)) (node (lf 100344827939109294114897932) (lf 1080962874132398132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429734148749317144652) (lf 1044913185855340558) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 114908697059469) (lf 107215269789712) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661834789) (lf 819747494782369820) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080978823360118928) (lf 1144027563506270286) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7852679219) (lf 9002812838871671652388) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 1144021519413788718) (lf 1269787) (lf 1269787)) (node (lf 12752142506) (lf 9371702681051725103134) (lf 12752142506) (lf 12752142506)) (node (lf 1117012018828214424) (lf 14160855096) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 8523833459) (lf 1098971775351849002) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 114356457701436) (lf 11208302727)) (node (lf 57727649128487) (lf 9150296708473952649232) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 1144019869743693864) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 747674507984289804) (lf 16577798375) (lf 16577798375))) (node (node (lf 112159850864772) (lf 3514795) (lf 112159850864772) (lf 112159850864772)) (node (lf 61026049777679) (lf 8855193843688383250456) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 927841585239539766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192058063) (lf 765693304271880212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 92369915805724) (lf 12013756563) (lf 12013756563)) (node (lf 93089501971846011145191444) (lf 1080959575597105180) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 116007872364556) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662549) (lf 882795694166409252) (lf 16443662549) (lf 16443662549))) (node (node (lf 4228112399) (lf 116561320345684) (lf 4228112399) (lf 4228112399)) (node (lf 12953575583) (lf 7600869293167915466782) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 630578717843881992) (lf 1728715) (lf 1728715)) (node (lf 141304358953151) (lf 97863783039024) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 84122371432583) (lf 3506487) (lf 1098986069003436100) (lf 84122371432583)) (node (lf 128104447402121) (lf 9150404794865009737744) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 819750796135940142) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 1098955282677366796) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 96217938911371) (lf 3285391) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 954868684320047128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092016033906830) (lf 1117004870659801164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 882786895388966932) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 878294296917508126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65425170161703) (lf 12885688348) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777875) (lf 122606553235492) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 1071947978161651750) (lf 16712130803) (lf 16712130803))) (node (node (lf 6509797401) (lf 109964249792584) (lf 6509797401) (lf 6509797401)) (node (lf 140200551833759) (lf 954868684722700318) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 747672308961034248) (lf 1040479) (lf 1040479)) (node (lf 141304358969537) (lf 936856480001851440) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 141303956250817) (lf 114356457701424) (lf 77978150488493595035746308)) (node (lf 1297089471120080912) (lf 113262784675918) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 17181450430) (lf 7600959365160463040542) (lf 17181450430) (lf 17181450430)) (node (lf 8657838161) (lf 765686707470549000) (lf 8657838161) (lf 8657838161))) (node (node (lf 110512261111943) (lf 3244349) (lf 9445804936808404729936) (lf 110512261111943)) (node (lf 127554691580040) (lf 105562780729360) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107132035209) (lf 105564793995310) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 936825693676208140) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 6420178585566483398790) (lf 3457393) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189333009) (lf 900803494800850968) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523155985) (lf 1117005970171428942) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084202601) (lf 8781505944386189901844) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 954862087250813060) (lf 878301993499017246) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730988573316399126) (lf 954873077803057180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728711) (lf 91266713542694) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 936839987327336486) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 3244303) (lf 1153019369732145202) (lf 1089541)) (node (lf 8412526037914533249156) (lf 7600743184681767469072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 9371900839435329765406) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 1044909887320457224) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3440973) (lf 1006739467) (lf 1006739467)) (node (lf 7315365931) (lf 756688302966538264) (lf 7315365931) (lf 7315365931)) (node (lf 8634004080183119200394) (lf 954868686199095348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 738668408241160206) (lf 1925227) (lf 1925227))) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170899) (lf 783713199668314140) (lf 12148170899) (lf 12148170899)) (node (lf 114912858316945) (lf 1080973869248675912) (lf 114912858316945) (lf 114912858316945)) (node (lf 111225898279994892218925104) (lf 90163980402724) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3825410069) (lf 107215269986344) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 1144046255204073500) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120967257) (lf 127558314950704) (lf 8120967257) (lf 8120967257)) (node (lf 141303956300021) (lf 93462515286058) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 13221601413) (lf 3293473) (lf 882809985133166652) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 6198817656675055681552) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512007) (lf 9150395800859894513704) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 7010429357724455305228) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167521805) (lf 3408215) (lf 5167521805) (lf 5167521805)) (node (lf 61026184060971) (lf 864778000074522648) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912724033677) (lf 9372062981116543303732) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 738671705970737172) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 936828446616682632) (lf 878301993096364056) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412501) (lf 954855485616750620) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 9372026969911710318676) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 1098968476816965668) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 105565331415094) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 7527055295275178770462) (lf 4094074909) (lf 4094074909)) (node (lf 679963) (lf 7248535612) (lf 679963) (lf 679963)) (node (lf 17181868252) (lf 1071950177185005610) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 11208417415) (lf 3522863) (lf 1099005860212703292) (lf 11208417415)) (node (lf 26940786647049) (lf 756683908678221840) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745161) (lf 927833888658145320) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 765688906493804556) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723237347941498886) (lf 3178857) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384971431) (lf 864790094702608408) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858300559) (lf 918844288031883336) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 81371108605972) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801155093) (lf 12886237212) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 1080962874132037660) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 1153037513016737812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205973) (lf 9003056033251550101540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 999903581552459926) (lf 131954281152547) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691307167) (lf 864791194616905758) (lf 106115691307167) (lf 106115691307167)) (node (lf 6510321749) (lf 6272559592575707807752) (lf 6510321749) (lf 6510321749)) (node (lf 9445881518900173848766) (lf 130849266139184) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 130849266565168) (lf 1335429)) (node (lf 417827) (lf 136352529055840) (lf 417827) (lf 417827)) (node (lf 565315) (lf 9371846796239801221150) (lf 565315) (lf 565315)) (node (lf 876647) (lf 74770817613832) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3277119) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745452171) (lf 7527172381168909221904) (lf 11745452171) (lf 11745452171)) (node (lf 8560226109437932765320) (lf 900815589428756526) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 1098955282677465100) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7600842271574581174406) (lf 3252619) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7583703081) (lf 7822347312344609701912) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412305) (lf 1117009268706312276) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856716849) (lf 747687701318516772) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 918841536971112478) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220161190) (lf 1080976068271767580) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023647) (lf 116009885728810) (lf 2023647) (lf 2023647)) (node (lf 9372063017957968363702) (lf 882796790993616934) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 107756703416376) (lf 4630585349)) (node (lf 56628540153895) (lf 9150269686876188377104) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377182341) (lf 9150666011339979096094) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 882780301003620360) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3408207) (lf 11476770955) (lf 11476770955)) (node (lf 7315267621) (lf 105563317043224) (lf 7315267621) (lf 7315267621)) (node (lf 59928820162573) (lf 1144019870549000244) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 78069352497166) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 3539327) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308920467) (lf 954849988058529820) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 954875277631717452) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314385) (lf 1044925280483147812) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 119307280490633) (lf 878301994572759086) (lf 119307280490633) (lf 119307280490633)) (node (lf 11511308765289750364200) (lf 864783498035396638) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8120901657) (lf 130856849883184) (lf 8120901657) (lf 8120901657)) (node (lf 141303956185305) (lf 1098971775351783466) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 936856480001851452) (lf 7231862348606289805445)) (node (lf 1384489) (lf 864777999537651728) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 900825489865244712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 738667307924226060) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 3391835) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637904994319) (lf 7822131139562495524888) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 954868686333313078) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361578709332567638062) (lf 7231862348601457147924) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1204243) (lf 918841536568459288) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1144006672784883740) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1144050653250650208) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306044981) (lf 936838887815741476) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 4093878293) (lf 109964049014856) (lf 4093878293) (lf 4093878293)) (node (lf 69823216672815) (lf 8855220868584682405918) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608356753915930) (lf 140752454680636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70927023726655) (lf 936842188229836842) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 40134926016521) (lf 3162419) (lf 140746079174716) (lf 40134926016521)) (node (lf 57727112224777) (lf 783705506442493968) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 1116985074618466344) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 76969572433932) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431691) (lf 3309929) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015105872015) (lf 819738701508034584) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 1080973874617516104) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 801722101559345172) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516071190675) (lf 112163272884252) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 1080963973643681820) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002017000365523092) (lf 90165523972132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 9445804912619148918820) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080612377) (lf 136352328081528) (lf 2080612377) (lf 2080612377)) (node (lf 12819292319) (lf 819742000042917918) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 738665108900970504) (lf 6241820701) (lf 6241820701)) (node (lf 70927023808609) (lf 114354578489392) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1153052355081388080) (lf 1335431)) (node (lf 1466531) (lf 1144050657881211000) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 9371864810638310735902) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1071931485487235080) (lf 1925349) (lf 1925349))) (node (node (lf 110512261177481) (lf 3227973) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288686629) (lf 954842292282884112) (lf 3288686629) (lf 3288686629)) (node (lf 1663051) (lf 954858784957300782) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 936825695555420172) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 9371900836136794882072) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 139650862661728) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084186193) (lf 8560036937906308562980) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10671546515) (lf 107212987695134) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 1144027563506122780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 14160429104) (lf 2023575) (lf 2023575)) (node (lf 66528306077753) (lf 1071947978161750054) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 130849266171960) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 783705503086903312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 864786797241417768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 639588116121894924) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3539279) (lf 13624270987) (lf 13624270987)) (node (lf 4093943821) (lf 83569326391320) (lf 4093943821) (lf 4093943821)) (node (lf 100344827885064449117683724) (lf 918833286473154612) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722662989) (lf 1044913185855307790) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5436219409) (lf 878288798419763216) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579237) (lf 1144001175226662940) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080978823360118984) (lf 954876377143345230) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140753663541456) (lf 801730897383931940) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 972861642219094152) (lf 918841538044854318) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819259547) (lf 756691605259616286) (lf 12819259547) (lf 12819259547)) (node (lf 16711885001) (lf 14965768248) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933528) (lf 9002812842170206535722) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 1098986069003108412) (lf 4765048839)) (node (lf 57727112241189) (lf 7822131135164449013776) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 105564391342120) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 8781388846397831544844) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3440993) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026049810471) (lf 9371657641756916432920) (lf 61026049810471) (lf 61026049810471)) (node (lf 990906280989720716) (lf 1144019870683217974) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507192090831) (lf 747678906030800916) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 1116999920173121560) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299813) (lf 927837185984806940) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974708232082422267924) (lf 122604673761288) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114419) (lf 1098968476816998436) (lf 16712114419) (lf 16712114419))) (node (node (lf 1302559) (lf 113262583898190) (lf 1302559) (lf 1302559)) (node (lf 1432213954964602910) (lf 864790095105261598) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1810587) (lf 130856849883244) (lf 1810587) (lf 1810587)) (node (lf 115457138711701987074490430) (lf 1153014971686027306) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 79791760605869319544422404) (lf 3522869) (lf 8560226106682844512324) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 810727104206766096) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614601) (lf 864790096179003438) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820840) (lf 1044912086343614476) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 96217938927759) (lf 3162479) (lf 96217938927759) (lf 96217938927759)) (node (lf 855780147877691534) (lf 900825488791502872) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191291231262545068174) (lf 954875284074168396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762365821102) (lf 936830091722686484) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117108257235077) (lf 136352529055772) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930791) (lf 112163071557660) (lf 34638441930791) (lf 34638441930791)) (node (lf 581655) (lf 936838888017231908) (lf 581655) (lf 581655)) (node (lf 8523817079) (lf 91263492030502) (lf 8523817079) (lf 8523817079))) (node (node (lf 6509813785) (lf 918844288233209928) (lf 6509813785) (lf 6509813785)) (node (lf 17114325151) (lf 900825489194156062) (lf 17114325151) (lf 17114325151)) (node (lf 1810637) (lf 738665112927502344) (lf 1810637) (lf 1810637)) (node (lf 17249067249) (lf 134148203708464) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1597579) (lf 3293449) (lf 1098976173398360114) (lf 1597579)) (node (lf 125906229469349) (lf 6641512492847125954576) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 9371873817837565493278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1152996279987929096) (lf 1925351) (lf 1925351))) (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4093992997) (lf 9150666003643397701648) (lf 4093992997) (lf 4093992997)) (node (lf 15772262603) (lf 864791196093300788) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 1098955282677858316) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473615) (lf 3219847) (lf 3288473615) (lf 3288473615)) (node (lf 11289920812058490978322) (lf 9150666008041444212760) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 62128917192721) (lf 7600977402648716738632) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 8560054952304818077732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159239) (lf 1116999920575774750) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 1144030862041055260) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385289) (lf 116011630624816) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 1044926380263669798) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 1044949469739221048) (lf 11074084997)) (node (lf 100616656707719) (lf 79171279880208) (lf 100616656707719) (lf 100616656707719)) (node (lf 6912811079) (lf 864790095776350248) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 6124985642184786214924) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 6198817661073102192664) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1116991671688233012) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 78072573820942) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 107212048171024) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661834773) (lf 105564390883356) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080978823360086160) (lf 1080980466318442580) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16577896691) (lf 90163980468260) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080612379) (lf 105565197197364) (lf 2080612379) (lf 2080612379)) (node (lf 12752142490) (lf 6641611579735509680158) (lf 12752142490) (lf 12752142490)) (node (lf 761939) (lf 127557509644348) (lf 761939) (lf 761939)) (node (lf 8523833451) (lf 882798990016872490) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 1071971067906097212) (lf 13355786375)) (node (lf 31338833174537) (lf 9371657637358869921808) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 900812290893873192) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 8560036924712169029644) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3195235) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 9150341748868272947224) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100948774286038799349235726) (lf 954863183003811894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 765693304540315668) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 107213658325020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593222676) (lf 1116988373152940060) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 116007872462860) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662517) (lf 8560226089090658467876) (lf 16443662517) (lf 16443662517))) (node (node (lf 86441664369572064459407374) (lf 12885688355) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 810734800788160542) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 630578718649188360) (lf 1728667) (lf 1728667)) (node (lf 141304358887615) (lf 4026990640) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 92918464454791) (lf 3522871) (lf 1044949470007853136) (lf 92918464454791)) (node (lf 128104447385737) (lf 900825488254631952) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 900825490267897902) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 1152998479011119116) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113810124955787) (lf 3342703) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176664227982) (lf 105563317600280) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 1144026468424073292) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 1044916484390223892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954846693886673028) (lf 878297595452440606) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 131954281152540) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827033) (lf 1153037514090479652) (lf 1827033) (lf 1827033)) (node (lf 17114800375) (lf 1153012772662280230) (lf 17114800375) (lf 17114800375))) (node (node (lf 6509797393) (lf 927853686511222860) (lf 6509797393) (lf 6509797393)) (node (lf 140200551768223) (lf 105563720253470) (lf 140200551768223) (lf 140200551768223)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271)) (node (lf 141304358904001) (lf 1044942872669356080) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 1106053) (lf 1157564758855909568) (lf 1071971067906097200) (lf 1106053)) (node (lf 303139) (lf 116559172075604) (lf 303139) (lf 303139)) (node (lf 17181450430) (lf 7822320294045380313118) (lf 17181450430) (lf 17181450430)) (node (lf 106390194929471084095537232) (lf 7231889363602151653384) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 84122371432581) (lf 3309885) (lf 1071984262045859944) (lf 84122371432581)) (node (lf 127554691563656) (lf 1080969473349779472) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107668906121) (lf 1080969475363045422) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803301) (lf 1044912086343712780) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62125695688745) (lf 7822338305145354944536) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412361) (lf 1144027567935701070) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 9445777882225291624468) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 105564056305694) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 109957605818396) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023635) (lf 116009617686566) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 1044926379994841126) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 3260687) (lf 9003056040948131495986) (lf 872488965)) (node (lf 1026919682161262724) (lf 7822104113566684741648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111478853765) (lf 1080950779504492574) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 74774038937608) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3457357) (lf 2885804043) (lf 2885804043)) (node (lf 7315218445) (lf 783709901133414424) (lf 7315218445) (lf 7315218445)) (node (lf 1679437) (lf 105565196648500) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 747675607495917582) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 810734797835190300) (lf 16308936883) (lf 16308936883)) (node (lf 132505178595529) (lf 1117002666804510792) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363561) (lf 855774093315014692) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31337759285257) (lf 92369916264488) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279119897) (lf 6420223629252828135454) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510288921) (lf 14160855088) (lf 6510288921) (lf 6510288921)) (node (lf 141303956300009) (lf 936842186350526506) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 1044939574134423612) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 6420178585559972954128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503843527) (lf 864791195287994408) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 666609717912698892) (lf 16443580645) (lf 16443580645))) (node (node (lf 1946263557) (lf 3424599) (lf 1946263557) (lf 1946263557)) (node (lf 34637904994343) (lf 7379409281792660979736) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 900825490804768822) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438094895) (lf 6567779561946705330196) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114358941237388) (lf 105564056256536) (lf 114358941237388) (lf 114358941237388)) (node (lf 33538930286629) (lf 92365419511836) (lf 33538930286629) (lf 33538930286629)) (node (lf 1990867) (lf 9372062998708729348180) (lf 1990867) (lf 1990867)) (node (lf 66528306159701) (lf 1153011673150717988) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269899) (lf 107215270101046) (lf 1269899) (lf 1269899)) (node (lf 173726931255324) (lf 7600842271570151194654) (lf 173726931255324) (lf 173726931255324)) (node (lf 1007691) (lf 14966161468) (lf 1007691) (lf 1007691)) (node (lf 2097372) (lf 1098971775351881770) (lf 2097372) (lf 2097372)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 1153049056546455612) (lf 13356032135)) (node (lf 57727649128485) (lf 8855193839290336739344) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 8855364989270316662824) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 765688909715030028) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723245044590043142) (lf 3211625) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105904783) (lf 810731502253277208) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 927851487286640712) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485231) (lf 1071938082557001748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 12885450780) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517749035156) (lf 105565330522140) (lf 99517749035156) (lf 99517749035156)) (node (lf 8117540287063797563540) (lf 1004393987374891044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641205941) (lf 1071946878650515492) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 999903581552459918) (lf 131954281570416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200686117039) (lf 7379517371482252951582) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321741) (lf 666607515668217864) (lf 6510321741) (lf 6510321741)) (node (lf 1148553160883421374) (lf 140746078748720) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 134148204101680) (lf 1597573)) (node (lf 1351843) (lf 139648916504672) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 7822338308443889827870) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 936823494652854280) (lf 942183) (lf 942183))) (node (node (lf 110511187370117) (lf 3350935) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772016811) (lf 918813495263854608) (lf 15772016811) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 918829987938271278) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 1152998479011217420) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7600842271574514024582) (lf 3375481) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703057) (lf 954846690329395224) (lf 7583703057) (lf 7583703057)) (node (lf 53331750395977) (lf 1144030866470584404) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084186217) (lf 747687701855387684) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671562903) (lf 927848736225869854) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161174) (lf 954876376337989660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826967) (lf 122606955495466) (lf 1826967) (lf 1826967)) (node (lf 2039929) (lf 936839987327369254) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 114354578489400) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 9371630615761105649680) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167502018) (lf 9372026940224896368670) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 9445615746041636225032) (lf 1597603) (lf 1597603))) (node (node (lf 13624254603) (lf 3440975) (lf 13624254603) (lf 13624254603)) (node (lf 4094042125) (lf 900803493189877784) (lf 4094042125) (lf 4094042125)) (node (lf 59928551661581) (lf 900818887963639860) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 78072573722638) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288473609) (lf 878285499884830736) (lf 3288473609) (lf 3288473609)) (node (lf 8929043885775664726162) (lf 86867861291036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 1080976068271931468) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153054011731804368) (lf 90167201628196) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 84122707067016) (lf 105564794544174) (lf 84122707067016) (lf 84122707067016)) (node (lf 94300641405253634983526424) (lf 7379454321087469649950) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564368585) (lf 140751649374256) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360920) (lf 1153014971685535786) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1044942872669356092) (lf 1006706695)) (node (lf 26940786663461) (lf 7379409277394614468624) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 918839888374759464) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 738667308729532428) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (node (lf 61027123601455) (lf 711652310450946072) (lf 61027123601455) (lf 61027123601455)) (node (lf 936861435992506508) (lf 105565330866230) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110621361578709332299202606) (lf 7674584206371291693076) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3422724115) (lf 927848735823216664) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 819750793317302300) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 1004392885984198664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 1044925280483246116) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 4093878285) (lf 109964250579016) (lf 4093878285) (lf 4093878285)) (node (lf 69823216672799) (lf 9150368773764572102686) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827037) (lf 116012436258896) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186634747998) (lf 1044928579286925354) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 40134926082057) (lf 3195187) (lf 1153052355081388092) (lf 40134926082057)) (node (lf 31339370061833) (lf 8855220860888101011472) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485861384) (lf 1144006672785342504) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 76969840869388) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87420906365063) (lf 3342697) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746023) (lf 8855256894083166552088) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 1117002671636545608) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 7674647256766074994708) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108257235091) (lf 113262784528412) (lf 117108257235091) (lf 117108257235091)) (node (lf 134152566636692) (lf 1116992771199516700) (lf 134152566636692) (lf 134152566636692)) (node (lf 729159) (lf 122606552809508) (lf 729159) (lf 729159)) (node (lf 16443416757) (lf 765703199339659302) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080612369) (lf 136352529645688) (lf 2080612369) (lf 2080612369)) (node (lf 17114325175) (lf 8855256897381701435422) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 738665109437841416) (lf 6241755165) (lf 6241755165)) (node (lf 70927023743073) (lf 127550328635440) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 97860561862706) (lf 1597575)) (node (lf 3557105701) (lf 684626310076760080) (lf 3557105701) (lf 3557105701)) (node (lf 46734412161093) (lf 7822347315643144585246) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 74770817679368) (lf 1990885) (lf 1990885))) (node (node (lf 110512261243017) (lf 3293509) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094042155) (lf 1080943082923098128) (lf 4094042155) (lf 4094042155)) (node (lf 5302231115) (lf 1080959575597514798) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 1044912086612508684) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854093) (lf 3473785) (lf 26939175854093) (lf 26939175854093)) (node (lf 30240126951443) (lf 1080947480969609240) (lf 30240126951443) (lf 30240126951443)) (node (lf 53331750395921) (lf 1117024661869101168) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084186161) (lf 9445480653445977653284) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12282159251) (lf 1080953531370700830) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 116554675683356) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002143725928598) (lf 14965735472) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926621024313) (lf 1098969576328626214) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 134148203708472) (lf 4630814725)) (node (lf 100617059377319) (lf 105562780172304) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 783718700582027304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 639588116927201292) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3293521) (lf 11476885643) (lf 11476885643)) (node (lf 7315365925) (lf 1080947480969052184) (lf 7315365925) (lf 7315365925)) (node (lf 100344827939109294114947084) (lf 927840485727911988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 882783596854083598) (lf 7584194661) (lf 7584194661))) (node (node (lf 82209907429028706310520840) (lf 878297594512916496) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339638579221) (lf 783718697226534940) (lf 31339638579221) (lf 31339638579221)) (node (lf 941365585509941392) (lf 1080977167783559246) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140753663492304) (lf 801730897652367396) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 118757524684936) (lf 107214061436974) (lf 118757524684936) (lf 118757524684936)) (node (lf 12819194011) (lf 8855193846986918133790) (lf 12819194011) (lf 12819194011)) (node (lf 14564270233) (lf 127550328823864) (lf 14564270233) (lf 14564270233)) (node (lf 1153058410315186392) (lf 93462515351594) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 1153029265336860732) (lf 9597689991)) (node (lf 31339370061863) (lf 711647912404434960) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120453641) (lf 1080969474960392232) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 747674507178983436) (lf 7449927719) (lf 7449927719))) (node (node (lf 112159850864778) (lf 3473761) (lf 112159850864778) (lf 112159850864778)) (node (lf 61026049810447) (lf 864783497632743448) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 900819987475267638) (lf 1695823) (lf 1695823)) (node (lf 132507192090799) (lf 765693303735009300) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403111059) (lf 1144021517937393688) (lf 10403111059) (lf 10403111059)) (node (lf 64325524299797) (lf 954858784151683100) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726246480931749908) (lf 116007604027400) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641320661) (lf 1153011673150750756) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080563215) (lf 113262785462350) (lf 2080563215) (lf 2080563215)) (node (lf 12953575607) (lf 7379508364282998194206) (lf 12953575607) (lf 12953575607)) (node (lf 1827019) (lf 5239505895649074839560) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 9445804915917683802154) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 79791760605869320014209030) (lf 3359031) (lf 9445669822222513602628) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 864791193677381648) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 810743596881182766) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 76973062094860) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124972175) (lf 3211631) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176664260774) (lf 918839887301017624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092566125297806) (lf 112163071721548) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762097385646) (lf 81371108671508) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117110136316053) (lf 139651063988252) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930775) (lf 113262583201820) (lf 34638441930775) (lf 34638441930775)) (node (lf 974871) (lf 1044957720103157796) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 1044926379994775590) (lf 8121147447) (lf 8121147447))) (node (node (lf 6509813777) (lf 927851487487967304) (lf 6509813777) (lf 6509813777)) (node (lf 105015642808479) (lf 918839887703670814) (lf 105015642808479) (lf 105015642808479)) (node (lf 794719) (lf 747672308155727880) (lf 794719) (lf 794719)) (node (lf 17249067201) (lf 140746078781488) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 1044932977064640562) (lf 1335443)) (node (lf 810740302977712260) (lf 6715299469142098378768) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681115943859833552900) (lf 954849988864278558) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 855758700152324104) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793297612932) (lf 3457353) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 2885984269) (lf 9372026932528314974224) (lf 2885984269) (lf 2885984269)) (node (lf 13758980235) (lf 819754094670823476) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 1152998479011610636) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435957263) (lf 3416479) (lf 5435957263) (lf 5435957263)) (node (lf 12282405043) (lf 9372026936926361485336) (lf 12282405043) (lf 12282405043)) (node (lf 101553901283135817486237712) (lf 8855355999663247949896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 70926083956785) (lf 765702103854563364) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 6715326495144419672198) (lf 1144003926154002462) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279136297) (lf 131948912312348) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 122608700391472) (lf 8120901717) (lf 8120901717)) (node (lf 113643491687329514818043960) (lf 1071947978162143270) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 127550597431352) (lf 13221568645)) (node (lf 100617059360903) (lf 1080943082922541072) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528711) (lf 7379508369780556333096) (lf 4899528711) (lf 4899528711)) (node (lf 7315693605) (lf 666609713886167052) (lf 7315693605) (lf 7315693605))) (node (node (lf 1946263563) (lf 3473749) (lf 1946263563) (lf 1946263563)) (node (lf 26941189349415) (lf 6420178589958019465240) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 1144013269855109172) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574799) (lf 1071934784022216718) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697043081) (lf 107212584484888) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299827) (lf 900812289282998300) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080978823225868432) (lf 1117009263874277460) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16443662515) (lf 936838887815708708) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579283) (lf 107215270084660) (lf 10671579283) (lf 10671579283)) (node (lf 12752076954) (lf 6715398556030482104350) (lf 12752076954) (lf 12752076954)) (node (lf 761931) (lf 127558314950716) (lf 761931) (lf 761931)) (node (lf 17248985309) (lf 936842186350624810) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 10134610055) (lf 3440943) (lf 1153035862406725692) (lf 10134610055)) (node (lf 57728185999399) (lf 6420223621556246741008) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166948361) (lf 8855337967672552390696) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 747674511205515276) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863553039) (lf 3228003) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943849737030778894) (lf 864786796167675928) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 1080963973644025910) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735759) (lf 765693307761541140) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 107214061027356) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 1144009971319816220) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 116007872856076) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114405) (lf 936838889694953508) (lf 16712114405) (lf 16712114405))) (node (node (lf 87421577519247) (lf 12886237280) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691372719) (lf 8855247890182446678046) (lf 106115691372719) (lf 106115691372719)) (node (lf 1663131) (lf 630578721870413832) (lf 1663131) (lf 1663131)) (node (lf 1153061708850118878) (lf 114354578456624) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 110510650499207) (lf 3178809) (lf 8781695128555888640080) (lf 110510650499207)) (node (lf 92919873962120) (lf 918839886764146704) (lf 92919873962120) (lf 92919873962120)) (node (lf 128107668906181) (lf 918839888777412654) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 76969840934924) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938911367) (lf 3375473) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719401) (lf 1080969473886650392) (lf 3288719401) (lf 3288719401)) (node (lf 44535523156041) (lf 954876383585796174) (lf 44535523156041) (lf 44535523156041)) (node (lf 70926084202605) (lf 81371108704276) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 954862087250813074) (lf 810737553727979550) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407855654) (lf 136352327729180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777863) (lf 116009617195046) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 801731997163995174) (lf 16712130791) (lf 16712130791))) (node (node (lf 6509764625) (lf 112163273048140) (lf 6509764625) (lf 6509764625)) (node (lf 9371810785588483047582) (lf 1080969474289303582) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1827023) (lf 747672312182259720) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 107759387836464) (lf 17249018097) (lf 17249018097)))))))
set_option maxRecDepth 524288 in
private def p33526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x476a8dac601236947be2a0815f0aa547b60238222a3d716dc049814b029202a406c80450082122c8f4c593036122ae49188aaa3cf1d8c3e251e58cb21bba8f1c03901a1477e2fd877523bd47861e691caa3bf1b0439187d5228e23fa8edc60123b545e62a19178a3bb15042cf81670e9e17b42a951618a86458288ec5432239476e3fa86e10fc524164838904a3b3160c2ca87b2a3af1dfc33e87aea3ab17d43e05123863e448a2b2c2531c1510962128564a3a718043f9877d0fc144861fa8601224145e63b09178a3a31ffc39a51cf8c064482848c603212115a62a185f30ad122ce0c7860303c606dc0d980e911651bde7bb82750ded47363ff9144916705b48d748659122219243cc5fb10f621e446d89151166249c26f85c70fad472e1158382a3930b748e3c92910c3241c43051c58bea1f228e1c5430ad105e68d8879c82e305e40b88022a383180c0cd81c303d546fe2f987c8a37b126c2f0447582de008a1c6c4750b2d0e2e1c58595071946ee3c486010fee1f828dcc5d5077946de0788148a36b0fbc88b51b38126428a8d8c679122146be043807b004546b6401840aa3571d3c3ce51338c0644ca8d4c5b70365469e2a084170a9d469601c80d490ef248c43b51a38dce46728d0d147121d467e21d88c39246230c2bc519d8f061e1c318519b925222c648388b0a33314c426851978ede17cc3e2519587ba101a8c9c18f22f5464630183f5212115a60bb8568a31f16a48c6c66d0f4145462fd83d122a1462e18f836aa313168c28c8606a30f03dc84e51858a8e17828c1d08b0045460629584f8a2ff1e043d9517d8c9608828bdc60307b642428bcc5f30ad145de07c909ca2eb024c34e5173922a21e28b8c77f0ef618c28b7c04102f645b600c80d88e87151c3a150cd8a8643328b5c2d71fe545a630083f50fcd459e07b84f4a2cb150c2f88568a2c7150c2b45161884215928afc525093613328aec49509a5456e2a1856491b3236c46c40a3888a165a050c0a1000e028a3b3c6e70dd618c23acc7590ece18c28acc31f0775455e18f83bca2ab1b4c36c8630a2a716e40d951518d821f4a1f0c60307c2066c0f2514f8b7244aa8a6c1c101d2078a43ec89110f9452e2da86910f6d45264689147924624828a2c5f50f8d450e3c0819b22830c7c1c7513f8386180c84883bd032a066c197513d8bf61de41e787d0a2770a3c31851398882124289bc46f117722ec89ac91f113544be2dc912e917b245445e513387da066c84851318efa18043fd83dd0fc144be0c781b2a25b19643ef512b832606ca894c5430eca429c31851278eaa1d7c318484191b62102418c91f1061449646c88db1231448e0c98789071d44860c79090a23f16c43d9511d8be210842b350c5815a0b94862511b80e62146428891b102919a633486670b2d446635686f0a22f1e243f051158c6e1e4433a490b842219a4485511380820362888c0ad01a1443e020908b01a144362c9848aa20f191c34d48f98c9211c434f485590aa1f3448688f90d910b661ba865705b1036e32f910681af035c00480daa21716d42cb51098b7206d226ac6650d5a1354125510780c2092a882c5950369440e0fe8aaca20316d434b87b485b3081c12882d90461225e4678896964f2c9c55481f516c543fe0aa90fd808205ea87dc4c90bc143e62228022a1ef10342a6841c8ac315840c150f58b5e165a855c0490ac6060a485c0670491204602490aa8f73204448547b18f6216043dc50f390d223a648688e8a1e3071c0e28022a1df189437850ed9002100a875c2e300c20a4c30e824a901320240024e319c1e388c1588e30a1d31c2433a50d7a1ae0c4a436c91b10d910de2078436a1cf019c2cb50e58cb21a72871c6590d3543861078043043d437e0308246a1bb1844429891d11b923ce40888f2a1b7246c42850d9841e012c32882249017202c42a484391f6210a278c41100c613c4331844ca1af214448d8866a1ab083c327873f044e002c197485d923a2172438c0070012091c30e82928633053c18c480d901a21c2869c40f0096194421950d18fba201a867c40f0096194421a50cd8b6215aa437c91d10dd432e0c988958b6606da26ac0110525133e26a85d3099d2086410890d11294326107804b0ca2088a863c04301a1237e40588df0c2143163568292a18712bc67d4839924620e2860c659212542fe32c8698a17b192434c410d8af220f448a88c68217042c008810ca1771cfc1b08770a1730e7c1d48ae8a16f014432a8232a16b0a1413f864b0d3142ce05c85e08d471a8c5d78c0b0cde3022858c917113f241c44f46a38d462ee43368bb68d4719c43398c2c8d431a8c30986a0a15f17fc84d50ad85ca367a238c47f08e2165a6cfc6ad0de536766cf8d9d0b2d124e0e08022891b124c2bf848ca157103c2b1864d086d42a63ed8806a14f1aac2f050a58b6e06d2851c5b7036d19ee4698679923e22ea304c67b0c1219e2850c4970965427e25184fa9027204c459509d8bfe110424d852109e9426e22084f8a133126c2654bd187b20f745e846f79bee382c12f8e108deb1bdc30e86f4837316e40db41af8372160c0d75097832a06fc0f5509585e2092a849c6470d3142460e181e4a11f16442c08097091d4236383870120c10e665808cd3073232aa845c0ab015e1782844c155065d) (ReplayFast.packedGroup 6 0x4b2e3be87dea59301ac0d752c7812206da962c32b0e8547a62bf91e8a5871a3431852c18ca210da95fc5b70ffe452c95ec595036d4aee45888d6a573063c0db52b78a02492a3d7c691092212342c888110f5d4ad6172828d04fe086c01152b3888214ea958c48b255f10542a846e78dd61b9c89352ad882a1d148ad52ab916224a43ea5137882e17ac89b855082f305e42a952a9808a10ca953c0a901a94a96293928aa54700fc04d52a18f120fec3f3529f896e229c41a529d87ea1f8294dc01302f54a66458883e8147017c05151ef8e8a47ba2e4c5c909654a5e02080d0a52b127426543238f0a0c8c3a152938b8e1f3a948c28d077d4a3e31884a10daa13ca462c5410922123421c8415118a19e42a7528d803205ea935c46f117722ec2a74197832e49aa277d0a709de1292945c44109e94a2624f84cca50f10ec26e5285893a1782941c0950d2a052c0a4848d008a4a0605480d89237067448d527f808a036233dc67b0a9d49f604a85b50d2e490293dc8a7117d49e60d18e1aa4c317943a79260a4ef037410c52758aa219e44698606a44717ac20b92230aa149ce4098908a26b119c89a84b0a4e30654011526f8386078a916c5b50d2e48b4247526d8cd61ed2935c32102b949a63268432a4cf46c42a75265893613ca931c49709b94986303867b0aa5497e0ca815ca4bb1994125518da14e1bca466c7f12319001600288cca4b719242195259846e0e4a92bc0ad01b1494e9298798a4ab012c3288226a4a715cc23352518cda1fc43d1524f8dbe1f7a926d2370fbd492e24b84daa4930d7c13c8390a45f0c7c1c5522d8b221ed28f0c0490865477e24a80bd0965460624d84f4a2bb1b041e687d4a2531a5c24650eb843a086c21b50b78f021ed2404c0731012205a84ac44109112f4635e84f8924700ec01f8566923f067402ec05d0b2d2476214915a9237065c011491591562282489c5f922b924363ab9128920f16cc91648fd8fd6477a47dc77923c123d61ab922e91e317fc8c048ef8fee465226ac21321d50c6610984d4841b083418c48db84c242da438c21310e122461ed8bd0845f082411747d78422425218dc20d06350c76106831c846708241194231841208c2145c20b0515106e206841a883b103420e441f881a107a2aac5410aa913762fc84dc8aa715042a9454f8a82153a2abc5410aad181e2fb86068fa317ec3e841dd8bfa07723e9c5fb0fa51f3e2fd87ce89c717ec3eb44e18bf2138a26fc5f909c1136e2fc84da843317e426f4207840e086243ac89110e9232646d88c89033243440c4881921a2202465c91d1195202648e8808912724744494849923a2122471c91d11e1229e48388a69057241c4154579922a15e2470c9151225231e48f88c69147247c4514873923e21ca2e6c9230b99223e44788fc919f223c4774899911e226245bc8cf116d211646788449053233c414481d919e2072446c8fb1119220e47d8882905b23ec41648dd923623d2445c91b1115208e48d88228c23238430848cd91c61842465c8dd0c21173646585cc918f23342e64579918e15e2464c8c90af123164628578846b082411a51898bee46228b0c5af0be24582923c18f03c91f562fd87d4884b17cc212512d8c0244b2909c5b72425426e293909a81b7084406d50df8422437a862c213218942ee32790baa1ab0d8486a50ad8cca42b284fc5ff213d089e1078226844b083c112442f881e10ba21ac40f086905762a4815c8443083c1104223841e088a10fc20f043d092610882488497084412542478422091a122c2110489090e10882428adb150c2b645678a86159a2b5c5430ad5129620984a48863103c2184433881e10ca27ac5ff09e91136208844c8527084c14944f78bfe13da279c5ff09e513e62ff84f889f717fc27d47e78c021f9a3efc6010fbd1f8e30087e2865f08541975089842a42228e0c193037107a630181e883c7180c0f141e58c0607923f0c6010fc11f9630087e4a3770fb48e043e387c646ea922c7830e85425e3019096a48706340d841eb8c0607aa920c4410a5212423d7c5b50ffe1a443d7523fa29a008a91ec0f503860fc40f3c60303cd48ee297848aa473187c34d44258a861dac212512d8f0e44b291bc76b0eb6455291ac65b0d3d48ce2ca81b2a46317fc2208596a45f0d441ac8f3ca45b06cc0db816f235d4536301914ca4571054245522988ee165a913c3ed03360e3a8fdc093031e428a44ec72323f62272454c8db115111a621d90a108d244d689a88a2a44b192c34e52239176119a3cfd1b10f3d488607480ef0045487e246848b0c8e197434d521d8b26124290dc39f0eee1e7290cc5190e4545f6107917ca42f17543e45215922a227241bc891106d484e0c780930361426e371909aa4231d743b69154a41f1e844878921924617ec49087d0a41b44943d0520b8ec61eca904c7630f61481e0c7860301ea05240f1807b010e06fc249515da2ba136a8b3c603088214a48b35205873e1ddc3d045698b6615a288bc60307f6445a84dc6032135480e0678022a137040c84d45518a821542900c497096d47fe21d846ca3fb1c9448991fb922a240a8bcc5b122f147e61078368a3ef1fcc8f6c77d0f65203e1b491ed06d5001600288cf101d448e1f791228ad31dbc2b451f5893e17828f9c09323e314cc0a451db87e6)) (q (ReplayFast.packedGroup 6 0x3b3e39f832e9a573b3c77a8f3f06824062690c03902724a9a68fcd211a3e141c6954ecf9d9e3bbc1a68f389d9f0cd419b8ece9a3b145428585191a393486280850f1a4150c627984fb027a14faa17c5b10be61d848ad542d8db6111c279542b8bea1782a14c4810c9200fc21a530b8b3a4c2aa13c5a30a0e181aa12c1530162008aa11caf522c22bdaa10c929125622c446c84db0ade181aa0fc5b3010e05d40d8541d9cde3c9415c8ff0a83700fc324848108655066337866d18b9505e02180d8a82b25cc336896aa7fb2cd40fd8ad4a73707ec5684ad395a630a49cd8ba095a74ff459981fb15a537cea0a8f411e2a09746f95415a82a09441348dfca82b38641298f86a7ff241446b53098be617d421b4f1d889e1a626fbc64d0f85310e2879308987f310c3368c3e9bd737dc133825b04e637aa6fbcf1d04da09546fb4f1da7fe37b214ec29d1f823d3c14a8fee853b0a7414b82a91e390a76796829d1f514c9e35693269ca339447a78e8705563fba728d4151cea0aa47285415856a0abc79654138dbe14dc39b5411801200640be540f800e004c0be540d8b4a1454a04540b84aa096c7924ff9803a003c06c4f59843a1db41b44f49941a19b44fd4f279e4e3fe47ac82b11e913fe615482ad20913c9e7938ff9056e3fa2a04c7f12691501e73f87971d1d50161728244a807193c11048758e9e21d2a00d3590d3521d68ee8167118221d41ae5347a68e1e829ffc2611e194ff60f881f515714fee0f88b6ca7f300640c153f7a1164f0c06844098fee10229fac04103052bce2f780c903a51f5e33287d68cb7196c3c64af18f962bcc5784b0ba7ea145c28e8b0aa7eb28ac28a8a22a7e7012401153f18be61dac3e053ef8d2a4d0a9f6c5e70c0d4fae1f49220a7d3179c28a8606a7cf179c2878606a7cb040407e8022a7c7011495353e1815a034a9efcbe10eee2f4a9eec0470096159a9edc6210c4e1bca9ecc6150de54f5e91b8734a7ab14b439b53d38b8e136a9e7d15b279e458a9e8d16322b605549e7c04902f54f36299869509214f2e29990d28333164c0cc84f52793128c011511d8b5e447222ac45511854f1e14986ad0e694f1630e8698a78701040228566a4434e8c9108493a74607a40f3819909254f0607580f100454efe044807d00454ef60548108a3471f848d187e2a77702540a453b987b6101a984c4170876179498490a1114a228c90a88d308ce1e4430353b78876488c233889b276b228c9d9c1cb21414ec61ed81c307794ebe0e181e6a75b160c2c9848ea757112407984f4a75307dc50b53a78c4a1dc29bac09526e94d5e3ba9356a74b200c8a253a3837e06540f24f058df20f343638f04a74314cc0a5525f837e497a9cfc87b108207729cec19522f54e6e0f68b18a73317d498d539783f22a629cac677272701cc9c8c81d11d94a0e2999282a71f06fc2f0538d89d214ea9c5c5012713125c10c5277892e49da9c3cb1b0fd62c5a9c2ca970fd62a6a9c1c1f9270307ec54a5271833249c29bfc0f503cd4df62e581d296e31ddc3ba8b70a6074c0c3d0519f8bf2467a3cfc59f0f3e154a9bdc0e126534ca40ee530b8bd6105c98553758d2a14cc2464e4b9c964dec9ba8fa5056a398a9bdc29505560aa47325375853a0a7c7374e4b9c963c9472682a31e31392e9ba8e4b055e3c6a9bcc295055a0aa47e15377853a0a847f8537585320a5c727537382a2067a9b8c61f0ee14dbe023936d8c9e089a9b5c66d11f916b62d285aca6d320e49b3c14101ba07729b2c049086d4d8e07c814895e31de457851498faa452430345ad8b3e16b458753618bd6154a239c48308e6165a9afc65d0cb6165a9aec5e50aa52c4e58985a71a7d4d4e58b9353184d4d6e8d885529a8b1fc46a253598c8e1f0a9abc7ed269d24864908606a6ab2bb45f681f314f14d4e0f98a96a6a303dc0f14cc3a6a21fc43f68cc2a6a332ec3f58cbea69f17940bc534d8e9e17ac0bc534b882e15429a4c79d268f44943034af38eea1ddc57953458eea1ddc671492d80120a4a43ec87d12594d0e220852709214d0604b819321454cfe9928488a67b1f843f1878322aa4cee3b687c29243248446841858bea132a0bfc185001605fa99cc5b50d22122299bc65f04954cd61ef8402a6671b043ea53318166008a26ac0b309a94cbe1eb8402a65b040c27d532b8d5a0b941495329a532137a993c0ad05254c9601f8436a647104c2f0532187b2100a98fc73f07794c7636f84f2a6371d143e251578386455a98cc043044d4c5e342868f0c6147b63fd91eca62b1a5c3db53138cbe001c1244fe784ca3f9a374c6e90dca18c2988c1c101fa078a987c44d0b2d4c360b38f02a617153c93d84baa61317ac850927b0a9d245648a84b6a60f153c982d1b10f314c0e4648918a60302a406852ff87361e7297ec59109214bee03581b6a5f3110427952f7832606da97ad14d120d4bce040819103614bc62e384b6a5df0bac6cf52ed812e06ba975c093035d4ba624b85cca20b160488252e78a621cda972c04508614b8e2ef84d0a5c301143268434a5bf10ec92552dd8b721a4c3db52db81220a1a93ac5e50b36143c20b9274a5b3052c0a480cd25af03cc01152d58d261ec2969c7ff0f8103fe0f580fb81f603fc01147d780c21f5a968c673240942662919098a59f02440d752cd8fe6) (ReplayFast.packedGroup 6 0x194777482180b22082a0bc0ad282d455e1f6915686330b9418c536f86ca4dba212c5af0849540619392448fa71afc9e987d2a9ff1dd43e854fd89f213dc22493c8a9f7462428c94f991ae2414392549f863e086ca4f51558f0645543f150f58a8643d2a7bc5070876136aa7ac5e109df02d427754f38386180ca1554f1831e06dc8a691aea9df125c79c54e9a06639fc257902ca9b32004a66c7630f853f367e69005052e416aa63c805081547b68f694c706960d547a154c7a06641ac1a78f50a82b16041c851eda0863da41a3906aa2a3024434e507f8efa1feca1b507d8a5e53627a4c5b923d93ace0d5859693f741f4801870320fd26a637884fa92d716ec2cb4961a9ca104c20886210c325334a7194150126024434f89a908161fa43fb88031e9225844b88a0b141a27ec50881bd0b521dd44b583df1396062c90283cf121e20e48a381dd0faa037435e86bf298d25ae5088a0b0c4e188437889b7060e1b048054961a9ca538ca6694150126102c4018f490fee1fa404889a900d607c44b9897512d625dc759839f1b062582759c7750a3216940f8918f121e245c48c9147113e23648ff860712de17042f387d122a225b40ed895f0a4a03e4759541588165054a6694e329ca00743108619002e0754401869929b214a42978ff9028253ac087540d8bce5032a0ad4e5299a53a48d68f4908161fdc313862108020f24a7586f1282a282c4db8a110d820c0c805541583e2257c4b9897512d625dc28c88fd860623f27a4cf4903e250544ba4f499e92282aa76c53329b153ae1ec8400935326a40f8895ca9d3103c20885b7091d539e9d690a2a9cb200420554e3a9c607c40f7893ca9c725c40fb8930a9c307c449854cda99a07d40f8893ea9bf14c40c254dd876e1782a6dc6010a8a1044897c789225d27f67f58eb705863ef24fbc523030927d64fa85010a1e27da4fac9fd0a0e27d20c2c40f08260612a6cc40f0822024c2db848aa9af14aca6554cf93de1fb44f954cb8826104498e5339881e104499c4a158fd218c4a6494cb0fde285420589ef13e6533ca6854d383e225d250ad4cb0fde18c4a648a1529a553562dc854508221e04897c1930b2d285647787ef081e003c0108a1512ee50bc0c181f103f626848978956a9a727bc4f994d10c0215143be84110b72165c0c7948ea9a325240fd8968a99718c4a6589e2a99f1d8c2dc91f6a99b25440f68970a9971fa420554c98fe21fac50888ef13c5531e27d8a04a957274c20b89daa93f0e2c11e90f10779526607684a309e952263fc92caa12b166c3034df38a4e42526f5cdeb1be551b635e866b0e61158e2b18434a5870fcc3f04eeb8d064b0a6d4c0b30d5a3baa6bdc01101a10356003801101a935aea558d6b055236a26b5cd7b1ad535cea368d731b3635ac6d4c2b71b5135cea3694891ae635ee1588d7aa91351b415494aaa9031b7436b8630a8db5224a4094bb293251b40fb81ef16f552262c7857d293e5224111549f8c9e527aa44c047291153160f88b7ca987001c004810ea983321464587ed191152fe50c81fd15454ea60f881f5275152f668d86c71a0952ee2c7857d258d52e60d48ad691b7085410983c08413082446d54b7847201a2a5ac31f07fd52ce02d8098a963187414954af827e0342a56c00d01b152ae6e38d9b055a35caa54c6150445526ea4d8206a94f192ca52c0430445528e32f8244988703242d48c42a943192c13e949ca93f173c3e4549d807a088aa3dc27b28f5526e40e884ca933180c5268a8503e228daa4bc1f716f552563968148a92719941245491890a02721efc3df0801523e4c4948d83e225a2a45cb7b16fe1fb45c0548983665206a409487a90e2dec0fa8aaca90f07b40f88afca90b197c124548383e23452a40c60328ff2ff459581fb158951f65fd841717e9182e305831aa8f7197ca3cc05b049151ae64281f11781365e0fa8ab69b070f5c2004d818cca09126b7c0610485359e19387429aab2a9c0fa8b249a9f197ca35437f86fe353c6aa8d811b2d353e1bf824d1ad635bc12b826f1ace51cc6a74d55849a093c13182651b0651cc6aa4d8184a209a4126837f1b0251cc6a9547780b6091aa3ac05b048551ce02d94718cbe091a625d47117760f2c625547187a20f345d5546f8b4633a2a36c58f0c0615f45958bfd03f607f456292c7149951ae12380170c6151a60f88baca8cf0144a2854658cca091aa31c375046151860fe8bfca8bf014411a545d80ae043aa2dc70928b3194c33b545780c20bb4087545580a60b6ca285453835201c2a28c6570465513e68a944d83e22e02a25c13f050d512639586f4a88f206443454458cee510e467885a820f015c0834a1b94362ed455e81ff1489286ea2181f503ee286aa21cad903e62992a20cbb503f62af2552caa503e22b62a1fcc55175a50f60f88b3ca877199486f543980c2043a1bfc37f1b72365c1338d6ea86f16e43db4d7786920d347aa437f86fe36941358d6a86ff098c1388d7686fb0dfc2bb837ca86b16d42dc809e904306ac9b940cb81660b8c14940318062106c41080caa867019c03084f4a6ff11f48694eeb85d60a4a44cc899103d0cf619e8eeb06a63cd219ec33d06763b2280cc3e526fd3ce621d850709b93bd6361850b04311f3e3ba87eb0f9d3bbe2ca87df0fc2199417783870495))) (q (q (ReplayFast.packedGroup 6 0x2d9c303866f0eee0e7c90651cb83160f2c8e5560f8a6647aa95bd2b716ed583621d927381c21b0c939560b808205f28c0c5252301582607c84f4ac0f07c45b056058cda19cc62b56038ce650f2b00c1f116e557be1cd83a5189156f60c581dcaaeb02440a55561874a57ba9a5c193035e48ccab052678a1e33a28fed575047a089c3458284a1d713f43914747812a1a54875937487031444ade40798bd6167c2a0818b0eee17f4339926725a24c0c4878911087a21dc8a38679070253fc9a587bd00f11ace337926723fa10ecad687470d6557fe02b8022a3fb16a48fe55fd810e06ba968c5a925a12abe298814a85af19b4557428b85ae0a2a192c1c5064957ee04881b7050e09fc0c89336abf30234afbc173035d57d626292e4a953010c05694a9052557ce29884ceabb3164c0db492380c20412213c4172bb24b7a026c42712464f0c9ee804ca5bf13fc96f55f18ece56eaaf7c6730f3557b62c285e0abd7458421080930a5e487a8fad0f123e957a687885e0abcf18c4af2c49d051e1ac2af1c0a902954d262d29348a4e71c8c93984deabc314cc39b55df8cda16a447087a30ae6463aaeec15f03611b4628886d0ab930e94ae455d9ab52576203cc14f00f1576e20b95d8a4a7331c1cf8c4c91ef29cc1cd8a768da317ac20b866d24a51ad6668839b19511ace35986b511ee1b42aecc59f0bd6153a95ac3f30fce4ad41df5579832255e29f7c09727dd4f2604193c8a45713f491552538b52494aaebc4410a5222eaaead1af035d574e04b90a4aba3064c66755cf8eda1d7431855cd8e8a1f22983c59f260d572e37184f6a4a7153c45f8679113e244492955c98cde1e6aae3c6af0949428628290a0ab8b485423355c3a09a12bc74250f9882243e2ae0c3a707423272adfc415096956f62f5866d2696488c33c85731222463a956c237121123f61e888fc8f47238490a87a3255a119aaddc78907f21f9aadcc6b9096d56de3c487deab6b1a5439954b5878252d41df55b38eda1d743b355b18fea46d2ad7c76b0f9142be29490aeab5b19b42888722aa6b140c0709534a533140c07081dd253254d2ad5c095092156a645888beab4f052c274814086a7010caaa4341a06e0d4c7a2433d867a3cf480b83411de556969d681b0888f092c223866509f5568e3328284ab4319a4124559f8c32188434d559d8c4218ac3c6952cab374d7c34c40db84fe036c14349a98c42104431384131351566630d86230d35565e0a5814101f214d2acad3a70f91564e2cf8178ab23015c08253a181264e82960c04b258110be218842f21a600fc3248286ab1f37dc217558da25a5002ac5c6150c3a1a6aac4c04704491c9635c8724ab0f1214350558581ba42baac1c095050956060548104a3fb14448fe557f848609140328668aafb41ac80782a91ed155ee35c830f018a39daabcc44521e93dae1548f6aaaeb01f411e827ea4f30f441e78c7a89770a1c98b9574896b12d42df84ba9bd337a493c55778fee1f1a840c66d210155d6143827f0cbe424aab9c6fb0cde30fa92dc47b24b555c60aa83bcaadf16042c1838eaa9f160c2c083912a36553a6f4c1a5035237a2ab6c1a51dfd55ae011823f072555a61869008aacf19340228436aacb1e243f255638afa178293cd2791ded5586a8d91aeaabf125c28086c7284350843ea555d888a1242aadc50127d955660798148aaaf03b496b55558c9e0892aa9c6e301f213daaa8c5ff088243d2933c6730bd6105c933554f847a008aaa6c5a50bce1d3c33d554b91ee1b2aa09d4130e6154bea978fceaa93292c0fa8a1eaa8f140468152b3891e4acc24655458882526297fc77725fd550e02d809c8cf7143c20b867b0c0d550627b84fb088214fa9d3c615274d54fe1078366aa7b1d3c2a9553b8cd612421f3c3e7081154e632787c8aa5301f4a945537924606c2a9ac6c3271147f68fe87a0920323fc480914711461f44978c5c125e11ad635a86b3119524261f5922e915322a448455339e5e4ddc7d555318eee1dd466a552f9f721e547e9552d882215142cb47218d721c82a95c6010a8617cc84552438b6605bc92150eba1d60a1a933c59f24cd54a60788239029201a42248534864b0c94a9155278af616240d855259cf6153471f5523831a0572794cfeb1e520adc7ff52338b0248caa90c19100d152de0788445296d547e2959362aa3b088432787c0a0f3105c3399078aa3708541088390a82b064ca0a81b6aa333fac7fa854d1dc5545e7f58fed09523fc28d5c44500d122ee248848b0c9210da406c057007202723a5c6e10fea1f7a308c59f235512c645d846683af1dd445581d72a110c760bb92ce80f31d2c3a3831d101a184203bc077000201e220cc5110d6a1064258479b8f3615c43d155158eea1afca89c7d523364e22933d2670f4554460c992c6a4b30fe43c4819324b1543e4c18985004554360c880830361542e1f89090a51714a494541d783ae137227cc0f90dda13e29ddc533277554262fd91471186541e2e194feaa0b177c0f153578bd64d2a6a7c2111a9d4afe2d29356919b168c4665261812e4afa277c5d309dd49462d29260a26f167489b52238b3a488a68fc5a324a1347668e8d1ea2bb1de48ae5503832a078a6bbc3511aed4dde14a9376962716b458950958bca42522b1c64d0ac5501633294049ddf) (ReplayFast.packedGroup 6 0x1af44788d00885f0e041c28d150eea15dc67b94870ad2342420b89e30b52113c0ea92f7035e15fc0af816d02e64d5c21888b9117e19e48a3889f122210bc23392ad18a9119e2d486730f42119c237843b04de34042958ffa885f277c4f184fd09fe3404a8f9499190a008c1e880f317a21f521c2c5772c2e521c1c281f10b52179c287860711aa4854048806b0ad22de420b929108dd0e16a438569035e07c443d43818aee16a4a4385692a0e33dc6848417224610bc688866d0a220e04035809108de315444f891725a10e06a4385692a0e34242bb8cf7085e344436887450a2219b45bd9123031606f420b85ef13be278c2d4844f07023154967815f26ae488c45c88bf087210ec41c8877114e241468095010d6632141e581dd01ba0e1427d85d30f910e163bb86bd0dd256b47ac82c9062a0e12359c0f90dda565c8ef84fa8703144433687770316105c2a089e113ba1f2c2d485fd25a20e7c487891707024c0c43b889f120a057c21d843d239611bc8828d010d66321412c86ed2cca0e0a217d4870aee541c2b48d0919ee113c3c787f5085e021c048843118aa41e489693590d3d10be3fa94870aee541c8918777031633dc2b48d09082e15042d4844f0bfa59cc62a92cf085e057c71793571172230c21d84571a0214ac83b56738eee062c2d485fd0ce64b441cf890f260621dc21d91cb1a02547c6425123a246333aa83c1f10aee16a4a43856910f64b3ca838b750a1e4fb446a88e12c474b4459e5507a2462d9a948c673167921ee0af8b7524ea2de22bbd4870ad21e3c2fe887b037a15dcb1180930b6e4bdca98929119ee342468a8ccf0bde167c1e7818b2a0e201c688953b121e22e4b1e8c55259e057c2a996718e8a1f0aa9dc839228e07743ea80dd0d7a1afc8578d00aa0f34242cf80930b6e4bdc66789df13c64e7c2999647190a4ad43a38c54a56b0e7c47d88772a0e243c21c953b24094a460f8887a8aef21ec0de94870ad2588c04985b725ee15dc9cf81f113c6277c67b8d11199e062c9488c552bf246ccaeb85950322340487892b5190a0f2c94c5291a90e024c2db92f7199e1ddc2b48d090b3e277c4f1839f2c7a243c43b91cb190a0fcc04985b7273e46cc0d7819102e643c49488022ac7b19bc902539f831a05b40d84577a90e024c2db92f7037a15a43fa85332c7a59c43a587e10fbe0f2435e86df0aee07c46808ccf18aa32140c5839f01c24e7c8e545778aee15cc3bb8ccf1992332c63c850126f559c62db8591220a05cc45d5623ac4621eea4385690bfa59bc2a0859f10f62df45ba8b7b16e617ac28a80930b6e4fb497b88d111a623545b388ab228e19e4470818b0eee230c21c9671240a59cc59e8b812bf20f3c3ea95d70d7e2ddab38c5b70126167cb385673a90e024c2db92f716ce2dd44b48965064a15a49028b3d2bf246ccaeb859503222ddc8789535256a2d42b38c66b2c3e123c967841502be1542ac2c745281921eea43966f0b3e15a443d8b81064a25944b48b7516f62dccb2380930b6e14cc5a892f716ce062cac2890f11a259c49f6866b0a024d0c5bb558587a21dd441c91470faa53fc35e86c70b962ddcac281dcace348143a38b3c90f7521cb37859f0a8217f45b9912323b6024c2db853316ce2d44b1e818b0eee2cf41cf91cb10ee21ec48788c90f4210e4a9d566f8ad22de2b36c7f5228948463fa962f24221f7ab35c00d003e05eab34d08b01b1599e3fa93f122a959961e487e6a62f17d4297809522c210843ad848d252a4c5ab31c57911a945568aa87e0ac1b0c0cb06566189364eaab2fc5190a2a33929ebc7f527ad59762838d02a56f56ec35e86ed256d1c961868724acb7596c56b83a515c9596e1d383a9187959662d992f30ace10ac0115657805618fc1035655a82a09fcb29c155008e060aa94c091248616cc2f99597278659040c89528a5af4b5c27a56518092158aaa7c28504fe1a2c113479d8be61dd4a84890f2b9a1e72a83c77510f645cc46489272a0d4ab619295f90122544418f92ad2a9e071ca5a80b3015a05029ebc53127ae475295ec58125794926142924904fd593e447885aac9b15242f052198cda4862934c56724d2458a0ebc5a90876075a907c775241d592e023821ea7771fd4896869f0c8e1f029d0c5b701264eec9d093cd015243e2b24c02321e2422c2f080b50285591e049853323e2052c07580f1240647aa192c16d064959160a0814b0a52043ab21c1912c8317cc2a1860121e2008c2f0952b016a0502a5bc093296d58feaeb80ed213958f629987f50d2a1cda026c5b702ea0132275c1930f120fbc1ca87e70c02150c2f985b329b6165c8788663089a13ac2f04395842a08441ca5369a6d2243aa5bc191296d58ee2988734ac734ffc39156378d2a201ab1ac75b258958ce12c946689f3110427c43bb842a084c1dd56318be61dbc3e4562f8fea475222ad62926921154487562d81f21b8c478562b82be4b3ab14c59f0a821e64983890f1232230c46c84510c0d589e29889690cd619cc59e80912bf24b3ca88814b050e05b4066835f2a9d21fe43f83aaac4b07c45bc562383e233aab10d3ab21e1587e5be866f1679572ea4c80ed2b9650b42c88247063e0e42b0ecceb2c37064c8d9561982be06bab0bc1f116e958560308248ac27490c0115611a5163402906c515167a)) (q (ReplayFast.packedGroup 6 0x25945bd80930b6e4bdc5b3939f0a5e41f4967950d23d22cf4245963d0846246401188d92c7e42542858b76914b142c673483d8936134409c84f48f77075c02a94870a6201e43dd85b7012606bc8d98593031a122c211818282f32d845b38b7916f61d3c1cd87770b3e1794b0c81788f77521c03c85b701261d3402a8531030a075c2fe939f0f7659b40f889df1a2a333c6849647079e062c2cf8c85256a20f462a47bba90e01e42db8093273e01543a68531030a17f4b378b6712ca167c0c5964716a20f2c3dd8b81256a2cf441ed5f927411eee95e92108e9b521c0c991b300f11b463688b7a887b4bdc895808700f605b4011849f019a13420ebd48700aa1e3c2b485b303ae10f403c809320fa14bc8b08421243e1d1424593170882277c4de89e7138a27544b285a50eee0e6c28585e9281110f60eb94870b6601543c795112bd601e20ebd4870b66015429880790126108488691b280f35804675405583ae33dc0eb805500f2329c5bd8d0902ce47740de8419918220dc3a543818b1206448c1405583ae33dc4b181d700aa16a42278381290e1d342d985f30f1e27744f08b7b1a22333c0de85ef0cda14440c5877707361e84aef890f107a249c452890310ee327464289671a2a201c1e7920f2a121f541c185c70f7a1eec21f843d0832232c4299451049a1a84820496793be278c5e88966993b1ddc2d4866d0f42243c43b818b079607741c182c905b656b24b3cd110e4a31524b1c1d700aa16a41c094870e9a17cc5bd8ccf037a062c3bb88cd1a2a0f3c233890f2b9a4bfa233c5a908cd23362f983ff8fea1f1a1c0c1d719ee0ffca4385f30b66064ca0f8055089e49a40af85a92a22075c3a68c5516f634540de877507022444418874b878a2bca1ffc5f3290e16cc02a951103ae1d343c494db13be31543a583a507fe344428895df12061c921ffc5f307fd1d362b48ca683af585c64e81d700aa5534b1243818ce60e943d041d7ac2e0e04a4385b30be6015428785e7193a23340f895310b4a181c46a88e111a2451c43b883917022d9c4b38963079e44f40c5839b25fe1f541c185cb0b8e1ef43dd95df0e9a195c0ee81d711960b6caa548cd8b4a179c02a850f0c0e32741c088d503e223842f985a516ce1ddc1cd92ff119a1d145be87f50f81327603c960697a3476ca94489fac462d9a1c0d6170bce521c02a85b32a2201e41c09607289a1dd4287889f074a50f244fc5a50c0e235447096030f410e062d981930a8618043c494db0b2e10e43a596170b4a143c2f38607070223523a5c5f30cda19cc4d18c5707ff1fd492687c0870348542d992fb08d9015603c94870702015467b8ceb1a2a329c5bd80930b6e1dd41ff8d090b3e059c9a6839b2ba206da1ffc05519ee2dec0de83811a2a1dd4a438ceb012601e465389df13c61e3c0ea85430be6490c212804d0e96333c0c5839b079e227c4038d112a76243c5e8856f193a387474c8d010bfe14a4b249073296e0ffa74cc6bf2556492a70ec09313be278c27e85031a0217fcb2481912365327662a82251c3a3f9c7a34bd18be64c6c97f489f8b6e024c29981b70b1e32723a5d4872c3a01561c096012c2e07c42f3948700f201543a58e992a62024c2d28b7d0a2a181c46a88e116c2227c1cd81af02be2f4274cc0930a6616dc0d781b70b2622ec024848a8da32de45c08b610e9e4afa02ad6170e9601e474c86d1049a07c42f395310b4a2df428a860711a2235443b914711c22e045b38b6112ce258c0c583cf0736457489e92ff2a120e0c3ea87bd0f761d3402a94510cae4372368c74b0da23a66a4380930b6e06dc2c7819103e2521ca7685330be6013404992430a862594b244e2f8bce557a1c0c079070233dc6758ca716f61d2c6678777073638bc684859f02ce4d32717d4870be6013404992430b6e277c4f19643036d32760c896488e97586ca434577842e3d1a1c0d4870702024cb0043818702585a1c2c5a50bca1d3c9ad95c887030e041c2874b03e201e45be85150aee23c25e8cc9d24a23332478d2cf290d227e3088b788e97521c03c8381070a1d2cb0081f1290e490c2f9804d0b66179c2d2807916fa25a45b38b6112ca14543bb839b0c0e234446a88ab11c21e84335924116ee54d45a894b72c811d2e9a09511259e328467685b302be597c9288ce8870b0e141c086d183e2179c2d2920d16f90e161c0838500f253140f88515290e06bc2bbc15f16f249445b04385a90e064c2d986010f12150c2cb84390702580491881f1070910be28a9546870b179c2d28b7d16ee145430388d111564adca9a8b5087031fd42d29487035e4af43a587df0d7a1b7c1c085b70a6646cc2c9849109161a24408804926121f021c0c5e718fa339c070850127124aec3034079a90e0cc42b4857707020e144ee89e119ee342468a86d1085e024462a889f199e0f3c1cf8078913f521c0488c550ce601ec03585691a12277c4f18193113e057c0b69137235e13f427f8d010946572a44fd4870ad234242f584171a2a1dd40488c550ce64c1c3a2918a90f70c948d746d18aee0e1467b94870ad234241c0878f100e3444b3886d08d673a640e58f06885f0e145bd81bd070234543ba94870ad234242a08cf70aee16a42178ccf03160f3cb398c55259e057c9ab88b908cf20e48a3950903ba1f5421c843b01ba) (q (ReplayFast.packedGroup 6 0x87c10b830d1e590e16a43805502f2076465380790b5207541c28d090e9e1e7497f9561199e10f462a479d9a1205e46538457922219e48ee8b7a870b0154298948702f2076465389df13c601e42d49243070a333c0c5839b035e05d43ce957527ae05240668d1500460f3c07984571a011e7602a817903b2329c667839b00f216a422785f50f1e315433992052ce636dc48785c32776451c89e8d14870b432ca4341d982f201e40ec87a30f3a23c41c247a38f760e140ec817900f201542fa94870b66490c967817510f607c44b489650f46225629292d88f4716a42fe8b6716fa2d845bb818b0eee19b41cd843b0f464c0c46a85bd231121ee28c94c48f770e140ec817900f2521ca8892cf0b661e760af846783e22df45b08b790a3249421c2c1d902f201e402a94870bfa119c0d7815f03e21e741c247a18a3259723cec5b3036e061c308c78f2c0a113c35085a916ce227c5be8b610eee0e6c48c8519207a36dc464852508762dda236cb790e9e4254892956088cf521c03c81d902f207c459e8193112a2df45b08b790a320e943a79095224a347a22ac0cf167a2df45b0821f0a32085c7ae41d983e20754a43805502f2076421e80790b5217f45b38b6103161ddc1cd846716f215042f2874f08aa1842233c055290e14c40a481d502f210f45b38b610736062c4b29575019e03340c280790b52490c9eb8023170203cc1e78b7708af10ec3ce443d8a6255d406780cd029206142fa81932a224b3c2bd857d0b0247f4aa7951b284a08dc8de810e83b30154298817900f207640a585a90bfa033c0f88b61113e2cf410f8b67042e0e94487818b0eee37bc79f8d6d08ae230a0ecc1f100aa14c40a5819780aa14c40c2817900f216a42fa80cd019e56c45b08965167a087c5c08673074a085c3ba87a1121e24648a3819716ee17fc24d93ab004643c4b26419791b21dd42d485fd0a0e10eca138d75119217040ec94fe82f301e42d4948700aa17f42b48179032e024421e8ccf1a1231540c587770a8219cc1cf92052606243c21c843b10ee34048e5852509365824642443da90e065c02a843d0bea14c423684d1093e119a236c0cd08cf07c4298818512ca21ea0cbc179290e01542b480790b5217d40cb8ccf1a122dec3bb85410bda119c688866d08da3154967815f0f7520f6284960c88db01e43368777031616a402a85fd073e58f4981890f087621dc68091cb0a4a4d8c6424467a90e01540cb8b7b037a15a468485ed0a8205e46678777031601e42d485f52cda59cc68a8c55079e4b3c233815f1172259a0cbc197087b07c40bc948700aa15a403c85a90bfa25a45b38b7912ca2df40c587770a8217948c488d111aa230c47084390876227c5bb92cf2bf2149424d949902da4b5a0cbc179290e01542b480790b5217f4298966d2a6211b4aba81f116ce2de40cb889f0316057c21e446d83e2015406780cd02f2521cb3695310a6206142b480790b5217f45b38b7912ca062c2a085e5032e05b4011814901e62ddc21d8451acc6509a21ec5e50a82243c4888919118619e446c855108a242520cbc1af290d05e6a4380550ad201e42d4844f0bea1e3c0bc806b012211b44f189df1a122dec62a85ed0ce6232c3508d11032e20f427e85251a0210ec8ff8e1d113648546428679120610f40af816d0aa246bc20a849f09a510f6227878f0d4219cc21e88070d6510f6add86bd061a1c8a0cbc09118aa277c4f180cd027e04e48d7843d061a05b40cb857f2006177c284896389ea3402465c5f50a6220f4066887a88db07c4236483d89a2104c2ef849f087a46bc0d6819688db521c0bc809100d601542b480790b5217d45bc8b3d0bca19cc4658b7d0a32462446a921523fe11b45bb84390a4a20f2465d48700aa25944b481790bea14c421e81ad119613442ef849f032e4d2a465c969019a0c949a54179a90e064c03c805525ee4af40d7857f2a3605b40b98bd111963444336817909fa14946808c9d1e8e58344b18c849e8f01e421d94871a2219b44f18193257a546c62a8e1d190a3c1e9e081409c3b0c1c9394c9d8a4a340427e89e3019a04ec01195212c1a08fc64241798296278c0d7817302da064c95e951b019a008c0bc8148919707c44654bd19196521c0d7817302da057c0c992bd2a364bdc2bf856900f216a402a85f50a6259b40c28aaf019a008c0bc9521047a07c46848d1518aa17b43ba86730f75232ea4381af02be01542b480790b5217d45bd8b790bca232c5be918911a6271633c8967ab9a154a4b1c2372491232ea43805516f615a45bc85e5035e057c03c85a90bea589cb368b810eea1eeeae681d68e9b19e495741d7a60a154a0bcc061063e505203cd48703ae01e404987bb0e9a232c6538ccf1a121d3c2cf92ff122219e48ee817891971d343dd8079290e024c0eb81f102f10e165b08b7d16f20e1459e47bb80aa01e4297948720fa16dc04987bb03ae17f497b939f1196259c4ef8ccf1a2234240c585ed17a2057c0b98963138a31524b1c59f0a821ddc337896297a34baca43496783e2232ea438079012616dc9cf92f700aa14bc83e87bb03ae17f4b378b7d16ce2dec4b285e50316232c0af817312ce2716a5d91b30b120644011849f019a50ac058814292cf1ddc2cf854116fa2cf4b0f8963873e58f49818911087219e495848cb8b3e) (ReplayFast.packedGroup 6 0x466e01e91998c9608921c1c575070532c62a48543030530feab98c3f0ce632c28c2c5b302ea54da8c1c3652b1140de31a865508c61c4433b50238c72082420d889310a5107632288491126107410349a38012042215ac2b5134540762d991c29e8b0f5c6dc4f3b84ae518a19dc33b1e76408c1a3901c86770cec7aa8335206d0cee199833b1e8944fe4b08998a25740cc1b99020a24703d48dd42199156451c10c510d84560b7243bc77f0ef618c48938876a1d71b7ca4450dd8022091a865c5b90f653d0602982c90465394e02d8277013d39367918f4104b63c3a15ace4d056a0aa41558e88856b393473b82b52839393615b82b9055a39ba4d1ce531346393415d941c93470ac44d14e539e5e394c1578f50a16319a498750798ef20e0a83bd4810e6141ce0a9817aa083063c937503d8eee0e7c8e545cb8f121f9a10cc4df043215cc94945c58dc616f2086c10d0fa2249c4958579108217140ee410d8b96170c08681dca0771f548cd84e0a04f063c0f44fe796c2329c0f88bd4883b059420e4ef988c2106a764cef31df20d547644f6582ce0f1472147c58be61d843e248b3916606fca784f5d8efa1fe496e46af8d5e0a4a7acc1930f02546a397c52d0d221cba7a3c7ff22953cfe02f9372923b1d942d8891c89df177c2774f078b364d72311c1c50c453b3e3c292c49d6b16749ab480d82722032727c5b72a1938760df95029b73083ca4f4db78a864fda0ccc195033135d62cf934e8f5f16d43d74d6d8b3a49aa234c4ff08d134ae1dd913e9a3f127435848db8ec24582236ca8b0fde2a1a0c2c49b11b6148c23690990f9219340c24c9d8e5a133a5e8c6910f612c861f987e6963b19c4a7d49a38566393a4b3c64b12c7011c113491784760a12489d36f0f91240e2a48547065d1f4e2c284f4851b1f542b987d281770a3405d48f19a361fbc68b48a596421fbc58e47a1914a1e8467648a58a322292465ceeb050d227e40091e6913716c48b2487b8d2212323cec59b0f3911b636a846c90ef1a1c3d8446d8bfe126c29195ed24c90fe62d2846c872b1e241fc83952be121d6ae08ae507362ba227cc52909f11a2629495448cff1a2433f86308f77037479c47a38a8a4c8a3cec74526b91b463688a7d0a3a33b23cdd06b1f8e0a6c7fa46d18a36146454346b38a5a132a311c3292a45186e10a953e8c2315a454145bd81f2149427bc49b09ed158e3a792fe88db1794a9e446b893657b427d44678a8611562ff91bc885710ac2b3443d893628921c2c24105f9076644988e68357126c29092f8832f0fcc8d141858bfe50b48c2863082f314ac98e40798cfe123202ac78f290e01542fa8079089e05e40ec806b012206144f189df194e315433983a5032e0e140d58b7b08aa02442fa8543120e127c21e86a11b72115e0e385e0870b31541d2867316f60e1422acd0908531d3c8ee91b10f350e1662a867313be278c22785f50f1e16cc8b285670e8a1d6c3b58415070a10e421d8d010a4a126c93286e9087a201c35086b2832f024462a83a50ce6277c4f1806b019a04fc09c8b7b235e0f1410b88751a1216cc0b791650ace1d1420a84c1070a10e421d8962830b0614214948703b202440bc80792c0e07c459e86730bfa2de45b385e50e9e062c3bb9628830b10a4a4381d90122021c0bc807900aa065c0c2815f08ce057c2278531099e158cb17960703e22cf41d286d0830b065c214948703b202440bc8079089e01540c294c50a32581c0f8846d167906160c980870a6210f40c284cf0bbe127c21a861b235e0ca40ae4429a90e0764048817900f201542fa85fd08ae115423581ab085207c45b3818b0c2111aea4380550bea01e40bc81d908ae024422a85b3010e17f40d991650ace061c0c695551d9e103c23581f10c2111ae298843d0936127c23544558b7a06ac22a45bd810e024410f8139027e03342d981b322ca159c2c9818d1d9e103c26084f508d746bc4de89d50a0e34aa22bd48703b202440bc807900aa064c22a84292c0e07c403c948703b20244b02844f0f1e1a8402a8b3d16fa0e9428c9041207a201c292813d16ee3ad40ed80e120760fe45a84429889e1e3c298843d030a133c24d849f120e10a431189bd1346275434f8673074a141c81e4455819a07c44b48965120d10f62fa9198832f521c0ec809102f201e422780550f1e04fc0cb86a12c0a07c422a43858b521e6c858846a832f521c0ec809103e2065a0ecc17900f216a40ec8ca7087a34243a78385199e115c97f43858b7a521c02a817903b2329c21e8d090e9e01e41c28d110cda16a422785f5259e057c5bd81bd0bda47740eb88b9118219e42b98775115620dc4888d150f364964642879d0f46012421a81830ac6192432881551eca0cd481347a38f46457c68047a38a121b0c489479d817a0f140e945bd82f20764653843d1a121d3c1c28d1118aa115cae4443d80f2521c02a81d9070a34443368179194e277c4f185f50bfa16cc9218b7b037a10f4a888ccf03161ddc1cd918f121e244448b883910ee20c4482879d02be05d42de8f07190a0f2c0ee838301ba0b6c16490eb028516f64ef89e30b5202f40668023078a074c2de93030876340429296608f3b16cc2a1856703664bccb2c842b0b1e47d221ec78f290e05e40ec8ca7070a344403c866d089e1a8462a81af02ea))))) (q (q (q (ReplayFast.packedGroup 6 0x564c9679233035e45d4a1b4a0593c6141c4ed85e50c4e18ac31786210c32228445c88d1212a28544f594df13b6274ca5593b31d69275e2999338931f1da4a9f494f929e275a4b7c5b30acd1e8e30181c30f45253e4b78a0503e207ec4c79193129d56ee1868fdcaa7f16cca9f519b84fa466aa96c7810c06066ca9646cf8baa1f1a366cd070d86322a306c6cd0c1a1b3aa41d483180531ce63987f118dd56b62f9915aa43b428c2db921cab53011c11155979c1a47e608e8de29347060c00389a2901f47e440755938042060aac4c7ed16b1324e28c8507192555d60e58b4e8aef0e5c2bb4de7aaea3bcc0d48de6aaeb06940d18e16aae700f404f533784fe4cdc1435561849642d2aafc18f28c155662fa8454aa9f142c35f8f3888eb16cc8a681c303664aac23a554d8d261cdaaa5c3c9275d4f4e1e68e2e8f9f10ec28486bf27a61f3aaa3c2511fc155162ef84caaa7f05dc2b5438fa60e0ca41c74d758e9e1ddc1cd8d74aa7b05dc44d553b81ba46eaa9bc097037154c60c7950aa2db01048b6817ca7bb230c45c95daa1cf4f749b650b1a1ce42c2258c59d082e13fc21d84b0a71f07f451344918d22124299fc549271d12462dc8491286d4c9699f93ba892316443d8848909221d843af93248ef71dec865547384f651ca84cc5f5213149ae39f926aaa5306440db467d8efe19f43db508f8b2a423c04b8811214937be7058df9049e37ba17dd13b05f5548e14783c2a5a717cc3b092d2a7e7024c8d992d7035e06349f94791915e1e44ae24ef9805a3be2a8fc50926091ac636986b0aa2b3e1c1338f72aa1b23d46fd55098a5e1342169cf751d5a0b4c7d24469882e11a2a83c049086153fe6b7814888cf17c423354fb8c3e1a7a6b6c5eb1ad953dea0187c2a9b71b1ca2f54c58be61f1a18dc3390635496e262925aa977192495454b7902a01c2a22c5b322b543de130865508c200b431e902304121ae4a224035806a43da307c14f0c1d08d6028865504c208d2a4fc601100d107647388ed083a207403a54638caa4dca511d46301820324511549783b21822a31ca17018a2ac2a30c09103714c562da87812629517ea2f8eb4a5f749c42cb52938122050279cd2fb2129364e3bc8bee9aff1fb42d285070b7e3ce445588b111a224a430385c129fd16fe2d287750b8e16fc4904cdf9b2a364c1b98d7e89bb125c26e4befa84e1b1c46888ab228e2db694994f695df2fbc5778cdf16d9517e45c88ab25bd51463be87e0a37b46441fa8595237a079a66fc1fb19bd51360e185e0a87b1df494e489b8ed2226aa16c3f103d1509634b93baa14317bc06190a0a83b05c48b154158be61782235c5f508d54fee2dc88b299a302340da4bef97de464c66852af831e453495791ae97df337c9fd8beea8130acc71346e78dce4b329fbc091036948c62da9230a7c7177c2ea852f0846033c26653d78936427422084cd0272122a9ddc5b509214e8626293e2a73f13a437a51838c9e460a9c0c21504220e2a9bdc7eb0fda31aa77cc6391df14dde0e183f5077d4dce11994430ce9474e1fa91d2a6bb17c421084caa6b71d3cac95357812e428a9a7c18d02da454a9a6c0fb05ce4e8a9a5c21504260f0a9a3c18f03c50c2e1858c57061e2982185c30b061a2a1a05ac0b502114c8e08c81151bb500c62308030a25f1804897531d832201726f0cde1024638d21c0c18d07014c6eae68798a2870fb48a1510b8d3a1a6c3c0910aa11b4c6c84690590dfa416a98dd05d20c61c448344f1b9e364de49bb8fa49e373c947a8829b1e353b2681c8f5704a23e620e0c1c103c523d6134825d1e210d0676488f506813cd61aa8f34a02f0cfc19d434386860ce41a78f3686873cf41a1901695c72f2c0f68ae29adb144c20b8d6ca62f1b5497c4f49a86e191c7a44a838b724c5252ac2cb0d9528ee3f7877522490e3e3c0838e944f2a0c51d8a2723262952983d14f238200ec0c151cb872e472a982c43b26f528ee9c08a3aa6074a1431851bda9ea1f9a813d1bd204d45063c09140952b019c1234a5594aa2a540f88a3aa5f7086446852d9900240968128f57066a40e296bc1910106428a962c3d905254afe38791148fcb1df43f242f38fba0bcc37a52b785c6197c86f524d8c9210d2924c4a908ba106a28fc70109b2147a526d249249a1fc43f58d149217197c3a0c90b049201942cb46438c861d04a4b8a368e8307bc0f88a848c872caca308a4c86db1cf43a0836c86371cec18d43598c860d640198206a1f318ec103460f86e6183a5dcc6490d3d2b762db90f90046020c24544dd9d6a56a426e440998da102456e81fb169521b68d795f6881321b45dc919318b10fa61f48408851b451c45586bf0432076c14652b580ae4ef2958c18f036e53c4957c13d255b06fc0f152ab832203bc0f15289812616dc2f88421223a14bc026848b02de43e40669288a52338ac2309056a4e71934954526b86c6422292cc01300320422926cd190fda3442924c8f11a25393e00380130306393a74cc5031d31487e2819514a42307c4617520f83e22eaa906c1f1176d47f6107821104fd47d6a238076a3cf16949a351df8a525562436cb4b03e231b2307d0db10da517c307831a913318e423080771132106a8e1c59f0b4a32e28ded1bd03c944962d2866d231244943cc51bd836e06cc02b803b2849) (ReplayFast.packedGroup 6 0x12ea705d65502fd06164fb818483af167c0eb4dfd8fd6487a2b1c59f0ac51ace2fa86b29bf302549e64def80fa46da638c7852c69284e2f995ae940b00dc20f4a038e464ffc84a4a0180724c024fcc039015a52ba178c2f1287527264e48a97162e07e45cf49c9939228ac0fe8ab6939307fc4e449f584b2095c6f7442b8be210aa4ebc70115dd1bde4eb89f50dee09c41378dfc93eb275c6fc8f7304e63e1a4ebc9d713ea096412d8e1893eb275c70582611fc1275e12b825f04ba38424e7c9d7139e393412b825f1e59275e4eb951504c609ac7bb49d79e1e3c341388f14939f093c12a95469397180c2f0858903c9272654b81fb147d271e6398c70937f16dc4ddc08f036126e609781231ce526d64da8f9f05a23aa24dac2cb05923b0a4d9c2b313660b2c1648e3a936739841688e32935b395c73c82db1c6926567bc900d05b63aba4c6d48728fd255e30b923892a70f6c07b93ae92a31fd499e494f8fea1f8a4a6c5b92571252e0c180230322241a4a2c59f0a8217e421d93dc831306244a1c961291a278a2b9c0550c8506260c489e30312250c4a889710ae624bc5048163001e00840be894f0c4e18841ed83e9142244cc4e581f9127a48f478289b6928715cc8c9818913c5248645789270f9d06262b985710311159e8ad83650acd169e1af83610ad906262b981890c061e3c49085a729a2063c2d991332b3924be2f987a28b4f24bc2c189210386169c0c485a5129e104c2a294f313a625a44ed89f32ab61dd4469867923ba26fc8ab89c727a626c41f881e4925f580c49085a70312253c2d286030f1e274c4b489db2ab6234c33c91dd137e455cace818f03f62522490c4130a8a53cc4e983f5275e169c4a781890b4a556c46888ab0a0203749c486bd0b87170c8b445a783121e3c3f485a7299e1fe694e85c38b2a46422d3c7e9277115ce2b989a111de26222b9c1890042003c00b801d0b4e543c3bb8573132a253c3f689890042003c00b801d2a1e200c9d2898d27a64c844be45a7931215cc401932e8ae725644a789951332142c3138189299216942f4860711a2451c4558621276607ec4c4894111de268437786bf0f9e262c83e898d133225647fc86b901923a6a0c4c18913c6564c0c489e30ae30f6c200418992aa44fc4978f0b129a06240e1894f092e189c315862f0c4218642b88573142627cc50a919307b640640f38957137603742d38ef525764fa22b9d23d27b515c63fc89f32326538c4ab418992aa44fc4978f0b129a253c0c485730fd2070c207800f00421b1c2b8953107e240644a48969285e276c0be8ff902c603243e68e448ae71fa44a793b90c5618bc30c86270c42285420789eb285e275c4b489cf25be22ac5024571a77226c20c4c5010bce125c4a289ad0ef250843bc89450ae214042f385f90d7e250c2d381890c0e248446885c3118610ec91e8572928725142b8894b0b4610ec28085e70bf2181c49088d111aa170c45594ef0af203740c3904103d20fc44a1494b936654c44a989d7129526ce4a189b929da26ca4d6c571226648f44d64945879215c428085e7247a4ebc8e7894301ba169c30388d111560864a7786bf0ae758344d945718a02179c36385711c5e2fbc1e483cd275e037410c8f3911a227e4aad85b50b4e54b48e789448ae314042f385710ae6181c95d924a929b253c4fa9133247a27249ed89b514061b1c1e68779140245d43ea8929125622c446c86070ade169c26f894d29c303748204a018fd24ee44e949f5929e142c4fa89d71401522646891bb2673037410c51758bc61e8a785c955125e522478591752919429604990a4a2eb2584785c94f081e003c313862b004218bc3108619133228544c491310dde268435f9339285e45d4400894112b205f40b18f0aa9bf024c2475489925e44fc4aa894f13ae27d4a70953f29be52244d086c712fa58644c4559f84e209ac6f6553fa9be275c4c6898b092e179c96f88ad11464ce420b945f12b2072c25954e193ae253c35e94e1131a262c2f392df11562344a1389890fd2189c310913126421be2a70d48d0c4e188489896190df124be9d981d5125e53840ff81fd2c3e2522a70d193125e07fca9f492f927653848c9892ea27f2554b11913f2b3e5386a708934ab3f44fc00e80172b3e24bab11c1f703fe07f449f961f92b2464c4b4561d942a25ca5b6c77916d95866402932096db1afc5b6560d93ae26e28ffc67123fd581e0fd8940a27f44fca6fc961291944feb03913f2c0626244d08959129e103c00786270042188499c942f100217d4a6f889f0dde26644c081830d7e059c7855607ac0644c4a4756058efa4b0a89fd6030c5618bc30c86270c422854a6f913f13d5580e209854529e5534e0fd8942a7b71df43fc93db22d11fe63be87f925392556a69899d12ea28340fd89ef23262552a69d4d3141957c62a68efeab3f4104a988108a6f716dc20784110912122c04b959e98e74dec63955ed8b6e44baaedc18f2b3957467e48ff7053641b2ae5c545082216cc89755c5927625240fc8968ab830bc4084467b8b3619eaac9c961132954fe0fe893ea9c707ec4bb54ab8a0e3ce2497c92f03f624c29d9d4e3132a24d40fe89589e6b0cec9d98f3506854ece19d834b06854ce6207942f132527e6207942f13f145d6207800f0c421864a17880129b2)) (q (ReplayFast.packedGroup 6 0x5d4afe406f8b5601bc8ff55698d7255a2276c175129502d603185850bc213b405a528d808646628efd28d23be2ab2a82d1270f85432e07b8e670a56432ca829647829200e40a356439cce4efc0a44cab995a329c3f68caaa19703dc295814701ee590c2c990cb0936006ab21c0f724dd541607b8023033254149d55641acb632aab1fcc5918aa1fb462d563580324fd2b19c5d5078158be3bb91e6ac53150c9e19668ac4f1cf43c65625815a444ab11d533290953ee30b94faac3f4db43e1561983da2d1ab06c25b1eef0b2486b8f76aa67001c00880d8a72b014432a9394a6f33f141688eaa9ccf104c73350f3a1e60c4a78fc411082613cc0c44f199e364de478c829705623c7a78ccf2f054a3c629bccf1b26f20adca995603ac06583473682b11d01583615d82af1fc5580e7ee8e7f056640cab00c411082606242959600ab3b02b4ace560189e636a437186af09e957fe1748402ab8f02cc0a34743a82e05021b6c3270eba0db43a155c1815a4b12ad7c1fb03ea2c8a6bbc5eb1aed52b60f68c1e9da71cd432c87369ccf104486581889ccb435c1184e638dc60624a40461b801a007c0be861a87a332541e88d408037006ca5642999cc6399473382991da5399e7328fc3055e399a732c2b105660a6c73240198032002c06c559d80720362ab1c2c91ee12c9e98b8b26a82b150ca0a554795662cb40fa8b96aa5b07ec566c1f115994ff69fe81f12a592b8e5718b58a19714ac27a4eb382ce10648ee48778b7219f48938877219532c60c68182835b06b46588eb2aa7f004c0038182aa5b07d455d55258b663eea8adc52923d512d6288841709693b6e3f793e89bcb37940d181a51c0537966f281a91db51ec601e94a126da1ec27ddc5f31f6b49548ad4fb18be615b2770c03d04ee087a76cced91db63eec1a28fb09db33b6477083371f693b661a883391db1456e873915aaa2b025c34b82869e8709bc7a1550f8032002c06853f980124fe283bc7550ebe1a4c83b54f58c9e4c62a77c27922f94a8601e821ea2ff16e48bf47878c961a6a375c6eb0f0e2c82851d0a30d41496695082f103d143be0bb81ae98e706b42cb4c4b83860efa61dcc73081130ce30f90ee94cb30dc5da83d118dd28ce5198a4524b22ed2519ca3303de07c45324a33946607dc5a3438b989630ec619423f863e08fc1c554ed8be216c48ad54e3a9322d0a907d20f16752ce65d481f1167149660fb81fd164549062db9240934749644d154df800e086c99b522d812a48b2a6bc7f30f8d534e0c781b0a9a342c41c851b18c8626342c8858129bd115e14986af08ad15568d88554a117422c88941eba9ea07aa905c5b924150bae175805709d204f4a6454cb86c25552a64c0b3021152be56b8c4707423162428c07110a2519aa46c1a300e151feb008bf4a87718042ff86f4a84317d4268419f8c9211c42cb86990b6210d20abc157033d4f762d88596a34716d42454b138f8e17d406945ad83121bcc8d186ee8b432c4c2d6859b0b422c629b9d37315994f369e68acea77b07ec0f68c2685ef084410982f6a67b4c0400393bca62f4cf498b529b800e4a6a9edc1ed279b07c40f78a28a6e707c4587533d83da07c45735317958207ec5ee530d83f2295a95dc1fd14b529d60f78a74a51b059c0b08afaa49f0024946524983e2300291fc18f255648fa757c411031227dc75786df09f548e62b98b2aa43f087c7254a3d83ea2cb20f9c1f31479477e0b28b78a36f1924323915aa34f014c32a82c926e545d68d781b09ba73dd416d8ff281ff0fc407f4d7d82fe4c326accd891afa094c6ac4dd1a59e26326e7cdcf0e061c646e84dcf9ba61c346e74c3b98760f3c5d3513f87661002118c2cb04613eae1658faaa24b0abc83e50e986e62bba86fd2c5080141f61598dc2a0470b94a3b4f3b84b63dda163c2c71e750bce274872b05e500d62278034a02f194c31b82710f2a43a27f0c27728ed3eae12b83730463195c1184d9184ae0dcc118487f8c1e0dcc43f4d8d8ba21f226c5cd8d1b160ac46c84f9f8b1215ec0db4f778caa3d0212ac63b04aa195433b4f49859658ca729c4611ca53cd6027811b00e510c62ed85430ba213442184f15807215142a480a92bfd35866b081a71aad3c2e2bd95629e0b195ca2a8f01ac9e1b2a77ac85910520392546c45d0956298c34a8a8c9da70a5c7444e639da63bd473182a51cdd3bd615d82a71f493b4e73b8fab05463fc2761c6130c2a1bc2757c017003a04126bbc59d234d26de2db8097227113b62ff858509da17821a1c0b302090d061a089b71aee3b2c1a78f0086773abc1a1833a9d5f405c79a4ea98c8e1dc24dbc3411aee0d1c1a58ed29363201c3d487c892fb2bf454281f916f5257ea928e70926f26c449b897d136e07c44af4937926e26dc0c480f707b607a44af818f29a524de4db893703fa257a730c0a9027613a403095c09ca700b48114899805a2262726c7f1224906162fa8184937304c44dc44b18bd612c22dfc7ed0b7d391631e92489c771df47a44a0580fe477a397c7ff0e5d19ee2f3867a8c83191450244a189424c5a01ac641006938d601e8e529c671fd49274e2f90021f124d4c9a9031113be2ed84ee9c3302e4ae346af81721aba48ec5f112393846a65818893ef535c0c448cb93ee0622065c2e321be187406544bb9196) (q (ReplayFast.packedGroup 6 0x4ab60c493c08bf317e49745263a55a432a911c6790f3a4752757ceaf06d148762db93eea11f024c29993ba89c7164434984e3211d481e7318413265a0622547c0c9151d137621d84ff09b947be304939100ed463e36394aa9be71a446f951818ffe53328b5c4bf01ad02d68dd80b50b2d45a607b90409b2b3654abf8f729323063c30185b929e226440df9350836b1e040c981b4a2bf00441255151952a0e428a0c763238940f6170827ea057064403d81b6a03317d48af4eafa3de0d9a54ac5970cd22a526e9c103159926460c785b90f0226448a7930723f615240aa94d09a8b44cc4c64d41887613fc45592629a7f1a54af04d3d83e230b2607c5810b2a4fda4a8c75d2a01253e4a88c0f129d34d621d84ff2445325664a91689a473ab48b58fa499bb374c7564cb9a53a32561fa859503d10f0e1fa81c3078531a631c91a6984b12fc26385e09847004c0c6930e98434c9c15a4c1f88263aba607c6df03112fae38a8fec8de7187c37947678dda06243b34b9d84d23c925cdc5dd03c51bce31286f2972f03dc8c0406f8a1201ba5b4d3110202008a5abc7f50ff1217e42f83d11a15217e1e8885f1a192b360c7942c90bf0f4442f8d0f0fd6342416e85a527d223448a38acd03e2320c5fd80eb22663332566c5e72a622b32570c0910509217e2f383d11a12448442f4acd87a2217c6844a0987a2217a4c9d0db0411179e1e88acd0aeb0f4468443dfa7c643c21e8d1ad29ca0f7c5cc8b9711de2e743f783d1160e14542f38b9b0b4a181c46891471b062da48ae94eb16ad0f7e8d683df0aea464c4778a09184a0f446108b071b062fac4c994e51845264e8c985a51db623448a380eb13252ace2db80932bad28260f883de940f19ac92043dfa35a15d48c98ae10aea464c60f8d8319ba06f469e83d1160e281c65c88ef1a82464c60f83cf031606f4a758c95253234d41ef94e51a7d0f7e3bc9193183e0f3c0c583df07364574493892b11c221048c781dd1a46037404985290291281e4778d411a7a53645038575161a28241929193183e0f3c0c583d1160e53ac64a92991a6a555c69f83df22ba249c8b9903d18d202440a48ab30a52348c181936a971f578c0a44b858ce255a2588d5230c612c3e2959552961b021cafb4aeb8cde58ba559c57507a22c1c27e8ab30b6e024c220868927e6122a570ca2703fa2c42559c5150a22348a221c4430df115d62ba8b9711de2e745c2857511de2e745598b9715c22bac5b4877907b6070c1e88b0703fe4ebc513901901ee2d5c9e98b8e95d744cc570d5470aeb2b845868b0f235a23bc2ba4ae1961a303c58783d1160e35148998ae115d535169b98b0d961a351440193b89a8b07ec6a24dfd8ef24f4a6a3d5410a75351658683d1160e34f49c188ef1a820f6c0e193b9203220049d7913312a6325469f80dd19ba34d41e68dfc961b54b4a564ae18ef2351457093d3161a07f44a98a269a8b070c80c938e9717177c1de4b858fde46b45cc4a3d819256e21e8c3d1113f1fa48a243df8fd623bc6a043d1a74a28f425382dd172e34f444f8cb90bea0f4469f88010f8d0f464779193183e0f7c1e88c951a8206f43ba9333124e24ac47088411b0633740c5839b03ba463c06e80e11a46427469a43df87b20f7c8768d3e87bf0f644778d412326307c1e283df19ba0e6c1e7902a968b024c90e489f9a7a464c60f81bd0bea23bc44f8d411a7e1dd4a758c951b060f449998cdd124e24ac0c581ef22e62104513903d03ba31a406e80e1012234d42928148947b15c425382dd14792cb681982ad1e792c561cf95ba962307bc60f4a3d961e52b45cb49dbaaae42724c8c6031eb253549fd41b58b721ed40da9473072523ee9d180fb03d1218e3ff92e690bf07c45fd46298c52008a409c09322a115d658a87ef1621138668787ed1a190b7651e82dd160e1384a758b7889c32de46c18b7923262cb45c58b6909c223bc5ce44e1a9ca2e6c3bb84e117321fc42d28b5701d6249c470963d168a02442ba85f5263515d6335866d170a14bc90e44e1a74a2de20e3c531240d03ae3f7915c8177033424f81c701d602ea16eca3d132207c416e953117f50b7616e913317f50b7616e8c8317f613848908d0e89c317a49c78d0d0fda33343bb904101ee33fc5f791fb19d10b7627082dc89c714b404b942489c327644ed8bfb27f64e3a16ecccd19062fec65291d31a1e4e3c3bc83cd2abe410462980dd01ee0e5c11582ff19fe1b1c16e886310be21844099173125223ec27185750b8e13821c7c3eb071d350e325864f0f69305e27d818893232c1c51e8d8313210e3e0c99141071d26468c994e5132207c44778c249323350c8c981f113222faa603c52d2b692f261cd83c51fb926468c993a5184217d461185e903fa289c4c88993a9d62f224c8c5a50ef2264c4c883cd0d82452427e85190a16301c60b85b727ae1a249f94d43ac92350c47793a51a8a351a6a1c7ed0fde4e946a15649a32644c4b2481f1184959263f79193274a07c4610532f90024cba10cc6c70431480e0dd83e09a5b03349014cf58b2607a251eca3d16f228f4566c1fb15f528f62b88acd2a5a28f2566cacd1565303e4778b14971707dc5134b07971633d469681f1181e464c583524181264902858c7f323692c1e0fd8b06870f0e1c1c490b0a3ff42c4334878c8b57) (ReplayFast.packedGroup 6 0xc043bc87d127023ad46808ceb020254dc62a8243017708ac72b408795fa063c542800519ee278c4ef810f0b6617cc0e1924703c64614a989133079232146678779270234045b4816f235249a2002c10f15fa283c5fe925b0176342402a8d130bea329c1bf8ccf071e34448a88c85017e033c04380050b26031c680852509365822063c779079e062c0de86bf0faa24ac4209366800b021c06780551a2616e44ee89e128c206c462a8049000a15da05fcd0900aa344c65389e313ba277c4f080bf1a02001462a92cf1962518205fc525093603e43e98ee8800b0e5c10b8779079e062c0b385ed0a8206f42fd86bf0faa2494493892b106221cc8b9884103a60d741ad907903ba031c05f87490ea20c5c1168053000a1ef424c88c6a2a30f3c0c580551a2606f4653887d22ba315449592cf28c221040c681dd03064fd407080490aef4064680438f999e329c3ff853123aa5534a01857718a90dfe2dc81932a2247048a78781260e0e3c62a92a10a9205541bf915081770154689917902de277c9448ceb0ec210ac0de89e325a64fdc6888d010d7e14248e48ccf03160f3c9828c850176252a8e4d17902de277c9448ceb0ec210ac2dc81930f0249b48e4525b941e190a8e4c78113be278c9698d110ec24fdc680883d190a02ec1f5956a9dd3149424d962108a936be3188e6326be496a507cca713c6277c57e810f031e283c6848daf1a9a344c4c8955f199e31543bc91cf2a6249bc8b48e0b8792321406e8d0105fe08ac36391c90fa936be6538d0902ce382c54280c10c0617d4a988c85060236bc73e910f1dd11f4645c88c1228e20dc9be87d09c17329c6848a850182353468981670bea1ffc688830f0c063664737910f1dc535363ba93d69a673a3ca4c8f02941f2bf42158a0f08eb278c4ef818f08e9283e57e85b3141e3eec15a4a0f8c0636da47dcf51066a40822b1c34d206513b60aa93f4896f33b420b8cf8847b03040648a7e821f520458d8d1529ca32fc68a81bd03aa3534a558d4b03de2a6c25b83d10bda059c759874f23ba34cc4608679106e24440e985632b9202f46718c6f2526024496793f90296382c292823d046e043a25bd4ab03de2a6c68a85b30be63eec2768d330bde03246a58d330d72353465f88fb2c360134671839b1cfe036405580ad0d1234ec2818497096e2284455953519360f641df48fb8b6652b4a8892c701220a1c0c8827f11f608ec99b44ed8b663eec5088a0f197e4a2415a80cd09da52b66a68d4b1a5219b463786a1042e3d3aa55d1ad1a295266a8793f4a90330ac58d91931a2951ce9b78f56a85b07bc54c5419a34207bc53c531b95ce468457651cb9b6a55fc3508f812062506498d487d8ef2457443e91ca8ae707542b95425895e413aa0ec39b2bbd506e947848a8f0b06843c252858a560662913d2270d821afc64052279a061b1c643432b87260cac2a192848f0b0f440bf81631e050cae3c2832b244d4fce183910c9afb38bc6be53d7a34244cc66753b796d205bc93453818d8e141406f9512a6bb0e943e74d7d9afa0f428d0c39b0f9d0aae7ee82ab1e7907ae30181ea9ccf09e439949a98eea4ccc8d0963c8dd71bac2fa87c92b665794ae744ed8122490c27692ce8d93062407b8e67135103fe0e180fe81f703ec88e41bb8376074a16ac6a900a2195c16a82332c9e1b229add41f2c254d363ca8fee951f03045474db781ae17c46db534b8b3e19cc20b84ff276d4b7e2fa84d28f23109c3c892dea4b714c4399447388e61a624a7c72b02891c8e284866d0e45248621d8579124123fe1fa894e8f9f17b40b3935a8e471afc39188ff1156451c3e74a558cae295281bcf1f29f9183e19b860e9c8b098481b4b1188222c42500c139140138ee0168e448ff71fec71d4b7987a22de2215c5b30855175e022925a8943149c25044ef8bae13ba97ac6d90da61b7c0c48630a1d74b3436986d921d6062489344bba3fa12ea086c5fb02192db63f78b6c89231ffc248441d80661072947c40f27e50e062c783808c1f0974307525f8a524f5a8dec213269911ae2ff846a870b1e2c8de42fb9cc60e1417d42fda902579a11cc1c521e24f0411c82fca37b16443c2928e9e0b136416d8f04a36f070c8de48fba36e1a62311c16f0c450fde0c983f711f5481e296920726b948ce92f8c1689cf139c2cb5207893e4474210852d02de2b728bac1c307ea4d2c49796669d9f125ca0d4c17831e45348ba4b118c3218ac9034909831e4bd23b4c4110826305a275c44909d5090695e87b4833303dc9379647033108fe1f59381047d06760ce823d072108fe76783eb121208fc12090f10ed1263eaab90ae8ed30c7c48483eb04222c420bbc5b90ed205dca9e898f035e48cc95542fb9cc60beaa0dc4ff250d423e348908e885705d421553f78a8617c4292849b29da11549d5840f21e14fbea80876716414f8e22091a2a7a70b9437c4cf587e2040c67a84f4a71f16c43b4941c816b070c30180b4a707070c1f8934b01fd49169228766a557506c3da40b58f0202d2942c6690a8624742f8930281f705bc0ba80faa1974a148b84629a932432a252c18f229a180c0e191692556178431484a4a6e717cc9a8c7610f914cb67ac94d5120d4c6e5778c97045631aa66ccc8f19b208ac630531189ea062217ac21104260bd2974d1610d39)))) (q (q (ReplayFast.packedGroup 6 0x13dc2bb45ad80b609ec3de41d99fee41b40ec851f85663a3a104c6650d5a13a43eb91b50df1076683688331c563fdcae885ad20be076499390c5057a0ba47cc851f20ce0824a218e448a3f412c7cc864b2632100c81c922f06ea2d9a0ecce2b0b5a417c09987191082129c6e58dcd20de3c7c0ec84c90982432492a824d11c6419c31a84630e92239447690db116e3d2428f8f991d821354a6e8db891c7093409982791f32231e7a488bd8596435a2d6c20f1c56210425384c520ae076483786ad264e43146d482bd05d23e64760904b1ca6046c833864b0e52196498c85ad080640e4917852506ea29da0ecd0570c7a38ac42084a7117a419c13992911df207643a448bd8d4e1c0c31e8841094e529c13c8f9910fb3d2442988e30d7521ce960919724a921064208e8f20da0acc7fb45e78e52179a420c833282e5742419cff7106341b41568f568fa71c747bb47d19c56415c94887cf805a18e479a939128b51ef601c813f29211e1681c840b03522bfa3adc04305364f847e447519e92593c52a47498dfa51622fdc0a51e76014c77a45e78cb209f491240318c6a12bc018457789b22e4a2aec26f207111d632f922487c3333c642822b18a90e9e27492ee871f33dc684841719d50dfe68a83cf199d0d765a88a3701be2dda184cb51061228da18bc2ab0d7e1b045aa40bf862e1b0405f43179a761b0c64d42d785ae2ae2155cba516be1b0c5ca41dd94861b0451a40c7818e4f320b0c0551589043ea3e8bf6810f2eb41cf8be4800b00140d08087021e53140bf410f821e021c0028f0302c653143c28ca4821f021c00281a102c23c0c087804102f6587c0aa9024821f3a3c83687c3057251ca043c0050342077400281a1021e05fc2f99351000a021c087831705550d6e0bd90732ae10c5e00281a102fe17cc927831722de01040bd907302aa244c6b58f19282a12749628b8a855706844f1880702fe17ccb35929b062e45bc0208d2d20e6054448985f31ad63c643e485430aba1dac3ad9415093a36bc357410f800a05841ad8ee302c206842f38eff05560ab4159829b0bea3b2c0878f6486b73b8c77f82ad05663b2c721925529ea3ec2155ceff055a0acc7658f6529ea1f22043c005034225f4400808702fe0aaa043c005034225f406385f30342021a18bc91305690aae0b08ef3074e4e5a0eed317194e10041ed8ca6821f505c76e40c783da4c3205fc6bf192100160028d83018e00145738c9f235a32ec05f8c41162a32f42dc880129d637346e594f72afe3b2205fc0c7017e00145739193235a32ec5ee810f193e0f3c3bc81bd1382270c967809129d6057c63b93330d820c0c4928ff31b3220c437a8af32b4e32d402085f51dd106ee950821f008e06ba063c0bf000a06ec06394eb1b0616e40ee92cf01224b1c95e8191266e011c120cd43044d07762dc81dd28064a848be824083bb200496c90391eae0d3c1a6907124d63c0a063c1bb018e00120ddc005017e043c6c181bb23260774a9283d1055630a4670831729d6326218bc1bd235a3524a9283d102ce457443e892518da20c4967874b122617d469842aba32646b43ba91dd234222e45f68aef228e53ac63d9279266507768d681dd07a217b40b383171a92464c6148ce103161de42a085fb29d60aac64c85990b6e0c0c8ae887d1a4e24944938c6d0cf215e4048855108a6383218bc1670bda1dd43a781d70f9e19ac96d95ee83bb46b42d981dd1a920aae6709193185253ac64c887d2bf631b20eec2ab0b6653acafd85f32bde36d4b1481dc855746b42d994eb2bf616cc2a195ef2bd6472a0eec2ab1cfd06ee58c8aed15e246841e885f303762b3c0de818b079e077492a8fbb12263ec42cc874529ea4db497f803d26d1077658c8aed07363cf45e482ad2065030635794dc817f077453a8005017e38bc1e88167100234cc8a28a8e817f02fc6c18004817f077453a81dd017e001408780c103de2a6453c877528320d72060c0c1151e2a6453c85f50eea50641cd83d103a60aaa0eec00503ba200405f835b1c5e0f440b3919314ae030469941dd800a360c05f8005062e02fc002822d021e001405f80c103ba30a45f6877523420d761cd83d10b6636d46db8e7e83bb077405f435b845a001218bd19314ad08b68c98bdc83bb464c00241d38b6649548739444817f28a40f780bf16122b9c0028acf03a6031c58c41d395ce0014087877503a60f4475992032635074e00281bb8be6021a05fca2903de2b9c0028acf017e031e4008d7c817f28a40608ae7000a043c58c8775017e0f442f6816723ba4c6c46083e1106e06ea05fc5f5000a021e1ed939d22f634ac2c1875b279d00160878afd194e001467b8087017e2ff40de85731a26031c684816715e620bc4198839228e22f475a8ceb01264704667818b079e1de40ee87d501ba1af48578d010d7e47c468840c799ee15cc68985b9037a50bc8bc876102be2bcc4178835228e229c0638ccf23821e0495540c7a85e105406485ef227a171c96980c7097102fe4f189df017e557c62a81d31322333c3bc91cf2a6245a4705904083a7063c2a1941f22f217cc0b784a4817f063c6538d131a9a3424a0f8474810f190c00280d719ee329c57e810f010e34240b38d4d017e344a063c6b91a2102fe0c78a85019217bc8e79531226649bc1e48c85199e) (ReplayFast.packedGroup 6 0x14e4446829914aa434c4764a638f8a4b0252aca551bba389c71084af14fd28e629c81d91472295eac68a4c947314e404c888d05321cd451c847b146e23b646e92b7025e23b252aca6114fe09bca744a398c96434c34f865f11da04bc51c826f14c128e67c094e904b2298a476cddd1c4e37ec70b8e2104ae12bc627453983b2223404c827911da1a4c34b90d3081614e2507cddd11e7389c2578e20825b37740968e308a732a3c5078a8711e604cc09284d70a723a12507cddd1c4e38842578cf891db076454789c3081623b2479c1251d163a2453a8e5a91bb23746ee81171bc523b60ec888d01321a5486988ed0cd62dd45b98a3716fe1e4c3e385f316f2105c6b681251d0523b673f8e1729d2049451c48e7a812377246ec11b024a38da457c09d014216e498e488d911a15de3988576911b035c04c94170aee026439a813b294e100c13c82f908162d4242ac6a71e091b1613982591f211aee12b8e168ac709bc7c04499952e2a743f68a9e88bf117c712826f2061117e13982711c2d114e09791f888074de416282c31d7d0dee7e0829b20c102661bd84991e4a100c04c8f7504a23f72201c6bb09323fc40ec8ff30dfe0ad409f873508be3fb204cc6bb00b6114c15a8039093236646cd837b049a3c6c0568213013202742db81ab0312008c0c6866928ee0b8c170840288a712647f881d91fe61bfc2b1873508a63fb22b1c6bb1e360ad405685628d77126470684991e4a0dec1348fdc88073ab47f481e9080e100a24cc37b03b20ad454784990d76278412786c5027e1cd42298f4c8d8b0ad401c91111e351aee0ec837b09321b145ca8a8f049a0ad478d80cb10fa04fc35d873509ee21545c98ea509b23d3243ec0392221215613387cd855a418235dc2b5027e1cd4a3d865f28ee0b8479384072aca1f3468c449986f612646f8826f1e7912661bd826504c6385a201c1db16550dee0ec837b08063fc47f98e0d0dfe1b1442a87351fda1aec24c4855856a27e478d46c5856a00e492b8f1a8d77280415a460d826a416a2bbccb103b1100e0ec8a8f08060ad41bd8f1b0aee27e46f84577856a3c6c15689f91c4d158e01c813f01a50f4e6f882ad1c4d0dee1bd873507a63fb47f88ff30e02117a24cc5771d59117e0ec84538c0a2e7a201c73513850f4e0ec8d2b06f7158c1bd8ff11fe6076437f8d991b360ad426384bf1e3653741e9853108050f4e0ec8f1b056a158c1bd84a71e4a3fc47f986a70dfe18fc05692971dc60f4c42788f30d750f4eb2b834d1fb90dee0ec8a8f0ac60ad426384bf098a129c5ca837b08a63d447a58ea50d4e18f408d83d310fa3c421e9cea505a23c6c1e9853117d9114e1568a5502360b442298f9321ae3d22229c2d11e36114c2988b688807100c5be445385a2046c1e9cf1b146a0b842018a3686f72e546b58a8f09fa3c6c15a80ad02760dec6b88f510d961a9c78888550c1a135c99e437b972a35ac5478f1b056a02b401582ad1b8637146e090510c8a1b2c7c98f490c1a214c26b88930836114c22f933d1e92215c44682cb01ba0b9c42a8f2709321b1494388af07aa0f4c0c5837b0af11b2ea2689228ac701ac0ec82b51e36295c2b1908d0d963fb47928ff11fe63fbc231802b0c7e1d2447388ed1126207471d8feb008a4f84088939500e627840278a0f1d591b2e846806b172a2b3c7a88f4f1e9a1a9c31a865308c6516c47290db11ba3d244f08a0f1d4a0b4426c86ca959f01ac01582ad20b6418409984630c76516c9ca88ed13c2207479a8a55141f0a1c06545639e360ad405685631e4a3fc47f98fef005618fc06b813b1d5a013c5078acf11d9283e3298749257e113c2308d311fe9158e78d82b5015a2a3c5ca85631e9e283c75287cf24fe3d2a2b1c2b51e360ab4830863b0ca6158c75e811b05a21f3c828831310d223a4a2d9115089e49cc83547cf88c21f3a2b1c63b055a00ac09d93e10082011477f905108c2516c47388490ac643e2491c2e3124534c69398fea94af0ad452b87351e3602b46988fed1fe23fcc38080d9171a01142548fea9a63076415a8a571a571cd4658ca8f13852fb675282d116d32d6c5b48b7c979304cc08d8eb896d30b842014a579e3602b452b805117923c947f9802b16d12f2652b81d9151e283c4474b95a0d20ab47a94b69941e3ab458ad45510b22b3e40e80d722260444a468ee290ab195c15e82e728ce21547934a798cae3c04a33488f8452223c75e89b520d2046c86b9454911f0ab47a98ea51e920b2c08d90d68c1b3c6c53c90691e920b2c3a8885b0d4a223c149860d05ce1f347934a79855a3d4c53ac6a70ea1295e0ec89e10bae3c6c5678a571e4a29e47564a57951e29d47a58f531d4a3cf40168a56959f02b409d8061159d27864f08f10959f0b8c26a913302092a3e38b870b20d1295e027811b14ad29d653a8a5494f33fc47ee8119009e00ac0d48071102e206c42488432cae080419a81db1fb20ecc7f44a75809e00ac08d82ad206641a452bc2d1046708cc1894a559d5a0ab475e4a0f8276035a4f0cf75055a3e4a119c8691032514a000c8e511ce436c44982330002106a4eec65904f6408a420c27b256d07667fb906d1082419c38981d90e6e270e2058b7c83b341b47fb81d9122722dc28f48e38c9e398a45bc9f92ba1210641994a103b1179e24285e68aef)) (q (ReplayFast.packedGroup 6 0x1a5c9608feb05aa1b94b0e86e88dbb00c478042d58a6a2fac16a467da6320a620b2cb65156e05fc0b28ee28063102c0908ef3013200c4182c6dd0dc61b5c0c49504806304840858ff1013225a43e1876306ba3fbc39b8c210cfa2cf472283532aaa43641828e6f007a3fac0188eac8cfb0264090896918420d743e187610ec61d7c779931905321ab44ae91710cfa4b7443192c10dd90d763e187630cb21a4c089c95d1c8900c670680a5022600c2090c10b1fe2076404c835d0ece1f0c3c188f31ea604843878fef1a9a09e499a87c71fba3dd438a85f306e642ec7ec48f38f061f0c3b381d902160d747f8957707c617cc85d8fd90e2a23cc7f7870f17461e5c7ee48f3ab1a09e47ee83731ee91c565778b6f0fe22daa090c1211ea61c3c38a8fef1fda19646a6939f223223ca3c1c10b06ba3fc45be87c70bea1ae45ba476783b20264085835d1e361e0caff8f1b1fe223bc7a9876722311e0e3e1809903b23c6c356810b06ba36647f88d9b1de62df4526870f0e2a3fbc7f686592b1a4d648498a15090a1e0c2398eef04fd23ce13c82d28ecf196436cc70f1fdd1b167f783f984be3f721bdc3731fb10d76205810b03b202643e1948b2cda2dd477986d30db21b7c0c495cf246e1b847f88a9f18410c1617882eb025b3dd41308e0c821704b40ec810b138504b608587c31de6026439b835d0ec61d84875812d1c8a0c148d692e72bc214acac78b6906f60d4caaa803d167a1b145f688f316e90dee08591ad1b5d0c163e1835d025a3bcc3af80990eaa398c182810b0e6e257436d83f8825b0d74a638ef30f860d743af80990eaa398c3b0876302161cdc4b48b51025a34fc973958f06f61ab48b892dd264e1bb60bf8b7516c2477c53146d5856a04fc141437b853204fc09d837b179227f42308b72825b1cdc096867d8db61cdc1fcc67d228a14da096cef30f861d7c3aa8e632a0a25748a286d51e360a6429b8043262a04b21aec10b0f861d1404c86bd0dda59b437086df0f8e17cc1ae88ef1b725784705435d9de6026437686d90da61f0c36f81892b9e1f1c2f986e12cda042c3a286bd08160d7469f8e0a86bb1cdc27e941316f62dd45b08b7f16f20d745bb9389115a19e41fc815f23be190c04b85b729a51bb60ec840b2915042e04c935903b23bcc08587c30dda1d543b38f031de91bb6085935901323bcc6da86ed0312065a6dac1d91e0636d27a9cba517461fb45cf4f0382164d643e181d91de602643708e630eaa46b4a454ef3841e084c78d410b813207640858ef31e063bec7938f1a9e071f0c779875502164d6404c81d90d2e3c0ca6b85f51e4e3c6c107840b12d22df437485350e3d3c9e3e1875526b2196410986ad2c3a2572781c10b1e03076477ac40b16fa2dec3f78b809de7042c0ec840b06132df45bd87f116fd042e08580990cb20c247798ef51df71f0c3b18659251a466414c800f12b93bd68d680991e3625a44ae4ef38e5246b432c87c303b2522c369966d0dbe27dc59e896516f62dfc5ba8b772b9e14045b083a5205d0c2608591ad0f861d1404c86bd0d2634fc184966d0dbe1f1c2f98e0b96e62dfc5ba8b79084e2dda184c693235a382a085c10b061223bc04c810b0cb24464764c2991d671f1c2fa80d69cff1d8caaa4e45a9ee3c6a4aec2130d5a5412182c95d12620c1449b412196ba56245af410b881602643948db90d26382c36986df1c2228dc0858f1b053209f4021812101522c4a085d35904264674085812104fa0ad4718c0ad00722c4a705d48b03b1270e69989c29b9b0ba4a284dcb8cb24462184c30916f930866108f1a9b5f36bc59e412d81a6457c021932701a602a415f4125824a04b26dccb51167a0c1451b4db5881629326d7cdaf049e096c7a74daf9e22099c7c848e3841e238a6bec427189935b632c86610f6d2a7667c8a9d15fd1c7e38b871f20b5353632590e29a671c5c38d9060953b2a74a74467d8b6a19f2698ce83022e3ada697c20f0eb20d4a695c60325f53476394814a99631e5c861410ba53a042a5f6ce8704b6396a15fcbed1d560afc7534bed8586558a5e4cde305863812092c133024a3a125cac6590c961a7a090cbc91c4604846f14b8d88c23cd25b4c6ad0cca4f4a54fd2c11fd612bca7a8e6e8a7300f4a5942d58a6a3fb468e84a91a5d026604c85391fe207647f986ff1385026604c82d50e621a4c3e1876322f90b5620582d503b259b4a4542d588160b5429c8b750e621cd47f8809916d239bc54f84af08f63faa5b4c2d50e62529c04c42d5881614e404c87310d2a09e47ba827d1c1a09347f98ff121a63fac0ec86ff05aa39bc2578b7485ab0764a0b8fa505aa1f2ca454a39a99e278a2bbc0430096134a29cd1450a7215da491ce8b0596396a446c0b3124514e604c94a1013207644468a8f147214e45c690c903b22a3c5a4960304de283a29cc40b0a712b3e8928d5c8a7314e439a85330a5628e43358acf0f861d843a288ec959f026454fc64b03b248d43ef948a953b298c0d38a0e94c73bfc72184af1df528e62058a390d2a07645478b7c9473102c0ec8a8f14722df252ac7df149928e639a85390a5619ac3e187c70e8a17cc476cb7516e62ddc2588b788a73102c29c809903b2223451c88ed0d22298c54788e714aa049473f826f18ad29d67cb8f8d0a9a3b52476c09921a6) (q (ReplayFast.packedGroup 6 0xad47f88fdd1cde3fac2578d610f862334adb90bb06f6332204dc025056a0a6437d8ef30062044c12681250e6e1cc43568873007a0bac06f92d50c9e04542968523031245c43db92dd0b62026ca0786bb151e04a436d4115856a093406f92d50c9e1cc414c873705d61ab437d80311de64dfc08a8a8f07a645c449d80c313a50f4e8a592dd07a504567f88e6f1d5a3fac257811514fd037e39882990e6e0bac37d80311356148c06f89c7151e045c75d8eb10f2e07f46894a8f9d0e3a2471b94070c6a469a4e3ca8515121fb4b368a8a81bf3fc47ee8fef1d5a18d43cb80531512518c06f8d0493570ad4018937f111e26ac69889c7022e030c75d8eb113fb1e5c67d49c79d0e38dca038c68935729fc5448913a9d21e5c83094251d0d223e7f88fdd1fde39bc6588fea90e704943bf46db950a1b560fd8a2087a70a6439886ad0e6e3bcc29b95c50db504960898025056a09f434a86fb006209340928729228a08f429b8e6f1d12377474584d712461a9c53c4125856a09f477a8125228a21cc04c8a7e804b3acc0128737027e1dfa012c02507a61ac68a2941687a7009402183d3228a03621e9c1130d261a040218ef3003a02a405782bf07a60be436b886287a753043588862804b3acc08980250daa1cda012ceb31e3658040568ef302261a0434591450032244c9df873502763c6c056824d07a6223c0128eac92271ab4993863105d21f0c367931e804b014406c8025162a3fca431c7c32b9e587a3bfc28502251d6e14081128e3f32e4321445388a6046475643d387a63832258c461292e3be2213c1f114b10b4e881897c8227044c7cc842705a6419c7fb825b20da1c4c78042d382260b4a04fc09f00bb016402e44279fee41b4169873712263fdc169906704b641b431a87370df638ac41984270222578429890d320ae4a44705442785a63fdc4198e2b20da147c39b80431fee419c836842726023b02213c75b0592129c2628e5320ad0b4e7fb906d04a30acc1568e8f294e3d5a089c03104a20b4c08986d91a39044e21382d304a2044a213c2d3084e094425886d9151d12c6ac38daf06bb1c7c5f58ff085a71dfca6382d30efe094401887310d7a218a169c77f04a20d7425842bf857e0b4a258c4b10eff1dfc4d5803104a2465439886df0d7a316462887c32cda23343a28a9f189e314caf08d7c934b0ad47188f1a8eff109c4d2877f13561ca470886d30cb23bcc3e195cf233630824d5c251081658fa4d2c2510efe1b84376477f884e1cd424289fd04a21bb68d6963e884f09444d586ed084e271c36c8c6b006226943bf943703f62b6a4e3c9c70db334cc36c8ff0884f09444d586ed084e1af401891ad10c71f0c3b087630e6e30f45b78c532bc2218c2958167189a313ca2f8c509e073fc47068fef1fd63bb631a84611c1700b49ca442793561cdc37686bd04a21f0c3a28eed2bc246b4298852b189a58fc62c8c4f18a223342138c528ddb26ac12880310e621bb468ecc5718d607c49dc8bb6951f09444e3cc6b0062315c70589c6935709445478d1d02273c0c32c840b0225269677987c30eaa1d8c3af8e450d5a26ac4ae4113934a1f0c3b181129e07158c780c40b18ad34761288a8f1a3a0d7620589a506b9347654784b18d2219ac12887351dda14c4295840b189a313c62887c30ec21d142588c52951f094468e8daf0ac61964a004563951e158c7f84dafab1a271a68eceed1b5e192c7808d1d04a21cd4299923508161f7cb1f4f01a94e36ba776c25108162a7c018488f856a1bec39a813b111d36be128840b056a3c6c0568ef300622694b1f935922aa44b434f8daf14c214cc39a82e9278d1b1612d825720611aee7808ee28ac71bfc7f9425184a23dd42b18f9104e23e022b1c56304a25284776456384a23dd42b18dfa84a31aec12886c504b6095c81894a11e791b1612886c51e493c060e58e6e8d8b52843624ef59fe238347f68e6f024e12b48a28a7e8d771aec706825d1fb91aee12c86ba9ddb3dd478882631f0139fe2ea954484a309441278fdc8dbb1b7471b81191bb926ae50a89aa9c4339fc3e14e0b87d248326dcc25d206513d635786f5223236a427a492d8442087c30a892c9b6b06bc4c64db38baa4b8a6d7c1fd18a9358667e8cf70fda33ea36dc6db2a0935365448a8b0fda2a125f6c7c30ec653da5e4cc5718aa1fbc62d4b99898243ea221c5b5277644e42214b6f967a2a7e62a81fd14c127f63ef93592469270e032910a91eb46d4a02419f8bb2067a479c64b21c91c1651581f715a11bb637687048f0735846d94705a0c21bfc83146ed8e0a1c3c83444f58cc613d2129c2532a1a3e02129c6ed04a623d479e46ed9be2094470b412182421bb481882511e9d1d9e3b3904f08c638823b3c45b08ba389238ac3351e6e0cdc7654335866a0d3477646eda8160482136c26d1e9e37c413a8f3c84db09b4134826b1c490e8eb2d83a3160109b6818826d1c2d1b7608a81231bc5042e12282430c26001c11140998132416c0858e888957090c122801129610b562a193dc82cb1604abf41219f223c441358f80821712ac8284099ab8612b42548e828063042c7f881d9024200c436e877d01323fbc38787c30ec61d845cc943702c9026636e80310242042c7f881d91de6026432c87c30ebe1d8c3b087551e4e535c78d8e450bea) (ReplayFast.packedGroup 6 0x1be431286150f861b3c3e385cf0ba217cc0f294cd2c3d079613b877106ca54cc967824b089a07944c6452386461cdc01281e71d9216b410480d50cca1b5c13b80df0dba24ec29146d781aa0c8c4d282868b5b079c01282e505323c6c02186e30312084436b866510c5035601281e701aa199437091b50489035601281e705e20c8c39b866501aa0a641728b6928ee091c29586dd002e148e4ae8d4c81ab0c8c39b802503ce19942d682e516d2091c291852b01a916b601281e705e20c8c39b86650e5204fc2d6824700ca3c6c3e186cf2306078c6da45ad9e361d6c0f380251e36010c2d647299e36010c01281e70cca1ca4123801116251ca6394875b8c9e1f0a394c1e7008600942d6c211044a16b4731432383ce0c8c01282790d3f3c6c346d0c505690c8e0f38729004a0bc41918299056a0b944ee86ad0c9623d40a286dd0eb6353a191c02503ce1ca433282110d3e1b843698e1128e2528c47a800700ce445c78d91990c964bd419185471a5e1a345ca469f83ce1ca4012869f05ca2da4a3894330ba61f1a34fd4a71e3516b63ae87c283cf0094398873503ce0a6415a82790c961da42d68533004a0ad413c865f0c962fb434f45ad804a0a6415a8279256e1e1436e85ac8f0b09e424286b1807a550a2d6cbed1a99079e3c287351d6614c409d85330a5602b401287310b5a197c35886930d9e1f1c2e785d10be6079ca9991130f2e092c22681e483cf02b417081e70f2f444c6e846b18e621cd47598531004a1ac4a9994708d630094398873526b2197c75985330d3e16b43cb91230d611e5e01287310e6a3acc29896228ed34adc3b4821122aa56dc17094a283cb066c0f281af071225aa3adca8515161f0c3aa875a8f0b00943988f1b0eff09e4a53475b8fda2a223a8d1b50fad1cf632f947100ce270a35dc66511ea446235ac66521ba4caa358d1c113190d761ae90328d3309d4819468dabda263231ece211499106e1359032874f445c32141a58fc62932089c0071af50096205802520da3fdc28f8025034a419c8368ff70e263e64089824d074e1a64ae880df140204447bb8ec0874f1dfc0d2c02520da3fdc28f802520da3fdc0d2871920be1c0c8378113074e1a0c34986992ba2037ca0b86ad264e14946e686ee834b00947fb8113074e1a4c8368d110a3e1a5c3498ced1fee3e64836824d034a20cc760827d1c56574406f8da9027641bc82f82cb0d4e141c53c43a7804a41b47fb851f004a3fdc8368113049a1a3437d87030e3241bc82f86590bae415c34c827d1c5642d4227841b1d820e9cae8441b805a18f479a881711261ae420d4699804a20ca346cff71f3241b40d28ec11066083c021827d0c9638ac34689eb2ba2037c98c8da920de1e1496782cb02da4f04643468da0da3fdc0d28ec12ba2037c140cda902761cd20d2c24d00a60b241568f5704fa38ac81c829b02363f24189886910163d24117906f06ea4c9c174904a804b102c0128f931eea1a340128f931eea1c5c08986990d621aec7c087c305021ad406f936f01223b540d28afe8d771ac434c80251f261cdc09f875b01be1ad234cc02502261a64358c113004a3e4c13f86b10d6b3dd4352c29b1ee11a6613e89e08d1b0acc72d40d3938e034a25bc3db148d108621090bc86bb069c77f40df815a431a04cd2c5080d0096205802501be0ad41ae8099299a1ec21bdd43708a5026601280df06ba0a6477981130132158c36c86ad0cb21a343cb4099a28a009406f835d02260a1467c82b505323bcc341869721a60264507853509ae27ac3e1876112ba541468586a5096e3fac3a8905286bb0ad408987c70bea17cc960835d04fa1b6468b891319f10d760188a4d0f8e174c15a87c30c9e0a64779837b0ac61b641ae86ad0cb20e9c34c8a150e7a1f841748d9f25161ad436e8a848d6b1fc40fe8a8886f70ad401882991de6044c1758285149a1f1c2fa85f3258233e468b8d1113d61f0c89694e906f607c45318bff008e0d9491083fb0d690dee4f587c70be6217c2fa87c302be059c54e8ca9181e573c3568a5481bf3bcc08980df0d760dec2b186d904fa1a0c3468f1b0d5a2854315895c86f71aec0128031022634441bd809108a51e5e50a862b2a091aee06f811304fe0a1434694cd2631114e0fd8afe87a7114cacb437b804a0bae04d803081bf009401886cf1d66037c09c813f06ba045468840df82260a147598025149a1f1c2f985f50f86559c367912d26b2037c36787c70bea505c2f987c3024b42ec1e040df9de600c478d80df0ac61ab450a873d0fc20ba499340df9a2233e406f813b022b07c40fd8bff268e2bfa06fd5170c0a416c1568f4c813734440fe8a86804b3bcc0188113049a1bec0128299056a026c69f80df0f1e1a4caa687310a6214ac35690d3031204540488089027a4b5432791710f6e160c0928a8f0566418475e8c6920a104964c686bb03c60d94839411582223c0c6d4811481bf026c01282b50df600c4089824d01be09f439b8531027a4dfc4478a8f2c060acc06489fd20c1037e08980df0509045608a88e7056603248308ebd20a20b2472941159d0e3a246ee8eed1d05037e04d8025155e009415a8113013634fc08886fb049a434c0a5872901be04541598125117a41a208ac92321ae0452092c11511ce0acc7a49068822b37747a48e8a81bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d22391c7eb0e450fee1fd888e885b1dac216494b87a22fea35ac2e50d6914e613b85388f4715a4a9242fb8c5e2c4217bc94b02f50bd617a82fa84730bdc11c40b5833602d2252c7a3094926962c390ca93231ffc83b4127824e2a324b5c42b240d25760c9932c92473d644c849138a92308a130c261272906b601d81ac90ef1ffc43b48f58c0646da0e3cb11038d239e12d91a691bf08a44fa48dd8e8a46fa21ec50b161610f427e850b19ea289245ec3cd135122de8e393f2914b16944d4489d8fd20092447c19b24b117362e685f9092a5842216c42d1f6121d60c9951a90e71fbc60148638d224822419cd070fda34122e2c5ff0b8a58b42958b0f01f216142e981472c8e59a239cd3e90e71202e6438c8b1906553c64047e5a85a30a23f1c18f204d022604494de8fc3143467947d79106206a3e8c7d103f607fc52147d1957607f451747b796ee374c5a847b18f62365c59847b183e24e6a39ccaf70e722bd23cbd0e525951e467728fff0a9a403a3b4c303061a30d23b3c59b28dd1d6e04891fc8ea3085410983c28e87499c16e473d8a8616c454a473983fa181c510850b230e2be2394c50b0d86280a38fd4bf03fe07ec51846d583e22ada0f3c1e70daa28da371c1f125751b863bb91a08dbb184c9b846db882e167421d87908db305cc4dd44698bde032457986b9253d030e20b859d018611a485081191a82228236bc16729b51b4e3bc8a768d9b057c8bc91de8d77440434b881129cd1a7e69684ce873321d41cc4667834242e41ce8cd28573316402a8bac80df19c444e806e82c30584580429f853e0ae231ec63d2646378231ec12f023a04a46eb45eb9dce068c70a45c78c2a4f122d6d2270d99158e05982e3287115766d493ae8973171c978922b0971108e21191a288d317ac234412b9372383c0958dda8a4742e4a5742a1a97a322214fc52305420a7c74d42b99fa239a415c8f208a473d9c1538e548a3f145453f43538ece0d4a282c05b2b4112669de8b9e86470e3c191845f99e21fb4677445384ee0502201c5050a2e34021fec13925690e9e01e814a86f73ef476e854d1f8d0b4e1bf8bfc83cf079c16943659986330466287ef19790d4e82c8e2308c24132191cd61082e13841c742ab8822104c98842518d820aaa11dd50b1319082605691a483cf07fc4be41d9942a27aa0d2cacf1b3105967218e830a9a3a3208ac043250102669c38b1880630264018409b914a1fc43f68b1e813312643f787f1154100c69c28a98804b0094018906d01363fdc04c82e5264e147a04cc40b00620454012809904f2419c837906d0d4e026c39886351fee1c4c68881651d820b8c64382cf2096076426a83ed05d505964f289e913d609e4833906f0ca609dc715824d1fee0844168811b0fa2321c1898651047621a446f87392275026601881150136009483681651fee0acc74780ad294a185404c41659fee059433282f105ca1aec7f093271c5623740f3855d14c105968368ff720de1c0c0b28c5701960c2c760825105fe0acc8338c871d1e09cca0b8e2b0b7a22dc68184d920bd05968368ff704a21cc208ac0311065035632580d38e7a528a04dd5d10063102c06980250062158c36c809b04f20d9204dc02500621a7c2b1403181a600c40128d1101aa04540b2877d013609e41bd409b81aa05943be802501360a6447a87de8137059406a8025013623d4965409b81a600c40b280d51a22026c01281a50412360488b82ea8413009401880d30136344406a811502ca010c19181a598ae1f940d28c87074e018409c8208834b0ff41754165822a034c0128d170f861b3c3e385f50be64b0467c90bb02ca09e448994170781059608a80d30f8603543e385d1004a18041a9829911ea069452a95b705c205921a9c64f2949045606a80d300623444012811525961d4465c82eb83e22ffa08ac2b51e3603540698031004a1b3c8628eef1a22069452a95b705c2199c125806103e2078c5ff40d581a600c4688809b149a07c45ff81150062034c04d8d11149a1f0ca6687611a1632a40b380250d9e03541759145230643645318cf885d707c45ff8353022b557c22940d583e22ffc4f582111e3607ec08a8aff05c601844c8955f0485026e01280d505320ad404d840308160baa201c5630db209e447a4209a8e20c6204dc03101a6009406a82990806158c04d40d588160354012820904f21b641754209841200948628f1a8137102c04d44038cca0b9488c43a78806348a175c0d305d5035601282090cca0354089824681ab0e9c01280d504110e9e01282090cca034c22f8d81048e001c35d8f1b074e18f222fc209004a0b9478d804301a60c8c36c83659df6295a191c02505ca3c6c06989eb1c42009417280d3042229343e195b31c890c6622f8fef1fba09d470642098816034c2b182ea83cf0bc447a81450a562da20f2c3d706310356177840681a7102c01281e706461cdc06a81e50dc2034c29883650412148c13b87428a470354191873701a6512c15a4365804a079c14c8f1b0086079436f81890da61994108886281a7079c0f286e106461cdc01280d304121c7a069c1e703ca1b8406a83230e6e009433280311e360a6413b80431cc2190c88b824b00220f4c0698f5d0db5079629183230e6e00940f3852b16d20a64af085311e36010c06a85ad0cca) (ReplayFast.packedGroup 6 0x12ce3ff83832a3a35620dacc811996314411581b50ffe36241c184438a661eba1c1c6910bea14bc39790a7088506d66408d03244e22dc8ae4109830a136c1cc85e9036a4fe4a9f838314fa54c45408a6b02122fbc8dd86d2870706140da815f073216e426d818f0bd2557c3149041239e54c41e180dd079226ec1c19275096631fc6798d93199112ce1c187670bd212cc8c785f51946332c6288779045618443ff951d042e3c5a36cd23f27ea0124af946118f42489c8a444b38bea320463a8c351016141c3ff85312a3a085c7b0438398fa339c6638c4d0d8e1de44ae41b58312136c1cc85e90362289c5408a7314fa059ca1388d30cf23c1c3a2953114d606d43698bee836316e40c7955f2082473c9198c1703620ecc0058139243d061626d8399031e27ac8ab83250706374c8b4888f1512184453b84b314fa06140b985bfa7ca49ba0c2c4410b6e16948ab916914ee374c53583cd064a070c0c795d314c226a45438527030a26fc9f288bb27924a92259c39922d2136c6e98a6b079a070c2f489e5150e061453f850f082e42542df88d3114608f4259438387320c948ab89eb09b6063c0c483830b6e47ec5448a771502274c53586d901fd274e3ba85a5079a1b1c6fe87d514fe249c8e288e10e8a486c9ab8a60870706241cc832522ae070c26d85e913a627d41c1877502e648fc5408a7d17de29aa1c1c399064a455c26d85e913ea1dd41c18a0313fa2fbca138c7f11a2410424b88ab0f7527f60c489fc940731f46738ce51bfa331a1c1c5e909b6455c4fa8775073217d41c18a0317de509c5358c7911aa238496792d11869280e0c4832513fb063c540914d2ba90e0e3ba8189064a070c53e8c7d19ce331c8208c17079a1b1c96780dd1e161f549298c4d092a249c115903b22e60e0a4faccd31a0a33bc6c98c8893d7136c1cc818f0bd222cc49d86112302450c192859b150e29dc3bc89e514fa27a45408dd314d61b041e691490a3e42749f2817322a527a62cd83470d7e142c06e954b2291279626d83990bd2462446888ab228e2db48ae8a811ba629aa4f0c909151526ee26d9133137527768b48a8a89c72a0c27192d489bf137c1f6c8b510ca26aa0dac3ed0369274ea9883988e7b16e40c7860323761e041f68623020203f41c980230e7a05d4668432b8c06070c2f8891d134a16e40c783ed065526ee6418ccd05ba37f467f495d8faa24a443089aa894716e43489343011e020c01180fd09464a92459c5b9116654c43644923a8be51b469a48dda3f635323e8c7d1144d232e3c08f4690c7433cb2883688fa329cc3708a768f3b328c3708cca8a3f147428f46ed8f4e48a2366d1890a3219c4b1c4629831e4534301895d29aa248a2a7d3ff10c5136e8c9839885ef001c00982f6887b1bf480343c38c0635bc5cd957e877f07340e78e4887330e640f381fb03fa0efc44e83990a9e0f1450e43bf87d20e643e881fd22660f0c57883db03860efc1cc854f0c0617a450e8a2d143e1b841cd83d1282a1abc1e2843d14564e9440180d714463a3a21ec6fb087a23749a443c387b643b21ccc4db07321fa43fc439983f6153c89986290dda0e6436684db16022ba4370877715f60fd41e180f703d2325484b85830b261b7c5cb8aff15ee17cc4e943c389b618a4366913315d21bb458086e115f60f0c8ba8afe878718a457c81c30d9a44cc57486ed16021b8457d87770a9e0e6426d86030bd2271c2858af5269216bc3a285f3282a4f448b08e1907851bb68e984da8d9b18a42a789ba8c530fa426dc1fb0c521bb43ce894725a62bec2cd854f15ca1b3458187e90bd21814465819515be2be436391cd15ee125ca2f8af50a661a445e885b50e8a1d7c2a988b91156136c21c93248f3b07ec37681950c522c0c2a78ae522662ba43768af913ba1de42f486c7079a37f45f787d515ee2494493867911c21e7458085a50dc24bfc4f08afa8f3b1ffc96986cd23aa1e7457d49dd91962b7a4ddc1fb15c926e61e2889c8ec31a44af04629a35a1bb20cac52b0ec2164c0ca86288ec303dc8a692628ddb07ec37647398a524f8a376c571119615c457f89bb1606153c2f48adf0d8227743768ae922ba24a449581c31162236439c91890b32169457a8b010be6236c3b08af7279e26e4a8149e18e8a508a4eec5711a89274eac293ce938f146433691e693871fbc67e49b981ba03dc9c58af88e73462439c454f8aba15c42a789b903f6251e58087ed1605223e364893a8a9f15c446581fb137215c45808b030a9e58c457d454f8ae22b7c8ab8ae9111e15c44a48947038617a40f3854f15ee37f49428af88a9f0f343ba85a50bea06143e48af90e8a1b1c5f787d515ea2494493867911c2153c90d841526ea2b5a4dcd181111d26ae17f910c911f15c446585711372223c4dc89ab0abb0fd42ae49aba2ae15c44039197135526e62b891d3137207ec4ddcaff0fde2c0a4dcd1d326e6450c2b889ab83f61bb62f48aff15be2ba45818afb01d61de436083cd0b361bb24b5c7f30f85232e91e81e6911f1fa43fc8a4c8ddb24ac8a488d90a321ce22e1c76f1f6243241b7455d8b8615749bb46db89fe1b6a2d6c6fb0b5917ee3768c3a81ab09e406a43a3849a0e8a08bc1170bf5218e3f892188fd7232c4b547cf8ffe218a1a3c7ef2a9d0cd61a383348ed709cc3e747498c6a)) (q (ReplayFast.packedGroup 6 0x23e1cc85b9001a063c26d91d313e627c454589dd1a1e4104899953127f6557c1e18cd5191632b40d88c5b02ce08ac05a8cf101f6023a05acc5b195a03746838507011e02d426e8cfc816b14c4b2582171e25023e6458d190dea16b41838f7a801b0e6426d87cb001a1fb404781fd0fd21f146a694cf13da2422047c1fd001a1f2c1cc818f09b6023c07e8399031e542c1cc87cb09b6003404780ff01f6289c3e78a7302ce24ec49c88cb016a129c2db87e9031e29ac05d87450ebe04045408df30946002c21b41018b364d8445c88ab0a021b1c93b926e817729ac53b84a723ae4b5412280d714c2032417f80ba81ff0e6426d87cb001a023c0c791b308d902d600687cb0732063c26d80b501fb46cc6a640b5801a1fa43e584db073202d434880fb27aa29fa07dc1c30c0654c40499213211e110c2c28382816b00343f787cb09b60e642369041226654c48b4955f1ade0402047c39909b61f2c00687ed0bd202d4253808f1a9a117c6868323208254c48b4850f01ba0a84419938928be4ed4456408f816a023c26d87670bd2460407d8a7d144e29cc287841702ce154445f88c1114e20dc06485c90e9503ee1cc84db0f96023c8c080b5021245a44e689d9030a26f436b89d4816b136c00687ed0fd202d48a28cfa816b1f2c26d80b514fe274408440b5913e0032047c00d0fde1fb43e584db08da23c44f38108801b07f405a808f0a860e6400685b7031e136c30185e9125e15a42f98425009a03ec15e80fd094e0a2449c8a7325a62a242d280ff15025544293921d070a2984112957f14ee23dc11582171e1d03fe6fe955b0a021b1ca448a7681fb03f41448a7e81fb1fac8fd893881f717cc0268569125e16dc07f80fb23f64b4c0b7862314d62a248b1909b0eea23dc3a28a810a024d2205ac1fd011e150c1cc800d0b6e070c3e5818f09b6180c2f48219057a17cca0a804d036a129c05a880705122a1c544851f0d8216943ba80fd079207a40f5908509ca14ea144c5f3009a150c0499243094902d625385f30f960af44478543031e45e40b784a5127202d453b8dfd0b7e2a020dac7cb111e06d4403828914fe274448442898386180ca0a87cb223a4584233849d093e4dbc37a922705263db47eb8295202908660478399001a16dc26d85e90ad217cc026892f01f6129c07f816f0c4645e4909916314ee2a245438a730e8a1de41cd851f269103fe0c281c3031e48fc07f8a6a81f724bc0c2890914d629fc07d8acc836b17cc026854322f2236c0b784a514fd0616a9889ae811f07f400687cb0732063c26d808f236624e2006c1fd0019007e31086270de23c7a006c7cb0732063c26d800d1ba645a44478939011e49bc26d839922d2070c49c84670be616cc0c79185276d00361cc818f09b617a40c48185001a007c4ea89cd2706141ca139041135e234406e8218830b06240c281c30f96136c1cc86030bd2023c969941512122a2424a8a7d15021dd4a138bef11a229ac45587bb159906160e187cb09b60e6430181851ba645a4535888f127229f454386d10d82023c4f28a7708ce50548dd873d0a7e13bc4039084830b1f2c1cc818f09b617a40c487a1030a003400f89d5139a279c9c19427208216b499c88d0830b06142f983990b66150c26d87a103121f2c0c782dd285e45e4144804902de129407f8a7d150e02d40da42dd8b66150c0c4818f0c06201c48493f114fa2a1c29e8a892b364202144c185073210ac0c481c309b645e4195816f247e29f454381b593ca29da0c2c7cb09b60e6404789d513b2279ca70834682130e6426d88b3011e1fbc8b481890362057c8e783c920820374a9886292abe070c0849507030a0b746668cff19d21d0c6418ca518a63b3c3bc86c710f20e5c11588b506fa219418a82df05120f020c2c399239e0f24aaf86292a6241046b780dd22d2136c0c281b508461b1c1f6945f0a0e10ec26f8c4e87db06d46728c4d0c0a0fb49c444239946339c6798c51082e0e5c1158f82836b320463e84dd18fd06166658cc718f2536c6644109a2d206240d8955f0c5254c48208d6f038616e43f486030bea040429891d50ebe1b644d28ed31225040691386f5190e2bbc5e4822b05fe3dea047c399030a023c08491690201042626d8a8922661f42080c39923f6136c1cc85e92082473c899953101ba0f244dd89f50f3a35fc65086e1198d023e0c284db073217a40e181091ba645a44478a6b144e29cc2cd81b5011e44cc53b8779079a03f45438527092103f628f86c12291023e22085f50a42427422a810101fa1524011808f084506d60b3839922d2070c26d8a7d24ea29fc2fa8455226629dc4f28a870ffe42648ea96511ac904260c28399021206d4a9884db1502289c53586c7096629fc2808dfd1e7254ec53b44b389b62a0453586c7144e29cc0b383990bd217d42598a770ef20f344f487d5150e24943ff9222896716e48dd88cb016a268c37a8d62836b04240c481c3073216e40c284db031e180caaf86292082473ca9881b101260f0c06e83c91376057c0da83470966110c5778c871bfa33e2259c3470b360e640c7955f0b7218a41e1809309b6180c2f4852f0c221b1c25987790faa2494494867910c2154420a848d0d2226ac62b44b38bea2bbc2598c468c2317d41cc818f2abe16e431483c30126136c3018c351016) (ReplayFast.packedGroup 6 0x124628c8b3e88db03e49564467837a56f222fc98f031214a478f4455812a59121a4c68305090cd6341891686670cf419a834906663b1a21bcb4d16921fbc5a3442b92ee00c45084427962e136c55b4423948600c454d431583de0c52202ca3f03e22a5a1c1d3530e0a07d41c143ed8d2e54dca8a809725824eb21e6c7111fdd0216042955c87330204a94438b86de05541b44185830a2bba1c2cb2516622ca445e8b34813715fcaec409995b22c6404c809a870707fc52c437d8bda4d2a195c1cf1cf10c8e4ab8ea881372c5c58d88bd15d9022e0458141029614a4a6140998136026218ac1f7173d0b7e5558aa715722adc1e688a485bb2274002428985121b8c3f2428985122e82150cc6d00622d2a144ca4103ee2cca112cc9316a507ce6208c490dc22d1a063c1f3018d07ae0f59441164507ce9d493db03e62ad210cc7b109322c5a0f5caa52b5e58620d8c1fd14b1031e38f80c7165d0616183831114d10426197833a820b30fc6228cc10ce232ca07fc6af265613ea07ed4091c1902ee28c95de81630acc7f6403183fa007e1e8801f016202ec0f8800d1492296c01886e11b06292a05dc1f10162007c0068a49137202c400683d1003e29248988a5d01fa20148a28a5102ce24cc49a80bb24ea4cbc52788772642292c2508a471bfa294a07ec3d1003e00340588a4902ce44c452e85e914b206c4400932f14961de4202859b07920f6425b93330d8224948a486790a2a154c9cc8a50816303f44dc80b081fb46b4058801f001a07c45ef80fd0fde44c408440fd97be1fbc5f140b183e246b4a72801f07a200342f48d83016203fc0b388ef020a1d3c370925115de2fcc28585190eea2fa407e8a0703ad041600685e917e2166c61688ef18621de44cd94eb179e1b041e6914909fa142c28c8c1b18161a2422080930b6e506a07fc3d1003e53946c180b10b3600342f4898112fe2f845ef93df11de2f8c07f8ba901224b3c9fc953f29d610045de933707921b040239149004614640c691b301f903fe0068bd30b3617a4b1e839f0cde243c4e391e7228e03f4285851522ba2f6c5ec9177177902c600681fb01fe2b4a044c00d262d00c652d87ed0161007e8d694d9003e02244778030811307c400f8089001a02c64778a5c8113007c0068427003e53641e881f10b3600342f48a5b0eea02ec6c18a4b01122914a758933126a1f2c52386c1079a452427e850b0a2a14645298a51149e17fc2fa81ab213a4d5c96b89b718663b0c08280b10b121a149814089ac7a243c8a3915d29d6291a00fd4d9001a007c04487e9080a0f74908800d03e204263f881088113007ca6c81f1001a02244778c2e811302241928b0d1b060f442cd800d0bd207ac04892cf0802057c8fe83dd112230c44d08bf30eee086460692d700460c0c0c28689171e235c60e84fd0a5e241436187211829086672692750e8a471460a41eb81120c945868d8307a2166c00685e903d608643bb88ef133e26845dd963d073e19bc48c91e7138e236427e8c0d030a4a3c56e421991de2fca0f5c00d021323bc6184089801a07ec4778ad4803f5364006801f0fda1fbc69e401f83e253646c183d10b3600342f4808929d62c3419281eb0ef2086400f899713322f341e68109176e0244967815f044a302496b80230d122e3c60c84fd0d8e4522112c999132e49d45f78c11112a3062084cbcd0ef20e7c115824d179a04242db91b30b1e0bfc6ca41098d461a848f38f8709fa51d4a7f401f8b362c3410c87790212007c3ad8978803f2c343e5859b044a0244967840102be0f2400f82890d82452427e850b0a3205245c7955700464b5c60242898b360a245e192d700461a245c78bc709fa0a5635f91488513166c28c927522922f1435f8895178d007e00b86210312007c2949560844b1f2c1c58ba712f61b048a4850b0a2a14645d98bb113b62eba084c7790f96166cb1e839f0cde243c48889c723ce451c33c84fd0a1614548ae8109003e2f1c5e289db178508663bc8c2d133a266c5e786c1079a452428585150a32306c60989db181507ae586859b15de260c5f88985177e1dd436081eb1756024420083c9229213f428581492aae2fa20f5c985130619bc18387290d9a2fa45f39557213a2aca044c3d129b2360c2cd861b001a07ec3d88ad315e253ac00681fb158625042f48abf0d820f344d49149157a142c28a85190112023c5648ac70d1228142fa8023036b152477441b194b21fbc52e4185a312181c606850b0d123072084c215041e3aba080c7b10fe22b4a07fcac10dc22b0a07ecbd70dc22f9a07dc4410d12506a05dc00d03f62862047c00d03f607c4565400d83fa023c00684db073203f40c4912101f5023e0fe800d09b60e6489089dd0732136c006808f01fe02ec3f48d0f1a0e23748a28cf1188633f207fd1211a3502ee006839909b602ec0fe80fd831e46444ee40bb83fa06241cc80bb001a063c26d919101f727c44f040bb8732448405d808f001a136c68d8d0f195a1b848998cd4817707f426d800d01760e6407d875111fd03ee0c789f313e22a2c0e18325229a21b491f40bb816a44841cc40b583fa023c26d8807149a003468c83991516277482095311a0e1bd42d6850b210a04ec75081cf0049023e0fe800d09b60e6404781c3285e45e449791d3009205bc4f8923f1515))) (q (q (ReplayFast.packedGroup 6 0x3e8c12f8f6e88233f8c208900889d713ac12b86c504b60ac481f44eb89d63e741388f8889d70ac4352432386460a6225bc6f7027e580c255827104ae39741598f9c895710c412f8f751ef20aec72b4431a0123fbc15d8e748857003c34f44138fba3b0a208c25f1ef1103e122824d080253ac1eb810a848b10048d6824d1e320ad405692c50c2a1874207869b139e0b841eb8244881f02b4109824d0b7240ac1f489cf0d3a204c8d9928f035e05ec88943e985c2091a1f3d5190d8a29d21adcf551ed20ac47984323ab8e4b120c1c1f1000905ee2c9858324750016198800481730cc41a0833b02aa05ec1a083310676055405c85832b5a060a0c8c0ad064502e6007833104860d0419d81550322008c1ad8561001e163c2c485e1070202e4725435b801e090c1da90f103220d6a1f2c7a119d634042848d1083cf079c4be43abacb631621c2c5b90f69077e9d789cb03be42421a2c57d0b1a1eca19bc385066e406c1a29042866f0e141a8833720510e167848ef106723bda1b2c7d707610cce3eb83aa864704140a0408995ce022455442fbac4a56740d742f7801a2592155c3330e290a76109820f1c95090e109820f1e3108b60c887a5263a06da0c4c1891975076630993d883132d940068bdf03e22d92082c00f04264cc2081cca7001a3f9a00ed1ad0312539408294eb1b060054081801c820b024c04892a1020a1a8414e41038422040c121401d835e005c0dd8f18802b005403d801d035d075e04891fd02050626a7580211b06084c081892d235a53940c482b51b0612ac49680ad23260a4c30a861d0d3637ac59c4189801e5394a758d830426040c49686af235a024c03d86a1020a3944056959d052635ac2fa84b72b29040e9678091003a005c99b824b0c26258a010c02129ca329a010c021197646b46534021994e08b45b18cbd194e008465788ef0df60d94b0d8c9f0eee27042fe818b02064a2429785f510be470c2f681890f9106d6a7593368313024c2db8745118a19ac191962b03ad040e6538021195e586c04981030be606240d789632c6a0ad20c4c5f30baa185430b81af27f242248dc92c50781040e0108caf01261f2408186470c9a539a081c00f1382329c0108caf11de040c3e493a71c9e1dc439f818907823c648788221008e4b3a0c4ccb50d72062400490de8313003c2a3861f197e1bec4e08ab321e232dc70c86ef0d7e37542f041038b6e3eec081858f2365040eb1482b48043003c0c485f5089e27040108103196e149424d93ab03b234b406781b483b340640ec80492bf9040e284810283b3003c2fa8ee90a4a10c480c4189996a144465388ef0207329c65e866d197e464c5ee88fd29d631da010c8ef194d0076007801105ed005e142896704fd003e0c485ff0206076421588ef001e25c46c1894312b20f9c49881ff127e16ccaed400f85f607c40ec85f3081e1044a2287450ad20bec2f4800d0856360c47783e907ca0aac081800f0042007400b89a1130a26641c28775073628ec9a4898b09fa4dea208c2fb03e20bec006960685f710ac17d9592800b0f1400243e987ca0aac8d685730822062420983e902f258b436491ad13110fa60ec892f27650f960818954855707642f987e90f8d07de3ca900e83b3040c0fb81d9141a00c44f741d985f6076415581f705f60f920fbc2fb03b225644b8896103ee24c4081805512e90bee00784130a8a007427583e701a20fa4006893d29e600344ff82fb2af6282a1f4c00f003a0344209854529e60bec29d43e792a606221f2c0312b250aae2b9898883b307641f2842b07d20aaa1f2c1d9235a0f9217dc627003a0bec14983db18950f960818a3885570f9c60f41d98c321884317862b0c4e285450586270c5618bc3108619142a07640188972820710ac0818ff90c32003ca6c82270569040e21581030312149478f83e50c4e1884317800f00420aac23691310de110ae4f18969001a523a1f2c3e5235a278a1f2c4110312040cb1689f70d9246b4a4741f98b464f9a081c10309de2524081893b03f2040c4b4429f856e3cca081c40f285e003c30c810329b2089a081c4ef2262149c08186270c421bc400e8293126e10ac007801d01a20a7c36089c8820706249d9810307ca4eba29dc93112e655ec4b6452789de149c17d80c68a4f189c00e8293001e034414c44ef89de464c9d944efa76613ae4f1800d12d10fbe1f795d11f5e0a9480841d98c4e18ac31786210c32076218fc53310f508fe18f836907d608fcab78d4289cb1d8c4b5444d89de147a212c2b105363f047e387951f6d0fbeae8829705623f521cacd110d7233da1c8c3910f1221d21c8c3ef0f12180422695790326554421295cb072256c427285f30a86172c63890f1072a4632226c5b309ca150c89784eb0a8616cc8978391089a18043c4891f25ed0e4e5ff81f11a210e463c581930b66150c3d1852707260e441d98f188a4f35ac3344521887a400c8048701201510f621e87110e0e403221ec43d2009147e4fd870d0e32421a277c7090e3a420a272c5f30326461226fd48b137232aa26ec2bb202105fe0bf834089b737946f482a51bcd12de2a185f1019e57a2259cb2d1fb9129615a91111e31128e32590be89432d245a68b4b14762cfa24cc91d25d10e164bf898100450b7e16f81f5070912565a085151691) (ReplayFast.packedGroup 6 0x464c688437b96fa464c59841c18382008a16fcf8b1c3e411482390f720910a9ea8c837b053657c482842a38cbe1e1a144d0330f2a41820f5c1eb054e40220f5c29705623f3a0c2c3d102cb186c0b282af05623a4c74e854d1c8d05963c882bb12bd042e0fb810b054a1e6c9a68fdc82173eb47d187951f5102662b88d8329d6042c864810101324a84a50949d0c9e05941af85c307a210041d983e709d61e441fc82a682cb0264a4e864f0f86200c90b92a129b2528408094eb02ca007c5698219061a19bc1e094a90861059604c949d0c9e1f0c401921725425364a5081011b0653ac0858289078252a4b0184ab073e061204cc1011b0653ac0858099008e088c32586f6820328cc00f81ea8133360ca75810b02ca43240d78b2703d653642e191ad0b422b4c21682a329521abc477821902024b7c04c410187a246b40804099835e02646f48de707521ae415d8cd91cb10a8ea7581af02ca2c9ca6c81eb1b06042c15194a70ded0a8e47781af0b8610b41e885a1235a07ac1518de701320406018810085470a8c0e781cd1c8238f412e8dd8854706bc0808b6b156a08ac1ce8de505463962080d4d927fa04042cd82df15a510b657180311aa90cde9b7864f293a06ba153c2a51f5105961988221043e592c30b800b085a0f440b28d83065d0596198821f0012088430a94032c9643848648165258a46e43e44165866e3b6415282a702c9186ea8c816505663bfc828854d20d5186644e906c8c23416c7a682ad1fd9181e0d38269293601d22f2c6ad0305172e0a3823f9b521cca007c00f047d172600793e48b7f003c3f145ad801e3ba22d5c00f1a55166600786ea8af3003c9ad4561801e4c0a17ac00f05e908e600782388333003c0cc4553801e305a1fbc00f07ed0bf600782fc8a9f003c9c743df801e0f7a2a2c00f1a5914ee00789908a4f003c8b844ef801e4efa25dc00f2b9d12de00792ae8943003c938449b801e46f224ac00f27f50e060078380832f003c0cb4493801e4faa248c00f1e8910de00792b08823003c33f4409801e12ea1f1c00f12350cae0078eea85bb003ca7842a1801e43c214ac00f244109460078492844b003c3734205801e1ba20f9c00f120d075e00787588377003c8d741b5801e449a0b8c00f02e10646007890c830f003c8ce4183801e18c2011c00f004504365848ab1001a07c456440bb835240ca05cd00d1cf20aec7f9401fa35a007600791930172007c0488f9f259e057c8fe81bb0342044400e88ef161a15a4a6c84011b0653ac20583d107921fa405d92d7205616640c195330bea3ba4086818716ba2d645af8b5b16aa2dc42f282250529061e37a818704a20c0c7f28ff31c2a0f1c44288871102206442283b100ee08142f2854f2311061e5c48b9f17462e945c985e516e22fba086c6f50a8200c40c3819115de35246928d371a96309c9a2843b01c2062c08641918bda02fc1818ff3039206446708cd719b61c8c6714191832230a469c8d270316547a0c8c19122ba30ac6948d3b0cda20f20c8c9c51249061e64c8bcb1936325c63d8c8d19224d142fe818b1241060e007801f25ae02e400e92cf02da02448fe8b0d0296050406d955726de471429a417b86563fca05dc00f003e4b3c05c801d02da360c586809123fa06d4878802306be06441e040b9866210046c183d903ae007e0dd801f01722d1c47781bb0bf653644dc801c817353ac0dd91ad003e31ac5a380b907a230dc18180bb02f631740c382a1030631241f1919318de29949b54183801e06ec05c801f168e0f4461b80bb02f6061c15089a7235a0dc40f98183161a0f241e592211769061e8d6880129b20074002907f0ff61e5a0c1cc5d18d630dc18182a126d6060a0bdc1bb134e46b463585b70126586c8fd91b3035e026c6248bb502be05ec63286890a52506a0bdc1bd0796061c2f680e10d864a64994846718c215bc41d874d02f502ee0dd801f134e2d1c27e80bb0b6e024c04d848b171e4a3a05dc4fd037646b46358c5d08221424632849b275602ec0c1c8ef18dd02ee00785f50376269c3e58005003a0c9469684d0803f02e41e891ad037600c48c98d830b3617945a48b23167602ec00e94d905421fc43bb840b0fee2d341e794eb166e1b0400f91490b6e124200fd1ad017200c48c981bb1646360c59d840b0fee2d341e7895b01760074a6c82a10eee2d243f8818b07a217942cd85f70a8204448ae86c1124e45242bc801f0a16146421c85f516862cfc24a928f24bd02ee20591ad017200c40dd8d8316760f442f287e910021fdc1508d750e9e057c97584a08173003c0dd85690486007448480bb11de0b746c1920f001e06ec8d68569003a090c48480bb11de1e8c2d582dd1c5e17ec2f483c50be6060c2048bb717761dd41cd89c7175e024c8d99289035e490c1c080b9176242aca7442dd878a0b7205dc8ef048606ec5a38d83167646b45a48569003a17cc2d98437169a38bc5a585a5073653ac59b80eb124e24ac05d88d9167e3b6c9448b40892b13f428594e288233174630851118d5007e00f8494881f0a5ca9741f7a01207dc7f143239a8656a2122c2451e9e1f347f74245848a0aa415b9008848b3d8c1588f2c83770934200824503762c3411186150c96103c25b83232b8213ac20883f91f520a947f743f989de0a941fc8f7489df)) (q (ReplayFast.packedGroup 6 0x90c3ab876505aa112c0c147598df629323a8c6db0dfe44d23a7c30f07551b3613b94788c2306c457c850315ed108630886cd06cf0ac41548f5e847b1ea421040c5847a0312155c2ab06ce1b2a034d1ab00d219745dc4403880633da062ca37018a2dd23a6c25f28c504260db81090d951d0e109828f0ad51cf62c08591091648d2391c1af03cd12ee02184ba8d531aa462a46358c7218dc31a907a867b4184729905085570aac19e45659e4615947b941fb9c1a07ec7ee46c38d5a3c622edca170bb628640f88a288bb728a40068a168b0b015c01145478d5a1cc20d2c081004506762a185491f3e05f2042cd8d033a06942a194290ca2151c92a936f21920d8434a86d90b821c8c39e82b1010906762c281a50a864b042ed85d12192067436c80df09a116160d2854325821314397419d8b0a15ec29795aa810b0694864804b0a864b04328820f0a8e15242c3857b1b7636c436c86c31abe13140568023033a021434a82790b82361c6e790e88e7b369c0d290c90096150c9608651041e151c2a485870af61b643618d5b098a02b46d08023033a021434a82790b82337c4eb8daa8e5f1b0c6ae8d5f0562356a361c6c320fa3662361c2af0576369a0d2c1a51b32369c36c82bb0d86356a0d2d1250db21b0c0d282b11abd1b0e3619416860f2df41838b508e53192c98c4723aa4e370c6cc87831b921c0c0d846c38db21b0c29785db0ba2037c26946c38b0a15ec2458317a94212220dbc3410716055419d86ca817f06dc063408f803a1b0c18b808f017d1c7e76581a31be11c565388a7b15422a645498dfd15210eae1d586428e0b0c0c54346f984ea567a1a0c36f06821b2a375c331067643fc1a0417f82fe2c9a374d2d70685077e35781de8dab1b5470b46e79d2e1e5474e45098d5e14222bfc57f0b0601a21f3c3e713911a6683086991c4d046675181191bd91b9601c8041035d137601284dd1cf91b8e0068ca68d9746b4081c10316c118b675a927b096906d63f992cd23ee35b437281b483af18b40eb400f8f02003a355c25b0fa5168601685a083eb07540fa41178592045a2f2c2110d55170610985e4842b085439f81828973170425c43eb81661b2a17ac3eb05e90c5e18b801c8dc34b0497282b48ccf01840a445238a46199ca5746d99b161b6414b82a51b4d1b666cc829b1b85133e86484ce8ccf199c58046d7a1b2438426746d59c360a9470146d387d64562368c6d11ad235e41588d708da31b4415482b71b4d1b466e182ad1b3110a65958c01129610a45ea41d783ae359a366c6cd20090e8e1d196408d931b4436986c91bd91b4e15682b11be11b467098df50552389a366c2b71e551b2615b8e0c8d8b3a541588e728d53003459e428b8d52029c14546ab8152018401146a580a2446c7a446a385420f02340c681122d19f65bf8d130cfa492234fcd531aa21782342cda31b4a1782239c72d08e513862708d088bcb19642f246838b4a1e4c3ca94f927d10e163c083848c5f18bc845467f999e00345b343ab950a003451b43a386620e8c1d5467d9a2600345bf4631801a0baa317c5f32c6918ae2d9944523c2458a313d435216d188e2888cea8c4305046a3461faa62186e91e81e68ad7061c590450b801a15aa217c6fb085e142c67945c397fa2fe42858bfe89d72f9459586e1180107d627581f50361090601e82408b131a4c570416f82de008a290c0930b7203ee29480fa844b08948fb4509a4aa134a1a3c64b0cf902d600380b50fba48f41a38da90d5e07a42c494f2868f4ddc00340b58ff2001a037c6ad0525002e4dc8ca6800f17d43e38571041e170c0058047037e201c30d80070096010c80c87e9003a0d1c05a83e515fa34546758d010d7e142462a830d00dd142610d8005194d0d1e0df85c3003a001c025851f008640643f485090a422dec5c08b7716e642541a388d101ba22ac8a38b6d23762d9a30dc5b90aa5142630d8b910a122e1a30dc5190a162e0a003c5c30096002c003820f0a5e10aa2e1c1bf100e45049b691c48a432de405a8d088a3f50bc403444d8a421134389851e899b1274a1542d58a4e0b5225dc5f52a72088a0dfc531037e12ec0668146897714c410781bf097612841d381e3219239fa02cce1d028e052493780590a890e9e2988147019a0e9a25dc043007a05121d3ce1d2c8506fe2fa81bf074e002c07b80f50a62083c8648223252a184c32587330e6e170c14a43a78a62083c077854501d20e9c01141bf81d203bc298820f037e008c025842a837f14c426687330c9606fc0058226837f14c426687330d0203a4077820f0c06086c0118549037e50ac24e84bb0f91133607b80f50a6213346d482991402186cb3686f88c371a04ad145c38fba1be2266c0e901de1aac301933f041e008c2a2804b0999168631c846104c115ae0f88bf6884f33dc1c9d61717ed06c60d88ad1084e2bfa0fdc25d1ee906c636a84aa803b06c41c981fb003a2cc20fdc571072506c61c981b1072612ac05a801c836312ac05a81fb03622b421c9cb7d07262df405a84aa86bb00e4020835d1c4d12ae68884ab0ad60f6c688456b88023442275cd110957309c00ec01d043110162ee85d90156443c8f181ae87f30f9c6888b7d03e20dea1f3c37b003b007418a8404873b15ac0c2437b86f60e746138bff036300740d8439d801a) (q (ReplayFast.packedGroup 6 0x1ccc1c143879f4e0a947f6434985620a9476b42d785323c64021936d068e042a105cf1905325294a53864f0215053e14b8e08815f384c0d48fe280bf10041ed82991e32017c32794a5049a53d4198936f06c21d1436c80af0cd609e4a5087a9035e136c56980c70222082c16b82ed029e3f6c14b8fb285db3b7c14b8ee4829f031c08887e9039a053c5518ab50bfa360c2d28aab03161ddc3cc891905da1b541b98dfe85db00a40b4882d103601c403b843f00a2361446442d7a0663bfc8108f931c4e183c0148051296d082e06387a92942193ca528279049a53d4198936f06c2010c40182190f7e082c16b829b0e061c646c78fbf1f8a59a429784a285af3f647ee8f751dc621fc706420b85620a947b78fa31dae380443f8fa0815f0d2400f820b015e0a9c4018218854f055c0f582b1054a1c447d3415782ae1c641e64157a0b21c4c7f640af84160d2400f82a71e32017c14c94f50802193ca52936f0db204fc14284db015e0b5c17685310a4a086440087f70eba16ec1da8c25070e47fc0328156876b36fc3898d9a85db0a6436c8f1900be0a9c1a480af0086200c3df85350bfe59a2057c13f008602ba105c349054e3c6402f82990c9e529402186d90416560c04a82ed015f14bc96080d9015e02ac3df8f0b2cd2162c24742ed9e32017c14c94f50c9e529404a840100862e3c0a480d928ae018417681ab09224972105c3491e32017c14c94f506c2010c12183b504160184351420b9e32017c9b7829929ea193ca5282a706920ed413b84db25c2007c088824d06c20b5c8308fc31dfe408475e90511c4e082c014814f014e1034230804f10110b5e0f5880110062b4c10c82d70cda00c458243b585323c6432794a5050a01f478c829929ea0d8402182430d450d2615382991e32017c32794a526de031c976829925c23c6486380af0156035ca7a83610db20d24b1984ca8693200caac853c854f3c6402f82990ede53d20cfcff120c23af47c981350d55017e14c8f1900860a9c3c1801f00be03640cf9255249e0d1c866810b0ae22b4a0cfd631054d018e7f890610e1241a202fc783003e0a9c14c8f190086090c249805f24aa0d1ca76810b15a5017e15385f104863c643c182990086124c066801f00be1d7ca50807d0216153c569405f8f060f440a482a70be2090c78c82990086124c066801f0db21d7c1da8ad3100a226ca76854f06be017c0318061050a0d241e087a7033d0ed678c878304860a64200875f07a205241539161019a1b643c791ad0216103c212916506d615f414c86d9076a2e62212c21d06be05c42ad805f2b3617641e0440f9e320a9c2f884cb0b4e177c1e043d1854e17c41218f190f060a640218493019a007c262813b0ace53b42b68ad302e215fc3af82790217042c3b38425081e0a22153c40107b60f443c1801f0f0e47143b38f19053245b496082a705620a5c7e5854d1dbd1e1e3c1801f0f0e1e2e4008ad28f0f1e0c00f83d11e320a6408594a1100608648e2916d2582136c3c886b915922ac40f88b088f070a648e280d68ecf1e6c15882971fa51d96819827120c11d7e04c8f188eb7176c1d0954926a91016372840526024d1a3a6c0530e991d661af96528927124c00345a78be2169a3abc7110e3a3fc23a5d13f1e310d6eabe835b056e0ab47fa4743896609bc5ce473982de16cc1cc46a980860a5498044e78bfe139a311c00d16f1180628a86228bf3024495045ed99de01545fa45cd80a2118401685a100e60c0c4c98814846b014488d82348b3b106473e4557955a003457e43e980260fa484b422b8d520f84006822a82eb2df43f88b7a82df05d40b74551801a282225cc94715f912d6255863116f904ae09a812a893749143a1432f97fa14545fb42058d2e58da0acc9030c02090c102832f0026056498742a384f20a8a234d23916fd0e961d28bac8897315459e86a928d108ae5b3822b16a1062636581888833106415982af20d9106674f82b11d1d0dfe38c870d20d20aa47b341f583ea2ffa175d4f5053102de05b90b283db126c70e41438fe20baa005c1430fde002c5c04151802615240a895a082872dec005c1ed0286002c3ac41ed8fd21f0a0d6c5d30f81050e0a1800d10e5050e0f881430eb21fa43e28d08828706f43ac81ed0eae112c0f88afd096a1d143b18ca702ce11a4680814319d6106475a41438bfe329c0b384410286064c3c0914f246206b47cf41438bda152c1bf8ccf028607bc41d83ab0cf2024c2ab84150e7111a60f88759096a1d8c65381670eae112c0de8503092e0f1423444b583da07c457e84b50b3a33ac3ab844b0bda34542b781d501921ae425c8d0122b6190a0a1c1d508ce190c06e81428973125c35f8503122a492a0a1c0930a522acc39c8045028512d60f88d150fd207b457e875922fe333c3bc818b06fe16e43ab844b0bda15040de85fd03aa154445c88bf1072230c45384670872190c06e80c90d7212d46758093097217322a8c1ed03e22bf43ab844b0eb21fa468a917f199e1de40c585b90bda15040de85fd01921ae43ad8ca702ce3ad42a8874b03de33ac20a882f106a0eac46188a7012610e425c91a30bf214a4680475b8bda152c90491d90eb6057c2a881ef071e46cc1d5475ba21252841b7475783e21d643ab800b8ec6002a3abc7e923a9112e4e18cf685ab) (ReplayFast.packedGroup 6 0x12a400042b7ac1a3ae2143cf971f020ce41a88f7f1daa085619490888003195400086768427191c10a83bc8303084c279903708920412084c69304860a1ca538341036e010408487ad1ad63c6436880ad00460604b05902b094906060568693294e0d0415b86cb03020cea15bc0ad06d2060688994ed07722e62084c2870d26529c1a082430d0e0d1408485b1223e149c6db8f190d8602b4b1d911282130a1c34994a7068206dc15b8693050e529c78c8687015a1b441a28341008204241b483b9064e170439a8c25222504260db834102121dec0c042b7a2fe582a024c04924990a46111917d008e462a143c6870d260ad4111917d050e011c1b542878d0e1a4c8be8299064e17048e8872d0f85097607b8140849716cc9e18380847f342467f8501160d08668e9898c83cb099446f8f0e83bb128493741ab807202a42c24107a746041a0cec2cd03b62f020c2c61b131905fe0068fe703e20e94600417b860e2cf20b8c58125f90576262804527c104662a3829882031abc0e285e081ff217c5bc40db9b52253a05fc41909b902e61c688ae803b12742bb400b8016007204ccb8116ce0f3c595408b8fd2514202fc1db17fd00c602f8031011621f40378098811701bc045809981320ad2045c06f0062017c0568039027e1004ae086150d5a52743a5959d2762200c30e801f04321134ac587a90932022a037c40107b2100402f806f07ba02e4993872f017e200c27a40bf8802017c1ee83b70d5e51242ff87bf0bc102e602f8401006202e4037803d26da4dbc1db83db06c21abc12180bf0166015cac8945d004604f40ae859309e502fe20080310172528413b80db017e040415982b11d0e396c71b871301fd02fe02f80bf0061036e2008031017209dc037803d26da4dbc1eb805f06c202fcb0180db023239bc7358e571c7e0dcc0e68b4e8233046415d8f751fb23b8c1b9957482333fc47bc8fdb039e0dcc5a74101820204a415780631f264184b068ebc820338e472f8e9b1d2e0474384960c81ff0474b0640db81b626cc66e82bb1359036e4da899481033fd41598e8c80df200c20083d707ba017c1ed83b3006202e401e80810d5a01bc20986f12876198c330822706d620843e4817b0ba231cca08408181b600c405c94a108020f7400e844d00be0edc1ed80c7012e020429f853d068611aa06dc40100be00c405c80bf003e036c96287c90bea17cc96094110309036e03e801f29420f7400e83db076602fcb01803d04861854148822706d605c4216830308621e2c3ca81f70dfa404a05fd4a1264e037c4fc83db003e1ccc226821881731004018805f056a57041db82b5007202b43688d6b099a0362045c74b06d2034400f817e8063017c018808b017e022c01882870802017c01882b5015a0a4c312861d0c2a02e407f808b0da235ac1ee83d704fe196c12580db00ca11cc0a440b981fe007c05c808b00621d2c14387a906d20cec59340ff811600c415a8287080209fc1ec83d70cbe044c12540bfa07a1002045c08b017300c43a593b0811f08fc0a4408b8062017c200808f100202e40808031056a017c20095c10c3a1854364874301160adc1588f230df209741228f0d0d360e0ca4a40b98d92286c3a1808b056e0ac479181a904ba176c78683830231023e15a801f0dca1292045c08b04ca3d0a045cfe304d23cba018c05f080203fc018801f017e050405c814b016636a417392c507b60f741eb86150c3a18940d5819d0e5a562c3c685c70362115404580850a52120c11380a32c62023a0cec0ff0062100402f80bf02820f6c05992c50c2a06ac173819d01161a5c11141ab850a1bdc080419d8356434c01880bf0296201429a840102820f5c1ed801f0f4e1eb43d4839d008e067479f84e68357100402f8031017e050405992c50c3a18541ed82e7029603fc29785310a4a530c1118801216902fe20083d901fe100402f95c10c2a010c1118285044e1ab401883b707b60f7440088032c62171c0429417003e13340d58219011f10b4181808f1b5900c602f80df006102e6b0181a907a203f2018d4eb03ca100402f88010fee200c05f8dcb07ce05ec018863d01664b141ed85c70dd2031a018c031146a077418180b882f7150c2f980c08063108c0188a6d06061b040bd43d183520ed405783cd855e377a1dac2b10576376a07ec0fd1bb9079607f8401050a1bdc1ed8a3281ff100402f838301fe05040f240ff80be100417094a904f203fa0f2c05f08020f6c1d980c7035e4dbc0f2864b29de09e440741e58802017c05f82e107b6031c7cf80c10bea079205fc57d0c06163c05f41e581fe017c2008383028207941da844d0e660f9a1dac0ff00be10041c1863d0282580c17086af03ca1fa431087fd100a360c1ed83b5258a1874125806709f614dc38a92d70eb50ed600880090496111c30985370e2a089c3ad81af29ce43bc9b2438387ae135207fc05f08020b84ae0861d076e0f5c12584d501fe15ec2be8113076a052207fc05f08020b841eb84d52b82187412583db076e52a40f28399070603fc2c3858d076b3094a0b40ff80be10040f282e107b60f5c26a95c10c3a092ca5483990706019c05680ff00ca004c30a931907ba0edc12686af282e037c25384c7098a044429885670432582c2168303011e3674342869f0bd622621c1c149089a))))) (q (q (q (ReplayFast.packedGroup 6 0x4184399827328ca0b9419c8fc281eb1beca3882bd0676060203ec81d10d60c4a033c06500b601cc01482f10e660c1c95b94a71e310196000905100b6389c014853300fa186483084611fe209cc0188c4c80c30004828805b1c4e01cc0308ebd068601f430c90610e560b7c7f8400180b6389c07a90611fe209cc11a8073005200040888dc31b8e40cc0ad801100ce01940c881711ea20ca478c4171a1a64b040b890f4832340cc11a805b1c4e01cc10880290a6657d430c803103e652e20adc04502b6524c12487330c2614cc219415b808a08448648f19015a008c1f181b7102249ccab382ab214a14cc2d7855f0e960c840ad83a30e6619a40c840f580b6389c039802904aa1a4430c87e91fe20d14a38903304de0dac07a803105710dae02d807d02910d4601180ad04150d1603e834380b6199c039433b84de40ca183c299256e051202dc07300b600a41838533027e01f430c82b5006200f4ab982b7066e41ac31382890cf90c1e18387330676528415a433b860e1ccc00080dba942036a183c07300b600a4a32949305ca0a6478c80430da6087a140c271206508d601490c9056901ce7c9823520c201cc7138ff105023af409c813d0b960a62140c6fb0222583211acf9300e6389c00082351e32567415a42359f2601cca508e26822b095c81940739b7200a4000811500e6113c11a905121a60ad4130c6e124e646fa12ac00121a652ec15a42358df604442d0845d20c201f482d4115805a00ac82890c91ea101ce02880290df60444039881f119e045483085a104aa098411a90511ea218dc025906b299644aa08ac1110c321c9c83486a51fe100a6014811481b7567478c4029850200a4830407d8e5a1862014c07d1c4e00a414c8ff1000219ac142833b1d7a0514299861921a6036c183433b9b52135439991330a56158a03ec02905323fc437d811104ee09f47c990612c1a3af46d4813d0e6500a67f886fb02220a0483080291c4e04e413b8ebd2c1a3e4a014c28120c21bec088802920a2168419d8f9280530a0400086fb0222434c22785331a7e1ccc03e90611fe20934b068f93218a3f0c19c82c300520c4c77f886926de23a4085860886770a048308ff1067604ec30c8ebd0e560b7a19dc02d050241842308ff1049a1bec08887370e6643147e1833900fb01f475e433985860602140c2791f2652847138ff1049a1bec08888c720d21c9c30c41158502418478c82b5015a3fc4000959d01b204547138283008a3af48628307a0a20b7e3b5906885033c6415a8f511fe2093400086fb02221a2c34a92a920a200dcace8e27022a3af430c87270e5a41a482d82d108ba060618994471e69045615a8f19050201f6000807d0532045478c407d9fe2093400086fb022236a4834807d1f26231c713959d027a0ad413e85ca80fb01f426a913305ad01f66d490691fe2093437d81110122389c4638f9309aa44cc3f482a70002060433e805500f9060604885892382135203ec0b3054e2fdc59580c91d12444c96740018222370c6e38531113a186482d80011ea201f4713830705be033c1538f1906521c9c19c86930d2a19f402a8bfd17ea1174283905117f2132426081810b7a040219cc0011ea201f47138ff104ca0a9ca1f8307800201f46e18306865300ac82d86fb20c21ccc231863b04c243147c943078a623c640a480f50d5e53ca03ec53100fa0b7c500824300b10b7e00082b480fb01f40008f511fe20a9ca1f8263096501f6000809100fa090c15a85451402387416b4001837e129c08882df1c4e000486490512be6529c16b906103421a6444c400185be389c0df853120b618642538111049a3fc418382d703420004194905108ba226403b9061102a1c9c13c90db20d23d247c94329819a0c9e10792cf21de4a3c1af8862860f0b7c30c8531053257cc06d804b24aa1ccc603963124990b7e0df82df01220b5a16fd4a120c2186401881bf041e14c482d889d0dae43242679051019a280422d82d7037647cc5fa8573269e33ba000c1a10a62129c08892550bf21b5c82895f31c4e093444c800085af0a9c4c642cd84ae0dd473242b7807a1b3413b861304450a9e018861881030204835419787e60eec0cb40c78aba031a143c031081508560dd8148833f1da464382ff18ad01be6d4814880031ca47f7806f00021ca48308fef0536037c7e0406f8e5241847f7829b1f82037c02182270c2a1ca4830829b1f8202b414982bd29ea495410f8111027604fc91e8ebb00de1ae4381871720c6419c17490c500620b7c0ed91c517ed01be92a904f1c4a00b402782bd049a08cc81840018086089c30b86150e52087ca7a820f00024194830829b02ae3f040c480ad052637bc011903106720d4480f82151df9000692a87290086087c088800100de0a1c82d871d08b60a9c71381391dc2067a153c24d05ae40cc0d491ee850f49540378043043e093439494f5054e0a6c7df84a9050e381408584b0850f010c113863302723b8475582d711ce3dc2037d05105363ef2000c043044e18cc30a92550e52087ca7a820f015a0a4c15e8def004601bc09c8ee100024154826902d1d6e3e3438e87950e9901be0a4808f091a0d4c6d482e7089a33b403784068003010c11386330c2e087c126872929ea044409c8ee10002067c82d400182ae062414382b708b6) (ReplayFast.packedGroup 6 0x3c6200fc00320d23fc412180271d7a007c7a88f19056a0124386870b00c6416c836813f0062389c132805f00c23e4c170904903b62eb4891931304a1018600f8f51056a000c8348ff100921c3482d813f1c4e00ac088807280bf007c7a880030092018c15a90691fe21c3482d85d720a2191409f8e2704ca009c75e804f022209fc7a8802b046e40cc0d48071102e212410391ed11f60d349358efe8093007c0248f5100a6389c01580271d7a013c1268ff1000641a4168811100bd014e78c82b5015a090c0138001012213bc30c8e1d006207d2024c01f1ea2000c8348ff1004e3af4000804920c2099c029905b09b2319c85784f718be318c28784aa80a73d447f88267000641a415a80271d7a0b44088813f00c10126024805280c3389c027802b00bf08cc8194053800218640188c568093007c78c8f511fe2009c75e8001049e09947c98e2705c251ec82491230c3200c402f401f9fe2007c7c98115006b009c75e80531fe2000c834945510b2207401a870d00c60184a5394a10091018682d811104fa40cc71380490bae414401694528093009c0a04035804e3af4001906928aa436c4338ff105a20444189401f8002019c05180350092317c23a906100c2389c71a801f18ad018623090c920a10126024802708a500d6024806701460a64170806104f200d2030c027000642bc14c8ebd20d2000463384d920b614bc0308e190c41028e7f8800320d200046e18dc70e16018c83682a304f2192c23a85b50f521e9c148890a80cf000c8348ff100020934051870d00c6416c23a848500cd028e1268ff10002028c23a87648147012414c82e11fe20184033c33b1c4d01861218027000200f40498251080207d2024cff10efe418414080030efe018c83080271d7a3fc483482d10002044402480611c4e1dac82890d32192131411b905b2066003e5778463001d0186000813f04ee416c62f90c908b64142024c0030efe018c83090691fe2009c75e8001215e00d48648c6720a213643b5905b027e389a01ac44f0006018c83080271d7a3fc483482d10002044404a82371c4e40cc577800f801e0e848fa8312801f43cc30440038002370c6e380031f2600d402480d5054609e417288f30532010c94686190b6a370c6e387a90f4e003c4854049a0c200d40018f930cca3fc40138ebd0002012414c8061027e1b347f0905b0c32448c177871d0062017c8244061806a00040018f9300920a6402180271d7a3f0c0538ff10586090c0888dc11b8a389c0a4804f04e6018403382ef209209440ed80e3104a209c41188191086219c189871b20da00c45fc8bad046e40cc5f281a906ee0de403b82010406119422c85e908a1019e7f880350002000c7c980491f86389c013814900c20a6402182431d7a1bd430c80310fba4124128819c80c309cc0138ebd009e029c161811109ae14a429280e521a620948288819005a2e32024c66505ca42b49938fe12b4d00d60018f930d1a3c62001c0491fe2000c12c824f1c4e52847a840038092009c75e80010006389ca508f19056a4c9c09f923d05d2416c30c90490062076c5ff8bad012a2fd428c8bfc800701240138ebd00a6044403581490282175c828802d000602ec03840038092009c03581490282175c82886591d7a3fc416480530002044440a88231116000c78c86c3264e0ba482481db07aa039c3e584d70ddd000e0138ebd00a63fc4164881521b608bc1b8881b1106205c449806b0452000439494a7066240cc0d4837300060ec48108eff0f1e435485a803520d5000e198864b04b2009c75e82c900a600049b7835f20d640841b9822f10a6215c42c886f1106207418d83ad00061e3c78e8f348093418402482991e32018409f8e271fe2418412d8229022217348288285219101867f880271d7a044403340499fe2009c75e9061022201247138061027e019e355905a80c33fc40138ebd1e76216441482c900a600040888e89014a045c07184d703b6412417486f50fba1862024c06b1fe2009c0a08149015a096c08885cd20a2131493f4027809204ec14c8da9009204f4713813b1d12009c14c82b51fe200040888dc31b8e41a4033806300c23e4c039c0bb00b5018617180d480b7096402882cb10a1012603086190062416c7f88243000212d4386875720d2418432c864900b61a741f280ed01e603dc16b92cf02de012202dc06120b6000430c8031096a1d5c8308ff10e1a41a41218dc31b8e120423f814b00b601cc26088070fb250ac05183de80b7018482d80010c3200c425a875720c212040a58001006212d43ab90610c92011498487c90272389c0228031048600043df88112ace3bfc2d781a300b60b5c12581b280c3018482d80670eae41847f8870d20d2196430c80310fd2090c0008dc300e6434433e805501d203dc97782990d523c62074c5c3065e39fcaac40739fe21a5c17890331f26095c2254061a0b6019c3ab90611fe21c3483490510c3200c43f482430002370c6e384f107ca03cc07b82d700c21eb43d38597031a1804215965f19ed018603085ec80cf18640008065806212d2030c00108ba116c713906102721a8413e82b480b703bc07b80e9094215e430840298c6212aa000cff100b6389c000905100ca416c22e8061005a01cc014811100ce3af407a8e2720a2416c22e802d0df6)) (q (ReplayFast.packedGroup 6 0x1644074930b0c5a1d140af8163035a2bf4a18910481d30a1c0718309039e2272073c28719ee038c18485ef0956344c675866d0b52180468084970876039c684838f0ea1039e14380e3061222743f480e5a32e0f1465340e381a6139414380d30432034c96687e90b7202ec6b692cd2c0a1bcc0ec91b50efa367c0ac96330f8d03562858b7481a70a1c00540bb848606d2058c2870969029e143898c814b12bc15d82b31fd5020674e8e7b05620202029c0a51062014c7b540a5804a014c80840a383fe12aa024c319009207ac13a806280fb0cac19a852703ad01ce15782b30001018603080011dba0a6c77140679f6e0a6c7ee406380c6053c7094063854a0ac4700406186920bb202fc3b51c25015e3ca805680b7016c02f80b11d09017e15d86c480b7000480282af1d29012602482a5052e3f8a02bce87056610c2029c2b1053d01267d182b11f7100ee675800d16e500de0068d00806b079c202864280674e8c10885e504a100c632182f713bd00be68f8182804f1b8c5b0401f864a06ea007c05707fa532414c4003864a0692000c619006200cc7f8800f000641a40008da91e31000600190691b52007c000800320d21864395938d053213147308f9301523fc417990491f860b0427484a70486009c19e8e27020e06aa013c01f000641a47f885e7025e389a00fc60d1fe1003e08e8ebc800700ec01780011fe200d400182d1058a0b3c3828ebd1f860e0c8244003806a009c82d8ff10e1a00bc00f80030d7a00040078036806b00bc013905b003e000c35e80010e661cd4a508279294e389c8648e89193a049c828400f804e416c386802f003e000c0008a6704ee09e411b8e272066003c830402f804e416c00f8f931fe21c3401d802f118e389a017cf9300763fc4165802720b61c3400186bd000200f4a5090610e6640cc537803f209200d40178ebc806b00d41738298807f0b2c1664035806a000a01dcff1004e183201bca5f1cce29ba013c027050e389c7f8812f006700041d54027854e000c0138299006600d6000803d260100ce0138003007a3fc400f800100663e4c13b85392a861e140d0844f08fa418481990510c72516c4758883056e3b84105837106620eba019cebd1fe23f0c00f86571e82214c42e828a804f000c7f894a120c2194c013827720663e4c019906b202e239486d82c71f5641241d990208067000c01e94a120c240cc13b8f930596194c9b7936d1dfe0cc41b090211b220dcc429886f041900be0018f3b10a6216c43788cf202e41ac9b7936d1dfe0cc41b0902106e60832013cff1004e04a408e8e8914023af2013c01f0002298200fcff10006007c713903304e25284830401f86763fc2001cf51003e009c01780031c4e015c15a824d0f7a106c830402f803e0ad478c8ff1000200bc1718f931402389c09788c70e1641b4018874e805f3d44000801f004e0ad49d09051006e3c647f88dc31b8e044cac081c32266309426a92a704123e4c1ae8e27025e016a013cf512066009c1318ff0804f007c0138e272066014c02b8f51000200bc77f824300663c6401a803b06b2081c835864520a21204a14803f25461564082818d036500ee0138e27003e21047c980b31ea23bfc019805320b60004423884b21b620b442182d920920b9cab69591007606ac15a403b83aa3bfc0a68169001a080c09a8ff0806b3c647a8802f1dfe00cc00f80271c4e40cc029805720b61af40009061211a18ec32990f90312212c427836f105a233c33b844f08b6414401f864d086a4a8c082854b034205340b5402fa06600d48308049108e3c640138e270076007c0298057108204147c9814d02aa40841b98ff10462214c017886f0c15012601a9061004e389c00f903300a6416c86d8f1910823e4c02481890e1a3fc2024c03b2066007c024836320423eac7f8404980ae090c1c58048806b007c0138e272066014c82d8f510cd618ec3298707005e213c46786750cee0a2401a906a805f3d44103802f14023a22029c0571ea223ec1a682431dfe00ec0aa8049820a06ac7254035889e116cb289050804f3fc400f8f190002009c7c9888d22661352013c01f056a3d44132905b026600ac00086a508ba41440229300803f3d447f8801f1c4e00ac13280271fe23af405d905b0e1a046c02782d100fa01c2013cebd1fe2007c713811b1ea20994015804f056a3c640568001004e068403888171092057482890330c8a081c1a692971dfd009e75e8ff1003e389c08d80010176176a00fc2b500720004252400384d240ca000c0490002009c13f8027003e012400190691fe2014c09f870d20b5009e024824d000200d47c9401f80023e4c024824d00c10006143805f003e009c75e8ff1000641a41688001190d017e0138ebd00be389c0278049049a007c7f8800320d20b4412181110e1a1c2c031905b20da09e47a88f19056a40cc01580ad0bae00c482881a90c8a2b7c03892cf102e1ce44248207066213b447d405f8092000c13d827700c6014a024c01f004e3af47f8800320d20b44000804920c2018c1408c3880933fc40248f93022a017c713801f004e3af47f8800320d20b440008c390e1a416c09f8061806a0ad202fc0271d7a007c7f8800320d20b44000825918721c2c8368031033d012600f80011b86371c32f824701a6035400886150526) (q (ReplayFast.packedGroup 6 0x4b24237404d850e2cac5fe8643131a03547f381030fd2013425a80eb065e054404c8be5007647048a786710b4607e4035815f11aa49d490a8bfb08de1054a17404d850e2cac08187e9049a17a43ff87f501ca05fc601877526ba2fec2f9804d23ce19ac339809b0075013614389870a02143c5fc803b2482024c02687272486117a075c2871656040c25a832f01d50266143864301322632075c287096a1fa41268b2b17fa17a44c680e502fe201c337962f08520e445f240a1850e263432180930b6e09345fe87e925ee2f94043960f096a0cbc575409b8a662d1204cc287013202845954099850e024c8e0809902a2333a04cc28701264704006815117c9008614385e9001a1fa435c80c9004204cc0a8830d17ca2c740c991b30075008614387e901224b3c95e815f0d7600ec0fc927511a62fec45195bf285d00161438091013616e4a8892cf01aa1ffc25a817b0fe61fa40508169000a2dec04c8b670ef2049c4689147051a03ac3ea8b7716a21af407c909f22260502002c2870fe605a4967815f01aa1ffc25a817b0fd207c40b88d0124fa00ec14386b9000a032431680210ad234220b8c5ef092e0a344508a3c82d30a1ca274151850e1fcc050815129060a1c06a81510bde0dc43ff84b502f61fcc3f480a102e20f2416983cf03022fe424b86bf061a05a4390418187761fa4290803b0ce207e446b89050e4905ee14386010a2a140c4ef85211a0105c6143877901aa05442f787ff096a1fa40b884970d7e1f544928175914628f20b8c28702a202840b88bf903e234020b8c2870ef203540a887ff096a1fa41218521007619c435c80c912021c920a8c28706e21ffc25a87f30fd2028406a896516f62e0459580990a2a1de409388d111ae0a344828b770a4200ec3388724824f0a1c28a89650fd24fb40fc856f00763a642908b7681430a1c06a955f0c5219fc09981270486009c05083970ffe0fe414386292abe063c30185b90b7e10dc16e91fb22a60fc40a8860104563e12093c2430929028614386292abe063c06a85b90206028404992130886002c069817b04560f0c7be40a1850e2dec314867f007615745c080a100162df40fc88d11156451c5b680eb0f6d0286143855d17022dec01d850f048618a4aaf818f0b724b4c08b81952b1e2de411580a107862ddc20b8f9b0d8e12dcaee945e81ab0a1c06a8cf68207049c143810282d70a1c3f4919709bd05a64548a3c82c74be401d415b85923e5202bc00100ae580a0accea505b63c420a7c38f082e188a01bc287006e2dda0a6c2870aad050e0e183f5248e041201dc287028600eca3f4143850e33aa099c287089504a67f68e0d08ba3faa05cc4611d0d02861438c85001a2d4201ec039007a0ad2036c06d089e180c0998d991c1a04a4050819b0f0216e47ee80b904d600f47924133889e19ac12d826704e23cf418c86b11f0104a63018d991c1a02842dc818f1fba097c2828f7480770a1c01d411b850e061208bd1cd022e0ad4365811b024f0f14012411b850e046c34894bb0cd6049c08b86cb167a2dd45b980d7042e014c44e92d316f258d420b8ecd0b8a0d5c47641278d26046e12183050e61045e12187c30a7653da08acec505623b42083d0571c56117482f4105850e079a07dc2870806145c3f040499c1a04447f780010e663fcc299813b21a63ab47f5804f005a118402493930e9103be15a80ef053103d614380f519ee03ec1c940f5856a129c07a40fb856a06fc07980f5895a02949e5805a81e70a1c5ba800d19ed03be0a594a10b9503b614387e9078a1ffc23440e9852603a415a91c522260d02074c7ff274d039e143965e81c70a1c1f240d3850e187a063c2870ae5007614c800b003a02fa05dc2871b69007614382b5003a43243278221053a17d43b184d3100e1664357401d803a0a62045c2870c85007614380d301761abc00e8d7301161dbc10d864f053a1d8c403872f09a613442f0843508f20a84a848399018d034e3df808a81770a1c045801d053a1d8c2cc88068117002c05f401d853200742f88fb503a614242c182870475007600580bf24aa0a642fa850926da00f4327829d003a134c0458771066a060a045c2870eaa1cfc40383f31715002e44f82870016038c05d8d1301da0a1c07180bb1a26002c67b84ab0fd23404a1e828701160f245bd8bfd037a034c6429299031642c466740d38fd2581205dc28701c619f4143800b048602ec06985b5044902ee143800b01a603a418485b501760a1c00580e90612022c1e48b7d16ea2d4407386bd01a61fa45bb943d050e1df459580e12a6a22d44c6886521622a0c5b393f3167903b606985b5017503a60f880e90fd25334143800d113a0f145ea40e9850e038c33e40e7850e038c00587e9259619f2071c28702ea038c3f8802881c70a1c00587e90ff20a1c44e8175039233dc25589df0016034c3f48bfd131a190c2db809325ee333c0c580e3190a0f2c94c80fb1a01038e1438197258637dc9ac91b081a70a1c07180d3061200340a1828701c619f2072c2870cf9034e14380e3113a1fa418480e5050e12ac0718d1319d619b43f4958f071e034c07387170f8640048608ffc81cf0a1c6848cf701c60c24255889d01920a1c6758cf7039a18b2069c2871a121fa407380e3061212ac67b860119d6034c35e86ff0fbe) (ReplayFast.packedGroup 6 0x1c4c096407f800204cc18c813f02ad00ce0588133000200cc03f80db0f5a07a40fd8253014e4704815948483f723cc23a81fb0e0638a412c8f9483d304cc05391c125ae5214a53825281b701fc01981330fd2039402a80db0f92441c32f80210976094a06dc0550bea0082044c5b7014d01fe019807f00661ea405380b10266090ca50830d01b60d6c2598f25019a0d3c00f820480ff1a8402ec093014d00ce019959901ca1a8402e8039027201fc70e835080bb529c019813300ba160c08482530cbe0fec8839615242e078a02ec133011207a42ca805d04a507a609980890066255c78c8253256e01740f483890fb6196a044cd711aae09946cc405d8c06242c0cd9123152900ce12187a70f5a180c01981391c3a528406d86d100ba1512019c7a90f5a4ae4a5381331e32094c37592b70cbe0fa401990fd1bce0222019c36f06d201041d98032844311847f541319fda04c4706421b826a04bc7114219823a3ae210bcfed1fde116c7f542158e061bf47f742119bf63e342308f90841b12341a9803a838338740e0420b88ba00ea104c04304461db43e44179a266022a0a1c1430115058e27e851102c50546058815102f200340f8966d004106267de8fbf08ba116c7028fc129423c620bcc789016205e401d855d0156031c3f4966d119a1f7c71980d516f21af436d817082f344ccb0d80a682a316942fb80b10aba029cb36802101aa07c40a88777031605e401d966d2c1d05e64668b790fea05e445c96711aed05e64668b790a82230c8cf843902e205e42e983fe80371b7cb3688cd040e47740c4933b12a24bd400d829c825704ac02d4031850e00c2103c287047d08161438fe684070a1c28f4027850e009a100c287065d07fe143820483f30a1c11541f5850e12e20f9c287084d079e143961683c30a1c47640c5850e03120edc2870755076614384e083af0a1c5b041d3850e148a0e5c28728d507261438bf6837b0a1c26f41b5850e10ba0d9c287061506b61438cf6834b0a1c1ca419f850e300a0cec287290d05861438160810f0a1c0434197850e35820cac2872915064e14394c083230a1c1f0418d850e0e3a087c287021d061614389b083030a1ca4f4055850e01520bfc287296905ee1438d7282ef0a1c8544175850e25920b8c28716ed059e1438d0082a70a1c5bd4151850e2d9a0a7c28716e9049e1438aac82170a1c6534109850e201a081c28718fd03ae1438c8481a30a1c5a840ab850e2caa050c28717f9023e1438ac4810b0a1c66740699bd60a0c099404b82a6582a01ac085006a36cc15a852d24aa19440259631086900d604280350386029a01ac085006a023c09980a11e32090c0558da900d102ae0508085098a00d404782430baa01141c08f190bb2177439980d10272071423684570c3a473495e88f880d3175402283811e3202ac2ec86c3218a071415081bb1bd601a48d5810905aa4932068c085098a00d412180ab038a0852047c287010a00d405080ab098a011412185d5011e26341d381e10529023e78c8045070202440478695249a15e42d987c92ca24bca050c0850156011405081bf050e432492a898d01220c9a050c0ab01a1026614380a0810b0a1c0758099098602146b984bd0bc1026604c80ef050e190c04c80eb24aa012c1078103238a5084b18936f093e433c25095d30209040e86480eb81320ad2050d36f0e45026e08580e4806b0a1c26480348133026436880858a8602148674099850e13042648d730bc101361438761299a035c15a94f709c6079a014c28701e6053c01d4021850e03544c6864317fa2cac04c8fe7020601343f48133013600ec2d181f911aa23840508bfb0b6617cca888be5004200a43ff80e525fe1d14509862a804317cc2d981030fd200ec0fc88d50a1e0084a0e80e4804300ec2878021020502860b3927481370a1c321898d013201340998b2b01aa040c3f48fe726822f9404d8029019213ac0508bfa8193024496792bd0d75028614385f317fa03941cd87772b9a503204dc287268216dc048898724c214cc6fc84eb171e11148f4816f17f502661438b2b17fa190c4c680d501d602840998099024e054404d82870a66024c2db86050a022fe42208ab3091605cc02283bf01923a3a0a8c2870ad22632093c28701d62cac014832f0135028614380eb16562ff4321898d01aa0c74afc874712962acc2cd85c3014103ae1438bfd0c86263406a803b01d60394093813301224b3c18e92bd02be252c93a87e900161fb460189231c662fe2075c0eb2302002a075c287131a05dc06a8bfd0076143c595864301d646040144127850e26342b4828700760394339824d01aa2ff42878b2b0c8626344a5810f06fa2fe409380eb24ea00a40e581cd0a563a1482c94bb2099049e143810f1296039406a8bfd0076143c59586430fd2002c44e87ed0a56073460191372b1e4cec719806b0e7a41d204dc28717fa26342b4894b0b362cac2f4864301aa16dc04992f717ca02840998099024e03941cf877702a2002c44e809b039a19acb38879e82a30a1c04985b725ee2f942cd909511aa2384b1e9205005219ac04d4127a57a482a050c2870bd257e43a38ab30052002c5fc93e9092e05d44694099850e2cac5fe85e90132028407240eb850e252c84a88d5242a166c01d810f24ea057c96781330ce2)))) (q (q (ReplayFast.packedGroup 6 0x47c0338e0d014e06a405a810c8033027c2eb8049000202c435c8041010e006406c807f02fa493ca958203232d021e04f8049098e009405180a680ff043406c80ad09b50106000809f0086033c02086c9021a1c7c0d182ad1dc5012604f813b0002090c01287e9001e012429785b7019254cc00c80b101ca1ae402a81c9010e01042a94049813e0004012803b0092027403f84c50162032c05590c5023d01fe01280490076000404f80b100fa505c869811f0195012604f85d70486003c02486d11ad63c6405682fb019e131c25f83810bc206e42e391c505264304a6e823880fb3c64000809f048a02ac3878713218a02747fb407b8dca0362038c6c9000203740944049806602c404f87290662003c13c8033007e012409d824d0222000435b86b900f63fac7568f751fba00b402781a900e2205440b881b21b6224c4419455083e3fcc251878f0f520ebca8c837306be3f6203dc64b013e1ca401980010e0601ec0339035094617043d487a71acd01ee04f800f006601240d480010e060a6c04f87290662003c13c803300920934088807b1f7a3f147b8802d09460144038878f06c901ee18180010d72027c0078033007e04ec3f480ad00f60a4c08185c70f52471203dc0ad04f2192c394804304860a3c0ee807d216a058432e81af02da0364a9085448093027c00082431c1a1b2414d87290c9638140588703009238a201fc03300760004094803f1c461c64058403f800200ec09482ad007e036c210403f813e00ec0008129053600fc019800f04861ca4325807b009200e203dc0330161012625193270d5a01f201fcfbd08ba3efa019c6fb0076027c007824d022200040198531041a04a439382ad053606240248df11c5209e40df8e1700f637ec165803f1c3e0b9c03f404980020ab401d824d022202a4126811120a63d2c13c88c71f1900ce37d803b013e003c1268111000200cc396872702520ab414d8189009202e482690531e961a9c13c902d1f1a0b2c53c803f1e0a13fc28390451d6e0b9c64740b9849a02a622e802d20ba108413c902f1f1e0144165823280930ab4a0b8df0806700ec04f8001041a032c39582ad009200ca04fc0a90002027c0908131007603f444e80bf026a57cc07a872d01723a0a09ac135003a471209ac001015202c435c80fd026214d40d2806d01ee04b207ccda925f203e435741318152052c05485330162000435c80a90a6614bc04f9603035204340d291fb025b079c0e4412180020a64054812101fa14cc23d80b1015636a40364121856a434c86785f1006a4954054801d203a029c003c55d000d03f60a580a983b603f409780a903b5047e14d87131f8102ae10a8ff30e26418a024d4170002012414d80ab1c09032e70682211fdd02ae7e084611f7902a60918e6e813f38341598ddc813b0a14007407b9bf638a471188551bc501b60a0863d03b500e601c87190e023fca01ccfed0e064172018c03100722e74706403984de098c6f840319c2e3cf41328fdc801f003c04f8031048604cc055803900da04e409f807b010e01fc04e80a90e4e519409094a9057d02a63998ff31d7e51c40ad409d8d7a1ccca3894a719ba056412782d11d4d021e0c781c080ff072c068406d82660c64018800f0266529c78c826d0e5a032a01cc00f026602ac121809f000200e4a53821f219201b409f80930076085c14d8189015a007a036c1330072529c18c4039801e04cc05580311e3202b406c85310072032c0188133001e02ac78c80ad01b214c401c809f0486071c3f481390376024c25981b70f52191c07294fb00aa0bd404340399e32048435a873280671b2412284611e95003e04f808b031e180c05480390266076c01882430022469403681ab1e2a20349d185b70a5a00cc03f87270d224d7c23b92650b56003c3ed83f72c4e471203fd059026a3fba019c80d0a5a19ac39982f100fe00ca036c18f0266076c0e080830076047c396809d00da19cc072411f823e08647f6411f826a047c75640a983b600c4054872d023902a618c81328023004405481c0813f027c082411d843604c206ec421055a036e22e8f4a813f04cc055809e8197094c95b8148815700c401e804304da094c78c872d256e591a04fc0ab019654cc121803101b24a040568f190db2529c111817b0c26029c0e085830b2616540cd8741013e04fc299872b00760be40fc8210813f2e3c244809e8197432402292571e3102ae0188105019a033c29880a7006a39fc0df813304863c6425081e31402032c129409d9fde047475d407f84e2097c7ba4033a0623f7412d8f80806301fc0198105011600c40c7809d0372428a04ec18f013a4d1c2ea80a38aba061204ec0390c0602a40d58f15101a4e8c23b84870dda05dc2d5407f826600cc0ed80a30622000403f8039020a02ac0fe81ef014200c40c7809d010607040d593a302ae3fbc17986fd1fe5027601981db000204cc051807f020a02ac0f781fd0142180c01c809c81570004099803303b6028c03f803906221fa406d80ab0c06054c28e80dd013b00ec04e855d101a19c408493471b7a16e4116921681bb063c0ba803900d602f404181c101ba02a469081371056235c84a8b7902de447206dc03303aa022a051c0a303620c541bd407f83b60c441e98fef0dfa036c1788ff2806702c4019807e81b7) (ReplayFast.packedGroup 6 0xb67388e9305623a0a014c00b01ca17cc00b805b0a6600242fa802900aa043a00bc009017e076c2f985f50f7e0ad402d810501024b0402b853f00de01c400b8133005a1214041949d1cea184c736879504be039472b8385049100b62db92b322fa192cafb8222802f39c473785b7089e068412680971bb64acc01682791cda06bc00b8e5706960d7c0288e6b00ea0dcc199407183660ac404b801880df39dc18783f880af1efc040800b0e5a039402b86e71d01015e03782b100ad01be73a87951cd901ae1c38fcc80cf002493a867b02be1d1400d404d8aa215d200dc5f30bea0ad4960816480171ffc00587630012014ca7a80be80171ffc3e140098fd2006c3e2800b228a0024026889d0f8653343b095670d9600eca7a83c500962de420b814e8013002c00d87e90f86533414c82b5022e500cb0f869300120464149404d8016006c03392d30fd2045c36581db113a0f148a280d701a203145bc814f009a0c0401d958f082e39c2033c00b2302006e00d8195113a073c03387e902d607648a2819700de059c03581db011604140bc80d70186034c0c7803b032616dc9ab83010786064472b406b8036019c037816700d622740ca81cd00161fa40b581d901ca45140cb89230076583c941853303ea046c2fd83a903260bfc7ef406f803606f40358195113a073c033800b0fd205ac121914500de17142958199014e583cac7818d0d9e3a447fd817f282e0d9a037c01b037a065444e81cf039a090c3f4914503b6022c08280d701a6070c9a383250326172418081731c7d01ae00d81bd0fd21b3c3e184fd0036090c005816b26761d7439a8ed30e6e060c2e081250d85019e00d80e500d6065200dc00b0df603940378151001656c437d806f0aba476c3f4914502a606b4050808501d61ddc0c583cb00ce1af436f816701c2119c41d883f0cf222c400d938880cf002c46685750fd21cd43e1852b0a661d14033816680df002c5ab808a80d71fb40068169033d019e4a2803a80474d3c2dc902b0045016670e80a6808b02c400580550401007e15a80450d923c6405691e3140227e4ace824300b2007c05340399e320ad405680d7252e17c401c404580d6006415a963100e2011401d806700961184122806f0eba1d8c2e384090d4101be78c82b5015a01ba033c26125c24712022c0711e320ad405696310da2090c0bd8079082a011425280d9016214bc2fa9145238a130421094dd0fd21d143b194f301ca019c2cc93270526029c07f837f089a1f9cac5859f087a1dcc607879902be1552033cf19056a02b406c91c50ec645143f4806680f301c403580791e320ad4056911306de002c02986d10ec61efc0728109018e23d40104079856a1b440bd91c50eda1d7403c84bf0a5e53cc04540799e3245142fa86d1048639fc265848d099a158435786590ad60612038cf1900d600641218071006a45148e2804b0eda1d7403e803b0d6614b403c82fd0d5d01f6230845d048a1cb421040719e320ad4056963100d6006406b80d9008a012c03885330a5600ec23082450e5a1f0c3a2818d0052078403bc1f1004101c60358019056a3c6405680d9008a012c889836d01ae090c210845d00760c7c9ba848d08220a3c43891eb026601ac053915703a607942b2406fa38a444c1b740678212014a027c2430e5a1044105842080973ca41588f2905523d6a01fc46308b638b41528e068067164c2c190c9062d000e04680028063048c0ed402b836a06b42818166804b010c5c780d8803300640ed83d3013e009402180192601009600c81db0d9204bc78c809f007e43147f98033003205747f58f25015a1b246b586d10002035c8b59297098e0fac7718ead009e0094065824504da10743a44025806200cc04f801901ae012c01f865f0d9235ac3688f19098e45ac1f58ead009e02b494b8ee3094e0004792863f005605747f584b3069a595c303884d089e225c320951921261ea4012404b8e5a009201fc25304fe04ca01cc96f020900ce00c811d03b5006601980b1013e006401980250096000401c81570cb200fca5d8045249a08f48e2404b8066006408880010486027c012800f049a01f406780b10072055c34b868f0302012c8e285f500ce0e040ff87d900de0a6c38c84211f7e53d43ae85c080df113c7f68d991c1a11c403b8feb102e224c71d4067809606740a6808e8097027c0008019006601f4058815700720684037916100ce4c9c78c834700fe012c1af83c080cf01f40378001003200cc012809f001e02c40ab868f0072090c8bb80870e52027403881a900cd027635691e5030e4fba043cf19218a09fa037c001003200cc058803900de3c649b7807e80fb027c00c803300fa009203fc00100e201840d3806680fb003c00080b1034a00e40ab81ff009206d434484f901b24c9c0218f18809300047f684210536505c7df40338032027c0198035113a01f40838053009200ea03ec019006600d4106809f001e4dd401f40338032027c019807d0e6a1ccc34a800e80fb01f478c801900dd01f60198019013e012494190c880e3383414d8e04809308349ba94a68067006401d804921a600cc44e8106809300ec04f86c9084201c423194bb0489006600c889d0a6214cc04f826100660106029941707dd006600c8001016202ac03e86b90092027c012809d218a)) (q (ReplayFast.packedGroup 5 0x2fc15a855d001a042402d87630f4a1eac29a824104b9006e00b860305321cbc15a800101de06fc2958e192899005e15a80a700021f249b792cf066d00469b780ba80170d849b640058f9200062fa8001004600842e9800b053213f42e58147000a02c2005c5f50002006c2f992c10046009401e8021041e13f406c800b0076025404980330022029a005c5f5002e1efc00d94170002008c227800d0162002c04d402589fa0064246803b004e505c01f81ea804700842f985f500364b0400094a1004600ec01280278032009c22e805f076a0f32013c02d00e60aec7ff4025a94213f401240238036528401085f30bea4b0400084fd0ba6008c9ba91290162039401591670089008e00d94a10c9600842f985f52582000427e8009294e088c05f8299028a011c3df80f902ca081a010c5f30bea006c00084fd03b6035c01094a1025500860ed8021007613f496081050b6e122422080fa8043146c28981ac8037000427e80090bea174c2e885cf056a014c00f8f1901ae1efc317959d029200141a08064801b00ec0738511035900160158da901ee058c0f94001800a02f415a85f30bea0014039800d017a00242ea80bf00361efc01e94a1018a04f405e92c1041e000405281f3160e07749a3941102c9000696080bd086218d4000900f004e073c3ac8fdb067e1cec0fb87530f7222241e3401b8036001405e8009017e1efc14c85f30bea4b041078019055e0aec80780210162009c3ac80471fb601b419f81cf0166075cb0180af01aa054c093868300460392013c2af057602f40b28ee503a22de2010c0bd00320abc018805e8037001405e8009017e1efc2fa800d0016039405e8009017e1cb406280f500020abc0fb400d800a02f402d40058bea0034002801b0bea035c2f985d5027e04ec9a3916d029a00642fa80170f7e0084a0b806303460182010c0190d920d6c00f81a3004e0d5408a40058bea003400480050081006e0148048800b003400d803b0bea035c00480511e32035401080a7018e03940058005016204cca538b84803717d400685f300360134028c0ad00f6029a026c0091e324b040448021014e031c07292bd07da0c8ca5395a480531084a0b806b05623f3200dc05d01ad005e0048040801b17cc2fa82b5258200b401480b1001a39dc0d286b901e604b2006c0170be617d415a92c1005a00a4058805b0012178c028800d16f2053c0a98067212a00ec4698529114648040b8400d8be601342fa85f3056a4b040168029002e02c40288001078a0c340998303001216743df8299053a006c3ac800d01d6042c0c6821d245a126c084400d801a01da028c6b901a9) (q (ReplayFast.packedGroup 4 0x37c007800d0012090c00087c929ea193c3ae820911c61a04017400f8012006400f86cb078a1b4400381db01ae022c0a98035213253cc01b916b0a1a1082006c009000e000400687c9003e3c646b580ad01d200e42ac8db6801b002400680430017001c089800a801b002400380de801300043e482b50132001e0048007001a3c64021953300173c6412180010f92002c351400d800200240568007282e03643728d6b0da2029c08d80c103bd001e006801f001e001c00891c4801f003400f8009019a090c50084bb09de024402c400d8012033c0668243238a4db4368800f027e28040ee800c801f00240678013238a4db46b586d10486003c2a280010f8e00540a485e501e201a435784570f52132c30e93a7006a08f200ac009019e03340098243001e151409d81dd002a029a009c0011e320bac3e4400f8a92004c00480cf048647149b68d6b001e0a84612400f8012033c0008549238a4db46b5810103da1f1c210800d00321b249b1814905c60b9c14781c500d20ef45cc82130f520554196804b0dba013c88e80e2801b002400087c7001a1b2c05380ed0122003a006c0010012033c9b6805d0842033c12185ad01c5002614c872f0002005c30187c90036007400481c30bc21abc70c915b0235002600087c90036007405880170012) (ReplayFast.packedGroup 2 0x2c15a8009000a00f4113817b04461cbc14c8243000e000408280b70005001600582b50c9e0012005c00b015a002400391e28017002401e800a8013003c006800700220024084894d020900460038142801f001c045400d80021f1a004c0010f8e0024003800f01ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33526 : (runProg 6 (evenMask 217) (s33526,get4 s33526 0) p33526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h88 h92 h93 h94 h112 h118 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3303 126),(R Z7670 u88 88),(R u1 Z3 1)⟩,⟨(R (R u16 Z798 16) u32 32),Z4636,(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R Z5274 u32 32),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6806 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z175,Z3583,Z7836,Z175⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4861 u32 32),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1879,(R Z5544 u32 32),Z1879,Z1879⟩,⟨Z2661,(R (R Z6997 u92 92) u118 118),Z2661,Z2661⟩⟩,⟨⟨Z344,Z3827,Z344,Z344⟩,⟨(R u22 Z1204 22),(R Z5018 u32 32),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2051,(R (R Z5769 u32 32) u112 112),Z2051,Z2051⟩,⟨Z2843,(R Z7263 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z509,Z4204,Z509,Z509⟩,⟨Z1383,(R (R Z5156 u32 32) u78 78),Z1383,Z1383⟩,⟨(R u107 Z2229 107),(R Z6356 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),(R (R Z7522 u92 92) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R (R Z7701 u94 94) u118 118),(R u65 Z32 65)⟩,⟨(R Z931 u86 86),(R Z4741 u32 32),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1768,Z5299,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z6849 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z192,Z3671,Z192,Z192⟩,⟨(R u22 Z1102 22),Z4902,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1930 109),(R Z5608 u32 32),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2679,Z7035,Z2679,Z2679⟩⟩,⟨⟨Z363,Z3880,Z363,Z363⟩,⟨Z1283,Z5055,Z1283,Z1283⟩,⟨Z2076,Z5798,Z2076,Z2076⟩,⟨Z2864,Z7420,Z2864,Z2864⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨Z1423,(R (R Z5184 u78 78) u112 112),Z1423,Z1423⟩,⟨(R u43 Z2246 43),(R Z6470 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3077,(R Z7567 u88 88),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R Z7762 u92 92),(R u65 Z66 65)⟩,⟨Z980,(R Z4765 u78 78),Z980,Z980⟩,⟨(R u107 Z1815 107),(R Z5347 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z6907 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3715,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1150,Z4924,Z1150,Z1150⟩,⟨Z1976,Z5647,Z1976,Z1976⟩,⟨Z2796,(R Z7144 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4056,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1315,(R Z5080 u78 78),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5856 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),(R Z7448 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4450 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R u93 Z1517 93) u94 94) u125 125),(R Z5225 u32 32),(R (R (R u93 Z1517 93) u94 94) u125 125),(R (R (R u93 Z1517 93) u94 94) u125 125)⟩,⟨(R u45 Z2300 45),(R (R Z6585 u94 94) u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R (R Z3205 u118 118) u125 125) 126),(R Z7600 u94 94),(R u126 (R (R Z3205 u118 118) u125 125) 126),(R u126 (R (R Z3205 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R (R Z7787 u94 94) u118 118),(R u65 Z126 65)⟩,⟨Z999,(R Z4789 u32 32),Z999,Z999⟩,⟨Z1853,(R Z5392 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6956,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z3771,Z320,Z320⟩,⟨Z1185,Z4973,Z1185,Z1185⟩,⟨Z2021,(R Z5699 u112 112),Z2021,Z2021⟩,⟨Z2822,Z7225,Z2822,Z2822⟩⟩,⟨⟨Z471,(R Z4144 u78 78),Z471,Z471⟩,⟨Z1342,(R (R Z5117 u32 32) u78 78),Z1342,Z1342⟩,⟨Z2199,(R Z6198 u94 94),Z2199,Z2199⟩,⟨(R u126 Z2984 126),Z7478,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z764,(R (R Z4571 u32 32) u112 112),Z764,Z764⟩,⟨Z1604,Z5244,Z1604,Z1604⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6736 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R Z3260 u125 125),(R (R Z7647 u88 88) u92 92),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R (R Z7678 u88 88) u118 118),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4676 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z5281,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2490 49),(R Z6814 u118 118),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z179,Z3604,Z179,Z179⟩,⟨Z1042,(R Z4865 u32 32),Z1042,Z1042⟩,⟨Z1884,(R Z5548 u32 32),Z1884,Z1884⟩,⟨Z2666,(R (R Z7005 u94 94) u118 118),Z2666,Z2666⟩⟩,⟨⟨Z349,Z3831,Z349,Z349⟩,⟨Z1211,(R Z5031 u112 112),Z1211,Z1211⟩,⟨Z2055,(R (R Z5774 u32 32) u112 112),Z2055,Z2055⟩,⟨Z2847,(R Z7288 u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z522 43),(R Z4216 u32 32),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1404,(R Z5161 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2234 107),Z6398,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),(R (R Z7527 u92 92) u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R Z7728 u118 118),(R u1 Z37 1)⟩,⟨Z936,(R Z4746 u112 112),Z936,Z936⟩,⟨Z1774,(R Z5304 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2517 113),(R Z6853 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1106 22),(R Z4908 u78 78),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1955,(R Z5613 u32 32),Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z7091 u118 118),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3884,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1292 93),(R Z5061 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2082,(R Z5810 u112 112),Z2082,Z2082⟩,⟨Z2872,(R Z7427 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z582 16),(R Z4296 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1433,Z5195,Z1433,Z1433⟩,⟨(R u43 Z2250 43),(R (R Z6480 u88 88) u118 118),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3089,(R Z7573 u88 88),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R (R Z7772 u94 94) u118 118),(R u65 Z70 65)⟩,⟨Z986,Z4771,Z986,Z986⟩,⟨(R u107 Z1828 107),(R Z5358 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6916,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3722,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1154,Z4929,Z1154,Z1154⟩,⟨Z1987,(R Z5664 u32 32),Z1987,Z1987⟩,⟨Z2809,(R Z7192 u92 92),Z2809,Z2809⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4084 u32 32),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1319,(R Z5084 u78 78),Z1319,Z1319⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5863 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2956,(R Z7453 u94 94),Z2956,Z2956⟩⟩,⟨⟨(R u16 Z674 16),Z4484,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1572,Z5229,Z1572,Z1572⟩,⟨(R u45 Z2310 45),(R Z6590 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u118 118) u125 125) 126),(R Z7604 u94 94),(R u126 (R (R (R Z3209 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z139,Z3547,(R (R Z7791 u94 94) u118 118),Z139⟩,⟨Z1003,Z4814,Z1003,Z1003⟩,⟨Z1859,(R Z5403 u112 112),Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z6968,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,Z3795,Z328,Z328⟩,⟨Z1189,(R Z4992 u32 32),Z1189,Z1189⟩,⟨Z2032,(R Z5755 u32 32),Z2032,Z2032⟩,⟨Z2830,(R Z7237 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z480,(R (R Z4152 u32 32) u78 78),Z480,Z480⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5132 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2204,(R Z6302 u88 88),Z2204,Z2204⟩,⟨Z2988,(R Z7484 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R Z775 u80 80),(R Z4575 u32 32),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1608,Z5251,Z1608,Z1608⟩,⟨(R u45 Z2333 45),(R Z6760 u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3264,(R (R Z7652 u88 88) u94 94),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R (R Z7684 u88 88) u118 118),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4708 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5288,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6824 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z184,Z3620,Z184,Z184⟩,⟨(R u93 Z1088 93),Z4880,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1888,(R Z5567 u112 112),Z1888,Z1888⟩,⟨Z2671,Z7016,Z2671,Z2671⟩⟩,⟨⟨Z353,Z3859,Z353,Z353⟩,⟨Z1220,Z5043,Z1220,Z1220⟩,⟨Z2061,(R (R Z5779 u32 32) u112 112),Z2061,Z2061⟩,⟨Z2852,(R Z7402 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z547 107),Z4230,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1410 u92 92),(R (R Z5173 u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2238 107),(R Z6434 u118 118),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3063,(R Z7534 u94 94),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,(R (R Z7736 u92 92) u94 94),(R u1 Z42 1)⟩,⟨Z958,(R Z4751 u78 78),Z958,Z958⟩,⟨Z1779,Z5311,Z1779,Z1779⟩,⟨(R u113 Z2521 113),(R Z6870 u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3684,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1110 22),(R Z4913 u78 78),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1964,Z5621,Z1964,Z1964⟩,⟨(R (R Z2731 u118 118) u125 125),(R (R Z7128 u92 92) u94 94),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨(R u16 Z371 16),(R Z3980 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1307,(R Z5069 u78 78),Z1307,Z1307⟩,⟨Z2091,(R Z5829 u112 112),Z2091,Z2091⟩,⟨(R (R Z2888 u88 88) u118 118),(R Z7432 u88 88),(R (R Z2888 u88 88) u118 118),(R (R Z2888 u88 88) u118 118)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4384 u32 32),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1439 u32 32),Z5200,(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u107 Z2271 107),(R Z6518 u118 118),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3100 u92 92),(R Z7578 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R (R Z7778 u94 94) u118 118),(R u1 Z91 1)⟩,⟨Z991,Z4776,Z991,Z991⟩,⟨Z1838,(R Z5375 u32 32),Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6941,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3758,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1158,Z4933,Z1158,Z1158⟩,⟨(R Z1993 u118 118),(R Z5668 u32 32),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2813,(R Z7198 u118 118),Z2813,Z2813⟩⟩,⟨⟨(R u65 Z434 65),(R Z4104 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z5105 u32 32) u78 78),Z1323,Z1323⟩,⟨Z2177,(R Z5982 u88 88),Z2177,Z2177⟩,⟨Z2966,(R (R Z7457 u94 94) u118 118),Z2966,Z2966⟩⟩,⟨⟨Z688,(R Z4558 u32 32),Z688,Z688⟩,⟨Z1592,Z5234,Z1592,Z1592⟩,⟨(R u109 Z2314 109),Z6662,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3234,(R Z7627 u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z162,Z3559,(R Z7796 u94 94),Z162⟩,⟨Z1007,Z4823,Z1007,Z1007⟩,⟨Z1866,Z5412,Z1866,Z1866⟩,⟨Z2647,(R Z6975 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z332,Z3811,Z332,Z332⟩,⟨Z1193,Z4999,Z1193,Z1193⟩,⟨Z2041,(R Z5760 u32 32),Z2041,Z2041⟩,⟨Z2835,(R Z7244 u118 118),Z2835,Z2835⟩⟩,⟨⟨Z495,(R (R Z4172 u78 78) u112 112),Z495,Z495⟩,⟨Z1360,(R Z5137 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2213 43),(R Z6314 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2996,(R Z7492 u94 94),Z2996,Z2996⟩⟩,⟨⟨(R u16 Z781 16),(R Z4586 u32 32),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1612 93),Z5255,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u109 Z2360 109),(R Z6784 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3281,(R (R (R Z7656 u88 88) u94 94) u118 118),Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3353,(R Z7691 u92 92),(R u65 Z28 65)⟩,⟨Z907,Z4734,Z907,Z907⟩,⟨Z1743,Z5294,Z1743,Z1743⟩,⟨(R u113 Z2509 113),(R Z6843 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z188,Z3641,Z188,Z188⟩,⟨(R u22 Z1098 22),(R Z4895 u112 112),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u45 Z1904 45),(R Z5578 u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2675,Z7030,Z2675,Z2675⟩⟩,⟨⟨(R u16 Z358 16),Z3863,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1275 u29 29),(R Z5048 u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2066,(R Z5785 u32 32),Z2066,Z2066⟩,⟨Z2856,(R Z7411 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z556 107),Z4240,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1416,(R Z5179 u78 78),Z1416,Z1416⟩,⟨Z2242,(R (R Z6458 u88 88) u94 94),Z2242,Z2242⟩,⟨Z3073,(R Z7538 u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R (R Z7740 u92 92) u94 94),(R u65 Z62 65)⟩,⟨Z968,(R Z4760 u78 78),Z968,Z968⟩,⟨Z1784,Z5336,Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R Z6897 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1114 22),(R Z4918 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1968,(R Z5638 u112 112),Z1968,Z1968⟩,⟨(R u22 Z2750 22),(R Z7139 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z380,(R Z4010 u32 32),Z380,Z380⟩,⟨Z1311,(R Z5075 u78 78),Z1311,Z1311⟩,⟨Z2098,(R Z5844 u112 112),Z2098,Z2098⟩,⟨Z2893,Z7438,Z2893,Z2893⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4408,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u93 Z1509 93),Z5205,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u107 Z2278 107),(R Z6552 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3104 u92 92),(R (R Z7593 u92 92) u118 118),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R Z7782 u94 94),(R u65 Z116 65)⟩,⟨Z995,Z4780,Z995,Z995⟩,⟨Z1847,(R Z5379 u32 32),Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R Z6949 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3762,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1166,(R Z4947 u112 112),Z1166,Z1166⟩,⟨Z2006,(R Z5682 u112 112),Z2006,Z2006⟩,⟨Z2818,Z7216,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),(R Z4124 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R Z5110 u78 78) u112 112),Z1327,Z1327⟩,⟨Z2195,Z6026,Z2195,Z2195⟩,⟨Z2976,(R Z7464 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z730 16),(R Z4566 u32 32),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u93 Z1600 93),Z5239,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 Z2321 109),Z6714,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3242,(R (R Z7634 u88 88) u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z167,Z3575,Z7826,Z167⟩,⟨Z1019,(R Z4844 u112 112),Z1019,Z1019⟩,⟨Z1874,(R Z5522 u32 32),Z1874,Z1874⟩,⟨Z2653,(R Z6979 u88 88),Z2653,Z2653⟩⟩,⟨⟨Z336,Z3821,Z336,Z336⟩,⟨(R Z1197 u88 88),(R Z5014 u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2047,(R Z5764 u32 32),Z2047,Z2047⟩,⟨Z2839,(R Z7255 u92 92),Z2839,Z2839⟩⟩,⟨⟨Z505,Z4190,Z505,Z505⟩,⟨Z1367,(R (R Z5151 u32 32) u78 78),Z1367,Z1367⟩,⟨(R u43 Z2225 43),(R Z6334 u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),(R (R Z7508 u88 88) u118 118),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z788 16),Z4600,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1616,(R Z5270 u32 32),Z1616,Z1616⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6796 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3295,(R (R Z7663 u88 88) u118 118),Z3295,Z3295⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z3305 126),(R Z7673 u88 88),(R u1 Z5 1)⟩,⟨(R (R u16 Z802 16) u32 32),Z4648,(R (R u16 Z802 16) u32 32),(R (R u16 Z802 16) u32 32)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z5276 u32 32),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6808 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z176,Z3585,(R Z7837 u118 118),Z176⟩,⟨(R Z1038 u88 88),(R Z4862 u32 32),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1880,(R Z5545 u32 32),Z1880,Z1880⟩,⟨Z2663,(R Z7002 u94 94),Z2663,Z2663⟩⟩,⟨⟨Z346,Z3828,Z346,Z346⟩,⟨(R u22 Z1205 22),(R Z5020 u32 32),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2052,(R Z5770 u32 32),Z2052,Z2052⟩,⟨Z2844,(R Z7264 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R Z510 u78 78),Z4206,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1385,(R Z5158 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2230 107),(R Z6364 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),(R Z7524 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R Z7703 u94 94),(R u65 Z34 65)⟩,⟨(R Z932 u86 86),Z4743,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1770,Z5300,Z1770,Z1770⟩,⟨(R u113 Z2514 113),(R Z6850 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z193,Z3672,Z193,Z193⟩,⟨(R u22 Z1103 22),(R Z4904 u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u109 Z1931 109),(R Z5610 u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2680,(R Z7070 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u16 Z364 16),Z3881,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1284,(R Z5057 u78 78),Z1284,Z1284⟩,⟨Z2078,(R Z5802 u112 112),Z2078,Z2078⟩,⟨Z2865,(R (R Z7424 u88 88) u92 92),Z2865,Z2865⟩⟩,⟨⟨(R u16 Z576 16),(R Z4274 u32 32),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1427,(R Z5187 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2247 43),(R Z6474 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3078,(R (R Z7568 u88 88) u92 92),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,(R (R Z7764 u92 92) u118 118),(R u65 Z67 65)⟩,⟨Z983,(R Z4767 u78 78),Z983,Z983⟩,⟨(R u107 Z1818 107),Z5348,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R Z6908 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,Z3716,Z262,Z262⟩,⟨Z1151,Z4925,Z1151,Z1151⟩,⟨Z1980,Z5649,Z1980,Z1980⟩,⟨Z2797,(R Z7167 u118 118),Z2797,Z2797⟩⟩,⟨⟨(R Z401 u80 80),Z4068,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1316,(R Z5081 u78 78),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5857,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2942 u125 125),(R (R Z7449 u92 92) u118 118),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4452 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1518 93) u125 125),Z5226,(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,⟨(R u45 Z2307 45),(R (R Z6586 u94 94) u118 118),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R (R (R Z3206 u94 94) u118 118) u125 125) 126),(R (R Z7601 u94 94) u118 118),(R u126 (R (R (R Z3206 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3206 u94 94) u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R Z7788 u94 94),(R u65 Z127 65)⟩,⟨Z1000,Z4791,Z1000,Z1000⟩,⟨Z1856,Z5393,Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R Z6959 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z321,Z3773,Z321,Z321⟩,⟨Z1186,(R Z4974 u112 112),Z1186,Z1186⟩,⟨Z2022,(R Z5701 u112 112),Z2022,Z2022⟩,⟨Z2823,(R (R Z7229 u88 88) u94 94),Z2823,Z2823⟩⟩,⟨⟨Z472,(R (R Z4149 u32 32) u78 78),Z472,Z472⟩,⟨Z1343,(R (R Z5122 u78 78) u112 112),Z1343,Z1343⟩,⟨Z2201,Z6222,Z2201,Z2201⟩,⟨(R u126 Z2985 126),(R Z7479 u118 118),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4572 u32 32) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1605,Z5246,Z1605,Z1605⟩,⟨Z2329,(R Z6739 u94 94),Z2329,Z2329⟩,⟨(R Z3261 u125 125),(R (R (R Z7648 u88 88) u92 92) u118 118),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R Z7679 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4696 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),Z5282,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2492 49),(R (R Z6819 u88 88) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z180,Z3606,Z180,Z180⟩,⟨(R Z1068 u29 29),(R Z4867 u32 32),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1885,(R Z5550 u32 32),Z1885,Z1885⟩,⟨Z2667,(R Z7006 u94 94),Z2667,Z2667⟩⟩,⟨⟨Z350,Z3849,Z350,Z350⟩,⟨(R u22 Z1213 22),Z5032,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2057,(R Z5775 u32 32),Z2057,Z2057⟩,⟨Z2849,Z7291,Z2849,Z2849⟩⟩,⟨⟨(R u43 Z531 43),Z4220,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1407 u92 92),(R Z5166 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2235 107),(R Z6402 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),(R Z7531 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,(R (R Z7733 u92 92) u94 94),(R u1 Z38 1)⟩,⟨Z941,Z4747,Z941,Z941⟩,⟨Z1775,(R Z5306 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2518 113),(R Z6855 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1107 22),(R Z4909 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1956,(R Z5614 u32 32),Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R Z7098 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3885,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1293 93),(R (R Z5063 u32 32) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2085,Z5819,Z2085,Z2085⟩,⟨Z2874,(R Z7428 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z593,Z4300,Z593,Z593⟩,⟨(R Z1434 u32 32),Z5196,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u43 Z2251 43),(R Z6482 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3090,(R (R Z7574 u88 88) u118 118),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,(R Z7775 u94 94),(R u65 Z71 65)⟩,⟨Z988,Z4772,Z988,Z988⟩,⟨(R u107 Z1830 107),Z5362,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z6933,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z269,Z3733,Z269,Z269⟩,⟨Z1155,Z4930,Z1155,Z1155⟩,⟨(R Z1990 u118 118),(R Z5665 u32 32),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2810,(R Z7193 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4088,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1320,(R Z5085 u78 78),Z1320,Z1320⟩,⟨Z2155,(R Z5865 u112 112),Z2155,Z2155⟩,⟨Z2960,(R Z7454 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z682 16),(R Z4496 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1589,(R Z5230 u112 112),Z1589,Z1589⟩,⟨(R u45 Z2311 45),(R Z6598 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3211,(R Z7614 u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3550,(R (R Z7792 u94 94) u118 118),Z141⟩,⟨Z1004,(R Z4816 u32 32),Z1004,Z1004⟩,⟨Z1861,(R Z5408 u112 112),Z1861,Z1861⟩,⟨Z2628,(R Z6971 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z329,Z3797,Z329,Z329⟩,⟨Z1190,Z4996,Z1190,Z1190⟩,⟨Z2034,(R (R Z5756 u32 32) u112 112),Z2034,Z2034⟩,⟨Z2831,(R Z7238 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z483,(R Z4156 u78 78),Z483,Z483⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5133 u78 78) u112 112),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2205,(R Z6304 u88 88),Z2205,Z2205⟩,⟨(R u126 Z2989 126),(R Z7485 u118 118),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z776,(R Z4576 u32 32),Z776,Z776⟩,⟨(R u93 Z1609 93),Z5252,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 Z2334 45),Z6779,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3269,(R (R Z7653 u88 88) u94 94),Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R Z7685 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4720,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5289,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6825 u88 88) u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z185,Z3633,Z185,Z185⟩,⟨(R Z1091 u86 86),Z4886,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1889,Z5568,Z1889,Z1889⟩,⟨Z2672,(R Z7018 u118 118),Z2672,Z2672⟩⟩,⟨⟨Z354,Z3860,Z354,Z354⟩,⟨(R Z1226 u32 32),Z5044,(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2062,(R (R Z5780 u32 32) u112 112),Z2062,Z2062⟩,⟨Z2853,Z7405,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z548 107),Z4232,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1411 u92 92),(R Z5174 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2239 107),(R Z6450 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3065,(R (R Z7535 u94 94) u118 118),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,(R (R (R Z7737 u92 92) u94 94) u118 118),(R u1 Z43 1)⟩,⟨Z959,(R Z4752 u78 78),Z959,Z959⟩,⟨Z1780,Z5328,Z1780,Z1780⟩,⟨Z2522,Z6887,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1111 22),(R Z4915 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1965,Z5622,Z1965,Z1965⟩,⟨Z2737,(R Z7131 u92 92),Z2737,Z2737⟩⟩,⟨⟨Z372,Z3982,Z372,Z372⟩,⟨Z1308,(R Z5070 u78 78),Z1308,Z1308⟩,⟨Z2094,(R Z5831 u112 112),Z2094,Z2094⟩,⟨(R (R Z2889 u88 88) u118 118),(R Z7433 u88 88),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4388,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1503 93),Z5201,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2272 107),(R (R Z6534 u92 92) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3101 u92 92),(R Z7584 u118 118),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R Z7779 u94 94),(R u1 Z100 1)⟩,⟨Z992,Z4777,Z992,Z992⟩,⟨Z1841,(R Z5376 u32 32),Z1841,Z1841⟩,⟨(R u49 Z2576 49),(R Z6942 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3759,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,Z4934,Z1160,Z1160⟩,⟨(R Z1994 u118 118),(R Z5669 u32 32),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2815,Z7200,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z437 65),Z4108,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,(R Z5106 u78 78),Z1324,Z1324⟩,⟨Z2178,(R Z5984 u88 88),Z2178,Z2178⟩,⟨(R Z2968 u62 62),(R Z7458 u94 94),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z696,(R Z4560 u32 32),Z696,Z696⟩,⟨(R (R Z1594 u29 29) u32 32),Z5235,(R (R Z1594 u29 29) u32 32),(R (R Z1594 u29 29) u32 32)⟩,⟨(R u109 Z2315 109),(R Z6690 u118 118),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3235,(R Z7628 u118 118),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z164,Z3564,Z7807,Z164⟩,⟨Z1008,(R Z4828 u32 32),Z1008,Z1008⟩,⟨Z1869,Z5414,Z1869,Z1869⟩,⟨Z2648,(R Z6976 u88 88),Z2648,Z2648⟩⟩,⟨⟨Z333,Z3817,Z333,Z333⟩,⟨Z1194,Z5001,Z1194,Z1194⟩,⟨Z2043,(R Z5761 u32 32),Z2043,Z2043⟩,⟨Z2836,(R (R Z7248 u92 92) u94 94),Z2836,Z2836⟩⟩,⟨⟨Z499,(R Z4176 u78 78),Z499,Z499⟩,⟨Z1362,(R (R Z5148 u32 32) u78 78),Z1362,Z1362⟩,⟨(R u43 Z2222 43),(R Z6316 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,(R (R Z7502 u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z782 16),(R Z4588 u32 32),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1613 93),Z5257,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6788,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨(R u126 Z3291 126),(R (R Z7657 u88 88) u94 94),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3355,(R (R Z7693 u92 92) u118 118),(R u65 Z29 65)⟩,⟨Z923,Z4735,Z923,Z923⟩,⟨Z1754,Z5295,Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R (R Z6844 u92 92) u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z189,Z3653,Z189,Z189⟩,⟨(R u22 Z1099 22),(R Z4897 u112 112),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 Z1918 109),(R Z5580 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2676,(R Z7031 u118 118),Z2676,Z2676⟩⟩,⟨⟨Z359,Z3866,Z359,Z359⟩,⟨Z1278,(R Z5050 u112 112),Z1278,Z1278⟩,⟨Z2067,(R Z5787 u32 32),Z2067,Z2067⟩,⟨Z2858,(R Z7414 u94 94),Z2858,Z2858⟩⟩,⟨⟨(R u107 Z557 107),Z4242,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1417,(R Z5180 u78 78),Z1417,Z1417⟩,⟨(R u43 Z2243 43),(R (R Z6460 u88 88) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3074,Z7546,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R Z7743 u92 92),(R u65 Z63 65)⟩,⟨Z969,(R Z4762 u78 78),Z969,Z969⟩,⟨(R u43 Z1789 43),Z5339,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),Z6898,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨(R u22 Z1115 22),(R Z4920 u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1969,(R Z5643 u112 112),Z1969,Z1969⟩,⟨(R Z2755 u62 62),(R Z7140 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z383,(R Z4012 u32 32),Z383,Z383⟩,⟨Z1312,(R Z5076 u78 78),Z1312,Z1312⟩,⟨(R Z2099 u112 112),(R Z5846 u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u49 Z2902 49),Z7442,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z618,Z4420,Z618,Z618⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),Z5207,(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R Z2294 u112 112),(R (R Z6554 u92 92) u118 118),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u45 Z3117 45),(R Z7595 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R (R Z7783 u94 94) u118 118),(R u65 Z117 65)⟩,⟨Z996,Z4781,Z996,Z996⟩,⟨Z1849,(R Z5381 u32 32),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z6950 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3763,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1167,Z4948,Z1167,Z1167⟩,⟨Z2017,(R Z5688 u112 112),Z2017,Z2017⟩,⟨Z2819,(R Z7217 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z449 65),(R Z4126 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1328,(R Z5111 u78 78),Z1328,Z1328⟩,⟨Z2196,(R Z6054 u88 88),Z2196,Z2196⟩,⟨(R u126 Z2978 126),(R Z7470 u118 118),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4568 u32 32),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1601 93),Z5240,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2322 109),(R Z6719 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3244,(R (R Z7639 u88 88) u118 118),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z172,Z3578,(R Z7828 u118 118),Z172⟩,⟨Z1025,Z4846,Z1025,Z1025⟩,⟨Z1875,(R Z5527 u112 112),Z1875,Z1875⟩,⟨Z2654,(R Z6980 u88 88),Z2654,Z2654⟩⟩,⟨⟨Z340,Z3823,Z340,Z340⟩,⟨(R Z1198 u88 88),(R Z5015 u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2048,(R Z5765 u32 32),Z2048,Z2048⟩,⟨Z2840,(R Z7258 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z506 u78 78),Z4192,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1378,(R (R (R Z5152 u32 32) u78 78) u112 112),Z1378,Z1378⟩,⟨(R u107 Z2226 107),(R Z6336 u118 118),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),(R Z7509 u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4604 u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1617,(R Z5271 u32 32),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6797 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3297,(R Z7667 u88 88),Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3308,(R (R Z7674 u88 88) u118 118),(R u1 Z18 1)⟩,⟨(R (R u16 Z803 16) u32 32),(R Z4656 u112 112),(R (R u16 Z803 16) u32 32),(R (R u16 Z803 16) u32 32)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5278,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u16 Z2455 16),(R Z6809 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z177,Z3601,Z7841,Z177⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4863 u32 32) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1882,(R (R Z5546 u32 32) u112 112),Z1882,Z1882⟩,⟨Z2664,(R Z7003 u94 94),Z2664,Z2664⟩⟩,⟨⟨Z347,Z3829,Z347,Z347⟩,⟨Z1207,(R Z5024 u112 112),Z1207,Z1207⟩,⟨Z2053,(R Z5771 u32 32),Z2053,Z2053⟩,⟨Z2845,Z7269,Z2845,Z2845⟩⟩,⟨⟨(R Z511 u78 78),Z4208,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1386,(R Z5159 u78 78),Z1386,Z1386⟩,⟨(R u107 Z2232 107),(R Z6385 u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),(R Z7525 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z35,Z3385,(R Z7704 u94 94),Z35⟩,⟨Z933,Z4744,Z933,Z933⟩,⟨Z1771,Z5302,Z1771,Z1771⟩,⟨(R u113 Z2515 113),(R Z6851 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3674,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1104 22),(R Z4905 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1939,(R Z5611 u32 32),Z1939,Z1939⟩,⟨Z2681,(R Z7073 u94 94),Z2681,Z2681⟩⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,⟨(R u93 Z1286 93),(R Z5059 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2079,(R Z5807 u112 112),Z2079,Z2079⟩,⟨Z2866,(R (R Z7425 u88 88) u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z577 16),(R Z4276 u32 32),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1428,(R Z5189 u78 78),Z1428,Z1428⟩,⟨(R u43 Z2248 43),(R Z6476 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3079,(R (R Z7569 u88 88) u94 94),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3473,(R Z7769 u94 94),(R u65 Z68 65)⟩,⟨Z984,Z4768,Z984,Z984⟩,⟨(R u107 Z1819 107),Z5349,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6909,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3718,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1152,(R Z4927 u32 32),Z1152,Z1152⟩,⟨Z1982,Z5651,Z1982,Z1982⟩,⟨Z2801,(R Z7190 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R Z402 u88 88),Z4076,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1317,(R Z5082 u78 78),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5859,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R Z7451 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4474 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u22 Z1536 22),Z5227,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2308 45),(R (R Z6587 u94 94) u118 118),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R (R Z3207 u94 94) u125 125) 126),(R Z7602 u94 94),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,(R Z7789 u94 94),(R u65 Z128 65)⟩,⟨Z1001,(R Z4794 u112 112),Z1001,Z1001⟩,⟨Z1857,(R Z5398 u112 112),Z1857,Z1857⟩,⟨(R u113 Z2614 113),(R Z6962 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z323,Z3793,Z323,Z323⟩,⟨Z1187,(R Z4981 u32 32),Z1187,Z1187⟩,⟨Z2026,(R Z5753 u32 32),Z2026,Z2026⟩,⟨Z2827,(R (R Z7234 u88 88) u118 118),Z2827,Z2827⟩⟩,⟨⟨Z475,(R (R Z4150 u32 32) u78 78),Z475,Z475⟩,⟨Z1353,(R Z5123 u78 78),Z1353,Z1353⟩,⟨Z2202,Z6230,Z2202,Z2202⟩,⟨Z2986,Z7481,Z2986,Z2986⟩⟩,⟨⟨(R Z773 u80 80),(R Z4573 u32 32),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R Z5248 u32 32),Z1606,Z1606⟩,⟨(R u45 Z2330 45),Z6751,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3262,(R (R Z7649 u88 88) u92 92),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R (R Z7682 u88 88) u118 118),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4700 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5284,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6820 u88 88) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3610,Z181,Z181⟩,⟨(R u93 Z1082 93),Z4868,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1886,(R Z5554 u112 112),Z1886,Z1886⟩,⟨Z2669,(R Z7007 u94 94),Z2669,Z2669⟩⟩,⟨⟨Z351,Z3854,Z351,Z351⟩,⟨(R u22 Z1214 22),Z5036,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2058,(R Z5776 u32 32),Z2058,Z2058⟩,⟨Z2850,(R Z7399 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z542 107),Z4224,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1408 u92 92),(R Z5168 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2236 107),(R Z6414 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3047,(R Z7532 u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R Z7734 u92 92) u94 94),(R u1 Z39 1)⟩,⟨Z945,Z4748,Z945,Z945⟩,⟨Z1777,Z5307,Z1777,Z1777⟩,⟨(R u113 Z2519 113),(R Z6865 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1108 22),(R (R Z4911 u32 32) u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1959,(R Z5616 u32 32),Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R (R Z7109 u88 88) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,Z3886,Z369,Z369⟩,⟨(R u93 Z1299 93),(R Z5067 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2087,(R Z5823 u112 112),Z2087,Z2087⟩,⟨Z2883,(R Z7429 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z606,Z4376,Z606,Z606⟩,⟨(R Z1435 u32 32),(R Z5198 u32 32),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u43 Z2252 43),(R Z6484 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3095,(R Z7576 u88 88),Z3095,Z3095⟩⟩⟩,⟨⟨⟨Z87,Z3495,(R Z7776 u94 94),Z87⟩,⟨Z989,(R Z4774 u32 32),Z989,Z989⟩,⟨Z1833,(R Z5373 u32 32),Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R Z6934 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z277,Z3735,Z277,Z277⟩,⟨Z1156,Z4931,Z1156,Z1156⟩,⟨Z1991,(R Z5666 u32 32),Z1991,Z1991⟩,⟨Z2811,Z7195,Z2811,Z2811⟩⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,⟨Z1321,(R Z5087 u78 78),Z1321,Z1321⟩,⟨Z2175,(R Z5867 u112 112),Z2175,Z2175⟩,⟨Z2961,(R Z7455 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z683 16),(R Z4554 u32 32),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1590,Z5231,Z1590,Z1590⟩,⟨(R u45 Z2312 45),(R Z6600 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3220,(R Z7619 u118 118),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z160,Z3553,(R (R Z7793 u94 94) u118 118),Z160⟩,⟨Z1005,(R Z4821 u112 112),Z1005,Z1005⟩,⟨Z1862,(R Z5409 u112 112),Z1862,Z1862⟩,⟨Z2645,(R (R Z6972 u88 88) u92 92),Z2645,Z2645⟩⟩,⟨⟨Z330,Z3799,Z330,Z330⟩,⟨Z1191,(R Z4997 u112 112),Z1191,Z1191⟩,⟨Z2035,(R Z5757 u32 32),Z2035,Z2035⟩,⟨Z2833,(R Z7239 u94 94),Z2833,Z2833⟩⟩,⟨⟨Z488,(R Z4160 u78 78),Z488,Z488⟩,⟨(R Z1358 u94 94),(R Z5134 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2206,(R Z6309 u92 92),Z2206,Z2206⟩,⟨(R u126 Z2990 126),Z7487,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4578 u32 32),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1610 93),(R Z5253 u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2336 45),(R Z6781 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3270,(R (R Z7654 u88 88) u94 94),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R Z7686 u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4728,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,Z5291,Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R Z6826 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z186,Z3635,Z186,Z186⟩,⟨(R u22 Z1096 22),(R Z4889 u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1890,(R Z5572 u112 112),Z1890,Z1890⟩,⟨Z2673,(R Z7023 u118 118),Z2673,Z2673⟩⟩,⟨⟨(R u16 Z355 16),Z3861,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1254,Z5046,Z1254,Z1254⟩,⟨Z2063,(R (R Z5782 u32 32) u112 112),Z2063,Z2063⟩,⟨Z2854,Z7406,Z2854,Z2854⟩⟩,⟨⟨(R u107 Z551 107),(R Z4236 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,(R Z5177 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2240 107),(R (R Z6454 u88 88) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3067,(R Z7536 u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,(R (R Z7738 u92 92) u94 94),(R u1 Z44 1)⟩,⟨Z960,(R Z4754 u78 78),Z960,Z960⟩,⟨Z1781,(R Z5330 u32 32),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R Z6889 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3688,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1112 22),(R (R Z4916 u78 78) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1966,(R Z5627 u112 112),Z1966,Z1966⟩,⟨Z2746,(R Z7132 u92 92),Z2746,Z2746⟩⟩,⟨⟨(R u16 Z373 16),Z3984,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1309,(R Z5072 u78 78),Z1309,Z1309⟩,⟨(R Z2096 u112 112),(R Z5838 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R (R Z2890 u88 88) u118 118),(R Z7434 u92 92),(R (R Z2890 u88 88) u118 118),(R (R Z2890 u88 88) u118 118)⟩⟩,⟨⟨(R Z615 u92 92),Z4392,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1504 93),(R Z5203 u112 112),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2276 107),(R (R Z6536 u92 92) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3102 u92 92),Z7586,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R Z7780 u94 94),(R u1 Z104 1)⟩,⟨Z993,Z4778,Z993,Z993⟩,⟨Z1843,(R (R Z5377 u32 32) u112 112),Z1843,Z1843⟩,⟨(R u49 Z2579 49),Z6943,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3760,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1161,Z4936,Z1161,Z1161⟩,⟨(R Z1995 u118 118),(R Z5671 u32 32),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2816,(R Z7206 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z440 65),Z4112,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1325,(R Z5108 u78 78),Z1325,Z1325⟩,⟨Z2179,(R Z5992 u92 92),Z2179,Z2179⟩,⟨(R u126 Z2973 126),(R Z7459 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z724,(R Z4562 u32 32),Z724,Z724⟩,⟨(R (R Z1596 u29 29) u32 32),(R Z5237 u32 32),(R (R Z1596 u29 29) u32 32),(R (R Z1596 u29 29) u32 32)⟩,⟨(R u109 Z2317 109),(R Z6692 u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3236,(R Z7629 u118 118),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z165,Z3570,Z7818,Z165⟩,⟨Z1009,(R Z4833 u112 112),Z1009,Z1009⟩,⟨Z1870,(R Z5511 u32 32),Z1870,Z1870⟩,⟨Z2650,(R Z6977 u88 88),Z2650,Z2650⟩⟩,⟨⟨Z334,Z3818,Z334,Z334⟩,⟨(R Z1195 u88 88),(R Z5012 u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2044,(R Z5762 u32 32),Z2044,Z2044⟩,⟨Z2837,(R Z7251 u92 92),Z2837,Z2837⟩⟩,⟨⟨Z500,(R Z4180 u78 78),Z500,Z500⟩,⟨Z1365,(R (R Z5149 u32 32) u78 78),Z1365,Z1365⟩,⟨(R u43 Z2223 43),Z6325,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3005 43),(R (R Z7503 u88 88) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z784 16),Z4592,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1614 93),(R Z5268 u32 32),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6789 u118 118),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨(R u126 Z3292 126),(R (R Z7658 u88 88) u94 94),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3357,(R Z7695 u92 92),(R u65 Z30 65)⟩,⟨Z924,Z4738,Z924,Z924⟩,⟨Z1755,Z5297,Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6847 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z190,Z3654,Z190,Z190⟩,⟨(R u22 Z1100 22),Z4898,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1924 109),(R Z5588 u32 32),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,(R Z7032 u118 118),Z2677,Z2677⟩⟩,⟨⟨(R u16 Z361 16),Z3868,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1279 u29 29),Z5051,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2069,Z5789,Z2069,Z2069⟩,⟨Z2859,Z7418,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z558 107),Z4244,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1421,(R Z5182 u78 78),Z1421,Z1421⟩,⟨(R u43 Z2244 43),(R Z6466 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3075,(R Z7557 u118 118),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R Z7754 u92 92),(R u65 Z64 65)⟩,⟨Z970,(R (R Z4763 u78 78) u112 112),Z970,Z970⟩,⟨(R u43 Z1792 43),(R Z5342 u32 32),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),Z6903,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1148,Z4921,Z1148,Z1148⟩,⟨Z1970,(R Z5644 u112 112),Z1970,Z1970⟩,⟨Z2787,(R (R Z7141 u94 94) u118 118),Z2787,Z2787⟩⟩,⟨⟨Z386,(R Z4032 u112 112),Z386,Z386⟩,⟨Z1313,(R (R Z5078 u32 32) u78 78),Z1313,Z1313⟩,⟨(R Z2100 u112 112),(R Z5853 u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u113 Z2921 113),(R (R Z7444 u92 92) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4430 u32 32),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R u93 Z1515 93) u94 94) u125 125),Z5222,(R (R (R u93 Z1515 93) u94 94) u125 125),(R (R (R u93 Z1515 93) u94 94) u125 125)⟩,⟨(R u45 Z2298 45),(R Z6582 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 Z3119 45),(R Z7598 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R Z7784 u94 94),(R u65 Z118 65)⟩,⟨Z997,Z4783,Z997,Z997⟩,⟨Z1850,(R Z5385 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6954,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3767,Z300,Z300⟩,⟨Z1173,Z4949,Z1173,Z1173⟩,⟨Z2018,(R Z5693 u112 112),Z2018,Z2018⟩,⟨Z2820,(R Z7218 u94 94),Z2820,Z2820⟩⟩,⟨⟨Z455,(R Z4128 u78 78),Z455,Z455⟩,⟨Z1333,(R Z5112 u78 78),Z1333,Z1333⟩,⟨Z2197,(R Z6066 u94 94),Z2197,Z2197⟩,⟨(R u126 Z2979 126),Z7474,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z750,(R (R Z4569 u32 32) u112 112),Z750,Z750⟩,⟨(R u93 Z1602 93),(R Z5242 u112 112),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2324 109),(R Z6722 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3246,(R (R (R Z7643 u88 88) u92 92) u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z173,Z3579,(R Z7833 u118 118),Z173⟩,⟨Z1031,(R Z4859 u32 32),Z1031,Z1031⟩,⟨Z1876,(R Z5542 u32 32),Z1876,Z1876⟩,⟨Z2659,(R Z6981 u88 88),Z2659,Z2659⟩⟩,⟨⟨Z341,Z3825,Z341,Z341⟩,⟨(R Z1199 u88 88),(R (R Z5016 u32 32) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2049,(R Z5767 u32 32),Z2049,Z2049⟩,⟨Z2841,(R Z7260 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z507 u78 78),Z4200,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1381,(R (R Z5153 u32 32) u78 78),Z1381,Z1381⟩,⟨(R u107 Z2227 107),Z6346,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3031 107),(R Z7511 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u16 Z792 16),Z4624,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1618,(R (R Z5272 u32 32) u112 112),Z1618,Z1618⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6801,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3299,(R Z7668 u88 88),Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3315 u112 112),(R Z7675 u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4674 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),Z5279,(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨Z2456,Z6811,Z2456,Z2456⟩⟩,⟨⟨Z178,Z3603,(R Z7843 u118 118),Z178⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4864 u32 32),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1883,(R Z5547 u32 32),Z1883,Z1883⟩,⟨Z2665,(R Z7004 u94 94),Z2665,Z2665⟩⟩,⟨⟨Z348,Z3830,Z348,Z348⟩,⟨Z1208,Z5030,Z1208,Z1208⟩,⟨Z2054,(R Z5773 u32 32),Z2054,Z2054⟩,⟨Z2846,Z7286,Z2846,Z2846⟩⟩,⟨⟨Z512,(R Z4214 u32 32),Z512,Z512⟩,⟨Z1403,(R (R Z5160 u78 78) u112 112),Z1403,Z1403⟩,⟨(R u107 Z2233 107),(R Z6386 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),(R Z7526 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3386,Z7725,(R u1 Z36 1)⟩,⟨(R Z934 u86 86),Z4745,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1772,(R Z5303 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2516 113),(R (R Z6852 u94 94) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3675,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1105 22),(R Z4907 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1943,(R (R Z5612 u32 32) u112 112),Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z7086 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨(R u93 Z1287 93),(R Z5060 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2081,(R Z5808 u112 112),Z2081,Z2081⟩,⟨Z2871,(R Z7426 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z579,(R Z4294 u112 112),Z579,Z579⟩,⟨Z1429,Z5194,Z1429,Z1429⟩,⟨(R u43 Z2249 43),(R (R Z6478 u88 88) u118 118),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3083,(R Z7572 u88 88),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R Z7771 u94 94),(R u65 Z69 65)⟩,⟨Z985,Z4770,Z985,Z985⟩,⟨(R u107 Z1827 107),(R Z5353 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6913 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3719,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1153,Z4928,Z1153,Z1153⟩,⟨Z1984,(R Z5663 u32 32),Z1984,Z1984⟩,⟨Z2807,Z7191,Z2807,Z2807⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4082 u32 32),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1318,(R (R Z5083 u78 78) u112 112),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5861,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2949,(R Z7452 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4476 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1542 u29 29) u32 32) u62 62),Z5228,(R (R (R Z1542 u29 29) u32 32) u62 62),(R (R (R Z1542 u29 29) u32 32) u62 62)⟩,⟨(R u45 Z2309 45),(R (R Z6588 u94 94) u118 118),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u118 118) u125 125) 126),(R Z7603 u94 94),(R u126 (R (R (R Z3208 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R Z7790 u94 94),(R u65 Z130 65)⟩,⟨Z1002,Z4795,Z1002,Z1002⟩,⟨Z1858,Z5399,Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z6967 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z325,Z3794,Z325,Z325⟩,⟨Z1188,(R Z4986 u112 112),Z1188,Z1188⟩,⟨Z2029,(R Z5754 u32 32),Z2029,Z2029⟩,⟨Z2828,(R Z7235 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z478,(R (R Z4151 u32 32) u78 78),Z478,Z478⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5128 u32 32) u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2203,Z6296,Z2203,Z2203⟩,⟨Z2987,(R Z7483 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R Z774 u80 80),(R Z4574 u32 32),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1607,Z5249,Z1607,Z1607⟩,⟨(R u45 Z2331 45),(R Z6755 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3263 u125 125),(R (R Z7651 u88 88) u92 92),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7683 u88 88) u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4706 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5286,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),(R Z6823 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z182,Z3613,Z182,Z182⟩,⟨(R u93 Z1083 93),(R Z4878 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1887,(R Z5561 u112 112),Z1887,Z1887⟩,⟨Z2670,(R Z7008 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z352,Z3858,Z352,Z352⟩,⟨(R u22 Z1217 22),(R Z5042 u112 112),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2060,(R Z5778 u32 32),Z2060,Z2060⟩,⟨Z2851,(R Z7401 u92 92),Z2851,Z2851⟩⟩,⟨⟨(R u107 Z545 107),Z4228,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1409 u92 92),(R Z5172 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2237 107),(R Z6416 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3052,(R Z7533 u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R (R Z7735 u92 92) u94 94),(R u1 Z41 1)⟩,⟨Z957,Z4750,Z957,Z957⟩,⟨Z1778,Z5309,Z1778,Z1778⟩,⟨(R u113 Z2520 113),Z6868,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3683,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1109 22),(R Z4912 u78 78),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1962,(R Z5620 u112 112),Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R (R Z7114 u88 88) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3976,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1304,(R (R Z5068 u78 78) u112 112),Z1304,Z1304⟩,⟨Z2088,(R Z5828 u112 112),Z2088,Z2088⟩,⟨(R Z2887 u118 118),(R (R Z7430 u88 88) u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4382 u32 32),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1437,Z5199,Z1437,Z1437⟩,⟨(R u107 Z2270 107),(R Z6490 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3099,(R Z7577 u88 88),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R Z7777 u94 94),(R u1 Z89 1)⟩,⟨Z990,Z4775,Z990,Z990⟩,⟨Z1837,(R Z5374 u32 32),Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R Z6937 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,⟨Z1157,(R Z4932 u112 112),Z1157,Z1157⟩,⟨(R Z1992 u118 118),(R (R Z5667 u32 32) u112 112),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2812,Z7196,Z2812,Z2812⟩⟩,⟨⟨(R u1 Z414 1),Z4096,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,(R Z5103 u78 78),Z1322,Z1322⟩,⟨Z2176,Z5972,Z2176,Z2176⟩,⟨Z2962,(R Z7456 u94 94),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z685 16),(R Z4556 u32 32),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1591,Z5232,Z1591,Z1591⟩,⟨(R u109 Z2313 109),(R Z6658 u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3232,(R Z7623 u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z161,Z3555,(R Z7795 u94 94),Z161⟩,⟨Z1006,Z4822,Z1006,Z1006⟩,⟨Z1863,(R Z5411 u112 112),Z1863,Z1863⟩,⟨Z2646,(R (R Z6973 u88 88) u94 94),Z2646,Z2646⟩⟩,⟨⟨Z331,Z3800,Z331,Z331⟩,⟨Z1192,Z4998,Z1192,Z1192⟩,⟨Z2038,(R Z5758 u32 32),Z2038,Z2038⟩,⟨Z2834,Z7242,Z2834,Z2834⟩⟩,⟨⟨Z489,(R Z4164 u78 78),Z489,Z489⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5135 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2212 43),(R Z6312 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2991 126),(R Z7489 u88 88),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4580 u32 32),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1611 93),Z5254,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2338 45),(R Z6783 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3272,(R (R Z7655 u88 88) u94 94),Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R (R Z7688 u92 92) u94 94),(R u65 Z27 65)⟩,⟨(R u22 Z894 22),(R Z4733 u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1742,Z5292,Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R (R Z6839 u92 92) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z187,Z3639,Z187,Z187⟩,⟨(R u22 Z1097 22),(R Z4894 u112 112),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u45 Z1892 45),(R Z5577 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2674,(R Z7027 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z356,Z3862,Z356,Z356⟩,⟨Z1257,(R Z5047 u112 112),Z1257,Z1257⟩,⟨Z2064,(R Z5783 u32 32),Z2064,Z2064⟩,⟨Z2855,Z7410,Z2855,Z2855⟩⟩,⟨⟨(R u107 Z554 107),Z4238,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1415,(R (R Z5178 u78 78) u112 112),Z1415,Z1415⟩,⟨(R u107 Z2241 107),(R (R Z6456 u88 88) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3070,(R Z7537 u94 94),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R (R Z7739 u92 92) u94 94),(R u1 Z45 1)⟩,⟨Z967,(R (R Z4758 u32 32) u78 78),Z967,Z967⟩,⟨Z1782,(R Z5335 u112 112),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R Z6892 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3694,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1113 22),(R Z4917 u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1967,(R Z5633 u112 112),Z1967,Z1967⟩,⟨(R u22 Z2747 22),(R Z7138 u94 94),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨Z376,Z3996,Z376,Z376⟩,⟨Z1310,(R Z5074 u78 78),Z1310,Z1310⟩,⟨(R Z2097 u112 112),(R Z5843 u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R Z2892 u88 88) u118 118),(R Z7435 u94 94),(R (R Z2892 u88 88) u118 118),(R (R Z2892 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4404 u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u93 Z1506 93),Z5204,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 Z2277 107),(R Z6549 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3103 u92 92),(R (R Z7588 u92 92) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R Z7781 u94 94),(R u65 Z115 65)⟩,⟨Z994,(R Z4779 u112 112),Z994,Z994⟩,⟨Z1844,(R Z5378 u32 32),Z1844,Z1844⟩,⟨(R u49 Z2588 49),(R Z6947 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3761,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1164,(R Z4942 u32 32),Z1164,Z1164⟩,⟨Z1996,(R Z5675 u112 112),Z1996,Z1996⟩,⟨Z2817,(R Z7215 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1326,(R Z5109 u78 78),Z1326,Z1326⟩,⟨Z2180,(R Z5994 u94 94),Z2180,Z2180⟩,⟨Z2975,(R Z7460 u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u16 Z729 16),(R Z4564 u32 32),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1599 93),Z5238,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2319 109),Z6713,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,Z7631,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z166,Z3572,Z7822,Z166⟩,⟨Z1018,(R Z4839 u32 32),Z1018,Z1018⟩,⟨Z1873,(R Z5516 u112 112),Z1873,Z1873⟩,⟨Z2651,(R (R Z6978 u88 88) u118 118),Z2651,Z2651⟩⟩,⟨⟨Z335,Z3820,Z335,Z335⟩,⟨(R Z1196 u88 88),(R Z5013 u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2046,(R (R Z5763 u32 32) u112 112),Z2046,Z2046⟩,⟨Z2838,(R (R Z7253 u92 92) u118 118),Z2838,Z2838⟩⟩,⟨⟨Z501,(R Z4188 u78 78),Z501,Z501⟩,⟨Z1366,(R (R Z5150 u32 32) u78 78),Z1366,Z1366⟩,⟨(R u43 Z2224 43),Z6332,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),(R Z7507 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z786 16),Z4596,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1615,(R Z5269 u32 32),Z1615,Z1615⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6794 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u126 Z3294 126),(R (R Z7659 u88 88) u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,(R Z7700 u94 94),(R u65 Z31 65)⟩,⟨(R Z930 u86 86),Z4739,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1756,(R Z5298 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z6848 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z191,Z3656,Z191,Z191⟩,⟨(R u22 Z1101 22),Z4900,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 Z1925 109),(R Z5593 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2678,(R Z7033 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u16 Z362 16),Z3875,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1281 93),Z5053,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2072,Z5792,Z2072,Z2072⟩,⟨Z2860,(R Z7419 u118 118),Z2860,Z2860⟩⟩,⟨⟨Z559,Z4250,Z559,Z559⟩,⟨Z1422,(R (R Z5183 u78 78) u112 112),Z1422,Z1422⟩,⟨(R u43 Z2245 43),(R Z6468 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3076,(R Z7561 u118 118),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R (R Z7759 u92 92) u118 118),(R u65 Z65 65)⟩,⟨Z979,(R Z4764 u78 78),Z979,Z979⟩,⟨(R u43 Z1793 43),Z5343,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2529 49),(R Z6905 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u22 Z255 22),Z3712,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1149,Z4923,Z1149,Z1149⟩,⟨Z1973,(R Z5646 u112 112),Z1973,Z1973⟩,⟨Z2795,(R Z7142 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z392,(R Z4052 u78 78),Z392,Z392⟩,⟨Z1314,(R Z5079 u78 78),Z1314,Z1314⟩,⟨(R Z2101 u112 112),(R Z5854 u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u113 Z2928 113),(R Z7447 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4432 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),Z5223,(R (R (R u93 Z1516 93) u94 94) u125 125),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩,⟨(R u45 Z2299 45),(R Z6584 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3196 126),(R Z7599 u94 94),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,(R Z7786 u94 94),(R u65 Z125 65)⟩,⟨Z998,Z4785,Z998,Z998⟩,⟨Z1852,Z5386,Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R Z6955 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z310,Z3769,Z310,Z310⟩,⟨Z1174,(R Z4969 u32 32),Z1174,Z1174⟩,⟨Z2020,(R Z5698 u112 112),Z2020,Z2020⟩,⟨Z2821,(R Z7223 u118 118),Z2821,Z2821⟩⟩,⟨⟨Z459,(R Z4136 u78 78),Z459,Z459⟩,⟨Z1341,(R Z5114 u78 78),Z1341,Z1341⟩,⟨Z2198,(R Z6086 u118 118),Z2198,Z2198⟩,⟨(R u126 Z2983 126),(R Z7475 u118 118),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z761,(R (R Z4570 u32 32) u112 112),Z761,Z761⟩,⟨Z1603,Z5243,Z1603,Z1603⟩,⟨(R u109 Z2326 109),(R Z6727 u118 118),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3258 u125 125),(R (R Z7646 u88 88) u92 92),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨Z174,Z3581,Z7834,Z174⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4860 u32 32),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1877,(R Z5543 u32 32),Z1877,Z1877⟩,⟨Z2660,(R (R Z6992 u92 92) u94 94),Z2660,Z2660⟩⟩,⟨⟨Z343,Z3826,Z343,Z343⟩,⟨(R u22 Z1202 22),(R Z5017 u32 32),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2050,(R Z5768 u32 32),Z2050,Z2050⟩,⟨Z2842,(R (R Z7261 u94 94) u118 118),Z2842,Z2842⟩⟩,⟨⟨(R Z508 u78 78),Z4202,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1382,(R (R Z5154 u32 32) u78 78),Z1382,Z1382⟩,⟨(R u107 Z2228 107),(R Z6354 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),(R Z7513 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4632 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1623,(R Z5273 u32 32),Z1623,Z1623⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6802 u118 118),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3301 126),(R (R Z7669 u88 88) u118 118),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33526 ok33526)
