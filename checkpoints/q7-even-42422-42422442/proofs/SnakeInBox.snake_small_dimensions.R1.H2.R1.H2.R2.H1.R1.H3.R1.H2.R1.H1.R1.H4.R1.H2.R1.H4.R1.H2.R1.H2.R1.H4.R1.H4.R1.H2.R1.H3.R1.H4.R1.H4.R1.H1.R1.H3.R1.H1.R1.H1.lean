import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s16357 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 8456732748) (lf 1204359) (lf 1204359)) (lf 99135754527527676485877768) (lf 8523849851) (lf 136352529105016)) (node (node (lf 3959676955) (lf 9003074061943710777406) (lf 3959676955) (lf 3959676955)) (lf 102762974726248130400632852) (lf 3457359) (lf 92367298560030)) (node (lf 12953460905) (lf 1827023) (lf 954870333587488792) (lf 1080956277868068904)) (node (lf 1126004372998078618) (lf 131957302051044) (lf 1008913531129298998) (lf 14228111444))) (node (node (node (lf 11342651529) (lf 1153051256106614792) (lf 11342651529) (lf 11342651529)) (lf 59928820162629) (lf 141303956250817) (lf 102264782405656)) (node (node (lf 1368227) (lf 8781713156148537688168) (lf 1368227) (lf 1368227)) (lf 2023575) (lf 3375457) (lf 837769590141796382)) (node (lf 101167016476820) (lf 1892547) (lf 107214866432030) (lf 12214435894)) (node (lf 69823216705567) (lf 1080995317913796782) (lf 927848738507571264) (lf 1008901982364893230))) (node (node (node (lf 114361021612168) (lf 1062942977796046890) (lf 114361021612168) (lf 114361021612168)) (lf 8781650092566125297806) (lf 3490079) (lf 7822239225953552613400)) (node (lf 26940786663433) (lf 15101272265) (lf 3506545) (lf 116556688949278)) (node (lf 66524816023607) (lf 16443547813) (lf 927848736896958504) (lf 113262583201856)) (node (lf 11806208975238779568176) (lf 9445818463007429755056) (lf 109964250038344) (lf 1008906380545622070))) (node (node (node (lf 12282175639) (lf 7674728341350577111096) (lf 12282175639) (lf 12282175639)) (lf 132506252353743) (lf 3293509) (lf 83571340050456)) (node (lf 61026049777679) (lf 2056347) (lf 3359103) (lf 7822257249148155150376)) (node (lf 12953526425) (lf 132506789159081) (lf 14228676692) (lf 14227767372)) (node (lf 55530505183301) (lf 2039929) (lf 1008922877850550356) (lf 8855392024062220468288)))) (node (node (node (node (lf 4630814725) (lf 1080980467258097748) (lf 4630814725) (lf 4630814725)) (lf 8560262142083443769540) (lf 8523833403) (lf 900803493189894168)) (node (node (lf 4228112411) (lf 8781695121958818873412) (lf 4228112411) (lf 4228112411)) (lf 9003002018649834406036) (lf 3424597) (lf 12885426206)) (node (lf 1466419) (lf 1013431976714764496) (lf 83571205496856) (lf 109962840309806)) (node (lf 173731159212093) (lf 16108069092) (lf 107214598553654) (lf 15033417824))) (node (node (node (lf 1171471) (lf 7674728321559367811092) (lf 1171471) (lf 1171471)) (lf 12249124504285601153092) (lf 141303889133760) (lf 113259898847256)) (node (node (lf 125355601207458) (lf 9003083094431732973676) (lf 125355601207458) (lf 125355601207458)) (lf 8120901717) (lf 3490145) (lf 100063880069150)) (node (lf 134152365310100) (lf 1990851) (lf 113262784528414) (lf 131953610063926)) (node (lf 69823216607263) (lf 62129856946281) (lf 1080969474624847936) (lf 8264979114614571089974))) (node (node (node (lf 10268876947) (lf 8707691961886615994416) (lf 10268876947) (lf 10268876947)) (lf 53331750412365) (lf 3326257) (lf 7379535382582227583000)) (node (lf 57727649128485) (lf 14564270233) (lf 3424633) (lf 109962437656616)) (node (lf 66524816023593) (lf 15638257831) (lf 12215148598) (lf 136352327729216)) (node (lf 106115624272048) (lf 68727597867093) (lf 123158389325900) (lf 8265042167208377647162))) (node (node (node (lf 1677910037) (lf 8707800052675719594040) (lf 1677910037) (lf 1677910037)) (lf 16174948553) (lf 3408201) (lf 8265096191712208519192)) (node (lf 8781442908838841073806) (lf 8389402717) (lf 3473791) (lf 900812289551695912)) (node (lf 106115288604825) (lf 9150634525732254580904) (lf 16644595832) (lf 1015884)) (node (lf 125358554259650) (lf 13872496543863466033208) (lf 116561319805012) (lf 1008911878103760960)))) (node (node (node (node (lf 13356032135) (lf 8707529810309797806088) (lf 13356032135) (lf 13356032135)) (lf 8560262142083443769480) (lf 14020088513050675216444) (lf 92369177608216)) (node (node (lf 86441664369572064459407374) (lf 1153051260133146692) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 974919) (lf 3408215) (lf 14227767326)) (node (lf 8929061901273685835922) (lf 106994141370981130044981282) (lf 89620399243288) (lf 123156980039726)) (node (lf 69823350956091) (lf 69826572574799) (lf 954870335869190202) (lf 16644014200))) (node (node (node (lf 13892706439) (lf 6494001601647080685604) (lf 13892706439) (lf 13892706439)) (lf 43435743043599) (lf 3514795) (lf 136349643374616)) (node (lf 100616656707719) (lf 6510288921) (lf 3342691) (lf 1080969471201902622)) (node (lf 93696104730989123407757334) (lf 15906709733) (lf 131954482479134) (lf 109963645616186)) (node (lf 105565935583414) (lf 62129722499121) (lf 107215269642304) (lf 954863182198439990))) (node (node (node (lf 14295441557) (lf 8707908134668730171440) (lf 14295441557) (lf 14295441557)) (lf 62128917192783) (lf 3522871) (lf 8855301930079440338968)) (node (lf 128104447402149) (lf 1007691) (lf 3187075) (lf 123156577386536)) (node (lf 12416639145) (lf 66528037642313) (lf 12886237248) (lf 113263120072776)) (node (lf 140750441873584) (lf 16712114389) (lf 13087244364) (lf 954865384040333370))) (node (node (node (lf 3825410057) (lf 1153051259327840312) (lf 3825410057) (lf 3825410057)) (lf 696403) (lf 3375437) (lf 1008889887736987672)) (node (lf 62126769446959) (lf 15101305045) (lf 10939990040) (lf 1080956277062467624)) (node (lf 1531963) (lf 16040960235) (lf 1597566) (lf 131955220676686)) (node (lf 13893181639) (lf 141303956283577) (lf 123156242071648) (lf 109959484899400)))) (node (node (node (node (lf 10268778631) (lf 8707691939896383438856) (lf 10268778631) (lf 10268778631)) (lf 7181279307) (lf 14093884496544365527102) (lf 756688308603781144)) (node (node (lf 6510092313) (lf 1153049061915164752) (lf 6510092313) (lf 6510092313)) (lf 1777863) (lf 3391835) (lf 1015838)) (node (lf 12416491669) (lf 1876163) (lf 1597470) (lf 11677974574)) (node (lf 34638576148511) (lf 69826438094895) (lf 107214866972730) (lf 7822257252446690033710))) (node (node (node (lf 1712271) (lf 8707908128071660404772) (lf 1712271) (lf 1712271)) (lf 100949364644900102929465358) (lf 3490073) (lf 7600842268271616311320)) (node (lf 1384489) (lf 15101272277) (lf 3375473) (lf 954876376337989662)) (node (lf 9076653869361651925142) (lf 16443613413) (lf 10939777054) (lf 136351925076026)) (node (lf 4362592313) (lf 13577312605488242360368) (lf 1008916280780783688) (lf 8855392018564662329398))) (node (node (node (lf 3691192343) (lf 1062947375842558002) (lf 3691192343) (lf 3691192343)) (lf 62128917192777) (lf 3326269) (lf 900803496814116888)) (node (lf 8560118009301034123400) (lf 2056413) (lf 3416479) (lf 11275321384)) (node (lf 136902151184567) (lf 108807456308923179341512744) (lf 1597516) (lf 136352864600136)) (node (lf 1630403) (lf 8523817079) (lf 1080977173353726030) (lf 8265042170506912530496))) (node (node (node (lf 972878684850667668) (lf 936856480001851452) (lf 972878684850667668) (lf 972878684850667668)) (lf 1744981) (lf 3490125) (lf 11274616862)) (node (lf 11879702697) (lf 778319) (lf 900827138058944536) (lf 954855488435683368)) (node (lf 33539064487979) (lf 68726792478797) (lf 878307492667850806) (lf 123159530176596)) (node (lf 44535120453701) (lf 9187586568371679461560) (lf 1117024662070427760) (lf 113258019799116))))) (node (node (node (node (node (lf 1597575) (lf 1008919574550937678) (lf 1597575) (lf 1597575)) (lf 99135754527527676485861384) (lf 8389615675) (lf 13087260796)) (node (node (lf 1269907) (lf 8560226106682844512324) (lf 1269907) (lf 1269907)) (lf 134704470204565) (lf 3490127) (lf 11677319198)) (node (lf 132504104607913) (lf 1843297) (lf 1008913529116033048) (lf 1080956278002286632)) (node (lf 1126002723126591642) (lf 131957302051044) (lf 1080963977066709046) (lf 131956428636256))) (node (node (node (lf 13490135177) (lf 8707691943194918322190) (lf 13490135177) (lf 13490135177)) (lf 100344827939109294114947140) (lf 141303956119745) (lf 105563317338136)) (node (node (lf 1400995) (lf 9003074085033454960744) (lf 1400995) (lf 1400995)) (lf 9076798002143725928598) (lf 3408225) (lf 864791188308672542)) (node (lf 134152768077988) (lf 1892515) (lf 107215269134366) (lf 113261912113206)) (node (lf 34638307647519) (lf 1080995317913600174) (lf 954870336271843392) (lf 1008901982499110958))) (node (node (node (lf 7748434236364146507923) (lf 8707718980185845383210) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781650092566125265038) (lf 3522847) (lf 8855256894083166552088)) (node (lf 57727649128487) (lf 16711950553) (lf 3252619) (lf 8456732702)) (node (lf 31339772715033) (lf 15369543845) (lf 1008898686447255592) (lf 116561118134336)) (node (lf 141300197744825) (lf 16443662515) (lf 113262784528460) (lf 9150666024534118629430))) (node (node (node (lf 12282159251) (lf 8707746009480191049784) (lf 12282159251) (lf 12282159251)) (lf 15101206735) (lf 3211591) (lf 7822347312344609701912)) (node (lf 97318524510375) (lf 1810525) (lf 3383707) (lf 8264979106917989695528)) (node (lf 16711688377) (lf 136904835670185) (lf 15033720928) (lf 15033172044)) (node (lf 97926681115941660810297348) (lf 66528306077753) (lf 1080980471888609364) (lf 8855446067257749012544)))) (node (node (node (node (lf 4764852231) (lf 123153759043680) (lf 4764852231) (lf 4764852231)) (lf 7969930299079227113608) (lf 16846250171) (lf 954846689523646488)) (node (node (lf 2080563215) (lf 1153049061109858372) (lf 2080563215) (lf 2080563215)) (lf 9003002017000365523092) (lf 3473749) (lf 13422362654)) (node (lf 12550856883) (lf 1153045214564942040) (lf 89620399226904) (lf 11677564974)) (node (lf 1564735) (lf 1957999) (lf 878307492936286266) (lf 136355548954736))) (node (node (node (lf 25840603750407) (lf 8707908119275567382548) (lf 25840603750407) (lf 25840603750407)) (lf 12249124504285802504260) (lf 141303889002688) (lf 116558433779736)) (node (node (lf 1368103) (lf 1153055660864077932) (lf 1368103) (lf 1368103)) (lf 5973385241) (lf 3514795) (lf 100064014286878)) (node (lf 134152767963284) (lf 8929278100447367282850) (lf 116559171977246) (lf 136351656640566)) (node (lf 106115691405495) (lf 62129856913457) (lf 1080971125838446656) (lf 8855301946572114755638))) (node (node (node (lf 1220755) (lf 1062946276330930224) (lf 1220755) (lf 1220755)) (lf 62127843434573) (lf 3359031) (lf 7822257240352062128152)) (node (lf 57727112224777) (lf 16711884953) (lf 3449251) (lf 11274911784)) (node (lf 66524816023577) (lf 15503777959) (lf 13087719478) (lf 12885917760)) (node (lf 140750441922744) (lf 66528306045013) (lf 131954482479180) (lf 900822188511789114))) (node (node (node (lf 1677910025) (lf 8707908139066776682552) (lf 1677910025) (lf 1677910025)) (lf 16175079633) (lf 3424585) (lf 8855392002071987912728)) (node (lf 8781505959783715618958) (lf 6241820749) (lf 3506559) (lf 7822320299542938452008)) (node (lf 136902151184553) (lf 9150666052579047833768) (lf 1335420) (lf 1032268)) (node (lf 1630279) (lf 13872496543862660726840) (lf 1080987068958376032) (lf 1080969472007602240)))) (node (node (node (node (lf 7305658333200028598407) (lf 6125057697579801018376) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560262142083443753096) (lf 14020088513050138345532) (lf 7379454317788934766616)) (node (node (lf 4362330137) (lf 1153055658179723332) (lf 4362330137) (lf 4362330137)) (lf 581655) (lf 3424599) (lf 15033171998)) (node (lf 12416606357) (lf 1892581) (lf 107212585287704) (lf 131953073193006)) (node (lf 35738356211743) (lf 69826572574767) (lf 1008908582051905594) (lf 16644030584))) (node (node (node (lf 13892968591) (lf 8707691955289546227748) (lf 13892968591) (lf 13892968591)) (lf 61028197523471) (lf 3375385) (lf 10201563160)) (node (lf 127005875314855) (lf 8120901705) (lf 3228009) (lf 954873077803057182)) (node (lf 105015642841255) (lf 16443580645) (lf 136352529055774) (lf 12482871354)) (node (lf 105015844192430) (lf 62129454063665) (lf 109964249628744) (lf 1080963973643862070))) (node (node (node (lf 1745045) (lf 9003074054247129382960) (lf 1745045) (lf 1745045)) (lf 53331750395977) (lf 3178813) (lf 7600959361861928157208)) (node (lf 128104447402121) (lf 1007643) (lf 3219847) (lf 131952670539816)) (node (lf 12416639129) (lf 66528037642281) (lf 12885450816) (lf 116561655005256)) (node (lf 565315) (lf 1117027414004498644) (lf 13087260748) (lf 1008908579434659898))) (node (node (node (lf 84628054252196339615170568) (lf 1062953972912341052) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1745107) (lf 3391821) (lf 1008889887871205400)) (node (lf 62126769446953) (lf 1843421) (lf 13087473688) (lf 92367298854952)) (node (lf 34638710399027) (lf 16040943787) (lf 878301994572759086) (lf 136353267253326)) (node (lf 13490512007) (lf 9445854497302812360920) (lf 123153624596547) (lf 8265096218100487585864)))) (node (node (node (node (lf 11342520455) (lf 1153025967338799112) (lf 11342520455) (lf 11342520455)) (lf 44535388921925) (lf 14093884494345342271550) (lf 756688308737998872)) (node (node (lf 158336117375000) (lf 8781713142954398154832) (lf 158336117375000) (lf 158336117375000)) (lf 2023641) (lf 3440987) (lf 1032222)) (node (lf 16443187365) (lf 1876131) (lf 107214061027358) (lf 102266795671606)) (node (lf 69823216705591) (lf 110620845065368920025317422) (lf 107214866989114) (lf 8264979110216524578862))) (node (node (node (lf 1450121) (lf 1153025969352065062) (lf 1450121) (lf 1450121)) (lf 100949364644900102929432590) (lf 3359007) (lf 783709906368053272)) (node (lf 26940786663461) (lf 14564368585) (lf 3441009) (lf 113258019799070)) (node (lf 9076626847213796245654) (lf 15906676933) (lf 13087260702) (lf 12483280954)) (node (lf 4362592305) (lf 13577312604388730732592) (lf 1080973874818842696) (lf 954863185017077814))) (node (node (node (lf 3691241495) (lf 8707718984583891894322) (lf 3691241495) (lf 3691241495)) (lf 123709085573321) (lf 3440961) (lf 954846689524023320)) (node (lf 8560118009301034107016) (lf 1810587) (lf 3441021) (lf 819747496258879528)) (node (lf 101717107875993) (lf 132506789404873) (lf 13825761358) (lf 13422788680)) (node (lf 1663171) (lf 8121147447) (lf 1117005970372755534) (lf 8855337980866691924032))) (node (node (node (lf 972878684850667656) (lf 1062963868517138492) (lf 972878684850667656) (lf 972878684850667656)) (lf 64327135043605) (lf 3359055) (lf 819747494782369822)) (node (lf 12953460911) (lf 1040479) (lf 107212584878104) (lf 1008898683830009896)) (node (lf 34638576115755) (lf 68727060930637) (lf 107214598144054) (lf 131955623329876)) (node (lf 57729796874311) (lf 9445854497302006923448) (lf 131954482577520) (lf 116556554731596))))) (node (node (node (node (node (lf 1597587) (lf 1008922873085821012) (lf 1597587) (lf 1597587)) (lf 114912455598217) (lf 8523833459) (lf 10200793112)) (node (node (lf 1532059) (lf 8707800059272789360708) (lf 1532059) (lf 1532059)) (lf 9003002018649834406084) (lf 3375445) (lf 12214255646)) (node (lf 16174686377) (lf 12986944728738600517712) (lf 1080971123154092056) (lf 100067235512366)) (node (lf 68723839311931) (lf 16108069098) (lf 1080971125167358006) (lf 136354475212896))) (node (node (node (lf 13490266249) (lf 9003074035555431710734) (lf 13490266249) (lf 13490266249)) (lf 12249052440094493458500) (lf 141303419248833) (lf 109961363914776)) (node (node (lf 1466531) (lf 1153051262549065832) (lf 1466531) (lf 1466531)) (lf 6510288981) (lf 3440993) (lf 954863182198259742)) (node (lf 134152768077972) (lf 1990891) (lf 109964249595934) (lf 116560447045686)) (node (lf 69823216672815) (lf 1080995317645164718) (lf 1008911880586788928) (lf 837769591349788726))) (node (node (node (lf 1220629) (lf 7674674293757002055728) (lf 1220629) (lf 1220629)) (lf 1712209) (lf 3211553) (lf 819738703387082776)) (node (lf 57727112241161) (lf 15101272217) (lf 3375481) (lf 100066832859176)) (node (lf 66524279136297) (lf 7047274567) (lf 11678277678) (lf 123158187999296)) (node (lf 141300197744817) (lf 2007157) (lf 116559171977292) (lf 1080963974449463350))) (node (node (node (lf 12282159239) (lf 9002893914660080746552) (lf 12282159239) (lf 12282159239)) (lf 16174948559) (lf 3293511) (lf 927825094444171288)) (node (lf 96218744414351) (lf 6510321749) (lf 3408255) (lf 837761898123837480)) (node (lf 12416524441) (lf 9150666052579048063176) (lf 15033983072) (lf 16107044940)) (node (lf 116561655931074) (lf 13872496543863466164312) (lf 1117009268907638868) (lf 9150593972437638709312)))) (node (node (node (node (lf 4765048839) (lf 1071984262045827155) (lf 4765048839) (lf 4765048839)) (lf 8560226109437932765320) (lf 68727732084797) (lf 83571205455896)) (node (node (lf 4228112407) (lf 8781713136357328388164) (lf 4228112407) (lf 4228112407)) (lf 729159) (lf 3490133) (lf 622622)) (node (lf 12282388627) (lf 1153045214564942032) (lf 83571205759000) (lf 113261375242286)) (node (lf 35738356244535) (lf 62129856929871) (lf 900827140340645946) (lf 16107143280))) (node (node (node (lf 43433863667727) (lf 9003074038853966594068) (lf 43433863667727) (lf 43433863667727)) (lf 44535523139655) (lf 3350935) (lf 123155503644696)) (node (lf 30239724216359) (lf 6510288969) (lf 3195235) (lf 102262903357470)) (node (lf 1499191) (lf 7315693637) (lf 116561319460894) (lf 12214829110)) (node (lf 106115691405487) (lf 62129722695761) (lf 1116999922857476160) (lf 7822320307239519846454))) (node (node (node (lf 14295408787) (lf 8707718983484380266544) (lf 14295408787) (lf 14295408787)) (lf 53331750412361) (lf 3424567) (lf 837753101896597528)) (node (lf 57727649128457) (lf 1007709) (lf 3473785) (lf 113260972589096)) (node (lf 66524279021593) (lf 1908841) (lf 12483584058) (lf 12885934144)) (node (lf 140750441922736) (lf 16712114419) (lf 136352529055820) (lf 7822347331036307374138))) (node (node (node (lf 1677893641) (lf 8781713129760258621496) (lf 1677893641) (lf 1677893641)) (lf 1080987069898670280) (lf 3457353) (lf 954846692208443416)) (node (lf 1450033) (lf 8389369941) (lf 3539327) (lf 900812292907139112)) (node (lf 136902151184537) (lf 9150666052578913616040) (lf 1597564) (lf 116562057658446)) (node (lf 5302198343) (lf 13872496542763149099064) (lf 1117015865977405536) (lf 954873077803089992)))) (node (node (node (node (lf 1122313) (lf 6493992579054663139336) (lf 1122313) (lf 1122313)) (lf 1663051) (lf 14093884496544902529118) (lf 7822176175558769311768)) (node (node (lf 6509813785) (lf 8707908152260916215888) (lf 6509813785) (lf 6509813785)) (lf 974871) (lf 3490135) (lf 16107044894)) (node (lf 16443187379) (lf 1925349) (lf 92369915805726) (lf 136351119769646)) (node (lf 69823350956087) (lf 62129856700463) (lf 1008913531397734458) (lf 1032316))) (node (node (node (lf 1171593) (lf 1153025969217847332) (lf 1171593) (lf 1171593)) (lf 100949364644900102929465414) (lf 3408153) (lf 10201579544)) (node (lf 100617059360903) (lf 5973286937) (lf 3342701) (lf 109959484866590)) (node (lf 7010591510958326464662) (lf 15638241477) (lf 10939760670) (lf 123157785346106)) (node (lf 1581121) (lf 13577312605488510992464) (lf 927851487487967304) (lf 100063880249398))) (node (node (node (lf 1237015) (lf 1153051258790969392) (lf 1237015) (lf 1237015)) (lf 62127843418185) (lf 3195197) (lf 7822320290746845429784)) (node (lf 128104447385737) (lf 104576584825608356753915930) (lf 3375485) (lf 136350717116456)) (node (lf 106115288719529) (lf 62129453998121) (lf 13087801408) (lf 123158724870216)) (node (lf 581699) (lf 2023543) (lf 954876383787122766) (lf 1008908579568877626))) (node (node (node (lf 828746454143238280) (lf 1071961172301299772) (lf 828746454143238280) (lf 828746454143238280)) (lf 1728707) (lf 3440973) (lf 1080947481909264408)) (node (lf 1369129474381430824) (lf 1810645) (lf 878304192119652376) (lf 8265096200508301541416)) (node (lf 34638710399019) (lf 15772246187) (lf 1008913530592428078) (lf 13825441870)) (node (lf 13893165191) (lf 9445854497302812360888) (lf 123158389555296) (lf 954873080621727816)))) (node (node (node (node (lf 13490004103) (lf 7674728314962298044424) (lf 13490004103) (lf 13490004103)) (lf 59928820162635) (lf 115457101795695841518534718) (lf 95667712540696)) (node (node (lf 303139) (lf 9003074071839315427408) (lf 303139) (lf 303139)) (lf 1777815) (lf 3490139) (lf 954858784151683102)) (node (lf 16443187349) (lf 1925351) (lf 100066497314846) (lf 105565330604086)) (node (lf 34638576082975) (lf 132507191861423) (lf 900827140743299136) (lf 8855274920576303972398))) (node (node (node (lf 1712265) (lf 7674728331454972461094) (lf 1712265) (lf 1712265)) (lf 8781650092566125297862) (lf 3408159) (lf 6863008534118911098904)) (node (lf 22542605918217) (lf 16711885013) (lf 3457393) (lf 113258154016798)) (node (lf 1515577) (lf 15906676901) (lf 11275624488) (lf 109964048269376)) (node (lf 4362575929) (lf 8892402629997261095088) (lf 1117002671837872200) (lf 8855446061760190873654))) (node (node (node (lf 10268893331) (lf 1062950674377441336) (lf 10268893331) (lf 10268893331)) (lf 132505178595529) (lf 3522881) (lf 1008889885857775640)) (node (lf 128654538793122) (lf 1728667) (lf 3473789) (lf 7822239234749645635624)) (node (lf 136901614297241) (lf 132506789388489) (lf 13826023502) (lf 13422805064)) (node (lf 1613893) (lf 8523800631) (lf 113262784905294) (lf 1008911876090331200))) (node (node (node (lf 972878684850651272) (lf 9002893917958615629886) (lf 972878684850651272) (lf 972878684850651272)) (lf 102762974726248130400632900) (lf 3408207) (lf 864783491727163422)) (node (lf 132504104607919) (lf 778271) (lf 927848735823216664) (lf 1008898683964227624)) (node (lf 855786745484361882) (lf 68726792429645) (lf 927848737836482614) (lf 136353669906516)) (node (lf 99135754527527676485877828) (lf 9445854496202495295672) (lf 131954482593904) (lf 123153758814284))))) (node (node (node (node (node (lf 106663500726406) (lf 1008922873220038740) (lf 106663500726406) (lf 106663500726406)) (lf 128106595131529) (lf 8523833451) (lf 837753097467183128)) (node (node (lf 14765211796) (lf 8707908145663846449220) (lf 14765211796) (lf 14765211796)) (lf 8117540287063797563540) (lf 3391829) (lf 12482723870)) (node (lf 16174817457) (lf 141302345441489) (lf 1116999920173121560) (lf 102266258800686)) (node (lf 173727132655674) (lf 15906717924) (lf 107214598537270) (lf 15033401440))) (node (node (node (lf 110512261243017) (lf 8707691946493453205524) (lf 110512261243017) (lf 110512261243017)) (lf 12249124504285802504266) (lf 141303889133792) (lf 10201169944)) (node (node (lf 10773348921001831055364) (lf 1153055660595642472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 5973385289) (lf 3473761) (lf 1080963973643681822)) (node (lf 1098979476094877844) (lf 1925315) (lf 13086851102) (lf 123157516910646)) (node (lf 69823216672799) (lf 1974385) (lf 1008913531800387648) (lf 7822257256844736544822))) (node (node (node (lf 10268876947) (lf 8560118009296671146032) (lf 10268876947) (lf 10268876947)) (lf 44535523156041) (lf 3309861) (lf 819738703521300504)) (node (lf 31339370061861) (lf 16711885001) (lf 3408249) (lf 105564391079976)) (node (lf 66524279136281) (lf 7449927751) (lf 13087653934) (lf 131954281152576)) (node (lf 141300197695665) (lf 66528306159701) (lf 116561319460940) (lf 1080963974583681078))) (node (node (node (lf 1253401) (lf 8560226100085774745656) (lf 1253401) (lf 1253401)) (lf 15101206729) (lf 3375433) (lf 927825094578389016)) (node (lf 7010555477762724118670) (lf 6510321741) (lf 3441023) (lf 8265006128515753967656)) (node (lf 16711622809) (lf 9150666052579048063144) (lf 16107724912) (lf 16643981388)) (node (lf 125357748953282) (lf 13872496543863466164280) (lf 116561319788628) (lf 1008911877969543232)))) (node (node (node (node (lf 11208302727) (lf 140753326932051) (lf 11208302727) (lf 11208302727)) (lf 8560262138234951729288) (lf 14020088513050675347548) (lf 83571339673624)) (node (node (lf 4228112399) (lf 9003074065242245660740) (lf 4228112399) (lf 4228112399)) (lf 974937) (lf 3359063) (lf 13825064990)) (node (lf 12550824083) (lf 1153045214564909264) (lf 107212585271320) (lf 116559910174766)) (node (lf 35738356244511) (lf 62129856897103) (lf 107214866579514) (lf 16107159664))) (node (node (node (lf 11745222791) (lf 1153051256911921172) (lf 11745222791) (lf 11745222791)) (lf 44535523106831) (lf 3482023) (lf 131951596797976)) (node (lf 96218610196615) (lf 8120967257) (lf 3309923) (lf 1008911876090232862)) (node (lf 93696104730989123407855638) (lf 6778560549) (lf 123158389325854) (lf 12214845494)) (node (lf 106115691372719) (lf 62129722695729) (lf 107215269625920) (lf 900819989488533558))) (node (node (node (lf 1253525) (lf 7674728336952530599984) (lf 1253525) (lf 1253525)) (lf 62127843434569) (lf 3506487) (lf 837753102030815256)) (node (lf 97318121824421) (lf 1007699) (lf 3506553) (lf 116559507521576)) (node (lf 12953526455) (lf 66527500754985) (lf 12885426211) (lf 13422395464)) (node (lf 1153027620231119024) (lf 16712114405) (lf 10939760716) (lf 8265096210403906191418))) (node (node (node (lf 3825410069) (lf 9003074058645175894072) (lf 3825410069) (lf 3825410069)) (lf 1728595) (lf 3490121) (lf 954846692342661144)) (node (lf 62125695688745) (lf 8389369933) (lf 107212584501272) (lf 954855485617045544)) (node (lf 136901614182553) (lf 7449976939) (lf 1335422) (lf 123159127523406)) (node (lf 98531217785703672605851654) (lf 141303956283625) (lf 123153624596515) (lf 1080973869248512072)))) (node (node (node (node (lf 40134926082057) (lf 6494001586253917896712) (lf 40134926082057) (lf 40134926082057)) (lf 5302231115) (lf 14093884496544902398014) (lf 8264898033328603856920)) (node (node (lf 6510092319) (lf 8781695128555888640080) (lf 6510092319) (lf 6510092319)) (lf 103367511432038938879508502) (lf 3359067) (lf 16643981342)) (node (lf 16443138197) (lf 1990885) (lf 1335326) (lf 11677958190)) (node (lf 69823350956063) (lf 69826438291503) (lf 1080971125435793466) (lf 7822239238048180518958))) (node (node (node (lf 1450127) (lf 7674728330355460833316) (lf 1450127) (lf 1450127)) (lf 100948774286038799349235726) (lf 3424537) (lf 7379481339386699038744)) (node (lf 8486322021408760414342) (lf 8120901657) (lf 3162479) (lf 8456339486)) (node (lf 9076653869361651925158) (lf 15638241445) (lf 13087244318) (lf 131953878499386)) (node (lf 4362592317) (lf 13577312605488510795824) (lf 954873085252239432) (lf 8265096208204882935862))) (node (node (node (lf 2080579607) (lf 8707691962986127622194) (lf 2080579607) (lf 2080579607)) (lf 62128917192781) (lf 3244349) (lf 900803496679899160)) (node (lf 128105521160329) (lf 1810635) (lf 3391869) (lf 11275305000)) (node (lf 106115288719513) (lf 66527500509225) (lf 1335372) (lf 131954818023496)) (node (lf 1614019) (lf 8121147507) (lf 1008919579315667022) (lf 1080966173606936634))) (node (node (node (lf 972861642219094152) (lf 140750239547452) (lf 972861642219094152) (lf 972861642219094152)) (lf 1728659) (lf 3457357) (lf 83571340443672)) (node (lf 106114751783081) (lf 794719) (lf 878307490654584856) (lf 8855392010868080934952)) (node (lf 34638710399003) (lf 1941613) (lf 1080971124630487086) (lf 13825458254)) (node (lf 1646665) (lf 9445854497302812229816) (lf 123158389571680) (lf 1008916276016054344)))) (node (node (node (node (lf 110511187370119) (lf 9002947931467330224136) (lf 110511187370119) (lf 110511187370119)) (lf 59928551710789) (lf 141303956250849) (lf 100065759117336)) (node (node (lf 1351843) (lf 1153051260938453072) (lf 1351843) (lf 1351843)) (lf 1630359) (lf 3318163) (lf 95665833492510)) (node (lf 16443023509) (lf 1990887) (lf 107214597963806) (lf 109963377180726)) (node (lf 69823216705583) (lf 1080995317913796814) (lf 107215269232704) (lf 8265096203806836424750))) (node (node (node (lf 1712305) (lf 8707664936990316838954) (lf 1712305) (lf 1712305)) (lf 8191291231262545068174) (lf 3440927) (lf 7379517368183718068248)) (node (lf 57727112241189) (lf 14564368537) (lf 3482023) (lf 116556554731550)) (node (lf 35737953558569) (lf 16443547845) (lf 13087604776) (lf 12885524544)) (node (lf 4362543153) (lf 9445818464106941382832) (lf 109964250021960) (lf 1008906380411404342))) (node (node (node (lf 10268893319) (lf 8707718987882426777656) (lf 10268893319) (lf 10268893319)) (lf 14027448521) (lf 3547567) (lf 83571205832728)) (node (lf 128655344099490) (lf 1663131) (lf 3506557) (lf 819747499614322728)) (node (lf 12953526441) (lf 136905372803273) (lf 14228414548) (lf 13825065036)) (node (lf 46734412161093) (lf 16712130743) (lf 113262784921678) (lf 8265096213702441074752))) (node (node (node (lf 1269787) (lf 8707908142365311565886) (lf 1269787) (lf 1269787)) (lf 102762089264516544363790356) (lf 3440975) (lf 954855485616750622)) (node (lf 16174686383) (lf 1843423) (lf 954852741401444376) (lf 9150666016837537234984)) (node (lf 1126004372998078634) (lf 13429734148749317144652) (lf 954870335600754742) (lf 14228095060)) (node (lf 99135164195684672269221896) (lf 2056315) (lf 136352529088632) (lf 136347898544204))))))
set_option maxRecDepth 524288 in
private def p16357 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x66c1ee841691bf051445fc3db07d5222e23d846684ff09c413f46d985fe0c2a36bc35306ae1d5a36ac1ed04011b4e45d820c8da309c40228280891b12ac246447b89c611ea367c3930e151b360d280ac897b12fc25e40ad815a04c226bc3e9026f04dc26b46cb8a7a0fa222fc27305ea014c22f40a9815204941a0812087530bb41d4413789b2131a09ac135054204da1d4c40107b209c415483c907511b2648183e48d8f014403082bf00f10b6e16c82db030119e613883c9050118460178040874b0b141a5c06102a6241a171c023116909be1a586d50cf20b8c1378611012a0adc368836d0d920e9415c86cf04e21b5c17683c90d8e136424388df04f91b1e1a586d50cf209bc30880950da20b8c1b686c901261b1c29f86d306a20e9415c86cf0dae0f2415b84c707ca0f6436c453f85fe109448543cd83be079444543a58cf209bc30880950da20b8c1b686c905fe024c36382fd06160c24212824504c61b5c36c86d30d961b34487821703da0e441d284c087530a04243848d09b212ac26384e509be0f9420a83a9081d09be1e686d105fe0b8c162830904de0184027803d00ed14f645884c6879b09bc17186790a7a14fc04b86c702ae0f3403a8019116e021a1e6c34b0daa22fc15f86cf0dae0f2417282c90d9219e415782fd079a121c26c84a3060a094c36548f58032001a45fc679012e1b1c137815700c2241a171c67905fa0d2c36a82e305e60bd436886cf0dae1b2c157809504e20f2430888bf05921b240ef825304fa22cc18248bf8cf20bcc36880970d8e09bc04a861102ae01841a586d505ea1b3c36b83c9055e1b2c17182fd00f201ec1e68023090e1b2426c825309460c12362c3d911a10b7613988be84df23d436886790dae0d2c36a86c507b609bc308891b05ba245448c491d84e2077c13e491585e61b5c1a586d5078a0f2448a86cf05720a2248dc8f50da20bcc33c826f0c221b5c1a586d50d8a0f6c04389151233029c26284e309c21b6448bc40111c509be47a86d105e60bfc36286790dae09bc16283090616109436c86d30802238c27084e30972243a225c4e3089523d636c8679012a184436286d70802238c27084e3090a246426a82fd06961b5415782e909420c1448b826f0a7a14fc47a808692331b5c17489150799245e36b82e906961b5415782f50d9e1b2c13883c904fa088420749158dae0d2c36a83c900a61b3a472c2f511c923d60b088f500e922f647584c4891f138c247829688db09cc45e445f857e0a2222ec45f08b909be362834b0daa1b1c0a083db0cf20bf402d8093012e184436882c505fe0bcc184836d048a09ac13186c90da61b34159835103da0fac26284cd09c612fc247846d052e07f4138826f03ba1b3c0288286922713a4240c4bf090124460b08074921f0d2c36a824504ce098c36586c90d9a0dec1a88391076924361a888a4921709ac18648f785660d441f5434b91ee1b4446c834a91f30bec0d488f8920306ac0e448f7920223da484c2ad04b20c12483c04f00f1237617f82c311b92416132824292070a44100446184e61182221c45f088524060b1834a889b132c2264437899610da026c04d000d120e084818086971b1c33c86d9032e024c04b86110da20b2c17f82f306160c24122841f0da61b6417d826306da1b3436486cb069607b410b8482895309cc144428584e60a121e7c4ab09510f3602280510d9e09c4152828086570f341e7832a91ff042c0be48fd8806061420848fb859601e247cc393083123de33c853d0a7e025430888f1859623c247ac019116d233616588cc815302a4090445188be11421fdc2c706be0fea479c2cb02da23c602788f0919f233c24348f180f20174477c05f000d236617f82c311b123b625088eb89c6138209cc10b027123a617d83dd032a105a473c04f010d2396028808691c70bec1ee81a7082d23861ee819511a1011e023800691bf077c36548dd85e60c2a46dc4d909ad122624484110996136a46cc2f308460c2a46bc203090e235626c846891a7132c24448d185f61004464841709ae233e26c84e4919b018403c444189561102465c4a90956133a464c4010821231e17f838889870aec17a82868697107c36986d70db20e442008418802302841a5801081bf028c06f446185e20a221fec49f08c1004600880b687eb0fd414d83fc8967130c25941e983ae07a225ac09f015110b621684b489630c4421684b0819f033c04f80e301520c5406e48c5813e0d04054434383ae0d0c0f348c383ae0d0c0f448c1813e0cdc05448bf857622f617a82889177027c1a180a886eb0dd406f437386e603721c4c2f105720c221c2c385062a0e2221dc4e30875225612a835111291c0636a83550eb11bfe38086ff07921bda21cc3c306660f4a218c4c90996116a217c4cd099e10bc218846d087208041498072908f12fc236436d85fe0b04133830886d70db4189836a87630bfc161841f06150c76180831c8427084c1d983b110d5084e42383ad109108361098299041922e60eb8283067e07a245bc083000d22d6164807a9167128c458c4d9090d22be10b822489070e4427583a5846a0e8e2188482863b07c412142e1874a0c741d1417f82ba0b2c03d407d888212ac275407580fa0a7403a417d82fe0b840be48ad86660d92053c2b7028e0fa204ec09d014d) (q (ReplayFast.packedGroup 6 0x100c24a44c185fa1004260891692ab154405c83a50e3a0bf4138895c840311c41134055893a11ac14b83eb0402015409e895492bb25643a6495b8922133a4acc05b122e255e1ee829709cd246603f80868e8b059403a45518aa21d1405c855580a20afc48c45518172008c3a280b9057e01442a885551275255600a807a92a707c411e4951804601d24a7c217092925360f684c88e8b24dc3a2493385ca0a9412981df1265252e0188006927b0d5c46f4745927a1cf43a2874305ca0a943a5873f04a6077c18284a1094623ac458827d01720f243a482770e3a1d3448b8688929305bc4a3c02100e9127e05c827f04fa01141e28167093d207e1ee881e928b0d841348105041a230c06d4439824210e409542a1854201ea4a1c481094d250612484c8927f0cd40f4493d81720b242a88555004624dc49dc07700be011a49bc04f017124b624084e90835235e0ef82eb11ae09fa495c6cb050124a603783e8924b014c14349239236103a115c4730455244e11a8913082922fe16083089167089c168840e8da30474043454f88020f642a746cd878a1b42311c3930831154e20084148a9f0e4420a44bb85a210521bbc3d908020a5c24884e709b6133c1bb44ad88020f6420a444991c622f4053406380c624aa1ebc409071f0f6420b4363828e22fa15ec1f1047d02e639f892501720914463874305d60af4311874b071e04144638743061e1d241e482ab05e60db439e83630e990c3e161841f061d0e3e49280b90e7e1d1c12a873d071b0bcc1b6406580ca12b21b1c36307b2100424288b111a623ac26384db06ef10541f2840f07160d341bb83bc86c70f24176892304f90786459827c81eb00941638363125102e6366892504d61d1c133873d126e1d2439f82630e82188c15e80b90aa6153c3a5838501ea00f415a821705de0dec49c874303c201c4029881083c30ad410b82ef06f60d4449684c708e6089a07ac37b05de0d4410b81ed056a01bc036820108ce11a4235884708f611cc25d84cd046a088c1dd83eb072a0e3c1c681e107ae112407a49378d9a249439f82630e82099c39e826b0e8e24dc3a5493983be09fc1118477091524de1bd82ef0586085c0f682f30e9a10041c8823508fa11cc46d8223081e07740ef83c5050a1d0a49ac913083124ce13f88b1125f128c18244c1892e13aa1d1c3a30981241602983d291ab11cc45748cd83fa2354111482987b2207e20084168d9b0af431188cd027a249448280710d9a1d240a3871d118e1d0c2a8855505e60db4184829b053a20a4025892f103e24c600d8006903f207c1e4874a925f012c08b813b0162001a495c10d0085246617a82870952242619f81e690531cf413c873f03ca077c4144905919a01bc31148cd924a188c463874305561b343a482f306da1cf4491874b118e1d0c1e482ed119a23e629e827c919b24ac1f4488b872a08ea366c2c309c70bcc18444d985ca0f2418288b30501134e1458343025513460f783108997132c1f244b18792029a224c4b10891132e14881fc8993085c11a44c3821604d225fc393034a106a25bc391046912be20088f8895b018c00344ab84960dec111823508f611c224fc2cb123d10be15a842e86e70b2448c430187ba1b320f1c3011209028e051837283a7074c0f1423785f208da140c271050109f6138827c860b0bdc182441785f6105a048c2fd0121106617d8418882b0bec20a441d85f6107211dc2f9047508d617c823484730be411c44978956125a248c4ab092111be255846e8933134c24c445589a6115223bc4bf08ed0a5e2658296893b132c264449389b2124a239c4d908e51256271849483df127c0f7449b89a212da188c4af06211266256831085ab126c16a4497893a0b5224ac49705a9124e24c82d4852f124c14b4491892a0a5a232c491052d07be23281ee88c7118c0f7448785ee242220dc2fb0835029e1ed80a684ef0574466427384e6130a021c277008502de05080b6861b0bfc186430985fe0c22145c27305150a1e139828683cb075c0f241e783ae079a11fc301047d0c3e17f830e81bb028c06e42418602090211ec3010479090e180824282230294088417f80c205fa1bac0a306e9011e003804700ba01da15ec2bd12490f36179830b85fe0b04185438985fe0b0c18542bd8c4609bc4458749057a0adc0a682f305fe0db4135873d07120d5c3a182710e960f241768486857b222c15e874904de1d1c1a982f305fe1554185836d05721cf41b58743079a1cfa496c3eb12570f643a642bd91161d24137874706a60bcc1b6836b057a0ae418382f306da1cf449587430e7a155439f81df03ca220a495c2550e7d0af6311826f05e60af43a3488b85e60ec43a382c305e6188c13782bd8e9a0bec17f8309048a0db4131873f0e7a1d0415a801706aa222a144c2bd05ea09cc0298288925307c412f821085130f441444927917a0fa2199c33307a60c7c1b349258c461d1404a8688809b0bd40268086890f0fb426384d9090e09f4491c1df0e7d24861508078923f01e403a82a1002a0fe41a68202911707b410b83910402222c11a4479895611e248dc48d09bd235646a8472923309a40118077053e084248ac14507b60fa2487c1370821242e0a986c6886310c40e0446b899611aa483c2470ec5138627182fb09c2105a481c40905f6) (ReplayFast.packedGroup 6 0xae414345fb881206441c745d3872225f420c4243848607d400345c5890e096425384bd077516fe1e486cb04f908d612681ed0469135e1ec84d7119112ae10b82ef09550f0e095812107860f4a2ddc1d705ea24922dbc2170b8915de20488128abb06144b7403583ae032c0ed8327065207641908319009e01d44a88947007600d401e84b5070e074411f812b07a623642108987073e0fcc2ae889a8acf041c21081d087e70fcc2b6454f86a6228a1b4c32106320da44c4836689130a9417683c909120a021f9c55906f6159a183c04f04ed0bc627280eb91b6103a065c2f5019501ae0d780ea80ab23641c181d706520c6417e83f30412223402a85d90bf2172c2dd85fb0bfa091c10b81ed07b20bbc159840112260e642bb888907a6178c13883c903be256413e8585090a06bc247808d10f901561908327111a0e7c18c820906ca0bf42df82f10b9a16cc2e985c306a20f64159824f072207b42a7880d112e139c183846b00aa0a5c36a806b09f50bc61908327073e0c641b281d706f6221c45082850bca16dc2f485d506a2224a142c2b905e20a12450c31903ae0ca416083d291270e44450488786520c6413c83d3110d22360ed832703b20c841318995047d221e1bd831906420d940eb8327073e224c0ef8887111a0d4430083910bb5224e2de85c10b6a0f241c888a88b7f082444485d10b7e179a444c1d705830ae417889248413075c0ec832106320b041338209041600941b345bf8c0617fc0eb832706420c641b285bf04aa077c1a8888304c617741cf839111110fce194832106321b641e683d306ca224c2b68005000624342e683f30b660d441e488a6921b0dec4cc890d0b6e16f41e488aa921b0dec0ef890d0bc926660eb889091270c6419483d303ae17e42e585bb0bf6178c0ef83c9112515762ae85710722159a4cbc1d70195248e1e48922932b00cc1d0823c93270d2c2c04383864e0c641c1498984d2213a107c1d703b20b2410745eb931217aa081c10303a126464c8824904a616d24c8c5c3049a16ca065c2bf0195213e0eb81d900460b24105429f85920a7a09cc1d703b204e2151c0950a1d09d6165827503b20f7c03082a2907b02542834837812614ba40ec1ad039903062cf81df0b4502ee427883d018202ec40e80d3106d263e152830492470bb44918280850f0bc414344d9855e136239cc73b0c421c6c4b687389277069c0d0871a925b044c0c0433b867607a2457c19d0d350cde04c860481ab024c04b862c81870acc06140d3866e035425a400f81a6003a1a4c18b0391003e1a4800f016d219e0af80da908b067c0d486868507048c141812081cb039406e4831873210622e2c1ed049a08da1f9c5c70b8a001a1aec0fb03910a7e011837300ee0d7414f81e904150cc6198833907e5205e156824d0609205615682e9060902ce20480b2902709441c8828d082a0a3c1488305128608d2146c4e909d612041e78235051a0c12380c391096e0f74496433580a20bd415f828709520cfc0f380231275081e19a820703cd0ebe4348845075e219a066c35704dd032e0288286819312f425340c384a622ba05fc0bf0192030c0668812817f1c0406580bf102d1c0641888148daf09bc36b87010f15263601b803f047d262e08381cc931302542824987930e26242dd82570b65262612c82530b95261e2f585b9049e175a3a0c74107d520c606288308db30bc415c86d8930b0b9c182498385ce095c182498185ea0a124bfc2f512d525f6168823484c3085c1c8822704c210524bdc40107d222f420a492f85be07d411f41fb83f6123a026c8b7009900be01780068823100c20848af83be0b944578473125d25e620484e092ef006c45b429d853a0a7c1074975848a07d4018823e92d300944b44973842e08e225bc255042e07b425b497185520acc32a495b92b60faa4b7c40306f6104a4b6c401089125ae042808692d30d844b3c26904192556157895492cb00cc0204963812a1902476c8ed0609257e119841c92ab0aa415b8668926f0bac140491985ca0a02465c0950c61188e311807289c31384182479785ca24aa3a6c1df04fd1d2e04a866e8e93069c0d48796882f100449384168e8f0f641ed87ba8e870fa43a0c8cb06091cfe1ec83db0f811cf61e4892a8907070c241445188a213b2216c2a907920bb4495437f885a0dfa38ec15907be0caa270c4e109410fe61e483e882730b1c1af8208826b0a9c49c40d183560f7c0ac813902160fe409a8123066e034425a46898812067c20b4623802a0832260c34107a50fee0af80d8865710841fd40b3833e188a054c159010a06ac0858181026a0494054840b01660caa09cc29d053606ac09c4479826a048c067817c84b70b1423c40b98172096c02884c08aa30d4415983d905f6085c0f68391046a11fc240805509d20b3c20a44c184b6154405c82f1058a0a1c254849f867e079c178836c88f30bcc36c425b8d1224dc12d874a84c311e4275425b8e861cfc17582710172154416282f3074a2464184871d04c20a9c39e825b0e821d3410b84c084c302e42a882c505e60c2412283a50e3a0bac4af874104b6098439e874703be2554148849f0e920f241a8896184fa14f629e83e4893f1d3448b84e509ce22c4235849e92bf085c17582710172154417983a512321c74260874c92bb))) (q (q (ReplayFast.packedGroup 6 0x41c157808512d625fc16b82d9099e0f24296852b0d82043c4c2824901461ae2087c40104d20f6c25084a511d6127440f841506c6062c1c5834d05b60ef4087833b041a001a267c269028e0abc17380a7098e133c45888db079e261412485110802221c207838b0442254c13e876c8a2309a429d853901461af212ec3db055e0b9c17b805b012a09742888619078a0b7432686770fc619b40cc80810812139427584e107ce1104124821501221ac433246198a220974083809507b604b41578873098a12841f48915130a04f412481c90cca18640d9802501fd21ce04a825d0a221fae47587e38c9a240c33b451184ba09a404a82af010a25ac16b82d90a1e142c33b85110942261412480a30cc9199e48a827d0fd61862288c1a700b60f6c21d88eb1112238c20d82d3071602444a982330cc90976157809504ba150c4c282490c6a1f8c2884543894223ac48b86348a2318ac17a82bb0b76021c16f854284bb09a404a83db055e0b9c042896b12fe0b5c16c825d0792140433784ff034e100427082490146198a12ec2af05ce21cc4c2824904ba245c20084e51162236c207822104fa18aa12ec2690a26144433380a3857a09744a980310146001c087818290e7128425184a511d622c424e8917122a19bc439861a925325fc35f48c180de1222439c27d0fd707744b447e388020bdc31080810342182610f84e5105105460c58828821b1824302860900ee043417a82af02a2041c4b58685029e07240c5869b124213ac1e7874b930a094c3454151821a0bd415782bb05ba16ec1e2810712d61a140a781c903161a6c1ec892109ce12741f4814d0a2e09bc02680b102a11b4e0cf84e08c1301dc08682f5055e041c4b58609012a187c0a781c9031618d448684eb079e18fe4c2863d84a61892304c2f5010e0b7c4b58107055e0aec2dd80950c3e053c0e4818b0c6a243427583cf130a09242a1c4f10c52013401882bc80c7020c031410d855e0b9c08685430c121acc3528253029e0c1425088eb020e14d40e486c103162482304c543021a0abc173869b07b2041c342814f0a6a07240c5892109ca139c27588b1093a0f3c4c282530c121fac35a4543821a0abc2a1874b020e18f44b1814f0392062c48684eb079e02544c282530ca918f629a89628a87043415782f710e60f6408386d3012a150c0a781c90316243427284eb079e18844c280810812094c10f86568a870b9c31e85430c7d1b4e15782e70a6a025431f81330c8914d60a7890082670f240f0410d8fc6053c08389010392062c494869103161a6c1ec892109ca139c458849d0c0a09a415782e70fd614d429b8937078a04ac092810d0266001c0a8801d11821b4a49bc3e900de24da494c929125b0254315492985ee21cc48684e5012a18840408409043e18ca490c38f10521024356490d871e20a404a84090c9921ce04a86348fd70f24494867887af06841eb47e38c3e1f8604a86848d6300a415e465182be0d2212ec25d121916a61ec87c680ef21cc3f588730ca216a43f180770d611f6e20084e08b530f242d482bf0fc11ac615782e70fb607842aa87e08b530f141e488a90fc101de32888730b5616a419a804f004f0f8401380768ca321cc3f186b1012a1942439c92110e5249e164834a924b008c488c04f12212486027816100ea0f84213887b8076074210fc8db11620bbc15483c904fa087c1f341e184a6077c0f0830490e71a5442d878289a723ac41444a989a612a210fc21f081d216e04a862e89a70aec269485986860a2a425c25309c1028605088f49087008c164813b91ce011a03bc2c90046239c09d80769083027c090420d803a083241fc1af06b907ce0f9820a8f4f02140d6892d06b9150e1298515834225e20aac155020224020dec1bd037e212c01f887a8747195c329863706f600b41cac39506d20e8c1db4369872a25ca1b3c3c50792224c3cc4323808a014c21686e0853b03cc1374237878a0f2444987a684230f9409bc137081d05ee10b81ed046d05e6027802682eb05d4421885b02f221ca0bac175108205cc41f417582f605d442c40bb8a2a025c2a14043821e010a007c883001e02ea021c05d008507a614d89208277083c1648023008e0c6c19181e906ce0a7207fc0ff04ca2592050c0a5014204ea107c02306d2083a105c211127e082a1f6c083014a044419488b687cf09c41758492851f0f9c14783ec924709541a884be921b0e744a948f985d60aa41a881df11f20fb20adc08112b901ee030802102b601ea28fc2a9124505960b289468a3b147428f800691d314d429b800691cf017c00f807691af021447348d1858a0bcc01e8308804f009c3a248a980a211b244dc191030a226a266c2550999229e1ec819711a122861e482a907b2065c44d8829037a249a233c2f5010a014c04342bd84be0af211bc3d908120e4448941fd85fa085c0f681fd08ce11ec247808b046d133617581df04070adc47b8351098e1334458884704fe01b4101489b87b20bac1e488d0912f0bbc0ef85be91270bcc15c80530951222617d88eb091e0b3c1c7461385d61d321d7c35306a2184a0a8c361004a054406c421384260eba443c3d912f512fe15388d688c70f7425f4363856e0d8a0eac1d508c507be0ea81ee90fb0b944c7480d880223a236ac2b712e11b2e17d83a8850f) (ReplayFast.packedGroup 6 0x182a0cec3db008a051c21680530d2105de30780e787b601140a3842d00a61b02044c08901ce0f6415782e7008a0de402986a50cf210b4242813d11d6054416b40e7820e14d435540898d36039c20082af05ce0bdc02286a100a6022435240e7855e0b9c0228053029e0b5c0c5892109ca22c433c8690811319e4244819d090a05dc475892080570d5c217400d814601dc044800d01ce07540228095055e0b9c02d83db020e14342848677034e014c025866d1266195c10c830509c2128425184a505a60ffc2038405087623ac44488b1093a1e9c048841b0cce18ec015834707320f2c26842198a16143c19c800683ab01dc0518089001a039c0228095055e0f6c33b81d504e2069c17382fd0c9a1f8c040840909ca13ac27084971162086a0eac0530cd904c6124898481cf012c0298045012a0abc17383db020e02ac0d389170802139427088b1048a094c12486790caa198c27f850101c30b5400340ab87b601143378933085a196409e81450c3600944a2400d8112028c03b80ab0ce201dc05180890156039c0a382b700b60f6c022880b043a014c40282eb078e0f2c00684e509ce22c424e84370e9a09fc1b180730fee07741a6801512cd0036029880505d609c440581a70bde17cc042805b05fa0114471841b05a60ffc20387a701c21e840488397073210f421f84991162113414b874d026200340ea40e1871600a4070844f092207ac10c40e1825e04c408480e1030206b43d0421d834e0adc02d83db014e112426282d3087623ac4448091083607ac014838b043308cc0f1880281cf01dc04480a301560114029880b100a0f6c0a382eb056e24ac1e583c704e2069c02d82fd0be617bc3e980810812240c27284e711620f9c24e844d052e1d3410b821906c604c4006834509a103161b18073018a04c2055c04505de02ac339891709ca22c402989550cf219a2055c3db008a051c21682b700b6041c0298807034e245c273849d086e11341b1807302620d34062801501560fec37a40898146039c04a821d0112191216dc01d0c21022604a82af05ce0bf402286470802014c3208679033a121404484d2833b0abc173819c843b01dc05180e705b608721bcc1070a690ce6122825304920ce216dc14f05b50d660188040868704dc1f442db85b601da10ec095043a053c15780450cee0f6402982e70cee0bf441f82d70c9a19b431d818b0102102434484e109ca22c41f3821b843609fa19cc6570cca0b56018801d008108760a78095055e0b9c0228053043a0b5c0c5890d09ca22c433c862a843b0abc17382fd0c9e19bc0408403033b09c426c86790a3e087446982d481cf18b403b80a301ce067408385350f7d0676051807700a6039c15b804505de0ce40ce433d88020f641778057056e0bf413883c90cf210b428f84851162234c0a6837d06f223ac24784c709b620a420a834707ca23240d4818708ae114c259849b06b207b41cd419d820e14d40e487c10f6e062c0ce40e781ce1f4c405805300ae0adc0228081068610241c784e509d6110404883bd067a053c3df43bd805222c417e87a1100a00b4175874d07ce200c3fb821505790d0e0d0880a867b20fc3df40e7808a0adc1778053067209740734339827a053c39f833884bb0bf41ae883f03161ea43e087b70102100c3044129843e1392073c05305de0adc02280e70252097219cc73d0f6d09763ea87cf033b20a446786788253014c17e808108061e2441484e5021b087c3bc40e781ce06840d4879a81cf1f540ce87a28147028c349810d014601dc073862d0f0e051c02d825d0f12069c48b840109ce112422681290792057c19c42dd85ba216219cc98b12fe06b437a83010f3d0a2e19c83d284bb051c042805b07b625ac16c8789034e245c273844d0252120c09740e784ba19c43e980e7101504a60a383db093a1134053812f078a042409240e7810206640a3805b07b6240c204844909ce13ac08383c5093a11342208363025e04c4048834d021202ac01481250252057c37d84b506020d5c18a833d0f421fdc06f826901ce070c1e0425d8c5a09743ea89170802112427383c5079212743e7836305ea12a416e815f051509760a3805b07b606642018789122e112427383c5079211340978109024a04a40af877911760972086c0a30d26028c086862c85b706ac16bc107039109061ce803304810a2e3e483570dc5043605180770f0e015c17e8727029e041c41f89010392062c39a808108061e2441484e509d6087c22080910ac61c443bc8565005200b417a804d0ede021c132892e8147043403b80a305b61814157810705160b5c4c282530d690b5e083828b028e129416b849d12fe24a41b180a70d6a0794499827b0186094c1ab86bb0d0209940af886085170abc3a5812d09421294475849d06c6029c25883c506760bd44bf828b010e0d0c0f3808302520c5c088433b8d661b041ab881f0ca219fa16dc2af012a0b6c19d83bd130a094c32b43bd8fd6128219dc5430c7d0b6e1ed82af05ce25fc16d86770cae19b40d3825303be0c1427084a305a211cc11242db87b60abc1738635034e100431e84e084bb0bd414540a3821a01dc12e860501461a6216bc4a111d6083635689030d85043e0ee827b0c45028e051810f078a0f2416e8690821f029c26288eb0d36240c34340a384d2)) (q (ReplayFast.packedGroup 6 0x4a407b8748813b0bbc04e40d382be0dec17780830252068406980f7831603dc0e44083871a1b54041409d82560aa433c851f091622c41688477098e08a411381df048a22fc04e4115855219e206bc073008a045c06b810107c206740af837b05de0724480818b035a04a4042837b071a045406e818307fe147c095c66f028e1eea06bc0d703160bbc1bd8129071a1b5408a808381060dec17782d108061f443e582551271020e1bd82ef0a3e103c3fa866f09be136c038846f093a020a08ac78111f21d7206bc15f02020722069c2fd075204a40d48798815f02bc03f807306f60e9c1f080d3084e22aa069c07f018b01cc05fc3a7070902be05780a700fe01cc1bd83a705de0f8408c8333023a0e9c1f08427039622940c5835302521bf2057c15f00fe01cc1d380ae8013218c419842d001102be1f0842702020742053c05300fd02763d780a70cb1020e159835104aa1b22004c009065e074c1fe8447013901ce02282ef07c2014c039813d02be020c0ad80af07921bfc0a7866b0f720f6c02b8809122e069c27380bf093a113406240af80e6014c041813d008a053c057407380a6020c08a804500a6020c31781b500e6034c0b8810d01ae02ba086c1ab1202042c23c40e18c2a0514320407387c2014c08e8117033a0f14022808300e5035e0a387b9067a1f1a057c0af085a19ac404896d0f7101ce0da807305e6034c06c890101ae18bc0a3872881b300fc07d830d01ba07140be40d7810a072448081ad015e037421681830cd620243dc83ff0891034e17e81510f1e1cdc0408176817f10cc21a88eb116220a433c8808810706d405f407f81ae0434041807f01c2034c177837b070a053c0af813d05e625ac1f0838d06d606cc0e180d902270f241f0878101be069c0d0823681bf0dac36b887e81b3153c0c040d381c20e14179896b02560dec1c681e501be0f2408983e30c560364069806f1055044e0ea81130c55075601e80d30076084a06fc6d506f60bbc44780df03aa0f642008129042206841034129880204a2103c3510c91075633781df0cb101fe08682f312d6035c070808700fe0bf40a8878f0e6e05de0d0878f0c121dea08ac3c90ef5037e416806f10dd020e08682f312d6035c07083e1078a0464043807f0106057c0a78115066605dc1bd819d0366070c06f41b3861a0c2c452882f075e01b401e8820830305d40c0834305520adc30a417587b60f6436f40df85e625ac1f080df02ea1ce20cec315064a0f4a0bbc13d02b60bf40a880af07d2131c10f87b90cd61124404415b85520adc33540af87b616a2041c10d05e60f8406b80870106038408c896b015e040419988c5078604840ad831702220dec0bb418188061004372417781da0bcc04382df071a20fc01b803f00760c341848895038a0a64063898d01b2194c12583a282b70f841e1831705e6021c041896b0242044418d8319062a0c4c057807f01c20f1417e838d107e00dc01f86d50742090c0ad8177030206840d4879c82b71e3c38987710732221a06cc06f00e22042063c85f011e208a057c2f307c2021c04180e1023225ac0e480d906f602bc19988c507c20f0c0908313062a0c5c08881af0742056c13783531072031c42840af871a02ba06cc3e10392062c179808700fe03844b582fd071a1b5405780d9030305440bb882909ca087c315814d0ded05de33a814d0e0503663bd878f0eae0f6444b40af82ee027c1a083d3063e0ca445688b70036036405880af036505de1e1843901b60c6418d897682b7212443583ab10d9043607080d7036a00341bd817702b60e1408680e71155056e0af83e102320ccc0ad88a506a609ba08cc119051505de0da800d06f6035c07083e1070a0434438882f00de19a41e488ab03a2040430b833306a622920adc3e1084d054620184010fad046e17a811b05b904a6178882882330c5c19283808227209c036881881af035c087c893093e0b0206bc0e1070a06d41f0800d06f60434417862d00da01bc41080d710e104361f080e1084d035e01d803d10aa227c1d988a501ae081c139836a81c306d41d380bf80e602ae179853e81470bf40ad408985fa028c1ed808902c205944a887350102100c05f814501c202ac073c3c90ef1038615482b30fe502fe17e86fd0dea04a448b40ab87d2043426340a38112058448881e905ae00d412e81b300c2018c050408982c225442aa407380ee028c006869300e6183403980ab017e0f6c1738045020e1b0c02986bf1266012c35a826901c2062c0d6869f01121aec072c21704920e64146841a81c309a40258107010a0b5c089818102fa102c06e82db11d102fe0298059028e0f6c15782e7008a1afc49987970d6a09a410684e509ce22c424e843704fe0d8c1a6810e815702ac08385350d5102ae0258053055e011436183d9020e0b9c35486ad0d7e053c204893305ae1ad40c5826909c2092435d808985aa23a2039c2af05ce011404483db00e6014c3058679085a121409e88eb05ae0544055407382ee0f6c15782e7008a051c02c842d01ce1004029804b020e038418284e1094212940c581a511d6127421b82d70d3a0d8c03981130232057c3d3833b002a05f433f840b04d2010407280be81c314b4295824504a6092435980e10d7105de15782e7008a05dc0ce86071206139445880530cf2) (ReplayFast.packedGroup 6 0x64c09580d90de21bbc14e812e81b304ec06c412b830a1cca06cc1410382036422d83c9093a04ac3f6413b81e61d9208ac6db0f6604543d88149053a063c0c2812f87920362095c2b31279047604b811b80121d8a08cc07f074a025c00487fc821b0f141e48893021901fe08c8093036a01fc33041198126025c004865c822f0dec3c7411580121e92089c2f311ad0436004865a82130bcc4b540af844602bc2074101848e253207bc2ed0229039e17688a681c307b4138895a81b310c414740d781ae1fbc1ab86f081af0d4c1a886e881770ba404dc2af0e85010e13483c0804f095405d4009804e010c00482f3058a0c2412d83e1013502f60ef80bc81770bac0ef8351017502f615482eb04f902ee15980d6816f032c0eb833480cb07c412f820a804f010c07080650eaa013c05b802680cb02ec1f080090856010c17a89970aaa0afc45482f5009e2544485846711ce1b4403281b1116e21dc2c981850be102ee00480430b4a169c06c80e6816f010c07080b70eaa013c134829e816f002402183e10856038407b82f5132e155415f88a900a20bd4011837312a20594485846711ce0d6c08d86d100ca06c405b88b7106a206c41d80bd017503de2d285a701cf1f6401182c9009e04ea070c009008607dc06c85550f0e0acc021878907b2065c41484e7093a013c0b2877907920fa40a4826e81bf0bbc47e40d983ee1f9c3f482ef07b2013c2aa81650fbe1b9c1e481df06ae036206ec21509250366154896080870024021807f016218ca06bc27d091622c442384c7099501fe1c6807e81a7065c414407f817202c403f862b114218d2063c2b908c1031623988db116502c604980b8815f07741e28284813b1b64463809b84d610a2021c0430c59020e10b83e680cb065c0c987c08087024c021400b8016001a021c009017100c6110827c8037097c18e4013849600b41b4400b80ca02c400d803103ea004a004c00900160bcc1628309007a244200bc31906420d92005c0090016058443d8910801700240278161002e020c40282a904e217bc2f982fd07c2202c21383d9015e049408480890df602740c5804307960f1c04d87bf00b60514097844f089611342208491098a139c1f5838f08360d5c1a782d3080e0c44048800b046607ba04dc04f122205842f880630135010e0c5804f122205842f88042815f0f84213808310160024027891102c2005c40285f1078a022437d809d0316010e057838f08121f4c0428043013502be17582a909ca139c458849d04fa24540ef87bf124e1fda04ec16105ad02260278164810700240b083e1084e00240278911002e020c042804301120494052809b806a23d2044c3e1033a013c16b81ad11ae0b6404280431222021401a8019000e03740528182810700240278088806f0bf40408403043d005e004805112fe0bd44cb82bf0196005c2aa8008802f239c472816112160cd41f6809f0505002600b838d0012020c00b80af0cee0f6433682a904e202741d383e10cae0d4412a81df03ca00dc1b5888303fa098c33240378012020c00b80af013a19b40f2815f0cae077c12a81b5020207240c5803704c621e404d844508aa062201bc65704aa19dc01b866512021c0432240af815e027205fc04512d502be1c6875b0efe077c17582550f2a0f64101807180de01c449140a787ce139204ec2f30a7e1e32041c10f002d01fe029802a80e708140f340378cee193432b817b0cc900ae15c846112120a1a00bc787001301fc00480a7013a020c1e48073008a0e340628037029e04f41d383850daa0dec1f080af0e8e037c01581a70dba19043d68255002e0362015c66f0df21eec3fa835306c6095400b802a806f0f841c683a7018a0dac179838507920f141bd810d017e00fc01b830d112a07143758655029a031a05fc3c90e8e07240c580bf01c2051c39240c5871a0f240af810102aa07240c58747017e1c940a3862a817f1e0406987528107031405f83c900e60dec1d383e1071a0dac041814f01ae070c08940d781ee2292057c13d07c20e9c1b5818b0386035c45283510fe9020e1c683e1074e0dac1e4837b015e03ec08b83e30106229407381c510fd045e43580f786a21d4a073c1a103520d9a06cc02b11ed035e1ec882909ce127447b83eb06a61baa05fc073018a02fa069c829117a23da05fc15f020202be0e4818b071a0f24057862b07c60e341e4814706f61e043a987251052095441f84e90e1e12f41c983b4815f0f241bd82ef10ba10343a9825510d2098c05787d10f9a0f6413040af84aa1e040bd876c813b002405380e68073109c0e8400980fe01cc1bd80a7015e034c004809d07c202fc45581c70386214c440808f104a0e9c1c6803906d622741d988a2813b0024069807306f6011417780c510de035c04e81290316023c0e48037104902761798045021a027206bc37b05de0bf407b40838df20534337400981a60bcc039837b074e011417783e111720464199819d022e047c08e808301ae062c0d58129013a21ac1a8835302ea002206bc0d90391020e1bd804505de035c0c58129010621ac1a88353071a1bb206bc37b008a0bbc17e80d701ef020c1d481290342192c0a686e081af217442f885710d605cc1a986e507b20c8a069c2f300e60dec02282ef05fa057c06b80c510de034c086809d0752)))) (q (q (ReplayFast.packedGroup 6 0x176c2e185d507920ca418c83d3064e176401c838104ae0dec01f889c8453049411185db03ae0ca418c82f312d6177c022890507b20a142ea842d01c21b2c09e818b0bb210940e541258a52088c00283290452044409284fd045a02542eb412583ae0ca40b080cb009e0492116c2230bb60c0c00485c2845308b427e82290bae08ce04a8528845b053c01a4229874a053c0eb84fd0582175429485dd0452072c21280548453088c2ed82b70316177c11480e0844723642eb81630a52025401a84fc83ff026c02a413582da00d2036c2ab06f60bbc10b824b03da077c09a822308ea11ac03681fe845707b40ef84aa823b05b408e4147854e0d440a34225848e07b413882eb03be235423240eb898e02ec11080ea83330584112403d8ae2001a01dc78b00121d92007c00f0c661a6404a878703321e440048768801f003c396822d0033028405c400f845a02e4007879102da15ac2b688f0801f04b4119875b045a02e411587870ada15ac4888089003200f401d826f009a1da40f283570efe094c0ef800e846708b449280b884571da40cc8791060608aa116c1b5045a1e1c04b8698845b06640ee826b0409066610082c30ada15ac04d878d0ed2095446c84e30172098c3ca8775045a0e4425b821708fa120423984e908320b3434c81990efe024c19a8632845b1e5446e84230172065c34c415f84960dec200815f072205f426a422b80121a62100c38d04021d64181822a840308b412d841f0eae1d6c3ae840103ba0914131874f0ea20bbc1bd8217072205f4100422d871a1a2c1c6862501620e3418188d90eb208ae34580090e9d08a6037820c844f0bb41134143835e073a02ec0590285007e171801f00ba001a113c2a7050108960278062843f025430f421d81fa207210dc21b049a241a10dc75504921d3a10cc0930c61084e19883868423200403f86b6841b0f241ec841682d7108c1c4411d87ea05ac1a6811c8407080c3e2420b80a611b2103c2c30851080e10387c304061eac353809701261ef4321804f02ce234403a420784061eac03f86a6840b10a412d407388be0fc403942038406190c3538205012a1ef2102c8d90f860c0c35380090f65078e173824903c5080e35387b30406160c2c288f28407080c3de88d900121f0a101c7c30606025c03b87b283fb067c1cc8409083907a617683c90d89012602e804903a504760f4811d008a005425f41f5809e1d120d1c39307321dc2038c0710e2102161aa826e80e301c40d1809b0e2901c604280710e2907be20f825a83cf0f6408483d682fb11ec47584c905221052067c0cf0391038e0d5810b02fa053c26180e30391078e1cc8217051a20c20eec2c509c5075602781d382ce23ea00fc05f003e22d20aec249130a057425041d1834e1c020adc8eb08f60e440a8808f02b5071e1bd80f107290716239819880e7117c065833f00a201d403988c68387085c2bb41bd855e1d020d9c25f06b106660ef822482ef020402d81990121054623d88eb02a105ae16583f682bb0be4173894e815b0f6c0a280ac82a308ec11c8291097504660ab82e2820705ac081407185e61c4c38c83d90e160db438481510c3a04643868263118e01c4387411985660f6417d811900ae1a0a0a8c36d0e120b140bb830904c61c3204dc26b061d021617982c307621c4c18487170e321c2c1c2837b04c60b8412288d901720e340de82630e121a0c386819701261c041c8861d0e0a0574436407980f2025430e40798e2e05442a38545009e0584042870f057e239403c805f116d02160a881b30e0a0214383819901020ba402d83db055e0bdc13883c9038609bc0a2891501361314122843b091e028c04881eb042a08b4014823f0e19070e0bc81c2810b013c04288e50e1e0f2417482af0a8e151438581e110861c220a8c097017104960a881248367055c0e286c70e1e06cc1e48716838b018417141b382ae1b1c38781b30e220b9415481c38e12078438540e785d20abc1ec882909c204a427383ad01cd06ce0d188d90e29068e181870b00121a0a0cec2a512310626153861283070bec1bb418185d608aa0bbc24b0aa105d617d895882e70bbc2ae416586aa17120afc4010825056e20d82910ba5050e0a1830082a706a4414415189820482031c0a51081012e0258062828f0f241f2413b83e20452050c157006a013c050412f9286205a095c53d050101f603e809081cb0b9c072411d85360a82038c0710999046612a84b70722085c0f6847f12260b3c14b407b858a01ea064c0c907710456019839d03c504360f6824703fd02b602d81a30159028603180a08213139c073c49d07c902860a9806100ea07a405040c581a602e2006c2e9055e00341bd8257060a031425140e19052233c07b40d983da222a06bc3d9080216fc04d82210685034e08e807f012e0bf41798009071a034c02782c5074a059418486f30b9e1fc405b87b504c605241ab82b30ff60f6c02d80e10ff1034e04b800900fe024c32f409d85520fe203fc3e1036a01fc08e809d01a613944588093012e0e3406b86d501b20114004810d0cb60bb414040d9812e047406b83e1036a01fc04e80930212036206bc3a501ad0366004810d0256039c32d40278792009a03fc07f023a046404b80d7858a0bcc1848009009e044c1c6816504d6155406b81150282) (q (ReplayFast.packedGroup 6 0x494292803f0a46108410e403f85ce085c0eb809909de205c06584a3038a14b200ac039000615a40928991011e075c04a80970186085c173812f055a00fc045815f09ee032c0bf85a3018200540e284690219057e083842102b206ac0e7408b812e025404581510b61022e0928095012e04bc0618399011504be0b9859c8187167c09a84fa81170ab40f682f9018610840af84a108f616dc045812f043a15ca097c8eb07ba238c167848e81870ab404b809505f2075c27b85790196016c1ee82250b45023e092812f03ae025404b808f0b3a167c27b821705ce030a047c09502a2023c0b9c13509f1054609a8512811f057c250847b11d6054411a808f05a210620afc2ad130a20542e8415d826a143a097c1250a4e1494173812f0201030e08080cb08fa07142d1403f807e13d2051c2e7042e1004409403f826a162a001c0a3000614cc0518003007e17b42ff8039107a020420181d70196179413882a502ba173201fc0030146057c061803e82bf02ac01f40c380aa14ca053c3d9055e102436940a3807e029c05580a302721462051c0a30a32025427940a78186029c00184268187029c28c80c3027300242e440c3814e00e428c80a30bd602041578383012a143c20184fb06f6203c0ae40a78a32015401f40a3807e00d60b08034807f000c06180a7007e08242b2403f807e0abc05180a70186000c01c81730272057c09882510b95057e157898502bd05ce01181f5041d029e01f80c3014600e40538989055e05ea053c0c30146029c1c688370a0503ae15d8980814f2624061403f8006028c07585ed0072030c0b980a70bca00fc4c485f8807f17b4128803e81d70e34061c0a3000603ac061417b827204c40afc09909f504e625088eb0bf6057a01fc87d094223ac01f8600824f09b444c40eb860603ac00181270a6217e400485ca824f028c0018039024e16f4300803f09d2120425b85cc824f00e406285250a76093c0bd852681d7028c00180eb04d6049c0ee88c70272141c0498532827303142968537113614ea093c5cd018a149a075c0a30006030e01c80c30b7a16e415785c10bf613ac1e781310b65030e09381390072028c00180c301d505ce04c850682bf026428940c38132025c27780c303ae032c062852c827300e409380a3000609340eb85cd0272128443e80990b8e032c27d413991d617ec1084127800617b4062852e81d7025c29940a38006028c2d640a7857616ea051c0c50a45001615281e08007000c07580a70a2617dc04a853a8007028c001852301d6028c00184f7014e02542d3400380720014001812702be05cc09c81810a36147407d8159039e23a421082e90a62070c2934181800a000c28d81af0a3904e60af813902e60ac401c819b07ba1024293824905ce13820b9c15f014e14ba0afc139014e00e40af8173012a17240c0821707ba015c0d0808108120be413882ab07ce10f4272846512be05da0b9c0a7012a16020a1c0fb0285057e0ac8139024e029c04a883f0ae904fe0ac8142824f049c09cc0eb09e5049e01c80a7024e067c2048139012a078c2934139833e10242978081005a024422184ed1061049e1cc8293052a015c0fe852f09d212044a0852681d7029c0518039026a16bc2cf85a703ae032c2d182a504e2100c0ae80810a45029e05180a711b2148a053c0a30072029c46c80ea82230e4411540eb842e020417c85af01d611f404d85ab071a167425b85b081d7100c0eb83e701af0b042d140a7814607fc2cf40a381d6028c28780a70146044417f82750b0d029e0518111024e02040c780eb007204b428785d1042e0be40eb825b0196107c2f381390c06029c06b40a3822203ac01c80a309f60614177809b0a0a057c28940a3822200e4051818505fe09d40eb825b0196107c2bf82030b120bb40af857a8147044409380390ab2100c04082f9042e0bbc09f827107ce028c27284d5101a05cc12d841f0bf904fe0c281d704b6107c06582ef0bd2057c2f14111824e044407580390a0604fc2fb82170596020417c81d70812032c2f083e709ca17d44068992827f04442e441398812100c30140f3827e03cc0e04127822214bc07584ef03de001400182ff04ea14740c6817111d2061429881b500720c9c190853b073e06c41c88874822300e41118111012e14da01fc191007d044617482cb02e2075c1948005012e14ec0c880cb0a5a04e4093834b022104e626a84df11d60f3c01f881710fa14c429282450271049e18c88fd078a059c0278089096a049a111c0eb012e13ba0c0c2890bc103ae01c80eb030a060404980990a5e026c298852705de057a0c0c0930a750496134813881d7024c29b405980b2255c48140d79206080c01fc4090722106201cc03f09fa00e42d080930a5100fe2ef8529007e175c0eb80d70afa077406582450baa0e3413585b50b8617640ef85dd122e0dec0c084e481af00e4294803f0bae0bfc13a80c50bb500fe01c85a1012e14a201cc5dd007204f401f82230bb6175411485d70b86177c1e482e9055e035a01cc2290bae088c2ed82e903ae0ca418c8039007e17541e983c910ca177c20083d90b8603ac04e403f8452175c0eb80cb046613f201cc12508ce08a42eb82230bb60ba415785d50792170c0f085b50072088c2ed81d7006a25a427e814d0a8100e611485d70446) (ReplayFast.packedGroup 6 0xba43ed4051801e07a4015c10f0031007e028820103ee00aa00cc01f036a00643bc800f05e61a4403f877d076201ec1008781032e100413187610eda031449a8100803f02e4348807500331a4400c8725012e007c05c4019925a025c00c40758ef2236409a877c803f1a4407f87610ac2157c3c08095034e0f74315801f0eda092403a82af11e61df203ac78109c21004007401f81fe1d8400f80f3027a05b40b487530efa09bc12980ca803f157c2b0801f11e21df200fc01f011209ba00fc04f0abe158400f875306ae0acc3b0807511a21de41298985094a127446f80a10e4903f60a6811081df03bc07e40ab8146095c200893310fa128447584af083218e431b838b015504261ee884a81570434001825f015504161ec83c9021220a207fc2e705ca1d8205dc35703cd00361ec82b105d204cc1e480ff001a061c44380bb06de0884196837f08b103fe1ec8401079204dc04e405d80ba0694228881e81f3016c08c8916819f042c0d5814f098623fc067810481d70e4c2a940a584a6205204fc0a5013e048a064c48704b20d54064404386be010a074c4a701de12f407c40bd817a0482023c84f008d00860e481cd02c6109a008c0ff01d60454019839d00420dd400880e8826710044608132828300cc00d413f84e20bb4249413984c6221202cc2fb00b104d60048760822f1ddc0168116807700ec34a413385da0f2415484d6825f04bc3c280d30d2504be35787dd00121f92095c269008d049e0ac8566824b003c3c1837b0ec5048633e81450d45047e0d2881e8233139c2268300815f092c05741178496071a088c2a9041904364a5801a81f30dec07c410582461b3409040839062020c27240d9849e036207ec355077103e612b83b681e70b24011806481d7099412040e782c6159a039c0810812068403940db81fa108409f40d9805a036206bc16d0acd02be1c8840105de0dec10b817d08e21354057407d80fa0414498804081970d5c1ed81bc818f05a44a3404780460b2402380b703e501f60ed807c815707640ed823d0005021610d876f0ebe094c3a8407d83b201f4001408385f2020a03ec265047d01ee1848207061901ce11e823f071600a403e841c80c30bb4200814b07b20f24487809c807f018408c4017807e005c063809b0402003c17981dd04b6091413183ef07e201cc03d80cb1292047c06d407b809e039a01fc01702261cea00bc0c70136005c06b800f070a0f140da8171030a104426f848d010a03b4055876b0f1e045c14e816f00f606c401f40ab8402031c1e2800f11c202ac18383d10e49021606383c5001e061404d801701ae104426e84bd09be123410080eb11c203cc05587250ef61d841bd8255077601ec04240ab844e02ac02282770e4103ce1e880c681b7008407c80da81d70f140c2841109be12343b580ab07a21e0206bc00f05da0bbc2ab83350ec1031e0ee824508be026c06b826f0402003c13180c70ed61e3c3bb878106f60bbc1aa81ed042e0a9c0ef88cc818f0774131809b048a117c17980c701ae09bc100800f032a207c276845d01960614079877b0ee209c415381ed02ea03aa065c195103e13a425e826f021a0a74065410d81960d541dc83bb0722040e1bd875e81d7031c06b826f0402003c04d868d0d2a0dec12a829d06aa0eec25c88eb101a1a6a063c04f018e039e007809b03ba09dc100872f04061c94131872102221c8a06bc16f009e251a065c8d70e6d03163bd876d07221e02061c845115e1cea05ec149028219ea055c2a71239023e10887fe81170ba415788ed095901e61e480bc80db1004073405580f201c2006c2ed001900e600e81b2806b1084081400585ce001200bc88d00050056154812a801b0aa42df40038072000c23380150a32015401a8017001a0a8c1e4808e801b0a8c0da800d012a13ea02ac0170a3204e400a40178a3202ac02a40038a320054001801700720f8403684250b2a025401a84f480db015421340398a32031400a4017800600e400b85190b2a162c12d808a8073000c00b858b012e146200bc017000600e42ca851900da16344c4809509e901b600a800300721654157851903ae025427a859901960ba42c781330b2100e605580178a32015400a80030b2e01b42c683510072093c1f08017024d01b603680450006165c00a83e10072075c1948319079a16541288599120a1364075859080db000c0368595002a14641f081d706520c6404a838309ea032c1f9859107a622ac448827b105d01b602a8518807f00fc0dc81bf109900fe42481bb10bd005628c803f00da16c400a88d90ad101b600a82f3007e00542b480390186043420f85af0b560bfc036827506da15e42ce81d10b3d01b60eb80d709ee0e342ce806d0b3d04362b483890029030e2b4816b0029022e04984f4807f00542b4808b05fe09d401f408b8a9600542b480030072022c2cd819305860bcc18483b104ce165c2c687010b1d022e00a8113007f024c27940158aca15a400a803f0116025404b80c2811715a400a803f0116025c2d58095026a1412060c1ad06b9022e01c8249007e075c0458095012e13dc2d880cb02b6168c250887c811f0254280408b807e022c04a8150811700e4051809502b900fe29880390a4e14ec0518536802b15a40018039024a264404780150a4e148429d83990a36))) (q (q (ReplayFast.packedGroup 6 0x2c00b8013001221f415282790c4a189c12b81310c5e18a409d800f0c3a181408f801109ce00ac22680ad0047009413740138a961524005871f0026080c095861f0fc20022009c0130e42002c38f8009054a260c25088eb001e0024051855301d61c8c1c581410e09004e00b872100161c7c00482a507aa0f64395800f0046080c4c184a111d600b4009870502c60d72011c2c7020e09a4210835f00860efc1b88212802f005c011871b0076011e0d086848077005c0118203001e002c38f8279004a039c492826f0e5603f430f402380120a9417283dd004600ec39b819b12f209243b2403b87ba002c00482a505ca09c417b803b1206066c27384eb12f2127402880548077003c20083dd00120a94172803b09c20924399403b834e1a1a011c00b00120a941728023060a128447589030e6e1cc413480468047002c00482e504e20bdc12280230eae1cdc3b8890303e2139434a840907ba00ea011c2450016041c00780471206139c24e802300a90096083896906c20094461886680ab003c34580e7124a1a5c25886048047240c275844109ca100412283dd00120a94172827106060bdc02d8095010205d40bb849303d600a410a804100e602140118628808f00242a687310d0e0254023862080a3110402d8081012208bc248403b80b6020406e8072802f00ec005871f0d0a1c6c2048009054a0b9413882f7002e24ec0408051060a14542508295087612540ad8091042a1ac439140518a92014201dc00b00120a9417283dd00761534398800f08021a1c0d3809509c21884028c245008d00ee1ee800b00120a94172819b12f2095c128875f001209e43a780f30c4e02543464013831606b440f802d0e09002e00482e50016121c25088eb001e004c01d815900a2015c02a84af01661a1a02bc009001600ec1d3830301f606bc010405580121a0c04a80a10c390146004890102aa0304076826f02ca03241bd86ce8077004c007800905ca002c24384a111d60e9c181802d0076245c40f8683031603ec010403b8d0a15242a588f3002d00b625784630d09004e007801300120b940058487094223ac016872b122e1a5a016c0090606002c1d38427001e004c1728487094223ac34b802b095e055c0a1871480270024172800b090e129424e83d9028e003a005c009054a0b94009800b005a041c00783c9000a00d443e80270076189a013c3d9090a22c447584c7004d00ee12283c904e203dc13e806903f2060a01ac3d909421294475849d004f009c09e809c805b00b434b80e7002500b6009800b01ce00ae4658008802f087c00440118842003c004898b0ace00d40d5813d04de03e410f400b8026005c00781610022002c06b801f0352003c2008009054a0b9401681090ecd002e00482a500aa002c0d48045020a031c06640118026003c2008107002e07dc00482a505ca0c0c060802b007604b40d383dd00220214270403b81ae00b6050872a8057003c00482a500160f240228005018e1ccc05d826e804f0d24414401f80aa1c5200bc009001e1a341298005078a0f2434b84210239004e0098045001224cc3b2401380261e2c00482a505ca1d9412981df000a0c141e284a508d61a5400a862f059605b448f4015812a0022009c1b500120c0c03b876480170f241ec82a505ca09c417b819d01c2005426c808d03f61212004c0090016004c05c820111b20a9c15982b50032007c31840098016004c05c820111b20bcc007810f0a7e006400b802700760f2400483510ed6079c36580bf0e65009e00580130172080446c82f3001e1a5c346802b0a7e009c34a40178016004c05c820103ee236400782f30f26043c29f803b0ece0e140f2801904aa0dec03d81df02721dca009c00b0026014400b802d04d6077410c402d80a2004c00b81b50016081410c4017805a0144005800f0586026c2718201048a098c02b8071002e024c317862900f6189a02bc1970802068c20c84e9090212f402b876502021dc202bc0f101b2040c1db4051801600b4009820105e61a5c02882c30612098c346807b0d1d0146179869707621a52016c00b00261e4c028863501361e3c00b807103ba003c131876b022e1a6a009c02d00260146049869a805b004c0a5800b001e00ac03081b70221004e005800f0026044c03f86048027002c007802b07920f8406982010026023c39d80791236037a009c687001e06440c280508017004c00580b901aa1a4a005c69300ce058c2b380130c5a002c39a800f08060a2400c82ab04e20bf402b80810f120684016872700b2240c27284eb116204fc2208215012200a4118876f057a1d543b18125070a02ba033c78502361a4a009c5630aca02243b188f10f0a0024349400b8d261d8c004878500ce035405c81630ace019c06a80b90f12002c393800f0802238c274848109ca22c40b1828900321e0c0608763024a0e14038805d002609bc3b780f50eaa02be0f281df031201bc431408982c2059c097402d8c5a02c4005c28902b218b402b82fb0ac615940448735010210240d081270f0620fc03880b30726139427484eb097a11040488029005a1dbc00780af04de012c00540af803204fc10a82bd0eaa1d8c12a80ee81130a240ac862d00320aac0d581cb001e10841768783018201c425784e51162033a03dc00f015e0e44115801880eb) (ReplayFast.packedGroup 5 0x10400e868a80270f64004800b0562001c05c80750116066c023838b016a01aa008c009001e0ba400580950d0e003434b83d90562001c05c825700ea029c0c5819b008e1a0c0a7835c801b000c14480188017002c313800f00120b9c005800d09e213cc00380b90006006417a80110c3e004c31081a10512014c0a7804d107e18c4043801f07b20b7c07280a712ea18a2009c00308ce0062008c00b0006006400884670c410046001801900160024006891709d60f3c052862505761104273849d034e13c42798007060605dc01482890416013431883c500020abc036891500ee09bc134807c801b1814005c0070172000c00c8199016d001e00180190012026404b86050a32145c19a4003800e002c00180b9066e0022003c00f0016001c0068696800f002c00180b900120f2434680050d160b240bc834b017a001c088400d83aa012428c851711dd002e00180b9012e0022003c197032a1a12001c00b000600340038009012a02843124007800e249c0014007801a001c0088013002a18841eb84e5001e00dc3134015802200340018009054a0b9407180cf003e003c24288eb02a5004e00a800c802300ac0064007801a002404a8011008a000c0a78063058e003c200804b001a09e427980a90c4202040d0883f000e1874313801d01060194314401180060f7c007814f065600340048011078a0674242809511d618bc257883f0c39004600183df001e053c195800d0012034404f885b0006012c0a7800d0012005431081a1107e02ac313400d8016000c3458279007e181400684e709d612741e7800f00221a5438e80250d2e09bc1ec814d0139004600482a500450036007800300161a2c01f8605036a0024152801100261a54083871d0d2e0f6401380f70d1201bc006401380120e4c059868702aa1a3413780e913050046001800906061a0c07d81af0042000c34180fb00161a2c00482a501b61a5c01a80168007004c1ee8003094223ac008800f122e207c08f855303160e2c00d868f07221a54083898b006a108434b401b803600cc341401180061284475801300161a2c48b800e8007002c0048003012a1a2c0048003012a0a9400886950047260c3464011802600240018095054a004400bc0090d1a1a0c098813b0d1d0046007827900ba008a001c00b002200b400b80030a2e1a2c28c812a805b002443e82a5130609443a7827901e61d7a00bc009054a09e43ab80f30eca04c43b840038026069c008800b001221f415282e50006041c06b874f001e1d641e48027006204a2001c011000615642ab812a8007004400482a50262005c001855b0255005e13c80f28023)) (q (ReplayFast.packedGroup 2 0x240008635012a1a6a000c0030032119c004800b012a1a3400380b90012002c04a80110d2a041c00782e90d0e003434b83d90a2e14640018019009a000434180c3014e0394129868f00721a2a000c0090016025428b8003003214640268001000e02e40088695020e003c343800d0d2e00bc009824504a6) (ReplayFast.packedGroup 1 0x380030002002402785710ade1e4c42180b70ed61d7400c80050792003a003c003009e074c0b3804900c6017c000803c8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16357 : (runProg 6 (evenMask 217) (s16357,get4 s16357 0) p16357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h70 h72 h78 h79 h90 h94 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16357 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5837 u102 102) u126 126) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1862,(R u45 Z3108 45),(R Z4728 u127 127)⟩,⟨⟨(R u45 Z634 45),Z7813,(R u45 Z634 45),(R u45 Z634 45)⟩,Z2178,Z3684,(R (R Z5206 u79 79) u126 126)⟩,⟨(R u72 Z1244 72),(R u109 (R u107 Z2419 107) 109),Z4100,(R Z5413 u126 126)⟩,⟨(R Z1515 u94 94),(R (R Z2781 u102 102) u126 126),Z4496,(R (R (R Z5498 u22 22) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z6880 u64 64),(R u72 Z184 72),(R u72 Z184 72)⟩,Z1955,Z3308,(R (R Z4955 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7843,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u107 Z2240 107),Z3758,(R Z5247 u79 79)⟩,⟨(R (R u90 Z1354 90) u94 94),(R u113 Z2513 113),(R Z4212 u79 79),(R (R (R Z5446 u22 22) u86 86) u102 102)⟩,⟨Z1588,(R Z2835 u127 127),Z4564,(R Z5579 u126 126)⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),(R Z7601 u94 94),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,Z2046,Z3465,Z4996⟩,⟨Z995,(R u107 Z2273 107),Z3831,(R (R Z5302 u79 79) u127 127)⟩,⟨Z1420,(R u113 Z2557 113),Z4288,(R (R Z5466 u22 22) u86 86)⟩,⟨(R Z1647 u64 64),Z2892,(R Z4620 u127 127),(R Z5701 u127 127)⟩⟩,⟨⟨⟨(R u107 Z548 107),Z7748,(R u107 Z548 107),(R u107 Z548 107)⟩,Z2083,Z3639,(R (R Z5035 u102 102) u127 127)⟩,⟨Z1167,(R u109 Z2327 109),Z3880,Z5367⟩,⟨(R u90 Z1451 90),Z2673,(R (R Z4348 u22 22) u86 86),(R (R (R Z5482 u22 22) u86 86) u102 102)⟩,⟨Z1743,Z3052,Z4676,Z5775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5859 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1884,(R u45 Z3121 45),(R Z4928 u79 79)⟩,⟨⟨(R u16 Z727 16),Z7824,(R u16 Z727 16),(R u16 Z727 16)⟩,Z2204,Z3710,(R (R (R Z5212 u22 22) u79 79) u86 86)⟩,⟨Z1254,(R Z2483 u80 80),(R Z4113 u126 126),(R (R Z5422 u22 22) u86 86)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z4512 u127 127),(R (R (R Z5502 u22 22) u86 86) u127 127)⟩⟩,⟨⟨⟨Z300,Z7272,Z300,Z300⟩,(R Z1968 u6 6),(R (R Z3312 u126 126) u127 127),(R (R Z4959 u22 22) u86 86)⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z7849,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,(R u43 Z2245 43),Z3762,(R (R Z5256 u79 79) u126 126)⟩,⟨(R (R u90 Z1358 90) u94 94),(R u113 Z2518 113),(R Z4228 u79 79),(R (R Z5450 u22 22) u86 86)⟩,⟨Z1592,Z2841,Z4574,Z5658⟩⟩,⟨⟨⟨(R u90 Z488 90),Z7648,(R u90 Z488 90),(R u90 Z488 90)⟩,Z2051,Z3551,Z5003⟩,⟨Z1002,(R u107 Z2277 107),Z3860,(R (R Z5318 u22 22) u86 86)⟩,⟨Z1431,(R u113 Z2605 113),(R (R Z4322 u22 22) u86 86),(R (R Z5470 u22 22) u86 86)⟩,⟨(R (R Z1672 u80 80) u94 94),Z2958,(R Z4632 u102 102),Z5720⟩⟩,⟨⟨⟨(R u16 Z566 16),Z7755,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u72 Z2094 72),Z3653,Z5042⟩,⟨Z1197,(R u45 Z2332 45),Z3884,(R Z5382 u102 102)⟩,⟨Z1456,Z2678,(R (R Z4360 u22 22) u86 86),(R (R (R (R Z5486 u22 22) u86 86) u102 102) u126 126)⟩,⟨(R (R Z1782 u66 66) u102 102),(R Z3075 u64 64),(R Z4692 u127 127),(R Z5782 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z6760,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1888,(R Z3181 u64 64),(R (R Z4937 u22 22) u86 86)⟩,⟨⟨Z750,(R Z7829 u64 64),Z750,Z750⟩,(R u43 Z2222 43),Z3718,(R (R (R Z5216 u22 22) u79 79) u86 86)⟩,⟨Z1306,(R u49 Z2505 49),(R Z4118 u127 127),(R (R Z5426 u22 22) u86 86)⟩,⟨Z1576,Z2795,Z4532,(R (R (R Z5506 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u72 Z333 72),Z7399,(R u72 Z333 72),(R u72 Z333 72)⟩,Z2009,Z3337,(R (R Z4963 u22 22) u86 86)⟩,⟨Z970,(R u43 Z2249 43),Z3774,(R Z5273 u79 79)⟩,⟨Z1385,(R u113 Z2549 113),(R Z4240 u79 79),(R (R Z5455 u22 22) u86 86)⟩,⟨(R (R Z1621 u79 79) u127 127),Z2856,(R Z4588 u127 127),(R Z5681 u102 102)⟩⟩,⟨⟨⟨(R u78 Z498 78),Z7678,(R u78 Z498 78),(R u78 Z498 78)⟩,Z2057,Z3579,Z5017⟩,⟨Z1019,(R u45 Z2309 45),Z3866,(R (R Z5322 u22 22) u86 86)⟩,⟨(R u90 Z1441 90),Z2645,(R (R Z4330 u22 22) u86 86),(R (R Z5474 u22 22) u86 86)⟩,⟨(R (R Z1677 u80 80) u94 94),(R u90 Z2988 90),(R (R Z4644 u102 102) u126 126),(R Z5742 u127 127)⟩⟩,⟨⟨⟨(R u16 Z582 16),(R Z7765 u64 64),(R u16 Z582 16),(R u16 Z582 16)⟩,(R u45 (R u43 Z2103 43) 45),Z3671,(R Z5049 u126 126)⟩,⟨Z1210,(R u109 Z2356 109),(R (R Z4062 u22 22) u86 86),(R Z5393 u102 102)⟩,⟨Z1466,(R u113 Z2708 113),(R (R (R Z4368 u22 22) u86 86) u127 127),(R (R Z5490 u22 22) u86 86)⟩,⟨(R u107 Z1815 107),Z3091,(R Z4702 u126 126),(R (R Z5794 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u72 Z172 72),Z6844,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u45 Z1898 45),(R Z3235 u64 64),(R Z4950 u126 126)⟩,⟨⟨(R u16 Z796 16),(R Z7836 u64 64),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u107 Z2228 107),Z3735,(R (R (R (R Z5220 u22 22) u79 79) u86 86) u126 126)⟩,⟨(R u90 Z1347 90),(R u113 Z2509 113),(R (R (R Z4196 u22 22) u79 79) u86 86),(R (R (R Z5430 u22 22) u86 86) u127 127)⟩,⟨Z1584,Z2807,(R Z4548 u126 126),Z5536⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z7479,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,Z2020,Z3437,Z4972⟩,⟨Z989,(R u107 Z2269 107),Z3826,(R Z5292 u79 79)⟩,⟨Z1409,(R u113 Z2553 113),(R (R Z4250 u79 79) u127 127),(R (R Z5461 u22 22) u86 86)⟩,⟨(R u16 Z1631 16),(R Z2865 u64 64),Z4604,Z5694⟩⟩,⟨⟨⟨(R u43 Z522 43),(R Z7701 u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,Z2066,Z3604,(R Z5028 u127 127)⟩,⟨Z1040,(R u109 Z2316 109),Z3875,(R (R (R Z5326 u22 22) u86 86) u127 127)⟩,⟨Z1446,Z2651,(R (R (R Z4340 u22 22) u86 86) u102 102),(R (R Z5478 u22 22) u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R u43 Z3005 43),Z4660,Z5756⟩⟩,⟨⟨⟨(R Z614 u80 80),(R Z7776 u94 94),(R Z614 u80 80),(R Z614 u80 80)⟩,Z2155,Z3677,(R (R (R Z5193 u22 22) u79 79) u86 86)⟩,⟨(R u72 Z1233 72),(R u45 (R u43 Z2393 43) 45),Z4088,(R Z5407 u127 127)⟩,⟨Z1471,Z2742,Z4476,(R (R Z5494 u22 22) u86 86)⟩,⟨Z1838,Z3102,Z4712,(R (R Z5821 u102 102) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z5845 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1863,(R u45 Z3115 45),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z7818,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z2201,Z3686,(R (R (R Z5208 u22 22) u79 79) u86 86)⟩,⟨Z1245,Z2435,Z4104,(R Z5414 u127 127)⟩,⟨(R Z1517 u94 94),(R (R Z2783 u86 86) u102 102),Z4498,(R (R Z5499 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z7133,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1964,Z3309,(R (R Z4956 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7844,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u107 Z2241 107),Z3759,(R Z5248 u79 79)⟩,⟨(R (R u90 Z1355 90) u94 94),(R u113 Z2514 113),(R Z4216 u79 79),(R (R Z5447 u22 22) u86 86)⟩,⟨Z1589,(R Z2837 u127 127),Z4568,(R Z5580 u127 127)⟩⟩,⟨⟨⟨Z455,Z7608,Z455,Z455⟩,Z2047,Z3467,Z4998⟩,⟨Z996,(R u107 Z2274 107),Z3854,(R (R (R Z5312 u79 79) u126 126) u127 127)⟩,⟨Z1421,(R u113 Z2558 113),Z4294,(R (R Z5467 u22 22) u86 86)⟩,⟨Z1658,(R u113 Z2928 113),(R Z4624 u102 102),Z5702⟩⟩,⟨⟨⟨(R u107 Z554 107),Z7750,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u72 Z2084 72),Z3644,Z5036⟩,⟨Z1175,Z2329,Z3881,Z5368⟩,⟨(R u90 Z1452 90),Z2674,(R (R Z4350 u22 22) u86 86),(R (R (R Z5483 u22 22) u86 86) u102 102)⟩,⟨Z1755,Z3067,Z4680,Z5779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z5868 u126 126) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1885,(R u109 Z3151 109),(R Z4931 u79 79)⟩,⟨⟨(R u16 Z729 16),(R Z7826 u64 64),(R u16 Z729 16),(R u16 Z729 16)⟩,Z2206,Z3712,(R (R (R Z5213 u22 22) u79 79) u86 86)⟩,⟨(R u90 Z1281 90),(R Z2484 u80 80),(R Z4114 u126 126),(R (R (R Z5423 u22 22) u86 86) u102 102)⟩,⟨Z1572,Z2787,Z4516,(R (R Z5503 u22 22) u86 86)⟩⟩,⟨⟨⟨Z317,Z7283,Z317,Z317⟩,(R Z1969 u6 6),(R (R Z3313 u126 126) u127 127),(R (R Z4960 u22 22) u86 86)⟩,⟨⟨Z936,(R Z7851 u64 64),Z936,Z936⟩,(R u43 Z2246 43),Z3763,(R (R Z5257 u79 79) u127 127)⟩,⟨(R (R u90 Z1359 90) u94 94),(R u113 Z2521 113),(R Z4230 u79 79),(R (R Z5451 u22 22) u86 86)⟩,⟨Z1599,Z2847,Z4576,Z5668⟩⟩,⟨⟨⟨(R u90 (R u78 Z491 78) 90),(R Z7656 u94 94),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,Z2052,Z3572,Z5006⟩,⟨Z1005,(R u107 Z2278 107),Z3861,(R (R (R Z5319 u22 22) u86 86) u102 102)⟩,⟨Z1432,(R u113 Z2617 113),(R (R Z4324 u22 22) u86 86),(R (R (R Z5471 u22 22) u86 86) u126 126)⟩,⟨(R (R Z1674 u80 80) u94 94),Z2960,(R Z4636 u102 102),(R Z5724 u127 127)⟩⟩,⟨⟨⟨(R u16 Z570 16),Z7759,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u72 Z2095 72),Z3654,Z5043⟩,⟨Z1199,(R u45 Z2334 45),Z3885,Z5384⟩,⟨Z1457,Z2679,(R (R (R Z4362 u22 22) u86 86) u126 126),(R (R (R (R Z5487 u22 22) u86 86) u102 102) u127 127)⟩,⟨Z1784,(R Z3077 u64 64),Z4696,(R Z5784 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z139,Z6779,Z139,Z139⟩,Z1889,(R Z3182 u64 64),Z4943⟩,⟨⟨(R u16 Z783 16),(R Z7832 u64 64),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u43 Z2223 43),Z3719,(R (R (R Z5217 u22 22) u79 79) u86 86)⟩,⟨(R u90 Z1336 90),(R u113 Z2506 113),(R Z4120 u127 127),(R (R Z5427 u22 22) u86 86)⟩,⟨Z1578,Z2796,Z4534,(R (R (R Z5507 u22 22) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u72 Z336 72),Z7449,(R u72 Z336 72),(R u72 Z336 72)⟩,Z2015,Z3432,(R (R (R Z4964 u22 22) u86 86) u126 126)⟩,⟨Z971,(R u43 Z2250 43),Z3795,(R Z5279 u79 79)⟩,⟨Z1397,(R u113 Z2550 113),(R Z4244 u79 79),(R (R (R Z5456 u22 22) u86 86) u102 102)⟩,⟨(R (R Z1624 u79 79) u127 127),Z2859,(R Z4592 u102 102),(R Z5683 u102 102)⟩⟩,⟨⟨⟨(R u90 (R u78 Z504 78) 90),Z7683,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,Z2060,Z3598,Z5022⟩,⟨Z1025,(R u45 Z2311 45),Z3868,(R (R Z5323 u22 22) u86 86)⟩,⟨(R u90 Z1442 90),Z2646,(R (R Z4331 u22 22) u86 86),(R (R Z5475 u22 22) u86 86)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z2993 u126 126),(R (R Z4648 u102 102) u127 127),(R Z5745 u126 126)⟩⟩,⟨⟨⟨Z589,(R Z7772 u94 94),Z589,Z589⟩,(R u109 (R u107 Z2129 107) 109),Z3672,(R Z5050 u127 127)⟩,⟨Z1219,(R u109 (R u78 Z2359 78) 109),(R (R Z4064 u22 22) u86 86),(R (R Z5395 u102 102) u126 126)⟩,⟨Z1467,(R u113 Z2720 113),Z4376,(R (R Z5491 u22 22) u86 86)⟩,⟨(R u107 Z1819 107),Z3099,(R Z4703 u126 126),Z5802⟩⟩⟩,⟨⟨⟨⟨(R u72 Z173 72),(R Z6862 u64 64),(R u72 Z173 72),(R u72 Z173 72)⟩,Z1944,(R Z3236 u64 64),(R Z4951 u127 127)⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z7837,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,(R u107 Z2229 107),Z3737,(R (R (R (R Z5221 u22 22) u79 79) u86 86) u127 127)⟩,⟨(R u90 Z1348 90),(R u113 Z2510 113),(R Z4200 u79 79),(R (R Z5443 u22 22) u86 86)⟩,⟨Z1585,Z2810,(R Z4552 u127 127),Z5537⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R Z7545 u64 64),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,Z2021,Z3460,(R Z4977 u126 126)⟩,⟨Z990,(R u107 Z2270 107),Z3828,(R (R Z5296 u79 79) u126 126)⟩,⟨Z1410,(R u113 Z2554 113),(R (R Z4252 u79 79) u127 127),(R (R (R Z5463 u22 22) u86 86) u127 127)⟩,⟨(R u16 Z1633 16),(R Z2866 u64 64),Z4608,(R Z5697 u127 127)⟩⟩,⟨⟨⟨(R u43 Z531 43),Z7708,(R u43 Z531 43),(R u43 Z531 43)⟩,Z2080,Z3616,(R Z5030 u102 102)⟩,⟨Z1041,(R u109 Z2317 109),Z3876,(R Z5355 u102 102)⟩,⟨Z1447,Z2660,(R (R Z4342 u22 22) u86 86),(R (R (R Z5479 u22 22) u86 86) u126 126)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R u43 Z3009 43),Z4664,Z5757⟩⟩,⟨⟨⟨(R Z616 u80 80),(R Z7783 u94 94),(R Z616 u80 80),(R Z616 u80 80)⟩,Z2175,Z3680,(R Z5196 u79 79)⟩,⟨(R u72 Z1235 72),(R u45 (R u43 Z2394 43) 45),(R Z4092 u102 102),(R Z5410 u126 126)⟩,⟨Z1477,Z2748,(R Z4484 u102 102),(R (R Z5495 u22 22) u86 86)⟩,⟨Z1843,Z3103,(R Z4716 u126 126),(R (R Z5826 u102 102) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z5855 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1876,(R u45 Z3117 45),(R (R (R Z4922 u22 22) u79 79) u86 86)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z7819,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z2202,Z3707,(R (R (R Z5210 u22 22) u79 79) u86 86)⟩,⟨(R u72 Z1246 72),(R Z2456 u64 64),Z4108,(R (R Z5419 u22 22) u86 86)⟩,⟨Z1523,(R (R (R Z2784 u86 86) u102 102) u126 126),Z4500,(R (R Z5500 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z7168,(R u72 Z186 72),(R u72 Z186 72)⟩,(R Z1965 u6 6),Z3310,(R (R Z4957 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7845 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2243 43),Z3760,(R Z5252 u79 79)⟩,⟨(R (R u90 Z1356 90) u94 94),(R u113 Z2515 113),(R Z4220 u79 79),(R (R Z5448 u22 22) u86 86)⟩,⟨Z1590,(R Z2838 u127 127),Z4570,(R Z5655 u102 102)⟩⟩,⟨⟨⟨Z459,Z7646,Z459,Z459⟩,Z2049,Z3470,(R Z5000 u126 126)⟩,⟨Z999,(R u107 Z2275 107),Z3858,(R (R Z5315 u22 22) u86 86)⟩,⟨Z1422,(R u49 Z2578 49),(R (R Z4314 u22 22) u86 86),(R (R Z5468 u22 22) u86 86)⟩,⟨Z1660,Z2946,(R Z4626 u102 102),(R Z5703 u126 126)⟩⟩,⟨⟨⟨(R u107 Z558 107),Z7752,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u72 Z2085 72),Z3649,(R Z5040 u126 126)⟩,⟨Z1186,(R u45 Z2330 45),Z3882,(R Z5372 u127 127)⟩,⟨(R u90 Z1453 90),Z2675,(R (R Z4352 u22 22) u86 86),(R (R (R Z5484 u22 22) u86 86) u102 102)⟩,⟨(R (R Z1779 u66 66) u102 102),(R Z3073 u64 64),Z4684,Z5780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z6677,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1886,Z3165,(R (R Z4935 u79 79) u126 126)⟩,⟨⟨(R u16 Z730 16),Z7827,(R u16 Z730 16),(R u16 Z730 16)⟩,(R u43 Z2212 43),Z3713,(R (R (R (R Z5214 u22 22) u79 79) u86 86) u102 102)⟩,⟨(R u90 Z1283 90),(R Z2485 u80 80),(R Z4115 u126 126),(R (R Z5424 u22 22) u86 86)⟩,⟨Z1573,Z2790,Z4520,(R (R (R Z5504 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨Z320,Z7288,Z320,Z320⟩,Z1997,Z3328,(R (R Z4961 u22 22) u86 86)⟩,⟨Z941,(R u43 Z2247 43),Z3767,(R (R Z5266 u79 79) u126 126)⟩,⟨Z1360,(R u49 Z2528 49),(R Z4232 u79 79),(R (R (R Z5452 u22 22) u86 86) u126 126)⟩,⟨Z1600,Z2852,Z4580,Z5674⟩⟩,⟨⟨⟨(R u78 Z492 78),Z7663,(R u78 Z492 78),(R u78 Z492 78)⟩,Z2054,Z3575,(R Z5010 u126 126)⟩,⟨Z1008,(R u45 Z2300 45),Z3862,(R (R Z5320 u22 22) u86 86)⟩,⟨Z1433,Z2628,(R (R Z4326 u22 22) u86 86),(R (R (R Z5472 u22 22) u86 86) u127 127)⟩,⟨(R (R Z1675 u80 80) u94 94),(R u90 Z2976 90),(R Z4640 u102 102),Z5732⟩⟩,⟨⟨⟨(R u16 Z576 16),Z7763,(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z2096 u102 102),Z3656,(R Z5045 u126 126)⟩,⟨Z1201,(R u45 Z2335 45),Z3886,(R Z5389 u127 127)⟩,⟨Z1458,Z2680,(R (R (R Z4364 u22 22) u86 86) u126 126),(R (R Z5488 u22 22) u86 86)⟩,⟨(R u43 Z1789 43),(R Z3078 u64 64),Z4700,(R Z5790 u102 102)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6781,Z141,Z141⟩,Z1890,(R Z3232 u64 64),Z4946⟩,⟨⟨(R u16 Z784 16),Z7833,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u43 Z2224 43),Z3722,(R (R (R Z5218 u22 22) u79 79) u86 86)⟩,⟨(R u90 Z1337 90),(R u113 Z2507 113),(R Z4190 u79 79),(R (R Z5428 u22 22) u86 86)⟩,⟨Z1579,Z2797,Z4536,(R (R (R (R Z5508 u22 22) u86 86) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R Z7467 u64 64),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,Z2017,Z3433,(R (R (R Z4965 u22 22) u86 86) u127 127)⟩,⟨Z979,(R u43 Z2251 43),Z3817,(R (R Z5283 u79 79) u126 126)⟩,⟨Z1407,(R u113 Z2551 113),(R (R Z4246 u79 79) u126 126),(R (R Z5459 u22 22) u86 86)⟩,⟨Z1625,(R Z2861 u64 64),Z4596,(R (R Z5685 u102 102) u126 126)⟩⟩,⟨⟨⟨Z512,(R Z7684 u64 64),Z512,Z512⟩,Z2061,Z3599,Z5023⟩,⟨Z1031,(R u45 Z2312 45),Z3873,(R (R Z5324 u22 22) u86 86)⟩,⟨Z1444,Z2647,(R (R Z4332 u22 22) u86 86),(R (R Z5476 u22 22) u86 86)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z2999,Z4652,(R Z5746 u127 127)⟩⟩,⟨⟨⟨(R Z612 u80 80),(R Z7773 u94 94),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u109 (R u107 Z2139 107) 109),Z3674,(R Z5053 u127 127)⟩,⟨(R (R Z1222 u8 8) u22 22),(R u109 (R u78 Z2362 78) 109),Z4080,Z5403⟩,⟨Z1468,(R u113 Z2726 113),Z4404,(R (R (R Z5492 u22 22) u86 86) u126 126)⟩,⟨(R u107 Z1828 107),Z3100,(R Z4704 u126 126),(R Z5806 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u72 Z174 72),Z6863,(R u72 Z174 72),(R u72 Z174 72)⟩,Z1946,Z3237,(R (R Z4952 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7838,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u107 Z2230 107),Z3739,(R Z5229 u79 79)⟩,⟨(R u90 Z1349 90),(R u113 Z2511 113),(R Z4206 u79 79),(R (R Z5444 u22 22) u86 86)⟩,⟨Z1586,Z2823,Z4556,Z5538⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),Z7546,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,Z2043,Z3462,Z4991⟩,⟨Z992,(R u107 Z2271 107),Z3829,(R (R Z5297 u79 79) u127 127)⟩,⟨Z1413,(R u113 Z2555 113),(R (R Z4254 u22 22) u86 86),(R (R Z5464 u22 22) u86 86)⟩,⟨(R u16 Z1637 16),Z2889,Z4612,Z5698⟩⟩,⟨⟨⟨(R u107 Z542 107),(R Z7737 u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,Z2081,Z3619,(R Z5031 u102 102)⟩,⟨(R (R Z1091 u69 69) u86 86),(R u109 Z2324 109),Z3877,Z5357⟩,⟨Z1449,Z2666,(R (R Z4344 u22 22) u86 86),(R (R (R Z5480 u22 22) u86 86) u127 127)⟩,⟨Z1731,(R u43 Z3018 43),(R Z4668 u126 126),(R Z5763 u102 102)⟩⟩,⟨⟨⟨(R Z617 u80 80),Z7801,(R Z617 u80 80),(R Z617 u80 80)⟩,Z2176,Z3682,(R Z5198 u79 79)⟩,⟨Z1236,(R u45 (R u43 Z2395 43) 45),Z4096,(R Z5411 u127 127)⟩,⟨(R Z1513 u94 94),Z2751,Z4488,(R (R Z5496 u22 22) u86 86)⟩,⟨Z1858,Z3104,(R Z4720 u127 127),(R (R Z5831 u102 102) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5856 u127 127),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1879,(R u45 Z3119 45),(R Z4926 u79 79)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z7823,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,Z2203,Z3708,(R (R (R Z5211 u22 22) u79 79) u86 86)⟩,⟨(R u72 Z1247 72),Z2478,Z4112,(R (R Z5420 u22 22) u86 86)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z4508 u126 126),(R (R (R Z5501 u22 22) u86 86) u126 126)⟩⟩,⟨⟨⟨Z187,Z7253,Z187,Z187⟩,(R Z1967 u6 6),(R (R Z3311 u126 126) u127 127),(R (R (R Z4958 u22 22) u86 86) u102 102)⟩,⟨⟨(R Z906 u22 22),(R Z7848 u64 64),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u43 Z2244 43),Z3761,(R Z5254 u79 79)⟩,⟨(R u90 Z1357 90),(R u113 Z2516 113),(R (R Z4224 u79 79) u102 102),(R (R Z5449 u22 22) u86 86)⟩,⟨Z1591,Z2840,Z4572,Z5657⟩⟩,⟨⟨⟨(R u78 Z486 78),Z7647,(R u78 Z486 78),(R u78 Z486 78)⟩,Z2050,Z3495,(R Z5001 u127 127)⟩,⟨Z1000,(R u107 Z2276 107),Z3859,(R (R Z5317 u22 22) u86 86)⟩,⟨Z1423,(R u49 Z2587 49),(R (R Z4316 u22 22) u86 86),(R (R Z5469 u22 22) u86 86)⟩,⟨Z1669,Z2949,(R Z4628 u102 102),(R Z5704 u127 127)⟩⟩,⟨⟨⟨Z565,Z7754,Z565,Z565⟩,(R u72 Z2093 72),Z3652,(R Z5041 u127 127)⟩,⟨Z1195,(R u45 Z2331 45),Z3883,Z5377⟩,⟨(R u90 Z1455 90),Z2676,(R (R Z4356 u22 22) u86 86),(R (R (R Z5485 u22 22) u86 86) u102 102)⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z3074 u64 64),(R Z4688 u126 126),(R Z5781 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z6697 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1887,(R Z3179 u64 64),(R (R Z4936 u79 79) u127 127)⟩,⟨⟨(R u16 Z732 16),Z7828,(R u16 Z732 16),(R u16 Z732 16)⟩,(R u43 Z2213 43),Z3716,(R (R (R Z5215 u22 22) u79 79) u86 86)⟩,⟨(R u90 Z1286 90),(R Z2486 u80 80),(R Z4116 u126 126),(R (R Z5425 u22 22) u86 86)⟩,⟨Z1575,Z2793,(R Z4524 u102 102),(R (R (R Z5505 u22 22) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z7289 u64 64),(R u72 Z332 72),(R u72 Z332 72)⟩,Z2003,Z3335,(R (R Z4962 u22 22) u86 86)⟩,⟨Z968,(R u43 Z2248 43),Z3773,(R Z5272 u79 79)⟩,⟨Z1383,(R u49 Z2532 49),(R Z4236 u79 79),(R (R (R Z5453 u22 22) u86 86) u127 127)⟩,⟨Z1603,Z2853,(R Z4584 u126 126),(R Z5679 u127 127)⟩⟩,⟨⟨⟨(R u90 (R u78 Z497 78) 90),Z7667,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,Z2055,Z3578,(R Z5011 u127 127)⟩,⟨Z1016,(R u45 Z2307 45),Z3863,(R (R Z5321 u22 22) u86 86)⟩,⟨(R u90 Z1440 90),Z2637,(R (R Z4329 u22 22) u86 86),(R (R (R Z5473 u22 22) u86 86) u102 102)⟩,⟨(R Z1676 u80 80),(R u90 Z2987 90),(R (R Z4642 u102 102) u126 126),Z5738⟩⟩,⟨⟨⟨(R u16 Z577 16),Z7764,(R u16 Z577 16),(R u16 Z577 16)⟩,Z2102,Z3658,(R Z5046 u127 127)⟩,⟨Z1208,(R u45 Z2337 45),(R Z4056 u79 79),(R Z5391 u102 102)⟩,⟨Z1459,(R u49 Z2682 49),(R (R (R Z4366 u22 22) u86 86) u127 127),(R (R Z5489 u22 22) u86 86)⟩,⟨Z1807,Z3089,(R Z4701 u126 126),(R Z5792 u102 102)⟩⟩⟩,⟨⟨⟨⟨Z161,Z6794,Z161,Z161⟩,(R u45 Z1892 45),(R Z3234 u64 64),Z4947⟩,⟨⟨(R u16 Z787 16),Z7834,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u43 Z2225 43),Z3733,(R (R (R Z5219 u22 22) u79 79) u86 86)⟩,⟨(R u90 Z1343 90),(R u113 Z2508 113),(R (R (R Z4194 u22 22) u79 79) u86 86),(R (R (R Z5429 u22 22) u86 86) u126 126)⟩,⟨Z1582,Z2805,Z4540,Z5526⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z7468,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,Z2018,Z3434,Z4970⟩,⟨Z986,(R u43 Z2252 43),Z3818,(R (R (R Z5291 u79 79) u102 102) u127 127)⟩,⟨Z1408,(R u113 Z2552 113),(R (R Z4248 u79 79) u126 126),(R (R Z5460 u22 22) u86 86)⟩,⟨(R u16 Z1628 16),(R Z2864 u64 64),Z4600,Z5693⟩⟩,⟨⟨⟨(R u43 Z519 43),Z7693,(R u43 Z519 43),(R u43 Z519 43)⟩,Z2063,Z3601,(R Z5027 u126 126)⟩,⟨Z1035,(R u109 Z2315 109),Z3874,(R (R (R Z5325 u22 22) u86 86) u126 126)⟩,⟨Z1445,Z2648,(R (R (R Z4338 u22 22) u86 86) u102 102),(R (R Z5477 u22 22) u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u43 Z3002 43),Z4656,(R Z5749 u127 127)⟩⟩,⟨⟨⟨(R Z613 u80 80),(R (R Z7775 u64 64) u94 94),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u109 (R u107 Z2141 107) 109),Z3675,(R (R Z5056 u126 126) u127 127)⟩,⟨Z1232,(R u45 (R u43 Z2383 43) 45),Z4084,Z5404⟩,⟨Z1469,Z2734,Z4408,(R (R (R Z5493 u22 22) u86 86) u127 127)⟩,⟨Z1837,Z3101,(R Z4708 u127 127),(R Z5809 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z176,Z6872,Z176,Z176⟩,Z1949,Z3307,(R (R Z4954 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7839 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z2239 107),Z3756,(R (R Z5233 u79 79) u126 126)⟩,⟨(R u90 Z1353 90),(R u113 Z2512 113),(R Z4208 u79 79),(R (R Z5445 u22 22) u86 86)⟩,⟨Z1587,(R Z2834 u127 127),(R Z4560 u102 102),Z5572⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),Z7584,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,Z2044,Z3463,Z4993⟩,⟨Z993,(R u107 Z2272 107),Z3830,(R (R Z5301 u79 79) u126 126)⟩,⟨Z1418,(R u113 Z2556 113),(R (R Z4256 u22 22) u86 86),(R (R (R Z5465 u22 22) u86 86) u102 102)⟩,⟨(R u16 Z1642 16),Z2891,(R Z4616 u126 126),(R Z5700 u126 126)⟩⟩,⟨⟨⟨(R u107 Z547 107),Z7744,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u72 Z2082 72),Z3620,(R (R Z5034 u102 102) u126 126)⟩,⟨(R (R Z1093 u69 69) u86 86),(R u109 Z2326 109),Z3878,(R Z5362 u127 127)⟩,⟨(R u90 Z1450 90),Z2671,(R (R Z4346 u22 22) u86 86),(R (R (R Z5481 u22 22) u86 86) u102 102)⟩,⟨Z1742,(R u107 Z3035 107),(R Z4672 u127 127),Z5774⟩⟩,⟨⟨⟨Z618,Z7808,Z618,Z618⟩,Z2177,Z3683,(R Z5202 u79 79)⟩,⟨(R u72 Z1237 72),(R u109 (R u107 Z2409 107) 109),Z4098,Z5412⟩,⟨(R Z1514 u94 94),(R Z2757 u22 22),Z4492,(R (R (R Z5497 u22 22) u86 86) u126 126)⟩,⟨Z1859,Z3105,(R Z4724 u126 126),(R (R Z5836 u102 102) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16357 ok16357)
