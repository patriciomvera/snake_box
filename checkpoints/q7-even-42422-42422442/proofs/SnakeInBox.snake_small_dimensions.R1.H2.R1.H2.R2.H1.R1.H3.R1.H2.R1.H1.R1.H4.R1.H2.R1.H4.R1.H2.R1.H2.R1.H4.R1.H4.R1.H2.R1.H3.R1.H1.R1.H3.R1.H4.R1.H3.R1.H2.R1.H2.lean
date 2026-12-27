import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s29407 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178821) (lf 8707908145663846449220) (lf 90119)) (node (lf 125905692598437) (lf 7822230214356251344912) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 837769597792239670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429734148749317144652) (lf 882793497022201864) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 110511187435657) (lf 3309941) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 9371756720948718764056) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214409) (lf 8855392017465150701620) (lf 13893214409) (lf 13893214409)) (node (lf 9445818464107210014896) (lf 7231862344203410636812) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88520417992841) (lf 138546787147804) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213631667) (lf 927840484519739420) (lf 133603213631667) (lf 133603213631667)) (node (lf 1007643) (lf 7822338331533634011208) (lf 1007643) (lf 1007643)) (node (lf 8389566573) (lf 1153025968144105492) (lf 8389566573) (lf 8389566573))) (node (node (lf 10268893333) (lf 113262583201859) (lf 10268893333) (lf 10268893333)) (node (lf 4228341811) (lf 7822239229252087496734) (lf 4228341811) (lf 4228341811)) (node (lf 7852564517) (lf 1071972720797663268) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 140753864228980) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 1135012668878323728) (lf 15503646887) (lf 15503646887)) (node (lf 12101460469257547055112) (lf 112163072344140) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104127393965) (lf 7010510420318724866056) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 12819243151) (lf 927847086555775000) (lf 12819243151) (lf 12819243151)) (node (lf 1080977173958426768) (lf 7822338321638029361206) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16443662517) (lf 9002677718788222386190) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 12013707411) (lf 12013707411)) (node (lf 12148170901) (lf 1080966172666970140) (lf 12148170901) (lf 12148170901)) (node (lf 6241820701) (lf 950349690455752712) (lf 6241820701) (lf 6241820701)) (node (lf 14093884494345342271550) (lf 1071946882005975076) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550660251) (lf 954875282128011340) (lf 12550660251) (lf 12550660251)) (node (lf 173726729928732) (lf 7822347315643144585246) (lf 173726729928732) (lf 173726729928732)) (node (lf 7449927751) (lf 950363986925699122) (lf 7449927751) (lf 7449927751)) (node (lf 3490073) (lf 1153025969217847332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 918817891967795224) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 1144027566593523790) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735783) (lf 1153025967338799112) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891648401546) (lf 107212584484888) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1071961176731369614) (lf 105563719712796) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 990909030104334484) (lf 9298059835337991585850) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023655) (lf 8560081961807954444302) (lf 2023655) (lf 2023655))) (node (node (lf 99516071190661) (lf 107215270084660) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503480342) (lf 1135020364117164060) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 17181671584) (lf 950350790370050062) (lf 17181671584) (lf 17181671584)) (node (lf 2105599) (lf 1044928582776586282) (lf 2105599) (lf 2105599))) (node (node (lf 105014166282383) (lf 7822104113566684741648) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911309471) (lf 9371756729744811786280) (lf 105015911309471) (lf 105015911309471)) (node (lf 108807456308923179341512744) (lf 1099005866588143720) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260709) (lf 8781695105466144456742) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 1342130965958639626) (lf 810742501127651352) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13758931085) (lf 7822257255745224917044) (lf 13758931085) (lf 13758931085)) (node (lf 1657386792662171752) (lf 720657313635139596) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671480967) (lf 100066497314844) (lf 10671480967) (lf 10671480967)) (node (lf 16174817457) (lf 98967589650460) (lf 16174817457) (lf 16174817457)) (node (lf 1728663) (lf 1144024269400817736) (lf 1728663) (lf 1728663)) (node (lf 8523849851) (lf 1062937482922655764) (lf 8523849851) (lf 8523849851))) (node (node (lf 12282175639) (lf 105565599850554) (lf 12282175639) (lf 12282175639)) (node (lf 1499317) (lf 105564660285470) (lf 1499317) (lf 1499317)) (node (lf 1892515) (lf 1098994317488193556) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 1044939577892864062) (lf 3187075) (lf 3187075))) (node (node (lf 864779649745617040) (lf 864777999537651728) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1614019) (lf 1135012670488936488) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 6124958618387998687240) (lf 7315742763) (lf 7315742763)) (node (lf 3309873) (lf 8707908134668730171440) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1153051262549065832) (lf 1138821)) (node (lf 8412526040113757855906) (lf 7822239221555506102288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302198343) (lf 927841590339813430) (lf 5302198343) (lf 5302198343)) (node (lf 132507057873069) (lf 1098966279136378888) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 792728653582860428) (lf 8855256894083166552088) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893181585) (lf 864793395250806838) (lf 13893181585) (lf 13893181585)) (node (lf 16443662515) (lf 7010555458514021908492) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 819744752982736926) (lf 9731940489) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 837769590141796380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056413) (lf 7822347340931912024140) (lf 2056413) (lf 2056413)) (node (lf 139104664527069) (lf 1153049057888632852) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805780629) (lf 131954281152547) (lf 10805780629) (lf 10805780629)) (node (lf 8254873651) (lf 7822257243650597011486) (lf 8254873651) (lf 8254873651)) (node (lf 15638241477) (lf 950363986120392742) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 8560036937906308562980) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 7822347307946563190800) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 138551351410812) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368015970476) (lf 1153012773199069192) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42333143965709) (lf 878288798419763216) (lf 42333143965709) (lf 42333143965709)) (node (lf 11476983951) (lf 1144019868669952024) (lf 11476983951) (lf 11476983951)) (node (lf 1745107) (lf 8855392018564662329398) (lf 1745107) (lf 1745107)) (node (lf 16980549813) (lf 801728704132038670) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 900827139132686376) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 112163071557660) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810645) (lf 950363984107126792) (lf 1810645) (lf 1810645)) (node (lf 141304358887615) (lf 792724804620124198) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1946378253) (lf 1144026468625399884) (lf 1946378253) (lf 1946378253)) (node (lf 69823216705591) (lf 810742502201393192) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257863) (lf 1071972721737187378) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 1153049058962374692) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 11074183301) (lf 11074183301)) (node (lf 11342766217) (lf 1134990677302804504) (lf 11342766217) (lf 11342766217)) (node (lf 15772278987) (lf 1135039059036438640) (lf 15772278987) (lf 15772278987)) (node (lf 140203773485263) (lf 9003056017858387312648) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43432789811215) (lf 878304192119652376) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695639569) (lf 1144001175226662940) (lf 62125695639569) (lf 62125695639569)) (node (lf 729159) (lf 9371873833230728282170) (lf 729159) (lf 729159)) (node (lf 17114783927) (lf 8781532962685419290638) (lf 17114783927) (lf 17114783927))) (node (node (lf 810731505810817156) (lf 954870335466537012) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577388723) (lf 1135039055815114780) (lf 16577388723) (lf 16577388723)) (node (lf 942183) (lf 1044951121556996110) (lf 942183) (lf 942183)) (node (lf 17249067201) (lf 855780696961564720) (lf 17249067201) (lf 17249067201))) (node (node (lf 855771900802187406) (lf 810727101253779472) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 140200551866527) (lf 864793394311282728) (lf 140200551866527) (lf 140200551866527)) (node (lf 16175145191) (lf 140753327775852) (lf 16175145191) (lf 16175145191)) (node (lf 3211559) (lf 1153019372550635562) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 900814493675225112) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 900825490670551092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107241) (lf 747685508469276684) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7600770206283894702214) (lf 12885188636) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132504104607889) (lf 109962706092060) (lf 132504104607889) (lf 132504104607889)) (node (lf 135254024700054) (lf 1135019269169315916) (lf 135254024700054) (lf 135254024700054)) (node (lf 17114833147) (lf 6567779561946705330196) (lf 17114833147) (lf 17114833147))) (node (node (lf 12282224791) (lf 918841538850160698) (lf 12282224791) (lf 12282224791)) (node (lf 1499289) (lf 954857689606422558) (lf 1499289) (lf 1499289)) (node (lf 1990851) (lf 116009886548010) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 140750240350270) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 7527028265980833103888) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 8855392010868080934952) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726091) (lf 1152999579059339272) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 1153051258790969392) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1153055660864077932) (lf 1138823)) (node (lf 1368103) (lf 7822257235954015617040) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 105565599924282) (lf 15503794375) (lf 15503794375)) (node (lf 139104396091621) (lf 6493992579054663139336) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693858444) (lf 7527109335172172431384) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13758963857) (lf 918839889314283574) (lf 13758963857) (lf 13758963857)) (node (lf 2007157) (lf 8560172032700990390284) (lf 2007157) (lf 2007157))) (node (node (lf 11879456905) (lf 107215269904414) (lf 11879456905) (lf 11879456905)) (node (lf 3557187621) (lf 1080963973643681820) (lf 3557187621) (lf 3557187621)) (node (lf 1728667) (lf 8855392031758801862734) (lf 1728667) (lf 1728667)) (node (lf 1153060609606910172) (lf 1153055654958497812) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1269787) (lf 138551552901244) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 918839887703670814) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676901) (lf 1071972720931880998) (lf 15906676901) (lf 15906676901)) (node (lf 3391763) (lf 1153014974101405732) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 711652306021744664) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490495625) (lf 1135017068803883080) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929871) (lf 7010555456314998652936) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9887797112474236461060) (lf 878304191582781456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16040419471) (lf 8855392002071987912728) (lf 16040419471) (lf 16040419471)) (node (lf 1744981) (lf 900825491073204282) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1071944681774759950) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801155093) (lf 113262785298510) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 138551351017500) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 1071972718918615048) (lf 16980353237) (lf 16980353237)) (node (lf 1153061709118554302) (lf 1044926383753330726) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10551960965571011592206) (lf 1080980471888609364) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405471) (lf 954857690277511208) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040911015) (lf 1071972722542493758) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 1153055656032239652) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (node (lf 15637749925) (lf 6862900447727854010392) (lf 15637749925) (lf 15637749925)) (node (lf 59928551661581) (lf 7822239241346715402292) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 1153055654153191432) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593097067773902854) (lf 918841536568459288) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 167133284016144) (lf 837761893560287260) (lf 167133284016144) (lf 167133284016144)) (node (lf 974931) (lf 9298239979323086733370) (lf 974931) (lf 974931)) (node (lf 2105591) (lf 1153051256509267982) (lf 2105591) (lf 2105591))) (node (node (lf 954862087250813060) (lf 105565331415094) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12282290327) (lf 6641584558137745408030) (lf 12282290327) (lf 12282290327)) (node (lf 1892581) (lf 950349691261059092) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 1071953479075741744) (lf 17249050865) (lf 17249050865))) (node (node (lf 106113677910169) (lf 918813493921284112) (lf 106113677910169) (lf 106113677910169)) (node (lf 9371810785588751548574) (lf 8855274917277769089064) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15638241481) (lf 720652915320127496) (lf 15638241481) (lf 15638241481)) (node (lf 3195179) (lf 1153051258388316202) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271623) (lf 3408241) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772115115) (lf 1080958478770372632) (lf 15772115115) (lf 15772115115)) (node (lf 12322848423038629232654) (lf 1080969475765698612) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17248952559) (lf 882793497290637324) (lf 17248952559) (lf 17248952559))) (node (node (lf 26939175854089) (lf 109964249595932) (lf 26939175854089) (lf 26939175854089)) (node (lf 92484965266054652776169490) (lf 131952938975260) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 761931) (lf 1135020368680943694) (lf 761931) (lf 761931)) (node (lf 17114816755) (lf 1153012774004375572) (lf 17114816755) (lf 17114816755))) (node (node (lf 1261021641035644936) (lf 1135014320964337722) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12148088985) (lf 6715425577628246376478) (lf 12148088985) (lf 12148088985)) (node (lf 7315726437) (lf 17181597856) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 140750643003460) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 837764098355052560) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 105565197271092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943787) (lf 8781316786604770230280) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 8560172053591711318066) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 1204363) (lf 1204363)) (node (lf 12282306727) (lf 918839886764146704) (lf 12282306727) (lf 12282306727)) (node (lf 8486430125394151096454) (lf 1080966176693944378) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057627309) (lf 8781388844198808289288) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 16040468651) (lf 9297996766251510611992) (lf 16040468651) (lf 16040468651)) (node (lf 1974473) (lf 1135012671428460598) (lf 1974473) (lf 1974473)) (node (lf 13724936101522781798452) (lf 1153051256375050252) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422724115) (lf 954870333990141982) (lf 3422724115) (lf 3422724115)) (node (lf 3557072917) (lf 900822184887795740) (lf 3557072917) (lf 3557072917)) (node (lf 1126020867216195738) (lf 9372026969911710318676) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 69827243728959) (lf 855774099891798052) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 3959660571) (lf 954873085252239432) (lf 3959660571) (lf 3959660571)) (node (lf 3959857181) (lf 1135012669817847838) (lf 3959857181) (lf 3959857181)) (node (lf 9003074085041038983332) (lf 950357389721616432) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375385) (lf 7010564478907416199204) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 819738698689249304) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1135019267827138636) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 1153018270757289992) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552868493) (lf 918841536031588368) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583311) (lf 94568603435036) (lf 16040583311) (lf 16040583311)) (node (lf 102762974726248130400632852) (lf 1080969476168351802) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 8781388847497343172622) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 139651064365182) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437260579116744491030) (lf 1144024264971190300) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778271) (lf 116009215295500) (lf 778271) (lf 778271)) (node (lf 141304359002353) (lf 140748629737510) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 86441664369572064459407374) (lf 1144046259834699888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 6862999535715749363752) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 1098994320709419076) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 8560081975002093977638) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 8560081976655523119240) (lf 6641584554839210524696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249124504285601153036) (lf 864793395116589108) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856946281) (lf 6493893502061884063756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 1135014318682636312) (lf 13892722831) (lf 13892722831)) (node (lf 16174686381) (lf 954855485616750620) (lf 16174686381) (lf 16174686381)) (node (lf 974871) (lf 927851487286640712) (lf 974871) (lf 974871)) (node (lf 2007273) (lf 792721505279934484) (lf 2007273) (lf 2007273))) (node (node (lf 3691241495) (lf 954870335600754742) (lf 3691241495) (lf 3691241495)) (node (lf 135801968418983) (lf 7822176178857304195102) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 950367283447365652) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 1044932980823097394) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329823) (lf 1143993478645252112) (lf 12953329823) (lf 12953329823)) (node (lf 17248559265) (lf 918839888374759464) (lf 17248559265) (lf 17248559265)) (node (lf 15638012073) (lf 7231754255613330292744) (lf 15638012073) (lf 15638012073)) (node (lf 3326251) (lf 9002812845468741419056) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577771) (lf 6862999526919656341528) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 7822338320538517733428) (lf 16040714443) (lf 16040714443)) (node (lf 17248952557) (lf 1098966279404814348) (lf 17248952557) (lf 17248952557))) (node (node (lf 1225005488064806920) (lf 116559171977244) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 133602945179827) (lf 837768490630152220) (lf 133602945179827) (lf 133602945179827)) (node (lf 1007699) (lf 1144030866470584404) (lf 1007699) (lf 1007699)) (node (lf 16846250171) (lf 1153018271562596372) (lf 16846250171) (lf 16846250171))) (node (node (lf 1261056275853262856) (lf 112163072270412) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1581209) (lf 7822230222052832739358) (lf 1581209) (lf 1581209)) (node (lf 7852630117) (lf 950363985986175012) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 140753058922600) (lf 3178765) (lf 3178765))) (node (node (lf 10773348921001831055364) (lf 1135001673762045968) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377247941) (lf 954862088592457780) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129722712141) (lf 765699906710355976) (lf 62129722712141) (lf 62129722712141)) (node (lf 3277117) (lf 1153049060707205182) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 1153051260133146692) (lf 155655)) (node (lf 99517413499013) (lf 9297969740255699828752) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 105565331488822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788191944845590604) (lf 1044923083607834632) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577765) (lf 6863008534118911098904) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695949) (lf 9298113875234985246772) (lf 1695949) (lf 1695949)) (node (lf 1990771) (lf 8560027917512914272268) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 138551552344092) (lf 9731956873) (lf 9731956873)) (node (lf 133603213598867) (lf 1080962874132037660) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608356753915930) (lf 8855392028460266979400) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347548) (lf 9002893894868871446548) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805780631) (lf 113262785462350) (lf 10805780631) (lf 10805780631)) (node (lf 4228341803) (lf 8855256897381701435422) (lf 4228341803) (lf 4228341803)) (node (lf 6778560549) (lf 1098994318561935396) (lf 6778560549) (lf 6778560549)) (node (lf 3293455) (lf 6272640672762163413028) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 1144019868133081104) (lf 15503515783) (lf 15503515783)) (node (lf 12101532526851584983048) (lf 113262583971918) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9298240007368016167116) (lf 8560036922513145774088) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 878285499884830736) (lf 13624270987) (lf 13624270987)) (node (lf 16040583345) (lf 954868684320047128) (lf 16040583345) (lf 16040583345)) (node (lf 696403) (lf 8855355989767643299894) (lf 696403) (lf 696403)) (node (lf 139104664576213) (lf 1153002877996924942) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 878300894658461736) (lf 12013723795) (lf 12013723795)) (node (lf 16443154611) (lf 1135009369000722460) (lf 16443154611) (lf 16443154611)) (node (lf 8389369933) (lf 950350789967396872) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 1098968479770247204) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627475) (lf 954875284275494988) (lf 12550627475) (lf 12550627475)) (node (lf 173731159162932) (lf 8855392005370522796062) (lf 173731159162932) (lf 173731159162932)) (node (lf 7449927719) (lf 950367285460631602) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 8781532974780047196196) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 927825091356753944) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893214411) (lf 1080980470345105492) (lf 13893214411) (lf 13893214411)) (node (lf 16175194343) (lf 8707745983091911983112) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828891648401540) (lf 878288798956634136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071961176731336846) (lf 954849988058529820) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1098999269653364884) (lf 9298077849736501100602) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023607) (lf 1153018271159943182) (lf 2023607) (lf 2023607))) (node (node (lf 117108257235077) (lf 900827139937992756) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292339) (lf 1080980466318344220) (lf 12819292339) (lf 12819292339)) (node (lf 843877) (lf 950357387439915022) (lf 843877) (lf 843877)) (node (lf 17249067201) (lf 1071950180540858410) (lf 17249067201) (lf 17249067201))) (node (node (lf 105014031999119) (lf 711647907975233552) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866551) (lf 6863008542915004121128) (lf 140200551866551) (lf 140200551866551)) (node (lf 13282128667113555558440) (lf 140753059340392) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309861) (lf 1153049059096592422) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 819749700382408728) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906611405) (lf 8855274923874838855732) (lf 15906611405) (lf 15906611405)) (node (lf 1657386792662171696) (lf 6567707499954620760076) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 113810124955783) (lf 107214597963804) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318390276241) (lf 100067101294620) (lf 97318390276241) (lf 97318390276241)) (node (lf 2023623) (lf 927853686309896268) (lf 2023623) (lf 2023623)) (node (lf 8389615675) (lf 1071944682177413140) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546515) (lf 105565599064122) (lf 10671546515) (lf 10671546515)) (node (lf 1581239) (lf 900814494077878302) (lf 1581239) (lf 1581239)) (node (lf 1990891) (lf 140751649538068) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1062953976402378814) (lf 3227907) (lf 3227907))) (node (node (lf 303139) (lf 7822131135164449013776) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1144019869743693864) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 6493893499862860808200) (lf 7449960491) (lf 7449960491)) (node (lf 3326257) (lf 9003056039848619868208) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1153052362060709992) (lf 1204357)) (node (lf 8412490009117514285188) (lf 8855256889685120040976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6912860231) (lf 954863188104085558) (lf 6912860231) (lf 6912860231)) (node (lf 139104127639757) (lf 140748226887688) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7379454317793767399558) (lf 3375485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1062946280693907620) (lf 9297978751853001097240) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1974479) (lf 8855274924974350483510) (lf 1974479) (lf 1974479)) (node (lf 16577880243) (lf 7231916387398939181068) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 878301993499017246) (lf 10805715085) (lf 10805715085)) (node (lf 8929061900174174208146) (lf 105565330522140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810587) (lf 8855392030659290234956) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131228) (lf 9003074038853966594068) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268876937) (lf 131954281570416) (lf 10268876937) (lf 10268876937)) (node (lf 105015911276715) (lf 9297996769550045495326) (lf 105015911276715) (lf 105015911276715)) (node (lf 15638241445) (lf 950367284655325222) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 8781397866791225835556) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 8855391997673941401616) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 139650863038590) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007367613317292) (lf 7231889363602151653384) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9887580933094851559428) (lf 878294295977984016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040419495) (lf 7822320290746845429784) (lf 16040419495) (lf 16040419495)) (node (lf 1728707) (lf 9298113876334496874550) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 855771899660582926) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190509587) (lf 98967590559796) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148056213) (lf 113262583201820) (lf 12148056213) (lf 12148056213)) (node (lf 1810637) (lf 950367282642059272) (lf 1810637) (lf 1810637)) (node (lf 140204578889967) (lf 801732003874881574) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1946329101) (lf 954876383787122766) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705567) (lf 819749701456150568) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257831) (lf 1098994319501459506) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 9003074047650059616292) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 15637749927) (lf 1143997876691763224) (lf 15637749927) (lf 15637749927)) (node (lf 8634004080183119200394) (lf 1144052855360962684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718443) (lf 1153049057083326472) (lf 17114718443) (lf 17114718443))) (node (node (lf 43432789794827) (lf 105564056256536) (lf 43432789794827) (lf 43432789794827)) (node (lf 167129056083984) (lf 94569274605596) (lf 167129056083984) (lf 167129056083984)) (node (lf 974937) (lf 8855392020763685584954) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 1153029266276384782) (lf 16577781943) (lf 16577781943))) (node (node (lf 954846693886673028) (lf 1080971125033140276) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819292327) (lf 1144046255204073500) (lf 12819292327) (lf 12819292327)) (node (lf 942187) (lf 1062965520066510862) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 882802294725836848) (lf 17249050865) (lf 17249050865))) (node (node (lf 855771900802154638) (lf 819734300642738192) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819292319) (lf 7379535391378320605224) (lf 12819292319) (lf 12819292319)) (node (lf 15638257865) (lf 1099009165123027054) (lf 15638257865) (lf 15638257865)) (node (lf 3227943) (lf 1153025969620500522) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 918828892184739864) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 918839889180065844) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 792721504743063564) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 12886237212) (lf 1187857) (lf 1187857)) (node (lf 8855301943827363070096) (lf 112161729380380) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5973385289) (lf 1144026468424073292) (lf 5973385289) (lf 5973385289)) (node (lf 16980599027) (lf 7010501419716539875348) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 12282159239) (lf 12282159239)) (node (lf 12953493673) (lf 1080958479173025822) (lf 12953493673) (lf 12953493673)) (node (lf 1990819) (lf 116010289201200) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 1044942876427747396) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 7822176171160722800656) (lf 1351843) (lf 1351843)) (node (lf 55530505183301) (lf 9371900844932887904296) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906726059) (lf 720657313366704136) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 1153052358302613552) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1153055660998295662) (lf 1204359)) (node (lf 10847144912192706764834) (lf 9297996761853464100880) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503843527) (lf 918836590108311610) (lf 15503843527) (lf 15503843527)) (node (lf 132507057823917) (lf 7010501413119470108680) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (node (lf 11879669927) (lf 7600896311467144855576) (lf 11879669927) (lf 11879669927)) (node (lf 1974477) (lf 927847088569040950) (lf 1974477) (lf 1974477)) (node (lf 68727329415253) (lf 8707745985290935238668) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11879587985) (lf 900827138461597726) (lf 11879587985) (lf 11879587985)) (node (lf 3557187605) (lf 1135007169977434140) (lf 3557187605) (lf 3557187605)) (node (lf 2056395) (lf 9298113889528636407886) (lf 2056395) (lf 2056395)) (node (lf 1139548161054703836) (lf 747687708834709540) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2080612379) (lf 139650862964862) (lf 2080612379) (lf 2080612379)) (node (lf 1126004372998013082) (lf 927847086958428190) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547845) (lf 1098994318696153126) (lf 16443547845) (lf 16443547845)) (node (lf 3227925) (lf 7231916400593078714404) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 756688302966538264) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1144024268058640456) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574823) (lf 8560081958509419560968) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95117487743115) (lf 105564056190992) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819161231) (lf 9298113859841822457880) (lf 12819161231) (lf 12819161231)) (node (lf 64327135043605) (lf 918839889582719034) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 140748226936846) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190509573) (lf 131954482970736) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098977826827436180) (lf 139650862661660) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353229) (lf 1098994316682887176) (lf 16980353229) (lf 16980353229)) (node (lf 1153061708850118846) (lf 1062940782262845478) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10551960982613777399830) (lf 1135023667417153620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117051) (lf 1135001675372658728) (lf 140200686117051) (lf 140200686117051)) (node (lf 16577781927) (lf 1044951125180874820) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 6494019617145101828134) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 864778000074522648) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285601153092) (lf 8855256909476329340980) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114718415) (lf 720654015100207116) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731956875) (lf 927848735823216664) (lf 9731956875) (lf 9731956875)) (node (lf 11879686313) (lf 105564390883356) (lf 11879686313) (lf 11879686313)) (node (lf 778311) (lf 9372026955618059157562) (lf 778311) (lf 778311)) (node (lf 2023657) (lf 1153052356020912142) (lf 2023657) (lf 2023657))) (node (node (lf 1237015) (lf 107215270101046) (lf 1237015) (lf 1237015)) (node (lf 16577388711) (lf 6715371534432717832222) (lf 16577388711) (lf 16577388711)) (node (lf 1925349) (lf 950350790772703252) (lf 1925349) (lf 1925349)) (node (lf 141304224686273) (lf 1098975076840013872) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10805829785) (lf 954842291477118992) (lf 10805829785) (lf 10805829785)) (node (lf 12953575601) (lf 9297996775047603634216) (lf 12953575601) (lf 12953575601)) (node (lf 15638241449) (lf 6051162634893771505672) (lf 15638241449) (lf 15638241449)) (node (lf 3244331) (lf 1153052357899960362) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913990596238000266) (lf 1135001674298916888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920488879339945998) (lf 1135012671294242868) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194289) (lf 1044923083876270092) (lf 16175194289) (lf 16175194289))) (node (node (lf 26939175837705) (lf 112163272884252) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319406406334308386) (lf 138550008840220) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 761883) (lf 1144027567935701070) (lf 761883) (lf 761883)) (node (lf 17114816747) (lf 1153014973027663892) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330573011789929414664) (lf 1144021520219095098) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1482921) (lf 6862999530218191224862) (lf 1482921) (lf 1482921)) (node (lf 7852597349) (lf 950350791846445092) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 1062977066146562152) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 105564660170768) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 900818893063913524) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846250155) (lf 1153002877594271752) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 8707908135768241799218) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 1335435) (lf 1335435)) (node (lf 11342766215) (lf 927847086018904080) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 1135009372222488634) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 1153011673687425032) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 3441023) (lf 11476770955) (lf 11476770955)) (node (lf 12819243175) (lf 9371783742546483036184) (lf 12819243175) (lf 12819243175)) (node (lf 1646737) (lf 1144019870683217974) (lf 1646737) (lf 1646737)) (node (lf 112434676543674628493180980) (lf 1153052355886694412) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 82814444134824463330082835) (lf 1080971123556745246) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852171301) (lf 918836583665713180) (lf 7852171301) (lf 7852171301)) (node (lf 1810525) (lf 9372081013107238862932) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 882795697656070180) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3959676955) (lf 1080973874818842696) (lf 3959676955) (lf 3959676955)) (node (lf 8389091381) (lf 1144019869072605214) (lf 8389091381) (lf 8389091381)) (node (lf 1892455) (lf 1044951123838697520) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 9002812838871671652388) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 837753097467166744) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 1144026467081896012) (lf 5302231115) (lf 5302231115)) (node (lf 69826438291535) (lf 1153019370268934152) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 1080971122617221136) (lf 112711552835717) (lf 112711552835717)) (node (lf 855780697633505422) (lf 810734797835190300) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 134705007206549) (lf 1135012671696896058) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800631) (lf 1153011674090078222) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190675) (lf 837768497676632116) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 954875276826345500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2105565) (lf 140751649472524) (lf 2105565) (lf 2105565)) (node (lf 17249067261) (lf 792727003643379754) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014166282395) (lf 1144052856904466556) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114341567) (lf 864790095776350248) (lf 17114341567) (lf 17114341567)) (node (lf 62129454243881) (lf 140751649931332) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178789) (lf 9002803832771928522790) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 6862945483724127797272) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601103884) (lf 7379535397975390371892) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856946225) (lf 7010402336126691033100) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671480971) (lf 1144021517937393688) (lf 10671480971) (lf 10671480971)) (node (lf 11879653521) (lf 1080956277062172700) (lf 11879653521) (lf 11879653521)) (node (lf 103367511432038938879508502) (lf 954873085050912840) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2105577) (lf 801728704534691860) (lf 2105577) (lf 2105577))) (node (node (lf 10268893331) (lf 1135014320695902262) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 810742501530304542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 1044951121959649300) (lf 1925351) (lf 1925351)) (node (lf 2105537) (lf 1062947379332612146) (lf 2105537) (lf 2105537))) (node (node (lf 10805780625) (lf 774706006990241808) (lf 10805780625) (lf 10805780625)) (node (lf 1153027620231053472) (lf 927847087629516840) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8855486620552901755048) (lf 1152998479547695112) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178801) (lf 1153025970023153712) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 3539313) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 864790094702608408) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 9298077846437966217268) (lf 16040714439) (lf 16040714439)) (node (lf 17248952553) (lf 140748226920460) (lf 17248952553) (lf 17248952553))) (node (node (lf 1225005488064790536) (lf 116553870237724) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 102816485367955) (lf 105565196288028) (lf 102816485367955) (lf 102816485367955)) (node (lf 679963) (lf 1135039060378615920) (lf 679963) (lf 679963)) (node (lf 9372081034555501134010) (lf 7010564470111323176980) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1261056275853246472) (lf 112163273834572) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1384601) (lf 9297969747952281223198) (lf 1384601) (lf 1384601)) (node (lf 7315693637) (lf 950367284521107492) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 1071986464424575084) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927598900822020) (lf 1144008873016803344) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 1080962878159061044) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129722662989) (lf 792721504474628104) (lf 62129722662989) (lf 62129722662989)) (node (lf 3309885) (lf 1153051259730493502) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 1153052359644790852) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 6863008529720864587792) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 900819992575541302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13429788193594314358860) (lf 1062937482117349384) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577741) (lf 864791194214252568) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174932173) (lf 9371900851529957670964) (lf 16174932173) (lf 16174932173)) (node (lf 7852679219) (lf 8781388846397831544844) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715087) (lf 139651063988252) (lf 10805715087) (lf 10805715087)) (node (lf 6863008549520194945170) (lf 1135006070465789980) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810643) (lf 9298113886230101524552) (lf 1810643) (lf 1810643)) (node (lf 139105067245805) (lf 1153029266679037972) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893321) (lf 116561118781524) (lf 10268893321) (lf 10268893321)) (node (lf 3959840811) (lf 864793393640194078) (lf 3959840811) (lf 3959840811)) (node (lf 15906709733) (lf 140751649669156) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 6494001601647080685604) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 7822320286348798918672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532535098123534344) (lf 116561118855252) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9298240007368016167084) (lf 8707610875103090622472) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 89619861569552) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040468623) (lf 1080969473886650392) (lf 16040468623) (lf 16040468623)) (node (lf 942163) (lf 7822347328837284118582) (lf 942163) (lf 942163)) (node (lf 16980549861) (lf 738678309348737038) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 105564391890984) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1144016568389681180) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241755165) (lf 950356287525617672) (lf 6241755165) (lf 6241755165)) (node (lf 141304358985967) (lf 140748495519780) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12550627467) (lf 1080976073842098252) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 9298113863140357341214) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 1044951123972915250) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 1153029267752779812) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 954846689523630104) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772262603) (lf 1135023665873649748) (lf 15772262603) (lf 15772262603)) (node (lf 17114734831) (lf 1153029265873731592) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171471) (lf 878300893584719896) (lf 1171471) (lf 1171471)) (node (lf 1071961176328683662) (lf 1080950779503951900) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1098995421161226388) (lf 7822347331036307374138) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783987) (lf 9002812826777043746830) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136316053) (lf 918841538447507508) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388647) (lf 1135023662652096540) (lf 12282388647) (lf 12282388647)) (node (lf 876645) (lf 950363984509779982) (lf 876645) (lf 876645)) (node (lf 17249067249) (lf 140748898172970) (lf 17249067249) (lf 17249067249))) (node (node (lf 720663361889681550) (lf 756683904920027152) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819325087) (lf 864791195287994408) (lf 12819325087) (lf 12819325087)) (node (lf 13282160193960348811304) (lf 1071986467847127148) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326245) (lf 9003074048749571244070) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 12550774955) (lf 837764098891923480) (lf 12550774955) (lf 12550774955)) (node (lf 15906480269) (lf 9297996781644673400884) (lf 15906480269) (lf 15906480269)) (node (lf 1657386792662138928) (lf 1153002877862707212) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 13892706439) (lf 102265520603164) (lf 13892706439) (lf 13892706439)) (node (lf 106114751766673) (lf 102266124582940) (lf 106114751766673) (lf 106114751766673)) (node (lf 1630359) (lf 954875284074168396) (lf 1630359) (lf 1630359)) (node (lf 8523833459) (lf 1098966279941685268) (lf 8523833459) (lf 8523833459))) (node (node (lf 12282159251) (lf 107215270133818) (lf 12282159251) (lf 12282159251)) (node (lf 12282306713) (lf 918828892587393054) (lf 12282306713) (lf 12282306713)) (node (lf 1925315) (lf 116009483894820) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 1071961175657136190) (lf 3252619) (lf 3252619))) (node (node (lf 319523) (lf 774711504548462608) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 7822320299542938452008) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 7010402333927667777544) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 1153049059767681072) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 1153055660595642472) (lf 1335429)) (node (lf 8412526037914533249156) (lf 9371765723749927010320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302181895) (lf 1080963977670688822) (lf 5302181895) (lf 5302181895)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7379454317793767399556) (lf 3391869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062946280693907596) (lf 864793393237540888) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695889) (lf 9297996782744185028662) (lf 1695889) (lf 1695889)) (node (lf 16846315699) (lf 8707655913298387664908) (lf 16846315699) (lf 16846315699))) (node (node (lf 11879456909) (lf 878304192522305566) (lf 11879456909) (lf 11879456909)) (node (lf 8929061901273685835922) (lf 900819985864507420) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728715) (lf 9298113888429124780108) (lf 1728715) (lf 1728715)) (node (lf 1153060609606975724) (lf 1153051256911921172) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805780617) (lf 131954483134576) (lf 10805780617) (lf 10805780617)) (node (lf 855786745484361882) (lf 9371783745845017919518) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 1044951123167608870) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 1153012775078117412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 9298113855443775946768) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 954873083708735560) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 8560054936911655288840) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 878300893047848976) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819193999) (lf 7822338305145354944536) (lf 12819193999) (lf 12819193999)) (node (lf 1990867) (lf 9298239977124063477814) (lf 1990867) (lf 1990867)) (node (lf 16443547829) (lf 1044923084010487822) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 13087801516) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154597) (lf 116561118134300) (lf 16443154597) (lf 16443154597)) (node (lf 2072797) (lf 1044951121154342920) (lf 2072797) (lf 2072797)) (node (lf 1153061709118619886) (lf 855775199403425830) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10478164980977407000588) (lf 1135020368882270286) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216672799) (lf 837764099965665320) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577847527) (lf 1044951124778221630) (lf 16577847527) (lf 16577847527)) (node (lf 3522845) (lf 1153051257985663012) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 774706007527112728) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 6863008549512073887796) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 9003074032256896827400) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789794823) (lf 107215269855256) (lf 43432789794823) (lf 43432789794823)) (node (lf 167133284016168) (lf 810740295393411100) (lf 167133284016168) (lf 167133284016168)) (node (lf 729111) (lf 9298113878533520130106) (lf 729111) (lf 729111)) (node (lf 17249001717) (lf 8781695092272004923406) (lf 17249001717) (lf 17249001717))) (node (node (lf 954862087250813074) (lf 1144021519816441908) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819292311) (lf 1144052852273938460) (lf 12819292311) (lf 12819292311)) (node (lf 942115) (lf 1098994317085540366) (lf 942115) (lf 942115)) (node (lf 2105597) (lf 1044931881311469616) (lf 2105597) (lf 2105597))) (node (node (lf 855771350710796430) (lf 837748699420655632) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325175) (lf 7527109343968265453608) (lf 17114325175) (lf 17114325175)) (node (lf 15638257833) (lf 140753461993582) (lf 15638257833) (lf 15638257833)) (node (lf 3424553) (lf 8560172049193664806954) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 927836091439497240) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556295) (lf 927847088434823220) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107185) (lf 801728703997820940) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9346855575561) (lf 12885450780) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 113261241024540) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 954876383585796174) (lf 5973385241) (lf 5973385241)) (node (lf 16980599019) (lf 9002749779680795328532) (lf 16980599019) (lf 16980599019))) (node (node (lf 6715326495144419672198) (lf 954870335869190202) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953493657) (lf 1135001674701570078) (lf 12953493657) (lf 12953493657)) (node (lf 1597603) (lf 116010423418930) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 1062957274937262148) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 810742500590780432) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 819754099771097140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846282987) (lf 6493920521460625080328) (lf 16846282987) (lf 16846282987)) (node (lf 3359031) (lf 1153055656837546032) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (node (lf 10847144904496058220550) (lf 9371783738148436525072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 927843789363068986) (lf 13893165191) (lf 13893165191)) (node (lf 139104396091597) (lf 7231862342004387381256) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (node (lf 12819243179) (lf 7822257240352062128152) (lf 12819243179) (lf 12819243179)) (node (lf 1679505) (lf 954868686333313078) (lf 1679505) (lf 1679505)) (node (lf 68727329300565) (lf 9002893890470824935436) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 6493974569610265067656) (lf 918841536971112478) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852171315) (lf 1144014369366392860) (lf 7852171315) (lf 7852171315)) (node (lf 1663131) (lf 9371900865823608832078) (lf 1663131) (lf 1663131)) (node (lf 1153060609204256988) (lf 792723705108496420) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1946378259) (lf 139651064529022) (lf 1946378259) (lf 1946378259)) (node (lf 1126002723126591642) (lf 954868684722700318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443547813) (lf 140751649685542) (lf 16443547813) (lf 16443547813)) (node (lf 3277077) (lf 8560081973902582349860) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 94568200765464) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638012041) (lf 927853684967718988) (lf 15638012041) (lf 15638012041)) (node (lf 62129856897103) (lf 8707655911099364409352) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112711552835723) (lf 107215269789712) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040583335) (lf 9371900836136794882072) (lf 16040583335) (lf 16040583335)) (node (lf 102762974726248130400632900) (lf 927847088837476410) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 6125057700878335901710) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 138551552737404) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 954873077803057180) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 140746615840776) (lf 778319) (lf 778319)) (node (lf 1148555360443678910) (lf 1071947981517602854) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10551960982613777399822) (lf 1144030866671910996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691372703) (lf 1144008874627416104) (lf 106115691372703) (lf 106115691372703)) (node (lf 15503777959) (lf 1062965523690389572) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 8560054953404329705510) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 2617319431) (lf 2617319431)) (node (lf 15637815465) (lf 7822131139562495524888) (lf 15637815465) (lf 15637815465)) (node (lf 12249052438445024641036) (lf 9297978767246163886132) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9372026984762366017742) (lf 6051171644292049518604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9731956871) (lf 954870333587488792) (lf 9731956871) (lf 9731956871)) (node (lf 12953460909) (lf 900812289282998300) (lf 12953460909) (lf 12953460909)) (node (lf 974919) (lf 9372080998813587701818) (lf 974919) (lf 974919)) (node (lf 17248985321) (lf 738678309751390228) (lf 17248985321) (lf 17248985321))) (node (node (lf 2080579607) (lf 918841538581725238) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841255) (lf 6862945487022662680606) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990885) (lf 950357387842568212) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 140749300826160) (lf 17249050817) (lf 17249050817))) (node (node (lf 106113677910161) (lf 1080943082922541072) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575585) (lf 9371783751342576058408) (lf 12953575585) (lf 12953575585)) (node (lf 16175145161) (lf 6493884492663606050824) (lf 16175145161) (lf 16175145161)) (node (lf 3260715) (lf 1153055656434892842) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292645) (lf 1144008873553674264) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920488879339913230) (lf 1144019870549000244) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141303419347177) (lf 1062937482385784844) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1224988445433233416) (lf 113262784528412) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 92487031319405306755432466) (lf 139649520484380) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778315) (lf 1080980471687282772) (lf 778315) (lf 778315)) (node (lf 17114816699) (lf 7010555462912068419604) (lf 17114816699) (lf 17114816699))) (node (node (lf 1261056275853262868) (lf 109964049014856) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1482905) (lf 864790095105261598) (lf 1482905) (lf 1482905)) (node (lf 7047258181) (lf 950356289404665892) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 1071984265401319528) (lf 3211529) (lf 3211529))) (node (node (lf 10773132748219717271556) (lf 954857688666898448) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125908377215173) (lf 918833291573428276) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224444023324234301610) (lf 738678308946083848) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178813) (lf 1153051258925187122) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 15503532199) (lf 954868683783176208) (lf 15503532199) (lf 15503532199)) (node (lf 57729259970569) (lf 1144016571477246010) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 6272640657369000624136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 11879637135) (lf 900825488791502872) (lf 11879637135) (lf 11879637135)) (node (lf 16174882961) (lf 7822320307239519846454) (lf 16174882961) (lf 16174882961)) (node (lf 16980549875) (lf 1153055654421626892) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 1134996726899245086) (lf 10134659219) (lf 10134659219)) (node (lf 7852171285) (lf 927843783054671900) (lf 7852171285) (lf 7852171285)) (node (lf 6241820749) (lf 950340894362599432) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 1044925284241702948) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579283) (lf 1135017070347386952) (lf 10671579283) (lf 10671579283)) (node (lf 8389091357) (lf 7822320294045380313118) (lf 8389091357) (lf 8389091357)) (node (lf 7449944167) (lf 1062965522348212272) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 1153019372147982372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 105563317043224) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7181279307) (lf 954876382243618894) (lf 7181279307) (lf 7181279307)) (node (lf 140203907735787) (lf 7231979435594699227144) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 774698310208405636) (lf 1135014318145765392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176731369638) (lf 819741997224149020) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 134704470204565) (lf 1144019870951653434) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023667) (lf 7010555459613533536270) (lf 2023667) (lf 2023667))) (node (node (lf 117108257235091) (lf 878304193998700596) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 1135019264605519900) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810593) (lf 950340894765252622) (lf 1810593) (lf 1810593)) (node (lf 141304359002305) (lf 801734202898137130) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88521357582479) (lf 6862873421732043227152) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200686117023) (lf 7822230227550390878248) (lf 140200686117023) (lf 140200686117023)) (node (lf 62129453998121) (lf 1062977069569114216) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195173) (lf 1153018272770555942) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 1342104577679573002) (lf 864783497632743448) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15906480331) (lf 7527109350565335220276) (lf 15906480331) (lf 15906480331)) (node (lf 62129856913457) (lf 8781289767206029213708) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113810124955787) (lf 107212987154460) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686377) (lf 1134999473395925020) (lf 16174686377) (lf 16174686377)) (node (lf 1728711) (lf 1080973874617516104) (lf 1728711) (lf 1728711)) (node (lf 140753999134952) (lf 855771900063236116) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10671562903) (lf 1144021519950659638) (lf 10671562903) (lf 10671562903)) (node (lf 12953510069) (lf 819749700785061918) (lf 12953510069) (lf 12953510069)) (node (lf 1990887) (lf 1062965520469164052) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 1071954578587369522) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329817) (lf 6641539514444890226704) (lf 12953329817) (lf 12953329817)) (node (lf 565315) (lf 954868685393788968) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 720654014831771656) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 8560172052492199690288) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92918464454791) (lf 3178869) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739125925) (lf 7822230218754297856024) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714383) (lf 7822347327737772490804) (lf 16040714383) (lf 16040714383)) (node (lf 16175145137) (lf 6125057699778824273932) (lf 16175145137) (lf 16175145137))) (node (node (lf 79724190736521) (lf 116561319460892) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213615283) (lf 900818886352863260) (lf 133603213615283) (lf 133603213615283)) (node (lf 1007691) (lf 1144046259633373296) (lf 1007691) (lf 1007691)) (node (lf 2072701) (lf 9002812830075578630164) (lf 2072701) (lf 2072701))) (node (node (lf 88520954929301) (lf 113262583201827) (lf 88520954929301) (lf 88520954929301)) (node (lf 864791196094234776) (lf 9371756724247253647390) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 7315693605) (lf 1044951123033391140) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 140753327358060) (lf 3244301) (lf 3244301))) (node (node (lf 99517413531813) (lf 6862999522521609830416) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 1135006073687605300) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68727060930637) (lf 801728703729385480) (lf 68727060930637) (lf 68727060930637)) (node (lf 3350935) (lf 1153052359242137662) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1106053) (lf 3260741) (lf 9003074085033454960744) (lf 1106053)) (node (lf 125905692565637) (lf 864791193677381648) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 918834391085056054) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 1071944681372106760) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 7822239225953552613400) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695945) (lf 9372080995515052818484) (lf 1695945) (lf 1695945)) (node (lf 16577896691) (lf 1153012773467504652) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316510998665) (lf 878300893987373086) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061901273753084066) (lf 1144013269854748700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810635) (lf 9371900862525073948744) (lf 1810635) (lf 1810635)) (node (lf 141304224719085) (lf 8707908119275567382548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88520954912905) (lf 116561320345684) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840795) (lf 7527109338470707314718) (lf 3959840795) (lf 3959840795)) (node (lf 16443580645) (lf 950357389050527782) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 7010510435711887654948) (lf 3408145) (lf 3408145)))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 7822338300747308433424) (lf 1384489) (lf 1384489)) (node (lf 12101532535098123517960) (lf 131954281644144) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8855504637150434525356) (lf 8781397851398063046664) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 107212047613968) (lf 1155085) (lf 1155085)) (node (lf 12819194023) (lf 1135012669415194648) (lf 12819194023) (lf 12819194023)) (node (lf 679955) (lf 8855364996966898057270) (lf 679955) (lf 679955)) (node (lf 16980549845) (lf 792721504877281294) (lf 16980549845) (lf 16980549845))) (node (node (lf 7748434236364146507923) (lf 107215269986344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 109964048269340) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369885) (lf 950357387037261832) (lf 8389369885) (lf 8389369885)) (node (lf 141304358953199) (lf 765703206855852070) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 837756402512576650) (lf 1135019269370642508) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148511) (lf 9371900839435329765406) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577798375) (lf 1062965522482430002) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 8781695104366632828964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 1080947480969052184) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758980235) (lf 1144030865128407124) (lf 13758980235) (lf 13758980235)) (node (lf 16175194319) (lf 8781695088973470040072) (lf 16175194319) (lf 16175194319))) (node (node (lf 43431850270731) (lf 878301993096364056) (lf 43431850270731) (lf 43431850270731)) (node (lf 1450033) (lf 1134993975837704220) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 9298086856935755857978) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 8560145012202737745934) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283269) (lf 927848737702264884) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388631) (lf 1144030862041055260) (lf 12282388631) (lf 12282388631)) (node (lf 942181) (lf 950367283044712462) (lf 942181) (lf 942181)) (node (lf 141304358904001) (lf 801737501433020464) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 855771900802187414) (lf 94567663894544) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 17114325179) (lf 9371765736944066543656) (lf 17114325179) (lf 17114325179)) (node (lf 13282160193960214593576) (lf 1099008065611399276) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3162407) (lf 1153051258119880742) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 105564660236312) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 9371783757939645825076) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792527921200) (lf 738678309214519308) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 13892837519) (lf 107214866432028) (lf 13892837519) (lf 13892837519)) (node (lf 132504104607917) (lf 12886310940) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023575) (lf 1080976073640771660) (lf 2023575) (lf 2023575)) (node (lf 8523833403) (lf 140748226986004) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671546503) (lf 900827140340645946) (lf 10671546503) (lf 10671546503)) (node (lf 1499305) (lf 927836091842150430) (lf 1499305) (lf 1499305)) (node (lf 1925283) (lf 116009618112550) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 1098982773421408318) (lf 3285391) (lf 3285391))) (node (node (lf 352291) (lf 864783497095872528) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 7822347321140702724136) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 8781289765007005958152) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 9003074054247129382960) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1153052362329145452) (lf 1597573)) (node (lf 8412526040113556504708) (lf 864793392700669968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1135007173199233078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900154029) (lf 6272631650169745866760) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 7379535382582227583000) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679561) (lf 900825490804768822) (lf 1679561) (lf 1679561)) (node (lf 9224480056519836713138) (lf 1153018271025725452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 105564056305694) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 954863182198259740) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 9371900864724097204300) (lf 2056403) (lf 2056403)) (node (lf 1153060609606975708) (lf 1153052356423565332) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 720660063086346376) (lf 138551351337084) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126004372998078634) (lf 900825489194156062) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676933) (lf 1062965521677123622) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 8560054952304818077732) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 9371900831738748370960) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638012101) (lf 1080973873275338824) (lf 15638012101) (lf 15638012101)) (node (lf 69826572574827) (lf 6567833598545164107784) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887797112474035109892) (lf 878301992559493136) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16040583339) (lf 7822347312344609701912) (lf 16040583339) (lf 16040583339)) (node (lf 1728659) (lf 9372026953419035902006) (lf 1728659) (lf 1728659)) (node (lf 16443416757) (lf 1062937482520002574) (lf 16443416757) (lf 16443416757))) (node (node (lf 46731190542357) (lf 112163273670732) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154581) (lf 131954281152540) (lf 16443154581) (lf 16443154581)) (node (lf 14832804045) (lf 1062965519663857672) (lf 14832804045) (lf 14832804045)) (node (lf 1153061709118619838) (lf 882796797167697958) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1302559) (lf 1144027568137027662) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 105564660367400) (lf 12953575611) (lf 12953575611)) (node (lf 16040911047) (lf 1062965523287736382) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 1153052357497307172) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342749833) (lf 6641539518842936737816) (lf 11342749833) (lf 11342749833)) (node (lf 42336231399437) (lf 864791196093300788) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 1153051256106614792) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961376916589078724614) (lf 900827138058944536) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1369155862660448272) (lf 819747494782369820) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 680007) (lf 9371900854828492554298) (lf 680007) (lf 680007)) (node (lf 2023669) (lf 1153049057485979662) (lf 2023669) (lf 2023669))) (node (node (lf 954862087049461892) (lf 878304194132918326) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16577454263) (lf 774711505487986718) (lf 16577454263) (lf 16577454263)) (node (lf 106994141370981130044981282) (lf 116009215361044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 1062946279820984368) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521357598865) (lf 105562780172304) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114325151) (lf 7600896320263237877800) (lf 17114325151) (lf 17114325151)) (node (lf 16175145189) (lf 5239505895649074839560) (lf 16175145189) (lf 16175145189)) (node (lf 3162411) (lf 1153029268155433002) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 12550758539) (lf 954857689203769368) (lf 12550758539) (lf 12550758539)) (node (lf 12322920488879339946054) (lf 954868686199095348) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194345) (lf 855771899526365196) (lf 16175194345) (lf 16175194345))) (node (node (lf 26939175854093) (lf 13087801372) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439284441139) (lf 116559775957020) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973286937) (lf 1080977173152399438) (lf 5973286937) (lf 5973286937)) (node (lf 16980598971) (lf 1153011674492731412) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 1080971125435793466) (lf 1253401) (lf 1253401)) (node (lf 1581237) (lf 1144008873956327454) (lf 1581237) (lf 1581237)) (node (lf 8929278100447367282850) (lf 127557510103144) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3514795) (lf 1071964474192019524) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 819749699845537808) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 837768498280611892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 7231790284410349322248) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 1153025970157371442) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3539273) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 900825488254631952) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503777927) (lf 954865387127341114) (lf 15503777927) (lf 15503777927)) (node (lf 139104396091565) (lf 8560027915313891016712) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 11879669903) (lf 8855274908481676066840) (lf 11879669903) (lf 11879669903)) (node (lf 16174915729) (lf 1080969475899916342) (lf 16174915729) (lf 16174915729)) (node (lf 68727329169461) (lf 1153029266142167052) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 927848736225869854) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 105565598990364) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056347) (lf 9298239993616737894484) (lf 2056347) (lf 2056347)) (node (lf 2089087) (lf 801730904363253796) (lf 2089087) (lf 2089087))) (node (node (lf 1946378251) (lf 918844288233209928) (lf 1946378251) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 1080969474289303582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369543845) (lf 140751649718314) (lf 15369543845) (lf 15369543845)) (node (lf 3293461) (lf 1153018272636338212) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 810731499300290584) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044945627757707400) (lf 1080976072298594380) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826572574799) (lf 9002803816279254106120) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95117487743109) (lf 900827137522073616) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040386703) (lf 756691601501437980) (lf 16040386703) (lf 16040386703)) (node (lf 102762089264516544363790356) (lf 954868686601748538) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 7231862345302922264590) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 83417800140907063963435012) (lf 139649520787582) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307680295) (lf 1135017065582231580) (lf 34638307680295) (lf 34638307680295)) (node (lf 1040479) (lf 140751649439752) (lf 1040479) (lf 1040479)) (node (lf 17249067261) (lf 1098969579281874982) (lf 17249067261) (lf 17249067261))) (node (node (lf 10551960982613777367054) (lf 1135039060579942512) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117047) (lf 6715425583125804515368) (lf 140200686117047) (lf 140200686117047)) (node (lf 9076870068535266164902) (lf 1071972722945146948) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 6567833615037838524454) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 15637749897) (lf 774711505085333528) (lf 15637749897) (lf 15637749897)) (node (lf 12249124496039062568972) (lf 9371765743541136310324) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974385) (lf 6124958620587021942796) (lf 1974385) (lf 1974385))) (node (node (lf 10671497359) (lf 1080971123154092056) (lf 10671497359) (lf 10671497359)) (node (lf 11879686289) (lf 918826688060915740) (lf 11879686289) (lf 11879686289)) (node (lf 581655) (lf 918844288031883336) (lf 581655) (lf 581655)) (node (lf 2105589) (lf 747685509006147604) (lf 2105589) (lf 2105589))) (node (node (lf 3691192343) (lf 927848737836482614) (lf 3691192343) (lf 3691192343)) (node (lf 100617327796375) (lf 864783498035396638) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 950363984912433172) (lf 1876163) (lf 1876163)) (node (lf 2105585) (lf 855781796473192498) (lf 2105585) (lf 2105585))) (node (node (lf 10805829777) (lf 1134986279256293392) (lf 10805829777) (lf 10805829777)) (node (lf 12953460897) (lf 900825489865244712) (lf 12953460897) (lf 12953460897)) (node (lf 16175145129) (lf 7010393326728413020168) (lf 16175145129) (lf 16175145129)) (node (lf 3309867) (lf 7010564485504485965872) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292621) (lf 6715425574329711493144) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 9298059832039456702516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177961) (lf 1071944681640542220) (lf 16175177961) (lf 16175177961))) (node (node (lf 1225005488064806924) (lf 116553869975580) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 102816619602099) (lf 819754091852234780) (lf 102816619602099) (lf 102816619602099)) (node (lf 680011) (lf 1135023667215827028) (lf 680011) (lf 680011)) (node (lf 16846315707) (lf 8560081965106489327636) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573011789929414664) (lf 109964250579016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581225) (lf 7527082316872943042590) (lf 1581225) (lf 1581225)) (node (lf 7047258149) (lf 950357388916310052) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 1099005863165591656) (lf 3293449) (lf 3293449))) (node (node (lf 10773348927599102173218) (lf 1080958478233501712) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 117111478853765) (lf 927840490828185652) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 747685508200841224) (lf 1941613) (lf 1941613)) (node (lf 3244349) (lf 1153055656971763762) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1335443) (lf 3440973) (lf 1335443) (lf 1335443)) (node (lf 12282290311) (lf 1080969473349779472) (lf 12282290311) (lf 12282290311)) (node (lf 12101532535098123534404) (lf 109964049088584) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 130307497500845) (lf 6494001586253917896712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403045515) (lf 3506559) (lf 10403045515) (lf 10403045515)) (node (lf 16040468647) (lf 918839887301017624) (lf 16040468647) (lf 16040468647)) (node (lf 1974417) (lf 8855337975369133785142) (lf 1974417) (lf 1974417)) (node (lf 16443662549) (lf 8781316789903305113614) (lf 16443662549) (lf 16443662549))) (node (node (lf 10403094675) (lf 1135014319085289502) (lf 10403094675) (lf 10403094675)) (node (lf 12148170917) (lf 954865381221548060) (lf 12148170917) (lf 12148170917)) (node (lf 8389369941) (lf 116009215262728) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 1062939682751217700) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671579275) (lf 1144024269602144328) (lf 10671579275) (lf 10671579275)) (node (lf 8389042205) (lf 7822338308443889827870) (lf 8389042205) (lf 8389042205)) (node (lf 7047274535) (lf 140751649767472) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 8560145024297365651492) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 900803493189877784) (lf 11342766245) (lf 11342766245)) (node (lf 5302214667) (lf 1135020367338766414) (lf 5302214667) (lf 5302214667)) (node (lf 16175194347) (lf 8560145008904202862600) (lf 16175194347) (lf 16175194347))) (node (node (lf 918813498284261508) (lf 1144021517400522768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071953479747289230) (lf 837756396002066460) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1098999269653364932) (lf 7822320309438543102010) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089207) (lf 7231916388498450808846) (lf 2089207) (lf 2089207))) (node (node (lf 117110136283283) (lf 105565197197364) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512780695877238806) (lf 954876376337989660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2105505) (lf 950349690858405902) (lf 2105505) (lf 2105505)) (node (lf 17249067249) (lf 855777398426681386) (lf 17249067249) (lf 17249067249))) (node (node (lf 105014166282391) (lf 864774701002719248) (lf 105014166282391) (lf 105014166282391)) (node (lf 12819325111) (lf 9297969753449839362088) (lf 12819325111) (lf 12819325111)) (node (lf 13282160193960349040680) (lf 1071984268823871592) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227941) (lf 8560145025396877279270) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966965346338) (lf 7822176175558769311768) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15906480325) (lf 7600896326860307644468) (lf 15906480325) (lf 15906480325)) (node (lf 62129722695729) (lf 1152999579327774732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706443) (lf 107214463729692) (lf 13892706443) (lf 13892706443)) (node (lf 12953460881) (lf 1144006672784883740) (lf 12953460881) (lf 12953460881)) (node (lf 2023635) (lf 1135017070146060360) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 1044923084413141012) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 105565598990371) (lf 10268893319) (lf 10268893319)) (node (lf 12282405033) (lf 837764099294576670) (lf 12282405033) (lf 12282405033)) (node (lf 1892547) (lf 1071972719723921428) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 1098976176351641650) (lf 3162371) (lf 3162371))) (node (node (lf 12953329809) (lf 6862900443329807499280) (lf 12953329809) (lf 12953329809)) (node (lf 614467) (lf 1080969474960392232) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 6051171642093026263048) (lf 7449976939) (lf 7449976939)) (node (lf 3244337) (lf 1153029268558086192) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110511187370117) (lf 3277173) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 9297969744653746339864) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071970524325265550) (lf 9298086853637220974644) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17248952497) (lf 7010501415318493364236) (lf 17248952497) (lf 17248952497))) (node (node (lf 9731956877) (lf 131954482479132) (lf 9731956877) (lf 9731956877)) (node (lf 102816619585683) (lf 918833285130780700) (lf 102816619585683) (lf 102816619585683)) (node (lf 614427) (lf 1144052856703139964) (lf 614427) (lf 614427)) (node (lf 8389615733) (lf 1153019371074240532) (lf 8389615733) (lf 8389615733))) (node (node (lf 84122774184073) (lf 113262583898190) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 864791194616905758) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 1062965521542905892) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 140753461575790) (lf 3260685) (lf 3260685))) (node (node (lf 95119098552453) (lf 864790094165737488) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 1144013272942362676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429788193594314408036) (lf 855771899257929736) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 1153055657777070142) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p29407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14cc38851038952440a89cc6e70756409629b9024a26f05cc81cc52501521e763ce9039035944d6348870ea267051c09f8022a26305a4897c1a1039944b605481aca257145423451298bee1c4a88cc3450665409681281b28e7b1b2439e9118a24f14242858390a1cb142c872512589460fa425a47ed912e1fb2891c64b223d4486204883d912e20f426d511f8d8a1b1c2b7511d8a02438a88dc89d105721dc41551198dd21cba88bc07502f14456298870ea22704bc0ba51118182443e0548e7a975f14e41d68baea1f302a473a502ba05643e2886c7552215407e1e4901ea21714b42a05103828a130a82cc5ab0bb53ffe375870e976b1b848714bb180ea05ca5d7c6e12206406a5d6c4e717570ec480f4ba98a62130a5a7c50b0a2e1c4a565c4a920b11ee63ff87b8906b20d45654a5786363e7241acbaf0eb62ebc1bc8a5706c62eac0ab8bad176a1aec1b78ba90a6e20d45d883d503b22d3c1d681931ffe406c18a8f818f662ece19e87ef910a1fba5d8cbaf06de2ea441a8f8121ba42f45d98bb0a21322143ce51078d2e432a882c6c10d7a15ba881c38f21c54406377870ea1ff136c3cc8897107942ee1e290baa1fb0ef40e385170e5d2eb65d68acaa1f71bcc378856ea1af12b4378868e975b2ebc8628bad0732435a262c4a9098943e637a83c90e6943de254852f098543d625484c287e70fcc25f50f3895212fa878c12106092ece34b8bb2a04f409c0ba50ef879e023632287328117022c003808ca1db14b438750978b4a161484b4835906a2eba875c64b0c9e15ba874c6a10d5a15ba867c6450e5920d65658835176a43145d68399073a433a1dac3b521cb05a40e34835959620d45d690e507322ea2872c835175a2b2c354839d176520d641a8baea19713b425190caa1c3432425c47f38ffe1fca41acacb106a42f45d9839f21af0dbc5d449e5912e225241ad0e5169e43845d886910a6e064c29084a303be435c0ee89e514ae13b40aa84b9106620d444788850f621e6c3d481b102f2439e07681aca1cb43940ec8baea1cb439480f8169175e058c0d081c90eb60f6c8578297071943961d88baea1c714dc35d83ad0e3943863538bb30d5e2ea41cf8acaa1bf0f040b4901ea1bb14a486d488d911e223286dc75b0a81436605485fd1ce9435e097837914ad435621390d390664346447880ea19f2ea43548bb2a19b221441a50cb897205d4864c833111e1e6a863c3c70e5d431637a86bf0e860ecc39750c39066223c3d850c18b4a1cb22e3c4a90d56171c2b750bf8d3a1a942b747b7909a1eda3d3c88f0f4d42f6296874d0a811ebe3d788970f4942ee0ae901ea173102421041f9807207e23e3c07b0f8e221c3b945b58b6a16cc274509583da16d484a41258ac6159c092830aa14709a42b747a1909a1e823f2c7e50f7521ae2f5809b04fe09ca061c2cb10d61ef2060c0c10012030a1acc1f10d160d648518224865307c419450b58bc642d285bc06509d11fe643687f8865304841949054a16b024c13050b387ba11441f850b18f9e1eea857c1f106461a24184480990962022856d0710f7542ae36d870ca1530484853c043029142962f08602a13b196484e50838cb2420a851c013061942860d5909aa13f078c2c0831b03ed42762ef85fea137023c07780aaa133195c31150978cd2176a84ac06d044917b602585ec90bb220c42e5093834a068c011509183ce0e0c832477b91121dea847c65d05991d7e3af8004a11b03bc165508b83460e42312c5910c4942262ce90878cba16fa842c88310c910161f08467080922061ee857f09660fc23f2c8870fc91e8e0bc87718ee21e8a3b5c69b02721dac44050838bbe1674840c5ff20f3153c4308887109d1c5683c87e48e1b1c342848714a0ff01a4274507d87c2101283dc5a50bb521fe436887ea0f3221c3fa50778bfe0b344358862a0eb0b44839c77b10d722243ee476d8eda21aa838c8870f8d1f2e0f5804d0b2e08323b0c7610f8d1d963b287caa0df178412f506d8c4641ae2f385e90a3121663e388870fb51d863b088590b7d41a6048825ca0cf1f243e8c8890fa121f63f2888710f91fa608c82f08ecf1d9c3f45065835602441d0825d20c71f3c3fa50618f9e1de282fc3e1009a165c200479787c201342cb840284270794109476b8ed61e5a3e7c8870f9d41760e081e0a0b721a43c0c84b0f01416629484c2a0af220c40250558d120c2a829c1eb009a165c105505190ca1efe44187be90a715f401a81fa8c571d94429854e8c5318a42a9862aa09f225c3d7504ba0964032826c0550b3e0852825d0110cb2404a409c8771025412625484e89c2f08c41148e16a08f1d5c2a050458b8e1952821c39520831be437b856e8bdf067c01145ed87c212f42c984048b8f17bc2f685188b8b223c41945438b8e150c2e2503f833e029281ec521096e06b481dc835207322143d4482d887611523b7c76f105940de0ee8ac0a06b099416982c0a0671bbc818c265072540be3778712a05b0f14546502b85620e4a814c179204f1ebc44b8798a04b1c741c7c7b7109a227a1c6c38f0a2e0e32811c163033a0732305c60b0c3615ba810c60d0c3a15ba80fc1a1038d4076177833ca03705640d9409d8132027428c501982420c2280bc1e303f13a06740803100563762740ce81004e385280ac043017d) (ReplayFast.packedGroup 6 0xf402084c0911f05ac444c06309d1221e1f386af21e5221636884e891071abc8c7416582ca008a43bc5fd10db114c2378863904a206a2e3c69f0b8d217e29a919a897f12a425f41e783ce419242bc4a3207907e62c181f890ab15c484e48538af642ca428c22f1c2d1fa60f487e8909f08cc826484d83ce41a2425c1e720dd21260f18852908f074c81b41b58a7206d2179c1e905e50bd60f482f485e307a4178421583ca085210bc1e5042d09860f3826084bb079c12e425f83ce097a131c1e704c50fb61ee83ec87df0f741f743f187ba0fc20fbc1e303ed07ee0f181fa88e314d423844b9894612e225ac4a309691c7629b871c837314e40dc41b18a7206c20dbc539036d1c7e29b871e8e3714dc38d47238a6e1c8a23bc53508ed11d629a847488df14d423744738a6a11ca0fac1e303e91d8e42687628f1b21343c64815909a2052002c88300091e4e4418792907f222441f48039112200a3dec8890f7921164448862904321dc410478b90ee1e2a26dc88509b51f3644287cc8f23223c3c8411b911e046a40ec88f1039202e44b880a8ffb1ff442f440f9096103a3c1c84b0f051dde42587768f2b21b43ca4843910e210a3afc8870ebd153e42a854e9087213c2a7484190ae153a41fc8510a9d140e42485029033211c281480b9086140a3c8c8450a05136e41f84da8ec7210426d444190321102207c80b081d046e3c8811a800b1d8c00251a982b206ce29c81b2a34f0c8c3448123068e0c221f9c52f07e51c8629b8720a1e307c487843598b660d62440c037110142d60f390b4a0ab07c482a420f83d6083a106c1eb04190ff61f083fc88070f84201468f895a1a3a093c4af024d08260f58208841707ac105422583da0892263c4a9098d130625484c088970f9422543ff87c20ffa8a0c099202910061f0840088330f8c20c427383de09ca185c1f106150c360f8830c861307c4184430583e20c12183c1f1060d40660f89018a2630f0489850d78dd2450239ec3b70e791b1636290d690d707bc43551a58082020a8d1c16907960732419c83302e9468620884e8a33f0fa4210519d984218a42fe8e4ea33706c427f8470a33317f47be51979842308c2fe843b08a5464e01d8082a183043c04550858d8e4302746d18f185124b6613817b1d1a20d225bc4b709324612419c157180520168428804896f309460f84eb094605ec6148527106a4624533812f00f2464c61385bd125a46544478833096e0fa4610853f229b309c41a849513e60bac164914ca32b203c3cd81732307135c212492d906a307c61385bd14ce01e46128c29125a460c610849513e60bac04582c91bf5464e249919307d230828c9c07909d6128c25b8833111e1e6c0b85183889a17f41f486291ee6460c7b6516583262eba408c66522ca2042411c84d1045464641c8892a31f0e7c5f8518d881220b421090d1a1a220728c5c58b0bb546260bd8c29073e4622863c6f5218d46261ba8bf0a30f434c20f5185984e05ec41a849b091e3a364f982eb059227cc6138c29184218a406085fd01523a328c1c58907f9460629c8155036544563539114a2ff0da41e8517b8dda1bac2b75175910a20428aac56f217e1af436e50cf8c22433a3ffc4ef02f11eb63ff87aca19f181c2b747398e721ba486748958a5a1d442a047e791061f9a0bdc8350e9a45fc613817b091e126c61080c113e60bac8aa417ba2fe1d34296917b14ce20d460f807902f61ba435f872d22961c2c36e858520f505ee60f917b02f63044615889522e944f68848170912b299c2778157227a1e6444b889522f945fe3a6917b14ce20d424c849f0926307c4f9808b1842030403c80a91bb545d6601836122e945f6373853707521aec38e517b82f630441ba9174a2f3029c22c5177904a20328bac39917e145ce25184b6a2e314b48b7c1d30a8112fe25f83f307ea189a8b6c54122d7127c0f051698a421e2609790ca830f2044442878882f714b40bd81af106a061c53381550e9a42f40f0849b093e307c61384ef0b7a45a48ab913ca2d3299c2a081e10936123460f8c2300f2450e2048424830f14b40bd86ef106a1d3485e915103b62fc44f9916b05d6061c8a18c2a830f42f40ed89f30e9a45ac61382c922d2307c03b8e39030e2ea477c8135184945a629c848f090e30846118637019210ec07b916908e545ae29c84990916124c60f8c23184201dc0648409087602a407a847122d320943c2516793e620d424c848f184e0bac61080c122ab0b248aa512d8a4a44b28b2c88510e5406e29c9159203630ac1d291408ed300144258768a2c716142b7516182aa05d28afc07302f145764fd80a91875456e4f780a9180d456629c83ad203505ee0bd8b60a2af204c3cf4839909a20e28aac0a91d1d1e3e3ff878ea29b20d4045914d1c71454e88487889c4f391c70c822d1c4d209644b8824a2a31bbc354870ea29f169432a514d80e601dc534417ba17a074c533883503ae27cc039874d0a5a1bbc8a5870e82e305ec2668170a2971a4435486a717e2309409690e18946148427690e102f545260e990baa28f27944374ba989522ea21f9c4a907e503de05480f690eb21dc43a51458d82172436e5143878e450639b913f8d7e1cba89ec175025204b40978bf1184a130e25485310d6a130a5d4c6a71751444e2769112a277)) (q (ReplayFast.packedGroup 6 0x1d540aa86bb09e6385c57244f389da45448808ae10d2213ca8f1c2eb15de07640ef91e324970d8c57151e385d62bcc51a84ed157205544e391e315d201d44f9836f15c1478e3ad8af31572271c32b848f0c522bac2fe848715da032492591e315e9492e86283bb15ca0e9c7fd4c15a3b23054924c3bb0ca61cca923c5a521f5491610f8022a48716942c3856ea48305cc03a8c3089e70554098817521961e64279904f22b148fe3f887ef0f6e447644d911ca47b4064600523b86ee20d291cc58d246f17942b7523587aa435a919c84110120fb28e5c0c9239611ca918c271072548be06480f4a45b0324620522b819206c280cc19b203148a62fe8aea8c9b18dc5b046498c9a19242b752278b1e1002912c3e9026a215a911c19322b1488631b86e113ca46c438f80c5074a072a90fc1930365487620c84e8a437056470b51b58192470a25ac4b5236a116a411c823113d486605483e91ce1485e371880aa42b067c06d81c4a4271aec26d889aa3b7476c0d8521181ee196c22c520f89b21c6a906c59307f9482e2fe8e988c2b18543088400a4131bd439a417b86f605ea903c43b10154816273818ea407011c1ff5201808e164c20151ff819206d28fec40916c147ee0e680e181b6038401151f998061c4a8c4c7370dd22b9e35f872c85d70bac1bd918915cd47de27184dd0e6a06ec28c51f58d7646e28f9c5d30add477e2cb907ca3b7135c23851d9874e066c8d451cf8c6e11d423984d7239713fc0d851b193ca209437086370e36135423a464b8c9e192c85f42eb85d646c28d7c0a923370fa48c651958f4e06b28c8c4e308fd453605491d4a2970f9c22a50d590562274390506987d2147486a9172a0cb18b438d501987564602746c691097130ae0238400984b1a3480c4c23a3221c0a3b1c53702ae1aec3b1889f0e353086237911b0e35307e0aa80c902e6217e884885e9823139c0e34a6788120324533885e97e3406c25c4a67a2ea10924f9c1312036220e28f81310d2e12e2175c88313e6299c1758bf1183e01d42778c1115ce14f4249848b1842308c0548525231a0f9c1f48c2518531a9c8794c27884245d442f4c11910630a429e8ae70a4e299c4f98bf1183e01d427782eb0916308c2498c21015246341f383e9184a43cc3578e8c9807144c2344bf189320baa419d1cb22250bae6018c2120d214f4613888313e6299c8ec8ae701520bac612919b0d4e43cc1f391d50f36209c41984c909de307c2438c23087630ac23742eb910627cc6018c2115ce02a429290690a7e14f4533812f05d62fc426f90650f5206b40c8819923be1bbc608506594ce13b48a642eb95ce299c09784ed110627cc6018c2101520bac2dc85d9183e01d41f491d523292fc61758a6720ca2fc270bc19b235d300e834853f0a7a300c61286a721e6117c3864c0394ce2b9c70b848f183e120c61184090a6a13bc44189f300ea128c8a586b90d86300c0ab91cea2972b9c5338e17091e307c2418c23081213bc44189f300ea41a429f883322961e7c36e881323b547c602e8084a3cf17f48f34e8d9d1a2b9a8f7c08523db004c0a451eb879e47a637a872ea3cf02a474c51e590561ed28f1c6e123812fc61758a670dba0dcc3488bf10262432a8f0d17b0a31477e388870f0a3216342f48626a3bb1b8438d51db8b7210928ecc88303c1475e4f2880ca3ab14943d3881d035a13fc22a51d389fa1c6a8e8d04f13ca447688e9158a39f43fc0b945c18bbe15c42e08601108b211442d506995ce41a461451cd80320522834d06905d5472e3b888a0a1a7434c25a485f8f6620a442f51c9903a21c433151c1875a470487151c789ae10828e2d14522f61c3a8e1c40908e120fe2df883f10b505ae02083fe82cb05ac0b251c1913e1edc0db51bf82aa064c0d847af8f5e06c270bc12f184a14bc70b51bd87d245cc22991b5904220da615c637236a30aa8c3c51d07d2461c8b9476f88de19843b78878a1a3107c8688452a377058c01151b98dc21c728dbc5fd0cc546d61e790d6a367164c2004883910646c617590bd185241a457351af8dce0e9c81251ad887611c28d5c163024d4676869842087130e24405519b825204b487a86b517e1465e3b48840a31f1b2439751858b1210028b3c65908dd406e864817296c310ec237488395ce299c44181d709362d8460f84ef03260bac1b383731066300c5f88799073e413c614901b22b21ba4615514da21220ca859d0f321ea051c200483385d6299c1b38832a13b012c200506fa21205d2441c2eb14ce04b44414e17825204b470b90f4a0d30e7c441506582ae0d9c601504da212444a81ec45d0a3140de31b846e925b055c889488386e62fc225bc58907f90016002877c85d712dc41a8a67206e27cc0398ae705d612640458493184203040548dd085d712dc41a8a67206e27cc0398ae7184e0bac1648dfb230a022a25bcae7096e40dc294883514ce27cc039817b1852149c29f9167183e13bc49684930916308461180a9231a0f9c441492d95ce40dc8b3914d125940de24f903d14ce126c60f84ef106a01e4573817b1852149c25b8c270b7a40dc1f38495184218a42fe8f730a52150436a90f29107220c879503d893e043c533849b183e20d403c8ae702f630a4613853f092a467281bc427101e207424a848d232d385e3578bf0912f) (ReplayFast.packedGroup 6 0x7240b385ee96bb447c39940d381a603540114841808a2d7221ed0fb081f1cbc891873080af13dc21d843d107a210402b840ea47b1c0422c522d8aaa0c1a905cf47070a3cea8f3c1a1039146f62bb9017215a085260ed1bd062630728decedb06323c5a8ddc19d02c6071a8d5c19d235546be1d881c8a18704b4861516784ca0a328aec3150679456e29991598c421c4289cc43b08e544d630b87108fe31fc48ec4c1982623062890c2650719441e3778390a1cf144c39850cb83460c225b8c15702aa2dc2861c521219541be3468308a09b059c8dd50378876102481b50278876459c8de4ff7825e13b40c98c169df70c4477d4e8d875e0f6a6eec7491bb9385e06b81ca9bbb1504608c50b0a120ef460883bd0e5d312e29a9120988f04bc77347898a42055c3c44c418326460261ec3e91ee129960988a649867112c28c47f18f6e1fc2617d24d037130b61dd8732983f18dc3b144b58a3a0fa425a4c1d86223b5260cc51f2195305e0ac902723512d9e2048b66982b1efc3be4c0f823a05b2605c049181316541074bb38c2e0a2a5b7c155204e46025b5c2af0d012da6025907c96cf01d460f4a618a3a12e22d3c5a90b4e13a252bc58724bd27c64f8831514ad27c64f88fb093f7298418a89fa96bb16445ae4b638a3a432a5aec287041d29865308f5e94e332ac5388ba494eb32141d68c5094e30eb468d4a6f87d245ca536c0c90f5d299628f8a6494d3024c12e4a6186223c8a4fdc31b1e2d27c61888ff693df0ebc81849db84da15ba3f9c7f3114124e620e8f7090771aec5d9889a8fa31f443ee47af9ca637740798ea689e70bac279883b0f5e29bc621925313e2077c4fa8499185a01d427781d916d2055491a8c472052488a359c6b30e1924de09681748f5f20ec27982eb03b21ebc5388a4d127229cc91a8a7524b2126453484eb0a72128c0ac92230d761ecc26d8409126d24e692c81930a721484251849314d6479c53a86e124461ec43c8843b126f122c53647af85d607640ef84f3107629844f78363093213b40ec81df0a42124c24587af13b62d8c5b28b6700ea46ba3d7c93703be1eba49bc52d0eba07645b789fb0f5a1a448a283d521ae1c343878937127218448bd49ef85d627bc1b1812f0a4230545b68b5d14ca27ce1b78b5a93df0d8c1b7812f0a4227bc5b68b5d14ca2d6a4f7c12f0a4205548ad89f313de312a530c4ed025e07640ef852113ee2dac0c981550f5a1a445308c490a5a1d548808c19181240643d887b30f4e44240d68173015201d461b848f185d30265308c09189105460398170829b0544005814c97f341343d94a6582ae441a530c39f06de2fea4f7d10717fd20ee27982eb107629bc4f789f10eaa14b40ec8b6902aa077c4fa9235188e488c35d83ad0f661edc70b9109113e305c39091510c6e2fe461e812d090e05c403a8c2c93df07645b489ef188e064c6228baf13e30d8c60549ef988a4314928483b85d613cc1b189ee8f5b05540c984ed025e14845f884b9106220ec82787ad21ce06c24f7c1d9181e27bc5318a4d13e229d491187b7113e0eb435d819302b21d542969139204a1c8453284fd0dbe18dc53687110bee14b42909151090e120c5308a6914d604d4602c4eb237927c691a8c0e93df07640ef8c090f5e2d740ab84ed025e1d54296852113de2d7c8be906f113527be0ab925d22011ebe276812f0eaa14b4290819302aa27bc4f887af180a01d45f881730d22442488087b3247927c60aa819309da04bc29086bb24460eb43d890250b8a1b7c89a84b893df27bc35d915922721ec44f885c51d1a4402604c1d918662dbe91a8b6e8f5f05540c98c1d090e06b43d78c08986730cc4fd47af81921eba619c155032613b4097852103be48d4620915d187606b442b83e90f4a30cc8278487245a06c20d9c1b3218612e24fdc1df246a27ea607c1d9181e298c526819314e62ebc53a91e7a18a493a4f9c4ed218a27ca8adc9f913f643141ce89f0981f07640ef8c0f09da128c3ad8c1516da2d74370915b091e2d8c2418b670c6e10243b1515b93b62db432b86290182479c5b24c1589da04bc290819302aa30540d6906f0f5130560c98c1502aa02a460e8baf244630e43d9848f2212490260ed15b091e3014241807524ca302260ac9f9175e27ba607c4ed025e07640ef920b183a1d6c27681d903be1afc607836f182a499c4f9839d16d9499e27689f9110627b260ac4ed16be27cc4f84c0f9062413c60a839d16da47646074c1596be30044f8819302aa06c40648c14a417195c3ad90c5189627ec5b78c410c524574060920b187531062478c33090601d462092658812307a92ac76924a9498e02280bca4c30284011525f8b0a1c3292ec6912195496e884892c8887110c073847ea4b30d8c53152578bfa116292ac62f108118962f58624a4a731141cf836f17f149461ce8c16a49f0e745324c1d98960e7460e4c2786c60baa279c2eb09e6077c0ec89c7157228d45788aef02aa13b424c8ae900ea1264574849309162bac57683e901921024613524da3ca11d28f1c0612325306e020907c97df0f9428c4ae580ee03e24f9c15506de0ddc5728bed106a303c03989f295cb05541b78377106a01cc0bc8799209e476460d89f317dd13ce1758a3515de13cc8f14ae1871e1c82279c1d9157248d457a924b0a5a))) (q (q (ReplayFast.packedGroup 6 0x32421d8dc487871b241e19208a6df163c1fe536d913a20ac8da536b8eca1df2441c40911054da610c8258a2f30a2c14485f722f137166e281b6a36b10ec8da5367868e13a289ac751226909c63778393206609c431353658f0a03e29b1c53f1d614d862048c20a6bf448c27847458ef61dd2046c74501194d7616982eaa6b714e421d80c9262e06c426787910f614d666ed853f1ba14d5e1f386911c4d4d5636483cd0e65213e37086e319791f1e42780550f8d305e0aa8c1723524d4e1898f80a6a3086416d82baa69f10ec412880b099e2d829a6c045264d4d2e2da8224a66b154499a46fb8ad215941f286faa69336e42288dc6a68f297c03b89c0a3bf01348ef534586564d0e024820ca47f48fc1d6833ca6830484185533f8ab2159c3134c0b9816417c71344f1959646cc97c445b83d607bc144445788ae13c422d533d83fa0a228c2c42f23094cee090832106114ce62c8820ca66f17ac31153358ab6188a93ace0b24ea3d52506c7012011281650683ab075a2812999c05d0105463e3a483b7231d4cc614386288e2b1c541d0532f850a18a2996c21905754cae2aa85630c45242e29c890aa653164410753278b2a083288ec7b32239105620a847ea64b1ba4388532388124c5a990c265057903960728022a63f18242b747478e8e0eec046524585864914160531d85c20f6a5b4c58f16d14c6e1c6834505794c6644b818ea62f10ec06481b11b8b47942384d9d9b3a36f432e8dc4a62b0f8c25584e8a62702cc05b8022a1a70bec869531189c2063a869c15b024d23e6251851d0f21238e47c88fd0045238647188e10045107e869841e8bf717ec1f58452a42f18dc390911b2271242e0cd9216921324244858022923b247448f8022a3cf0f148f3530f8392142c2a0530d82d20f2c0e552a18262220a8f1c6370cc529be28e8a6ea38308c49504c198d2e306249bc157126d461e0ac91c0a0d313ac834488389d6461a08dc4a7023511061ef8440848b09148f141c782ba071a0bfc05f02fd07e6276888283c7078c0fc48538066214a984c15d261137760ec8ddc98170cc460552678c6e499c38f530b83ba038a984c1d1175521b621d886c90ef10ec2918876a00306840e249358776435a499c6a90e1924be49a892f0bfa24ca7c5c899111a1c0a713c52921e5388e7118e27046608e47c54fc18eb614ac2a04fa787ca15942b484ab004200740d386fb8df614627cac6e70dc225c27c4c3e92001391e28b87109c47391c7e0822b1f4d214670f8f9510a23e2411a8e22a60f1bbc38841b38a4206ca982c6ef0a3147fe1d591fe9f7312740414f959c3e38cc7ca822b1f714c0e25583e30d86058427441b3826a064c0d9530192f60fa44c352ff9352267c1f489b4a5fb1cfc57352fba53a188c2f3872ca04f102429284ef07d204bc8b99187106220948134c238a3e308c25c52f98a5213028f9c5cd23e521ae1d7886a880b011c2c78404a5ef190c31f856e941b28541d38a0c96a72d4c5e152f583e207bc1ca45f58bea15ba427c1e5109d1f963f282f4a3c7041c8f15283808a4a0a979d0b106754bc61b98834a5df178c12f52ed8d0a0bd2975c03125a94ba60cd9180a5cf162c129803f04154b2e12692caa5cb1ddc3e152e389662d12969c1ab09662bba962c58125894b06134826725a64b0411252e1857616c432a52df84ce008a96ecb0f163e0ea45a352db8b620892850c02f21414b6621a8086a5af00c404792d5982a07ea969c55f0446008a968c5ab04494b3e030805d057d49161339244a57b4af45cd52cd87563222965c5ab2593018411252c78bc20982962c03103f51fee3c087faa5870e140f347d18fa20b4290dc38f0e450e2635d921a870f0e1c1c44c15982a02aa960c0170add4afe1d683a917094ace02a92b2a57b0e9c65e52bb8126098295cc5e304c14ade07580bea56b01840114b5387562d4a959c5a304294ac632b929ca55f183c2b752ad812e03a2955c0592553167c10a52a797c24a961ce8bc8867700c40fa43398676136419c417f82fe303a951c43120bd4a8602c859f059e216410a49a193462684011529f81ce44c2939c689061103f601d80fd24e54a762f28622985314c461451e18a66478294dc81710f6109433284070c5a11fa219c4330b1201042015299897240ec89644b589d612d294bc5850b1a1b72841c57121054a5631b90370d764352949cf7b1ea2197c7ba5291861a0cca947c5310a6641f2946c18b029102f6006801b01793e162c785930e19387e70f8237046208ec7064e1f9f0a08e41168e1e9f0b3e14708528b801602fa944ce031e6208ac78e5287807a0222942c18b02994a0e2c8820aa5030e147e541c783a2071a93fc0a901f549f60ee910c841316541044f8584663e1293dc019029d49e62c88208a4ef010c0a740e38a52150206ec0e301ba008a93ac0f11d6549ce04b80bea4e3026c05f526f83da07ac12c526d80920134260526b8f6a20ac3d985390192102426d84f708e146568ca87b0a4d31ec405485252329499e27e846e904710ec31b845910461c6a932c52924b343cc92c90f4a4bf4084388525da1ea43cc090925980960522929c5090a160e4a928c26505152b861d68ae12445493e10e85b6a483001c05f51238086011c2604c25872630941c645ef84360aea0b3d1bb0396) (ReplayFast.packedGroup 6 0x13940e651af81c6062456551a985120baa4f9c75513e6038a5afc6b50a621d542618e270e1a1c3c0a3858f08be1bb48d749f395721d3c8d486ef13e62d7a8d7c4010932189a4f9c39913e546a688a84f2a0c3178404880af20c209821cbc1f103de0e5a86bc4ad061540a60ae81c4837349ac0dc50019cd603b46fd4c43a60225da225c44b0a3130be11281850b692fc62be92d497cb07b40f782be945f02a472f4a2d881214d427784a3025e14845f881730d221e643cf883d10261ae48a185b90db928ae3ad8f7c945313b40c9813516dd283603984ed20524ba20cfc19f03891ace506900c87670ecc86b46118c221aca513c409019230ba512c5330c4240ba50ec73715cd200e12592d08b87200c2e14a11830613a2504c1d9235d28060ae81d3200127d631b86e1236e21bc4f1c82513ca2d844e9c4d50e3527062fe8c428c9b287450890c5145e274ca1a8a01286e07640ee89e31382064c0969439145a14b437789f517ca44d45138a2b0c9a0d8c504464d875a46a45b787b5099213bc4158a25090e1934514543993a650d41cf8a00a86f50d450089d3217a0e7c5164a11942250d61b78a1ca63b0ee498e542d811637ca508d42d142150be0d0942ea867185c3a589328e3b226438e50c78d7e1d0486354318d224842a17c3c5206550b64e98399140150ae2949347912e13c2919c0b50176008a555c3dd246509ce1d782728fcb1afc399454b8a8a152c3f281fa8beb12ac256850d0a1e17d24f5caab13d601e40398a2495574d1c55552bb8bc24aeaa14c42f07f9509e1a88efc8a8f1f4c3df87e70a8d50962ad85daa7e74fcc1064f3f87020e1479f54238b563bf27cdc6db1ea93bf684a822500d613a2776c0110012021a774c27d25cd0fc61f8831906360c4477e43f187e20c4c18e8f9a87e33ba418a8eec82730fc409c52e5805a4b9403d54218f061f5aa0fc00904ce082aa0ec21500020982a0dc1db0a81445e2779116a8330eb494a419d833a0712a0bc5fd0876149c31b86e10a6e102481b8c21104e134440e879103521162a0ac1dd0a8148fe412904f03264f223cac6bb247d0fc63ca83f0826f046409b5413845608d47de4f9da8263bbc1898f9ca8270c641888efe8893112423f54118cba197c807540f860a43c4091818ea80318dca0052e5a5ca078a87ec25d20ce084a0e8c1d102ba1d0c35f90fca70f07ac9c3820ca81b00fca05c58b04194c6625784a9029d050e0a19318a8131a241835407833605641d381b8a6870cc49a15405831a020a899d1331595460e2669182a057068437a902aa807077427945f38be609caa00c82513ca06da9ffc4c10d6d4ff601781ab0155223e044837d0d86223a9fdc32d264d0906030824101114fe60d58aeaa4231ba4296873b0e1d0d0635d8340a3a70b6497b868088ef047c0a44473895212b435b446d899e11b43c841b788ea11cc26a91d2836b06dc0da84d709b213fc280847722361c8a0d8c43b01921494054819303624e5c3d887b5103a1e2c90853f782ba074c0e553f58dea1cb29f9c00b000e0c242ae8224a7e310741f653ef8a621a9c88053ed8e8215029f5c12f16dd25461b48950a7d31afc92453e78ba2172c87d53e5996a0eac67951cb997a18dc65c4a6f904a413c8e544f589d629ba02bc4f500ad4b060f692c0a533148494c522589d648925f8c4ed17e14f8e35f8746a323464439953e18b961b729efc4d50e454f763808e36a7b7176421b53d9864e4f5e34486b6a0cb101c26a906508fd40960ac9024a72f03249cb8472a7ab194423f5209878e4822322c64525f94f4e146933905114f4603b85bd1c952f96377874f22b127ae4f5807517c94f3e2c686b6a4cf12bc25683088e431c8426a9266a79b1b8438f51cf84de0292812c6bb20491f8e3f182ce888f111c0524bef89562fba42dc6210e251e563ca880687f70fec26040e58192473a06fc0df01c9200e401885aa39703248e584d708e938ce16480771c654f2e03b84248d930f1c20743b78d920edc39953c98876476e06491daa78f104c27450d58c6e43545b053c598da0e6465a53c3870a3d0209dc15b0276063a9e0c63716554efe09784b8a77b0e9c7fb53bb825e31ba9dcc00d003e0522227c44f11f120a681b8637087610244148c2109f2136a83ec58f20f94ede79282291e714ed609093b38092053a9d8c2b30229219e3fc8866a6ff13048d990f4a1a704ec869537b85ae099415d519782864dea17bc2f726fd04ce0999196a75f080c14453ad845e4aca9d5cb0702622d1a9d4c1f103de0e329d3c5090e5d4e961cc8cbaa74706ac73d53a196660e7c63a539f873e31ba9cec2c100ce08929cdc58f0b1a43ca9ccc39f18b105de0bb915722854e5e41787b903614e561ce8cb4a72707f41718290a4a307f49285391873a32ca8a5c43b22954e3e593938d873a32c29c5c155205206c285bc069216d2a2e0aa815915154e2605483e910ad434e0d190d2a70f155c01153858aee07ea606c5fd18194e0e1e391208a8f0bd42a381faa3ff066c8ff53818b0607ea9bfc3bf2241112e04e844aa6fb448c05f535788a64d5c381537b87ee225c891926d009d032e0659196a6f3055460c447b88f613a29bbcf551c1608d4792537584ca494a966c3ad25994dce2438cdc9d873a3c71c80ed1d854dc636591a09b8b)) (q (ReplayFast.packedGroup 6 0x30e45798c450eb60baa61ccaf313ee127c24a8c3908360bac86e848d06f2513a622c9f90a8214ac8888c3897fb04a4096812f17fa3114a34c6af15951c864f288250c6e1c82624c48f1892121ca348c38a8cb0e746095199903611620dac637036e03240da502b8eb64fc280fc1a1203e0f24273902b039128ae07391e693ef0baca32848f093246645158c370eb6126c060910f13ed28ae8cc946d1456126c886848f018227e4054875b1cf528aea3684990bfa44342478629145551b68cc910d091e30e4a35c39f06de2fd28ccc48f15d64434579848f0eb61264314919915e151a60d88c3ea8cf44b461c5465a17a2ba4618839f06de2fcaa30d0db0a561282a2fc63728bb17f4807545782aa06c24f9c1d913e62db28cec52109de46745445453881218dc064924d245529360aa83631499513e5398c49188a30c48138c3ea89342f45d484f2a88b064ca22912c976313bc5d8485f819210240aa885f222d394e0548e52a88713bc533c07514cd306e2c98c1a883f13ac1f48409083d4fc60ee83bb274d47be01e91eea7d700b49f853bf802e00840b69314a6cb13ac25c52478d7e1f94923872e8fff01e43ff53599e2608dc7984fb7846a3c4a7d9cfb3070a3eda1ffc04b07fd4c3622f9226a4f312a461486a717520fdc386847720d612fa8e2c19309da4faa60bc3ad0d76305a8afc15722bd3a3661486a70a623e148e24181830213a23f8c1590fe20cf25f7c2e11d19298e00e8021034e2fba526ca6302b22932834c079025e41a273fcdd71cfe08d47444209a4f2082438649f389e607644f952ed819229bc9b2519183364e2a8b9c0751459305e0cd8c1696df064c5b7516ba2d6038a6e2c1591b8945462309184a26f14643749044a15b13a41a9934aa0b3017c0c28082848f091c82c4caf82324bb2656d0ad25651d862cf8760995301049134ca789c61b72651c6bd0611327e2b186b6992f106c042487f8cf23d12403c4b3006e1dae08c8685062e1daa265c2d3051106de3dc88a10f6a20ac0648637036d05e6265817890034d6427a475f81ae4c3234cd04d09d106e60ac86bb075a06e22a6c40908e9046e1ee857f07da2004403887f0d321534342811b0ebd322e32d865f1b7d30362998621260d2a2609791728f532a243d4852d22a12c460ea9440951346442958ca30a1614245889449151244dc654812f094632b429387a9277e32bc29b86e1192e126c64f848d09ea329c418843b101630140cc8c0d13de322a9dfcb1128922a2409787a90e822b9c24d862d193e123427a8ca726b320c441291fca3d31d0435f91e8a3231ea48a8cc97229b077c86d51378f5244dc0ef8c96a16714a43578e27287a42ca89bc52921b6325a629c51703912e0e29093be8f531ea464b4a0b8a5a45423d4cb1128922a2450587a90a5651742418ca7091e327c03a90db03b250d45c147a996221ea46458199229a51245448a0b194602a45d58ca9226e314c3d287ab209e1e2c07a9443018a2e0c91791812032329c1d28caf0e92194c873d0e72321314e5888199225a0e641ce812918a6130c6565137962251245448a0b229a1ea4645819919462eac6549137025204b462984c3289d44de5059449151201d464f87a91916510ca298b82975704bc27692988f531ea45d58b8328ba44dc5059449151201d4a2b5137941644dc3d987b522121e2c9ac545da8922a242779457891e327a9acd449151205545888173035603d4064945ca26f2c4450594491512064c0aa945e8f532c445059449151245345d58b830f5a32a40c98155194602a43d48c9f09de01d489b8529025250ac9af9358a45f02a491f8785245d1ea65d58b830f52514e5058ca31622064ca2b912c8f5351245448a0b19462eac5c18b11229a1eb465494610f512eae8a68b1128922a240ec8bab02a6514c8b48ca8a8c71abc87b5461825a1abc629545b80760214a25c011017d453650594491512453403a8c9f28962e0c348945b091e328aa2dcb110326512454480a90f5232a4a2c94578f4a121c91f8ca68f532c440c98e2715960f9c094912d0f52121c653514d9622512c5c1819328922a240aa86911416516c65494571946389c56583e702524534896879b0f5205cc65384ef090e327aa2bca0b28962e0ca2d8ca928922a240aa869107e6327c277946102e604a4a2b54619416512c5c18b110326512454481550f32413ca2fd22b28bb120c653545b9622064ca248a8902aa04bc27681730f321e6c82787a7245644b4653848319455166290812f0359515e34890f6a8ab0764886544ba8aa512aa21c1d9221a510aa2acc9728a7076486e47a98f5620843d4917528922a24588945119460fcc64f84ef00ea42e2a28c525015220b2a25cca92896325a8f5c6bf0e8247aaa25c1d921b614b465686972895513e1ce8caca35f1a9c8d7544d83b642f2a25c36f18a5440e3579102a8930de464b5447834649caa21d4431959511691f87a4a8870e74588464b8c964622a20c0d723cd50fe16f83daa87b162436e543b8d6e1b728fcc5330c4247e29a1c59526854e9e35f93a727d94fc62ba93f0a873068437a83c9072550762d185e3283950de12a85da8ec31d8410a5435832603249c54ecd9d9a3b2420e8de69d0300b474052d58c2e1d2c983526b8b0a188a8dbc3cf01ce1cd4289851708fe) (ReplayFast.packedGroup 6 0x1d41dc8e3c90332414481844d0e7a15942af85570caa188ca2f88fe8e4744346ee90ef28921474251843b0a6a066409788f91032226486684f5132e0e744db89bb12b618dc1d486bb0e45265e24c839d13391c7621d89310a6a235446088c303323774a2a944921de236c46388f907521aec38e43878e7a01c4046893113420e1c46889971185268648c89a3132f07647e043878e7a01c40468931070e003c010814b06fe0f94255801d0abe005c4cb852b0926123c86d808503b2069c46e88a914c6246c489812f27be1ba403a9137124218dc6f84997922a23cca2a839d134d0e1e29a800f0042007400b81df229a125424d850b122a26844cb83b51bba128c276840912aa26ac4d4408d92222334a24893111de254c4c3808d12f6484c0ab8387076f0e744c843878e9a123c8b98976811b0dfc498898709462334477812f0a420664a2480210ad20c34007814b0a6a0074226843b011a22d405f80a9225a398c1c387a4811b127c4c69027093625da038c73d07c201c40468c29076e23344c38a1d116a126c24f88ef12ee409c4c64a1d87c230a44c3851d02aa10ec0cd8af3272e1b7c373862d143a26521dbd0bd0a5a0f8461486fd033606bc1bf81df14c61b7c37483b714e6255c326852515e529ce21d819b0a6a147447c8af30f62406445f43b78876066c29a88d51146236c47c87b123fd023604683b711b20e7446043b7a1e2003c4988021029600740d7837f034e1d6c21d819b07c212ac1db90ef0df6463c28d849915e622dc32688a707d204bc78243b782aa1d6c0cd81af0d7e4efc1db862d272e29ca8c7c44d0aae1594311801d004206bc1bf81a7033612ac87786fb0a362bcc45e88bb0c9a229c2fe812f1e1943c649881af229a127c24d8509231e4d6c87790f111b14d6e37190f111aa235c46788db249b18dc43b50f1a1e249328c7c6bf231e4efa926c905136a26e4813899ea1e310ec0cd853520321ec43da88f9105626c481b8998811b264429a819b08762334371852315e622d492687b106fe40648c08995074a1afc3a08733011a18b44c68931093643c44c3524d8dc623e4623c931130d2bce0aa935a80e3066c0d7837f0e7a003c00e801700e22bcc07580c901d2311c24993df119a26344c881550dc648ac45089950e82123c042924ca7bf14ac2558021003a069c37d93158d7e0d8c9df4c47934e0e744794af3801e008400e801715e623444bd843f0eb6038c0a588f3188e2682579caf32427125445a4af38a56436c0ef8a73914e0e7445e4071835e0dfc1f08c29217a14b4038843f092a228c45a864d14c6229c37488bf075628a41b788ac887f25ec0ef88b880e314b41f08c290dfa066c0d7837f0e7a14d40078021003a005c53988d11342055425184ed2456298c47987b10f661b7c29087ad025e171488483990f222a245b38173087e00b40384a738dfa066c249848f2426055491587b322122bcc4d78a73176204bc47f4af38a5a2bca926c97700ea37a2579c19b02aa48ac3d9910901921bf40d7837f14c61b7c37488a1120a260c579899e91431ee445087b5105618dc1d593df08e9484e2478493019214b40d7837f11ae233c2048a630dd2236c31b924d23fd43be37386e3137529ce1f089b1185226da4d7c493091e266a4d6c8b9092622ea49cc9391ef126ae0ab921322f91c7e37386370e3d260e1f089b5185226ea4b5c6371dc5255e1f0800f0042007400b88e31852240a4a3c07508e11cfe35f873f21dd24c61f0800f00424be471386af0291245e36193148e7b1cf44c148f58d5e29ca39ec73d06c6255a469c25328191cf64698931135623d419a836f128e13b45328937135a1e64a2a904f122e1cf44d78a2891a70de4469493187c230a44d694430d5e23d487985090a160e744b589ef126151263619448a8870f846149443135951260b49314a887251c1cf88f48e7b431439e896b23b2255a934c19324d2487a4d7c9af075a255a9ecc50f09d14c967aa82311e71391e2858e4681ef03243c280f6a64714c4879531f82aa510a986c613263d49e62c6856ea45b1d0436e50f190ee2c9c8788a9c90ef10241f48876a1e3409c9c6501d8b2a4f6208dc24f27f501c6038811aa03713ac80d84f49d1b03bc6e84c499bf20e146fe447188120fa421d90b922ee11c2618c82108a9215e0cc84ef07d202a40978856984f3a341f08c28981748b41064bf38c6e278a3f9c3a90d761fcc8be4b5f83ae42f24f9c1d7288105ee175817b035e27e44f990bc82f7309c4fc8c3102f60bac93e81df16be2fcc6058bec97e749f40ef8b5f17e627b4605cc0b18912fce624927d03be2d7c80e92790326056424c84930916302c5f98bf526462fda605c75524fa13cc249849903be2d7ca2493ef0d4e43c460589f0a4f328d4578849909162ba442f8aeca03b195c624c1df24fa2d7c296875509e6512461486a7009649e4986870c988b02a425a4c3f8e764c924f9c9f924fa27ca0bdcc3f186227e40bd89f303c105ee93e817b157130fe6188c3983be0baa618d0bd13f12d7e0f08b5f09e52ff63a6917095e704bc5d847f38fe62bca5b6c6af09892bce0ab901c94e705142624a4d828a518a4fcc2eb15e630e40ec81df03ba2db44fc8a73149a2ff461f8c310932312261fc19309de2ec45b3879b187e1e9c24194669873)))) (q (q (q (ReplayFast.packedGroup 6 0x13548ee41b98e2e0ec439e8565003a157c00b81b9087e1d5c4c686550c6e228c07488b501924d8a451c8a32606126c24a895312ee50644bd48a38c6e311c46688ef0962003c010812f0296269a21fc1b90e7a10fc4c388a32836127c24d8495119a26344778977204e25ea451c1b9087e12e639e88b50192005c1d8801d01d20f8425c8493093225dc9808eca887f10fc47744b98e2e1cf42b2855f131a195431b8ed2887f0f8471386af128230a40fcc39f132106e61d8873d003a005c3ad914d282a03a449881b911fa193446a819302aa07e4249848f1362514c4cc41f9819223f4007801d017e28bc4d141b98eb650548a6873d0372230445384ed019210fc47981f90c6e23fc24c894711e107e639e843b02aa22c49cb8a6f032220c446c890303f222ba21fc8a71182005c1d8801d01d21c5c39e800f0aca157c249848f0caa23fc47880850c6e01d46f341b9801e1d6ca0a80211262052c8a690db0e2e22c439e85650abe06e4451812f097210fc4d684930c6e195439144b9a29a1d6ca0a88a3025e13b429081930a6a10ec25c879b22c112e62e288f909721b843489101117906e6007875b282a0084498814b002e0ec400e914d01d21cf406481b9017e28bc064895511a106e639e80c903261c5c2b2855f0926123c32a88c911ae233ca2984eb0372054c48b88c691930324276812f16ce3a7c31b89ae91630ec4038873d12ca239c0c9891d12e6253c464893112da13b4290812f12d6453453188b10dbe2bcc5b38969091e259a4b5c8e70a5a25c41cf8a0c929f239c0c9875b0a6a49f4981941526163e544a7852b12da25a421d88f90f62488a48ec07112ca1d6c1d893f12629238e0f090bc91b30f94255852d2609231629692d4916f0eb435d921b24451c8e29f8f0e876329cc39e85650abe155c45b88c503b237743ad945521b619542958623076222e445f88bd28be22ea1d8c00f003a23140ec90db0a5602fc86e88b700e200841d8896f134a23fc4d893090152235c0a5812f1cc10ec646294550aae159445b81d921b614ac311800f003a02fc6ee83b1185a241486c89ba8763003c00e81d921b614ac05f875b00e21cf431b83b112d2443c47343b1a8aa155c2b281d921b614ac311855f1bba1954a2483b10e4624bc7bd48c580e2259446290bb119a22dc4c6873d001e1594010855f11de24c44c3814b025e0f148f489950caa25aa462c8b50e7a51244a9800f004200740e988cd1262052c4778157130e04bc462853f091e02fc4bd80a91cc9231646688b512ee01d429f8a2c916f0f84007801d002e1d5c2498499017e22dc45a897b12ee23bc05488c503a62334498808500ea4c046ec48c5916a25ec05483e101c64c0473848b78932124c038873d001e008400e801703b2437445b88a711ce23cc47888e313664c2427580c5128e230245bc1d921ba003c00e8493017e126403883e1116e25a44588967243225b245bc1d921b6146c86e94550eae1264249873d001e15a40108557002e4c245d6808502960dbc1bb86b70dba16e445b88d1119e236446a88c50d2e107a45bc8b7025a04bc4a448b7923a22e445b88830c99247648e8dea8e47157c00b82d50e464c82539c07114e6385c4ca91eb12c9385e0eb80711bba51044b94c2d935237744bd4a7383ae125424f80710e7a15942af87170caa29cca20896894e7075c85e85570aca125424f8623288225bc4b889650c6e1d6ca2e40cd90de478a065c0cd019528761df931a941b0dbc49e4a09922a17f448f483f8aea20fa4dbc6370d761c6a23ac0f90cba11d24dac5bd2285253629784c091c304b4470894c9367068450449a79e1e14fc77149598a620f84007802112b213024d0ce3b062637ca4cec1551419265e128934492b3256487941cf839e385a4add00d0a7e3dda4acc6b5029125560978ea292530f841f1806f00ea4f6c4bb491d80ea01cc49443f38d5e0fca484cf3f1ead228606486e7114123861f08129025e2db44da48af86de237a40cc2c30e470ddc11245038d7e1d0c61643b7844a0aea1c3c7430fc9071e1f0800f0042007400b891918522472046c2a30e5d01c639e8071011a0e1c45a944d038e26421c3c3871222074c47790bd076d0e1e981895306fe14d41f081af03360324a0387b9038e2644614852d11de298c4c386df0dd2128c29089950a06228421d898d092625ea0e3c39d11dd0236038875b282a142c295808d038e24543ad94150a564c0c4aa902b071226a20e3c0710eb65054285808d24fa4c0c39e85350876071c1c3902b093e43bc40c819911f21ec444c872323b20e744ad4723801e008400e8017121245f449043878e7a01c40ee875b282a142c04681c70a5649f4981800f0042007400b80bf01d223841c38903117a1c760648e52870f066c21d85350dc623e441387b1033647649e488ae838f1d6c98589190eb64c2c981895920560e244da408d8772071a038c73d001e008400e801700e2023449883871232238ca2a839d13650e1e39e8071011a0e1c38e843b06fe14d4251851d0e4607640ef88dd11520664097912d0f4a14f440586df14c51c8e39e8071011a003c010801d002e443439188e191ba0e7448e47238e7a01c4046875b221a0e1c38e800f00420f8400e80171bba512439188e1120a0ea440c849f0932229c04288f107d2) (ReplayFast.packedGroup 6 0x244053854927fa1df43bc87cf0e52369c95d82f28e53415c12d866b0e521e0c248844d08be368c3ed8da527d6349c0878d6c8fb716941b989128f07096c16387831b4a24140f58289267d1e0e3b287bf061e1e0c9c28d768f07179425684ab03d616442b785b11b0e08c495582f28e53179416384ad0956271c452828903fa0814482856f138a36942d882311b0d152607782f38572350a178c66b2539085e1788217000602441798da91aaa361c95c802f03561f4c3eb87650f024eb49fe909b1a4e35b40758d4300ba24ba179c31f05e30bc46c2853f1ac90bc616380a704b6085c187800305e60a24254832305e215241148237046a364c6c68d23035610cc57784b31b1515261878091095a12bc19d88350f760d7c3e7830d06fe0972179c0911b52361c6bb92b904524bca178c00301220c3c6aa8d5f25720c7c19187d31aa235843df92c485a30c7c6a8421780060c3c168821706fe079a10bc1ab061e42440178091042e36a46d092b90fae1e0484d82b31a850b46168825b0a22143c1c983af0006355412d82c7014e0c7c8d442d18006355410bc4ad095e0d141864003870a029c12d8217058e12b425584a90006354c0f68d4f05a216c4179836d09e60bc414442f3895a12ac17591a905e3081491b828c85a30e1410b82f11a7a03bc048825d0f9e1f6c1688d5e85e30e1410b80910006354c12e8d4f0f9e1f6c03382b71abe096c16380a709520b4407580f31a3a24bc0c6890285a30b4432e8d5b0db6358a10bc30f03cd033e3fd83a080070e1418781e7061e0e14048825d0fa61f9c3b28003066e084412d82c71aae033c6af93ad1a3a085c6a7818d057e07044aa40cf819e085e1ea8d4e819f0c3c1c2809104ba1f4c3f3876500060cd406780eb01e603bc68e8d3d1a9e063482e400385e20bcc0018549042d033e1c2825d0fae1e0c287851104b60bb41ca82b91a7a016406781af07a21ca46b14955820207824a9c4ad095648e24a7c5a30425152e1188d7c8a8f1f4c3f3831684c7152c2a382628ecf0c5c3b387d504b9247e0b7891e928f03ac077808700ba34f2497c03f049e5012490c65726611fa638a87e8923f0404999491d89662cb248dc2512815246625484af2765245e2188402922b106c04549138b0a19dc2ed49119222365a482c5a51209244629f8d68921b2c0c0978c80920f20d41bb82ea920b12b42558585246d240e14484f291ff014c078807a91fb1c044fc48f9a0be4d0c87948f389da308a478c4eb22490d361a6834f27b1239e66f83e919ed180e3b6860291c3106c91348dd8a56236e296929c91af178c04892b320ce098246ac3fd241a50f2324c64923110fbe20e83ee91a3139ca1346c98dea1b22269c03117e111b6269846c8e971d2c61348078afe201a20fc51d083d233e2778b66919313b454448c78afa4292312c27d0c49230e3a68a0a91831afc9164317862e32ba45fc06f1d0122f63a093a6917713b45c1484986322122120c03f048122e62468070823700fc08d43df850e4a0a02bc3df00ad22c65f29244905314dc414417789de05da457c535269d1e560ac87948df712ac37d48ab8a3a3012454c3b92059229e2969134914714a49af48598e36446c2a6485382aa299a40cca81025e2c1a402c25127f51cf6380876a8c0b15d422888530cbe2014302471da0123eb411c8e4e87f714bc1fd46738aa6327a26ad29309aa196c32e8f7289ab3d3c32c8f4c89730b3442c8212887f0b4c92843b18ca646da198c3af287d083e3ae8bee8373404c0dc9004839f43cc19884c0838f05740e741b989663c3a038c07107c2003c2b480210aae0ec40dc890d087e237410784930932245448981c7123e12e448c83e906de241c0a786b70d2e04d478144b98eb64c2c498420f83720ec421f88dd00e2243486289210eb61cf400785650042157c00b891b0caa18dc107852b091e4534a0a8913010a22a44618931029601d448c812f1be1083e48d875b0aca155c48a820f038f23743ad86fd217a49f429688d92202071c0ef88c303221a445d588a8887f0ec40dc8910841f188c504900e837322c40dc820f218e2652107c1b911621cf48628905032610fc25c820f092612644d4899f08124c5c24f88be89734314482875b0dfa42f493e852d2202260c0ef88db0d221eb445f420f837222c4862820f087f054c0ac891712b9083e45890c5037224143ad83b10e7a003c010801d002e083c8a6941501d222fc46d8931019223840a58ea2841f26ec4dc83e10aca155c294852b1352188c2fe81b1117e077c24d92ff1ed906e645881b9087e083c2b4802106c60dbc1ea8309224d083e0dc800f003a14ac26a80bf002e0ec407484b9087e142c28488b10abe128410783af05c20d8c40c420f8e7a003c2af8557002e19bc33989ef06de0d8c1bc8377041e0894042885114da22aa26ac4b9087e1d6c0dc852b0a5214b428585090e2e22c439e85650abe077c24f86551efe155c2b2862307c218dc4d889a5133627bc1f4892f1ed912e624d81b90a5a155c2b2852b0932188c38b855f0caa0ec439e800f003a005c07480bf0a7a12e431b88ff134a1c7445d44b987c23ac47bd8f6f1cee032422888b8887f06e4294898711de064c39e85350a5a2644370852b12f610ec47c8899104e10fc4c68757093e12e221fc63716c2)) (q (ReplayFast.packedGroup 6 0x4fe209bc0b1046208bc0f280cf0006244418f832d026e356c6df8da51b8206ac2d18685067504de282850f0e26029c286854b08d20b4468e8d2f1a6606ac09b42d1814e1414286854b08d2143c389803f25ce0b4436d8dc885a307941688d5f1ab235546b085a30bbe0f742bd81e70d0a41e2168c1ef095612bc01781ab026e372c6dc857b03ce21a413387810046426c02e8d4c826f0794380857912022cf42288db71b46168c32d85df0d0a4202058c2d1000a12a405887970a963634218823b1a4502c600283d91b1e0b446a9802f019e364411380a7061e14342828d8b08d215ec22881e710ca21a482b87930f0222046c981ab064e426c0588aeb1b0e35040798203026e348c48f8d6687b30b440028d53044e033c00189110952137426f827d09a6414c2db8d8b1b2a19d4312870725a6364a168c0051aa600bc0678d9100062444187850f095214146b98237046a363469184331b16160c0fd87c50eda079c6c785eb05a2113433b926b0db61b6438742d1861e35cc6a9802f0b0607ec3e1880911021b646c941e78cb6177c2288600800b00140f380cf0006244418782d10aa216ac0d58497005e143c26f872905520a9c39a83d91b0235f469f865d01de41d484d43d989c2089c1548511054e073425684af046e35246d6909b07b21df496087bf008207ec2c18db28e530cd439e8345069635dc3948d788e7b0cd411b8345069636946d6872987021fa224bc497046e08d469644979a4208ec6be42d1800a144405381e7044e033c0018911058e143c26f84e105520a9c39a81cd06c2089403082d103d206ac1ec41e9895a12bc13281e925210f665718af5075a2ae2168cd79046a34a20f4c1ef095a12ac134927905210016001891105a2079c11380cf000a0cb40d584d303de12b425581e90ade507c1ec8d3304d20cda1ecc4ab095e00fc95a41e98a0a143c38981ab014e14342548597040a11a457789f915d64d2425987011b690016269823b065a06ac01783d91b820c7c154854b1b5635346dc81e90232023c029909b07ba00121ecc5050a1e1c4c07981ab092e0aa42a581ab09520c7c1ec8da71b461c0497143d981e601bc0d5802f058e029c25481e902321ca4259857f0c9a1cf408a8dc907b22472394cdb51a8e1c04047805321362404002454b895210bc3cb4497895236fc6de831f0cb61c046d288071692275c6d9849723bd134e0f784ad095617ac2c8856e85a3079c11380cf00062444254859b0b560b4411d8dbf063e0cb46d28dc103d21a140d5833b04fa414c57784b31b650cee6e0850f0a0a1c4c6de865b0bbe1c042bc85ff120241e2168c5ab03ce089c06780031222143c28282d11a6234b40d5831f065a349c69981e90d0a0cdc13e8d2f0e261c044809082866f12a48298aef096634aa168c551044e000c48881ef095612bc19b41e7844e000c48881ef061e12ac25781e705a215442d58d5b0476347419bc03f00c24b7c10542d1861e000c48881e7019e089c0f7850f095a12ac28282d11a3a08ec6ad832d0b1635842b785eb1aba1c4c380826913f10b460f780a70a22143c28684ab095e137c2708505007e018401182a9054e09bc133941f0e6a07346ab90530b22085c2348c1316ca0eac61d41e783de12b425584a90a92354411b82351ab6347415485ab086634f46ac808f01de160c0fd87c30f0202b410b85eb22c5033e0018911019e079c6a882d104520cda168c0cf0a92079c6a882d11a7a0c3c0fa87bd0fba423219bc2ab1aa50b4600182b11221079e00189110562079a12dc2290a9507ce36b833283cf000c48881ab03ce0cdc12d80cf0a92000c488830f011e03bc84d877d0f7e07cc1558d7309a6363a0f9c1ef120a07cc4a985b11ae608dc6c641f3861e07cc168433783ce033c2a4800312220c3c12d909b0efa1efc19d82d1855635ca12dc2ab1a81079e0678549000624442f881ef058e029c187850f0a0a096c11481f50f7a1f7484682d1120a079c14887131a9623f46a642d186de000c48880cf0a9207bc2f8825b061e08a40fa87c10ff21ef43ee87c30f021eec838908d1a92167c157851109c2073416883a115820e9c109425b858e029c69f909b0efa1d9412d8d7d05e708c4955425b8a1e141448281e705221c4c6bf88fd1b05033e0018911055e0c7c001891103de17c4179830f09be138415882ab06b6096c6c48d531b0e350401781ab0702033c84d425b8a1e14441c887830e52096c6aa827d07020cdc60047839a8a36b4168877f84624dac955472983561ca46a18381066e2c22394c1ab005e426c3bf87810ff21f841d0908d070208c46d242f3895a12ac2d2858b0add096e69e8d5b04b63572168cd572142351212dc0ef0cbe470210bcd5d08a235620f3c4ad0956490a001c003042e096c0f382d105e60b1c053831f051206ac57886711b090bce001825b058e029c179800303ce0b4410b809104b6029c18784ad095e0c7c39493fd21221de46bc87cf06860ae41868d3f06fe29a2394c2c7059248ec8d441f3a70a07ec2c08dc083cf07cc001821704b60b1c053830f0a22143c14487830fa61efc19d82290e520dfc1c982b503ce354a394c4ad095e1ca23c1c003012212b4257825d06fe1ca6186835d05d51526018802f1aa10bce18f82888007000c1878d55042e42446d081ab005e) (ReplayFast.packedGroup 6 0x4bc53c4625801249ea300c03d0291170621d88aa8b07075423b8c328a97193c36392088a9337d41168df68a5f006494545038a2e142c8ac44dd90de198a269c38d20de0e4a23ac53310b511b602493410aaa083221ec9091e7e0e0c79e44338d7e02c439743f58a5e43ca1f6c12f2072444a1ecd1dd228e19821dece27213a2b2a1c3c5770472405a19dc23306750cf634e868e8677009c3e343398dba0dcc239433780e210f432a425b8de21bcc8758b5c83a3001c8f640b184b602c41ce81d0819f4d0c06742cb826a04b45514257a736188a0eac00923990746058825b0dea4e64058825b073e1bd40e893e318c5074637886f50a121afc1658c59127624f43a1825716e60ef41c3833705961bd462c825716e6096c0e88a790e8631840a6812f1dce07544fe833905920ddc5dc433987ae3be212bc6f5059631643a186bf0162096c29385090326095c8a68a7913fa055419d833918c249245fc922b18bd0cee37a850904ae29e40aa81930dbe0cec62e81b12492317a19dd1810f6a1e2c41587b102aa123c2418c5b18be13bc03a8a27019211b423a885286731bd449e893b0a121afc3a183270de20e948758386866f43ac193c1370d561b72165c0b1073e096e37a82cb04b60c9c1bc8a3a864f096c1bc82cb01620b461cd8a36859f06241f8425b95f61bd412d8b16859702c437a82cf042e377405882cf07761d0c35f92490fca0e6c167816f01621bd44728abf0596055460c8b1e8597193c03886bf0de2145c28490eb0b8e0b2c87a42cf95f61d0c37a8af902de14246ee93ed229a2aec4e4837706c60f5c1ea82cf159a2bdc3f28b0300e60b241d3862d1c624bb4045848716010b3e6ee8abb0932122c24f8afd1602217c4e4425b873602c210bc39b162d05e60988b2c816305e437480b106c62cc20bcc2cf0dd202c412d8a490dea2cc410b86f1060e1ba437a8b2316260ddc56e81791bba2b1a0bcc2ef02ae0e9c8ec8f570f660f5c88487ef1fae0cf419c822f02f10b3e37480b107762cc212dc0b10dd20de459841378b12161c87940b18162140c12d40b1842e1ba437a80b1026e0de412dc2170dd21bd49d2413787322a62058c72b0e4a085c37486f502de04b412d8cbb24921d1c37486f5198e37745c58509229a0ddc5099445016204da165c5510a1e142492c90f3002604741fa921c84b70e6410bc6e918e6085c6ee8b7a842f1ba46398509229a1ba46398509042e095e3a19414842f1ba463987430dd2085c63b8a7f1406095c42f8c7e84af1ba49f48c72842f1ba437a8c65160a066463986df0a121d24247849b282a31ec5018a7f0a4a2bcc2438c7e84270f3c0f041f38b5e10620f4d3b91f3904de54c8cd117a63304663812d02aa01e42de8176819f1f2c2ca93fe8163123c66140ad895e435a002cd951b0a08ac69b4003826e02b40018911000a095c0f9400584b60c3c00280ad0a9202c40fa87c50ffa033c0f48db11b5a15dc84441e9819e137c287873503d204dc00280ad0006244425684af042e0b2c19a821d04260c340f942cb843a20d4110851109c20aa45e381cd04ca2d4a10bc005015a085c0f48003122217ac0f784ad095612bc2b7858d0666446418683730427099441a41e984b60c3c00280ad0a9202c40fa87bd0fba033c26e84df0b6e07a46c8908f1b1907a612d830f000a02b42a480b103ea1eec83880cf03d2253c109859f1b7d07a600280ad0006244416380a7066a0dcc0f4883484b71b6c09b4257895a12bc1c583430619085e00282c7015a029c14892f0826f033c1878005015a152405881f50f7a1f746e682cd0596197407580f31b8634dc6b88257086a063404541018b1250a2058c0ad1b0a02b40678d81020235f432e8d51000a0b1c053813701620a440d5867915b5079e218816a816304dc05680cf1b0204046be865d1aa21524002800312220b1c05384dd09be06ac0588d3f06be0aa42db81e8826f001448340b181de02c2080c2d1015b0dcc0568005019e000c488883504fa04046ad8dbd0356322c10b4101819e00140568003122220d413e8101042e06ac6af8d5d026e16742b881e7108a421a10bc2c715b61a043ac8ad2826f12a46af8d5d1ab216748ef8797089a106c2e04101858e197c6ce40b1a13641cc16740ad8162152c00280cf020202b410b81ab026e096c6da84a904a22b64259832d1b8d096e228865b1b6d04de56d81fd15e102b606780050162029c282850d0a9611a409b80ad0356357c68e8d5d0cb6096a080c32704a602c42a58005015a085c0d5833709522b641f4843515a902b6129803f014e1414058850d0a9611a400280cf026e06ac6af8d5d1ab2353c2bd81e70066219443490570f020fb420d894713d202b4080808f1a790c9e0538505016214342a58469000a0c9c68e8d2b1a5e06ac2288136864f195c058854b04b60c9c19bc67b1b750c9e228867b1b91096e0538505016214342a58469000a033c09b81ab1abe357412d8d590af6079a12dc0f30eda1f8a09bcad703fa2baa058c003122209f42f5800503de12b425591f31069001606780031222137426f8227000a02c4117813704b6134c13e85b725ce34dc68e81ab0dae0cdc699425b8162096c11482d18db6361209bc0b1045e08a416380a70a1a12a428281371aa2096c6908d7f086611a46bd84510522))) (q (q (ReplayFast.packedGroup 6 0xebc0668270866302a4292843b247e4662066c1b50412216c3aa852d06fe214c198864d06ee297c16480a90dde1c442fb8913090e2abc91f80cc86bb216c2798755075e0ddc377852d0e221c3c2c681b504e208243ca864d01520ecc4808ba31a322fa4039922f1a22121c0458e411bb60eb4060828722821ea470d8df306ba0c64640490190b61d541bb8191036a082432680a90dde14b438885f707661494489848712022e9c5d08b59087618dc16491c908b1244e3aa83af06ee1934377852d0e221c3c0da89eb0116376c0608285050e45048908e391c3637cc19182c906322ef2480c15503622f9c03982c924fe1e1c46187a718fa04b489647958eaa0cc2279c4f314aa2acc42d839f14fa43141ae891285bf077c16f83af0eb60f6a279c4f311fa19340da82090f2a345c5d28d0502aa06c42438d128f2b216c1cf90c506c60dbc6428b7922ca3142279c8fd083613cc0da875b120113ce497885b075e24ec5d28d1b09e609941c6836305da1e54655493b90b60ebc49788fd0c9a01d420d839f0a7e0ddc1b1836f01162de453a8e40925f431442d48fd8eb6216c198c1df066121963c580fa90b72194a2a8865036a082447e8b8910b612640f4892f0916331242dc86511fa2a545c481550eaa06d4104885b198a1234243864d197e02a403a836f029a31843798e6528b637ca42dcccb0a5a06c442d492f8c9a48bc1bb89ea91fb24d447e892f07120dbc1cc836318a123f61b788fc925f0dbc1cc8b78925714b48a649018412193405480751cf6516c705486592020e7443249019202333248fc6bf252e4bea48ed10922bd24061b789008a0f141c289870e836b3f0424981b4922724ec54341b583ba244c0da8755181a13ca486cb3f0c6e4bb20dac1df0c9a07740da8a45123e123c2418b3510d3217c59f41b583be19340ec81dd122606d45588ba31a2e431424784831a32340c6889165119e1ea4096835d121906d60ec81dd122606d44958ba5218a123c2418ba7173a2e8437084ef081218dc1b18b810d7613da0dac1dd12260d8c0da893d123a064c0ef864d02aa43142478483125e21a20dac1df0c9a076486284831a3629c40da8d12923b077448e893d950e431449dd165156924760c981df0c9a07640ee8155218a123c241891d125f459464e945319492476683891d0b7a0dac5f549138a5624bc249891319963f044898a95163e077c0ec864d1712064c0aa893b091e32fc49a8ccf28a6120c662493b92262c7c666886586de2192489c93b12260e740bd48598c6e216249dcaef1227244c295892f8eb65052489c9130e863f041b783d50865244e1b78912923b2ad46838d15263e2e9a489c363122614ac0a6837f0eb6123c48e86210e1a1c44a0485131f3a1e5c23483772699244e6288c8514fa14ac8be83a9113e1edc97489129257076452a491f83b22b0a48ec39907362d12489cb7903b2436a484cac307122c3a483c935168d24161ba80b092070eec47c49018732320a47ec399190923e63a1836f086523c61cf89f891cb11fc03848a581764eba446d39f19ed220623f84e5225d21ae230829090d30e7c6424865873e3182429cab507662a52422c265075e494c1c686ef0e9e1c3ca239032906b0d84219420996760824686883506de339241ac39f18f108264228aad10a62e7c67288351a1612641048d010c9a0dbc2458b3b18f2342409688ce906b3394296883510b74534326483590a62e7c6728845155a055441a8d0f10b634041b78b3b18f204b45d88799209e488c1b18ca090b721145568853173e055441a8d0f090e2cec6848193036e48aa429d45519c9211693e8ce4906b24d467247e1839e1f82404c29105124e6c99b41cfa0be073a3fec6e10d7605641d690e31132226c44687ef22ba1c0a27bcc2109ee1d8a3fdc6370dc2148c2fe843b13c6206c44593568fd3077c86e47e787561c7a3f1c4ef00f226d23f0d26d11f24c9c87a47dd83a605740c747c792c2263c1ce88ea8f6b118497c4753808a502a308c1f103d60fc2165d3bb14f505e616581791479181e62c8c73073a2bea174d0bf0e1909ce28583948417062c9a3420986f207a617481e904e62ecc3a986170e1a0a3405b837727f507a63a981e904120114303861106d6082a303d32918121c32104c7530c0e07a41bb82e9106a08243da8fe50472042471c47b5846e08d40848e4a84130ba47d48f970476042470d41e98c0e0ba43a9820903d21ed23e0c5ad27b11ed62798377106a3c947bc82371ea91e4e37783948f07048c0b6420986ee1d4c10486110416012401f905305d21e0c19684c709e64ec41ed47838ea60ba430382090c22082c0249053106a0cb426384f3264a3de219dc41d067507a63a9836f03d21d2a3acc6470579181e3a986770eb109ce30382728eb31b64386427384e60ba43a9870d07b61b645b5473d85f6422a139c2730c0f1cf40f7875884e71d4c17483db0e7a181c24e837704e51d663a584f284e709cc43583d500220024050808902291d2628e88f08e7b0ba43a986170e1a07bc36c869d0d4a1cf23a3c1ef0c8d1cf632386808d4714c437586a30e1d07a60f881e91255191e323807125ed1cbe11a8fe48e574edc7aa47298026001c0a746f3826a04b454a46c781c2059a347c3e908ad19d61d483ad16e5131e29884c68c9f) (ReplayFast.packedGroup 6 0x10747a64adb8a460822086c46502190d4e1a88352817b408405e43ef80c230ba016c02d07dd2a1e329807103de2a1a56cc12306092b5e01f820c95ab1a7c36e419d82c60672561c00b060902f605e860b0181090621a8240956b10d48604241a5960da41204ab3813609ec9314ab18dd2456a444c05f11112abe510807719bd2ab654a8710811b1afc0468ae6952b14246014a8982f229ea472c58b20f50f962b483e507d62392543c2af04b529f651089ff140e29944df4a75a09a07322d6c5ad09d129ce36e86c306f929c6050806581d2019483f472d89be143c39642e183a60b82032c06501d129b63e7941c945b16ac5164a5f80c200ec0848a5e94d3106c25048e587c62392533c41b0801094e21a825294ab4b3c52a4a6183164a1a126c061049a2952142c02b182a0e1a086c10d050a0302129c66f04a50d4e1a984e894bf4164043842d2159295601d810925b12916000807a84a71694129918a945f163c6154a27944e1de2516c6d31df9289e3e7884c941b075c06b83cf261d282e9e08b3294132c5c59983a916150b860ae82e093fb26fc54e807714b927e609884ed14c127be1c487a8824b049428c49eb972217f45cc49e995e248a40bd49db88be389a4e9c5250a4e33a24d6c43b0c6e11ba3c8c07509de45d488489ac88df14dc3c888271132274c23745398a721e443d8882723b527161178f8c938333741f48ce686030b5c13283bf26f64d44110830093770eb4812496b895225aa486c2c91219107e2de8697083d26e631b913889b306dc31b922b01ca1364415889d23b926ce4d889e700f2285a4d8c07500e62f5a4d7d1cb196926568208994935b471c5d849a99146269e0ea8dda89ef13bc35d8637081213da4d2d27324b90ee61dc81d907b5268e0548bd886030efc132912120660c0481084f3169d267e3e982609337148429282088eb308743ac42e185c245ba4ccd14b25f126564ed8392930703148f348a3a3de50aa0eac529224602fc0ea88a292e7064c98b43ef8aea0fba468c4e111a111b6192846c870f00ac1c3433d8d7a0cf2464c521119125c60658b2c92df011c8a847af8f5e40040788e8c92db14a4148828b01364df24b5c09d26f925a62da87588fcf03bc6f447c5879e096a301c6030f890e5e826839687f7051c1fd438f871e1f9a365c6cb278d259e21d91c292cb43ec39a440f87c60f94472425b84b6103a4aec74d235d23763a086bf252e237242dc26510b525561c690cb0725254e3a693ee872f06841e28396929f1b141f54397872e47ea4a3c4a9273641b249ec7370dd2445249dc621126511c6275847081a701c4069492f8a6a481a495c6c10d7a4c32489c5110399243603b927e9217139c36e49098d762b82280c5012259241e2d79044830f13ac03b85bd07d249fc0c3842689bb18dc39084dc92030b4c99e44cb83fa099426548fd816a02ec82691fa8f2f14ac1478469091e1e5a47dc1a1078a40c240cc135103123de8eb9142918b102441291ac915f16f421348a189d64e22434c61f255d216e9ce9320906b1a4445d47db8a42444c86488c88f47408c1844795879e0ec48dd80710d8d0ec61e783b101ce139c0e5470b9e523d341198dfa8c8b00ec77680be8c6b0a2c3a9828c8c63004c0ad921c89e70a2c9a6828c894f02c432243eb8ca601c487543b3a1f62b9a1aed051118d0b8628581c485bf1d041e6883484e314b48c487370dd21aa446087db0e1507a63f180790f46205a0dac15924460eb435d935324d105de938828a819b46d48f291fe81970de406680cb02ee1e5457741778eb603340658ddd077207642a090e525ba3da2065c0cd1586032c0bb81e909320faa0bbc0cb0a5a1d540668b4305c22c7c98391010b1a0ecc5a381b502ee19345618a45075e0ddc1388ad90322145403982c905be121c48642df82ee193416480cd148a01cc5618155166a0b7c27785bd222e4e2c3b880c525350b8606580cd120e033456181770c9a29140aa90190f6622848848b3f090e0b820bbc92b0197033456180cb163e05dc24c80cd06ba0fae3268a45166a217c2458b3e82ef05dc06682d515dd05de066817701962c7c1f5864d019a2d0c5a281b5041243145a3837715b2121c16489f5167d0fae0bb875b0c9a03345228b3500ea2d0c1bb8ad901160b2471c42df819a2cd45618869148905de06680cb05be2c7a065c0cd168a032c0bb42e1a22e2cd20bbc64d0eb606d410480cd1586066c3718523148a2bcc59f93e9168e0d8c48440cb893e0334561849b019a2d0c59a8b450196123459f40cb881206d4104843b019a291427785fd03361b8c291815511f623dc1bb8ad900f21f8c2de880d02ee4344412890b115e00dc1f591c3094a129c31886350195033617081d901990b8617080cc841f1bf4462817a819b0334107885a85c30b8424580cc85c303343ae8499036a082447e864d01520ddc4f5808b1bb60b8404b924101d10b86066875d093206d4104864d01520b8442d83af09e609941bb838d05820aec4f5808b068a4b6c6ed8853800e512a279c2e10182397c74780f11bb60ddc860435d8eba077c5f740cd836a0d74066885b03b25154279879583b206844f7850921b513ce32682090c5203040bd89c121f10d7642d8b11019b0d7427987550a5a06d442d86ef0e222954558870f0b1a)) (q (ReplayFast.packedGroup 6 0xf541eb81d905de14841a08199075e1844097839916e245a488986910f321e6c386904f0f4e188480c81ad16ee02a44ee461186c60de41d78399149e0e2453b43af875e0e6462b93bd16f90ebe1cc8a80868314b41a08747075e31345b9867523890ebe09782270fde05443cd85c511761a44308870d0e1e1874310860d0dd60c1c1f8820d000e002c007816d22f644141d793d88fdf277c5028a288e8f2a0c54b8a79137a294437982c9075a3bd21a0c22710322e346698a1515360b2403984ed1bda50d4045848719910bbe3a387ef16060bbc1a089c9133a2aea1a0c4ed160604c41a08ef485df2c0c51b8a3914621aec17787f08fdf2c5452589d915922f9c1d38ef48e8f2c944e68af9164228ec55f82c902622c3c77a43ab895214c43538c2917521a8c4ac83aa85cf0b0c3a7822705ce185c38686d90d4a1a7427987470d011ece3a786fd0196255c25485310d4e30a45d486a307571c3492c93b9009640843109227023a30b21a0c9cb182e270a16ad2811fdd0b4649a82c385aa0b4415d836f06c60de43ad89d71206284c161839907722dea161c36f06c60de45018a7f00e606bc5458399190e31543739223075622dc7fb87b30c5a032c88487ef095214a486e911702e20d041ea8c770252084424390f5057a0b0c3678a709427284c54c8c65191a335409681510f32413c91183b91715275e16882bb12060e743ad83b906c60dbc62f491d923a45f24e8c01b001a07ac0f7845b017e186414542d185aa1d6c1bc836306de0aec48183b913a2275c1ea8ac709260de41b1836f044e0aec55e8af305a22c1c0398b0314ca032c25489310932122c0458b9503aa38c4709896d08b60a2473f8237125619dc53880ef1d8d2af651d89cd157e12642458b1910be2c724ebc75b21ba0f6c06583a514ca2c8c55e89d694cb29945a349d18eb60de41b1836f13a20f545628ac796462d345828a4916262b1c5458b0305de1aec7c09018958b2b144e68b2516122afc59083ad05923f6a4e8c75b21b643741ed8fc10a36032c1d289d114ca2c8c55eca49133a2b1a532ca6505a226745648abb0fe62af2532ca3b1612299457c49cb93960b243d44b0387560ea455e4ac5960e2c0c59a49c393860b245624b359fb60e6c1d58aba960f0e6c5834b0387362c0a4ecc9d905922d2a581c9c905922c0a48ec91d11352bce1cd89c893ab2cd46338df504763c724e2c32b21e90aee1b782ba908b3b5c1188ede89832bcc4ea941313890aee42282ba875f104420984a085770aec1d7826524a6453215dc3af04ca0e3492982d506ee436c1b783630eb6076413582bb18c6120c245847d098231ea631d26701d2318c0324c7b90b64c842a8855d0b561b04a1d42bba4ce0b0415d85b125b63bf4631c01319451306135852918c61f2c26090f295e7275470d82291c51275671c94131f2d21ae22f886a93a327544e889c313ae17f4579426b834a0064135468b8d164cea5dac01306112b3e1b18ace907705641d6883b176931e61188df698cf2cd411b82351c05318e9be880889831f2c9a193270982002c939912698c338243808e0498bf31841cf8c6722ca313253fc39914fd316e62f8c5a98c30e7c5b94c5f873e330262ec291051a08148514ae585922b921f2c55707c927761cc89dc98a30e7c67449b580ee26d2457c077115d04ce1cf8cfa825704ac0994c47873227fa619c39d144130c636d885082ef05dc14849ed80420f84614814e91e323c44f64c2fa7463b9a616c6c1234130ae7058f5501e639ea5dfc39d177d09ae13584d294070e645014c278dae3e72611d42f05d53086658839d19bd304e9c88ce898132a341ce8aa694bf0e7465c4965843a0aac4b24a2d8492297a125c24b14590ce626f8338972b14a43f04ad581962e52517c6bd15a9119e2338a2e867b1bac19e4583a632160a0f4c4ef03d122c620788b0830f0b240c34631895e18c2422c36310890386073807101c11be637c92308bdf0b6c2f74c058a1644aa436c4b31e950f361e6886d00e1300e10e82589803294c5cb8b951726409c5c74bf1879e194c07390e690db194c9aa451d87d2147443648c5918a206a580cb03249a2c025f7cb3d18f60e646614beb906e13fc61847a3a2621e8a5f4c62913d23df2571c4eb15c52f9e0948ba927552f960948ba902f12bbe5779130978f13ac03b8ae2977b203485c47e78fce376a5d6c22d1c512a26258812f151121b6204886c9027204c8e34ba789de01d48cf4b9f9c4e2b2c1f38129173e42e20cdc19b162d0f361e6825a974b1b8427b4ba382ae430a5d0c4ef0dba16e48a18b9fa2ae05c2505ca0b165d2b6e28f8ada9703225c5c08084973b4b841604b898d7621625c1c651249d2e0602f806320912de68a48cb896d71d345534b67942e13dc50d417389da04bc0b94b5da5f250ac215904896b314a488149e3997a32cc4d789e3196926ae29b89aa902316f440887e296a7064c5c24b4793920e6c4e64b45836e488a5a1c1311e152cfe28890b6967701e480d4b359bf63d3411c8f14965b3d2473780f31bfd2c7e4f0864d137e27fc9bc8a2095ef2bdc95e8c9a96232e641d68c9895ef4b3457b4b0f87560eb458449ef93de2e5a363d1bb0d8d0e3e1c7901895ef4afc5bf4af3939227643fe89ca95df0314a004ae38a3a466a570cdfb1e96) (ReplayFast.packedGroup 6 0x408c898927287cb003c2748699037a40fa1f1c58d27ad0f8674e8e97096639921dacfd51de612cc7e74125815a04921b5c2a902290d8e8d580e085af185c06042cf97660302147d383018107e628180c08367069c49f81ef03e223ac0d9890f073e0e644c7896103421e4a0d9c1a711d624fc16b81eb03e20d8c0d982cf217a0a3a0d9c1a705ae0d8c4a8815911d624fc348836b03f226140ed8135036622cc275926912ea123c4bc436b834e23ac49f86a7051d0d8e0d388eb127e007c006814911960e7c514898f17522612169c2d301810bae05f81d885af07bc0f883a5071a069c49f8961073223aa147c39f131d0a2e22d80c084cb0a2c06041f98ad6156485e86b683bf069c63841dd801e07bc9304085a52e0faa038c3610f51008616b80c0801f22e4007401d88421ec200bd4330181003e0d3801d119a069c45a800f11de04a41f0812f025a261c5b68940801f005c007801d00e2020c0d3892700e60082038c01d00e2003c00b81dd090e02120eec1a7125200860d3801d00e20f8400780211262121c0a589771bde120c980401d86f2077400e81f911dd077600e828f07c222d4477894111ea264403883e10aca155c241848b12f6263431180a90bfa3a4c2438c42803b42f40e9801c834f077c060401d83ba01c4981800f0aca15a4010855f0aae005c24584870a7a14fc00e86230c4e069c175827d04ca0c345318705059e0dec11280870bb621441ba892285d70a3c1bd800f06ea4f4a0d3c3e10aae01c424581dd0aca188c6148627090e4c0c0078569095600841f1828305a60dd418489ed14221b3c1f888ad129225144a5894311be061c491401d851e003c010801d002e069c20781d906f60dd49c341a7851e003c010801d002e0a340d38e470e221c3446c85f30d520a441bd9386834f0a342b681a707ca3e9c161c2650181069e0388021003a11f415687e5018209940d386fa851b0a3406042bb981a1b5c512428f801e007405f81dd890601c20ecc28f018105ee61884c081830bac1b7890303ba0bac06090dd03b205ec1cf8b5b17fe45941b18bec818305ec175875b0e3e1d0c25189f721b63f04275850b0586030424f848d06d60ffc5b28c37186a0aec1bc83b5081230ec5358c070dc2307a1ffcc3d13ed0dae0ee874313ee106c1758fc10eb6480c1ff40c183ba1d0c4fb841b05d63f0438f875b01820dac1f48f7107ff0ffc617436b83ba0bac3a18fc128d605ea161c1dd0e8627dc20d82eb1f821c7c3ad817b0586431435f88d51ee20fa4a3242c385d60dbc0ee819305d61d0c7e0871f094605ec29386fd0eb60e7c5ff8bf50586444447842c382f61b8424f848d17f626b45fb41dd8e8e0dac57882eb03ba1fa43ad89f7217a3f0438f849b15d618a44f4848d07d2400c576920d02020b0c4608af48e8f30e40ee436b893e0772161c17b0ff618dc43b871e83bb0bac0bd86fd0586271c3ad84830e8e07743a18a35090e122c574862913d201d4727808b06d6228a3a3c2c305d6120c3ad817b0dfa122c5f44743a8060baa1d8c3b10a7e2fc2161c2eb0e8607644fb841b28c20764161474395722bb44e380c902f6240c57a86e1230e492a1cbc0e7253e408c4d2426f84de0e5a38fc0cb05d50fe629886b1026e0fe42cc46f3932625fc31b898a869f0d3c1a4838c8ceb392c1158fc28c9f2eec1cc8bc88c233f7477b84b31fc5135e06982c0881f0a6414b840e889f16f447b871e884317143d39459089e232220fc193232a31021facbf30c6e21bc33043db8b7a41a21ddc6af07e9034e06c80d2860f50247ff8306848f295c12343b9a2f6497a1d7d26d22460a421d6c697026223ca1c8c425107e10821bbc4ed12390db676187e701e203cc72f430384d64104849802307220c0c4ca43418a4e04d434b936485df1bd4849839285cf143c8bd85af0d310b963069021220a4f82161c75d26390aee3a18c1083bf0ddc16182e505761fa40ef80cb06de1d6c24f90bd1f82126c1ed848d07760b9c177836d06822f445e68bcb204e2f3a173c75b07b60de41b78fc1217a0d8c06582e7075a0ebc09783b9073a135c1cc8c7687730e745f743afa17a0e7453f43ad875a0ebc1dc8b49166e2c145a085bd08124a821dcc4ed077201e41f4841f09ea2cec4098836883f04c458093aa87732ce458687f315f90ebe59e839b15fd0eb65238a41146e292451f841f14850b9e1d2837906de0d8c06583af05ce0eb48e283b918b6135e03c8b3b07d2135c8ce43b98eb60ee45c343ad952e2a4454783ad15250ebe57c8a3b16122c6458d813102ae2cea1d6c5bd11050b9e379864e85a32b0c60542c386ee0dbc1d682e705a20b0c1b183ae875b0b9c16182bb06c62f0a173c37706de0eb4173875524fa0b4416183ab217a032c91a81d90c2204bc276839917822d441d48b6e8c230e6452c43ad86de0aec16182d105ce24d45ea927d14b61d545dc812d075642f406581d909da2d541d68b6e85cf0b4416182e706de0db61cc8bbe85cf0b4416182bb17a60dbc1cf8bb885a30ddc1618acf06de0b4416182bb15a20b9c5198acd0f6624d485e84ed15be076460b8ab685a30b0c15d8ad115ba0dbc16842e786da49f417343af87322eda1a0c37914b50bbe56882e795ba0b461cd8acc85870dbc16182bb05a21d3c1b1837905ce0eac065814d217a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c1fc493b80724e02345c1ed12750d261a4868a83e307c4344845a918b13bc5cf43ef84920fba180c2f706011fbe9d487ee8e8f4dbc8ef9203052113e61f484f901e603c4462882c8dd743b438691450dd61d1a4b6c5c70e2113e623880ef15c5136e26d84fb09f226ea26dc5370d76136c88e48df8e9e0b6441f42738a1209ca278c529075e13c233fc5290926127c33c84990cfe073c46f4969845a38823acc0eb12b10b762ae855105ba1d624b2c39f17c125664d989fc92af39443808e4e92a33144594494b8b2e389a4a4cb27073e337a4a2c39f16e9250e9d08cfe928337dc6fd82291be924fe0d3935d17c124ee04b8067004524d63058394926305a456c408988360222496cfa3083a3862495c64d142e0fa450c492981e602aa493cc15202d248e1bd814c88c7118c81e490f807a29840c58fb892030aec4b4874e91fb302451e41f5805607d247dc57b214923de0d083c5220d23d638f81c4882f105c47a46178ab6111430b48f58eba41223f9cb0b166628f457d87f3162d1ea6157828c8757069c5524133834e015e1d58c71165e04cc4c582e500ad0eae5978cfd13160eac02b946916b20b940948aa519f60e7465c83610f52055c47b8cdd17621e644f288f491ef2cbc4c582e519f60e7465c86af1c4e0f9ca348129091e339c05488f723aa226247bc3610f5223d68fa83a50642187a351d12303b10b963a682e481831a8c06043af875e0302181c303018123ce4e880c0906f20dc060417782ee0302435c86b018109ae13580c091e34e4c06048ef95620302180c30101811fbe3f780c090b7216c06044cb8996030246fc96d0181236648080c08f2f1e5c06047e98fd203023f3c7e701811ece3d980c0919b23ec06048b99276030231ac635018113ce27980c0916f456c06048a5914a0302458d16701811d3e3a780c0914f45e4060475ba3f20302382cc0d01811bee37d80c08c534f4c0604621a6ea030230fd121018110fe21f80c08c3b229c060461991620302309c6290181183e81a80c0895712ac060460d8c1e0302304c60d01810a1e14380c085070a0c06041ff83fe0302101c203018109ee13d80c085030a04060427f84fe030205dc0bb018109f613e80c084eb09d4060427984f2030213bc277018109a613480c084db09b4060426784ce030205ac0b5018107f60fe80c08b43182406042d985b2030223ac61901810a4614880c08663187c06042e38c3a0302100c20101810aee30980c0840f081c0604205840a0302144c289018105d617180c0816702cc06040b7816e0302038c2bb0181015e02b81a719ea0eac597817519f622dc1ba8cfd154a13b4597812f0946120c2478cef19ba102425f807082eb069c67a8b2f00ae0eac67e817506622a9222ac47501810de631080c086631d34247845519b905d60d38b2f19fa05d41b087a9118632e48be889f0f6e488c1bc4175834e2cbc02b81df0732030415d8cb880af069c67a8cfd00ae33ec673833102e90de61bc8b9686632cbc29b874d0d52230c1b090ed19721ea436f8375033245f45528421113105d61d581a700ae33ec5978ce70a5a33d40ef8399018232e4377874d0e1e1c4434885f7066250bc5cb4057834e33d456d81a7075633f459788b700ae0dd45524057965e04bc27683610f52055c02b879902e9015e5978ce7015213b41b087a902ae1aec4c486e1094614dc4f2883d23ba168402b84ff125a1e6c40e85c5247a22ea02bc4ed025e128c5d584211142202c34a86930f36015c0b9433181520cc425a937319dd1a8e37587050eb51156097852108361a8c677848319ce270405488a10f2213fc40f84548d4701d409784ed0946102425f87a90d862e8434890e0897f14dc35d815721fe2ec2172c52917521a9c61486a30d6243b4386804b0dda117c91382e5097d22d60b4937087730ee406046b19f0a1ac47134809901203021d5c1a7143e22e40d38aa519fa2cbc45a81df025a0e641cf80c1197233ec296874d093612541d59307091a33746738cf50bee170467748b5916a33ec461836116be27bc65c48b5916a1ea45979165172e27cc52f48b5965e0e7445a48b9834e513467d8b2f06ea22da1bcc37922e102e605c80c0907f20fc06048b585ee32e23adc61d05c90bde17b80c086f30de445a875a916f0e7c0ef48b5834e2de23adc1a7172d0de61bc874d0eb60e7467d437986f22cba456d42f0181067e0cf802290d30cac19684c484df41c4536400f801e09ba1dcc00f07710b9600782e48607003c181483f801e317206fc00f01bd0b9e00782e6906f003c91940dd801e037240cc00f12c91b1e00786c6817b003c05e4813801e455234cc00f0d311fc60078a748767003c1d94301801e0c023f7c00f13291f1600787c48fd3003c49547e7801e21a23d9c00f11f90ba600782e88ebb003c8824755801e47ea12dc00f04b5192600786488e9f003c9864747801e433a3a1c00f248d1c7e007904c8d93003c36446fb801e474a35bc00f2265192e00793e68c53003c9894165801e0592313c00f23e5185e00791e08c17003c8494167801e059a2f9c00f0c95171e007917a8adf003c874456d801e42fa2b4c00f0b8d1596007911e8abf003c8204557801e410a281c00f0c1512ae007902088b7003c2b74023801e008a177c00f05dd103e20d85da87ff) (ReplayFast.packedGroup 6 0x8e41168e2483e707cc7cf421789660822109c2331e2507ce7c382331c2502c61e29252811b3ea47c682331c3502160e687a3126100764818085042600741388741011a142405893ed0d5a1f140f940cf819e355418c8d76819f0c4c1888d50810b007413880cf0a12261c1d780cf0a12261c3a0913f010a007410b82af09e5085e3a080cf010a14244c3913f0f52033c2948085068e007419b901d0b2a14243a0913f0a56146c285890304261a44138863d008a2acc05f83950c4a0d9c1bd821685bf17f425a4217814e0e941e782eb05be085c1e9836f02f2107c4f58ee0866f02140678509130e1d041eb913e819f021400e82710e82033c132833706820ebe35086ad07d50d061578432866f4fb43a0890304261afc3998987079e07ce3a780b0819f00741968989003a1d04196859527da0214481821304e2033c146934d06f60baa067c595150d021600e82710c7a1d04067808508ca07ca067c7410d7e4a5c00e82710c7a120c48f869d0c9102163a080850512033c1ba8905068210ca067c741019e09c49f686bf252e240c10982eb8f8a07820f9c5f3123d021606780848377283c0a9ca21073a273a067c63d0a1223744c34085803a0cb413e80850e82240c109863d27da054c49e869f24da247c067848f08be11741bd894d03c24fb413886bf07ca02c40e881f323ed054e9f68741003a0cb404286bf252e240c10982710c7a0bac48f93cf091e183422e855d0de214641d983370376431c1e681530832001c99c837b07620ebc1b7815502ae2dfa1d8c90304260ec20a9d0c71206084c35f84e91422054c1d783b1963e2dd453d8c6910be31b21d7cb1f06de0ebc5cc8cf110be337a1d7cc19073632da1b7caa707362a32175c11b0db223bc8c4869d0956477c25085af086d02163a0872d04e212b435f808485bf2bec53d8c6f0f12313a109c2df034e084a16fc63d0e8212541b7891f05d6007429486af0936506c16f848d016213c41468987075e17c42c142138e82283431e8741092a0dbc48f82eb04260a4413282df0a1244fc1a0c2af130d0b7e08593ec84271d0400e82710b2a096c10982af130e0cb40584213803a1d0431e849506de247c175828d065a00749a6837b0e8202c44c3862d04e200742ca825b074a12341b784950c7a126c10982df091a125431e83b1068205640aa8a8486830dbc90f87b10b8a0d045fc888c8683265454e8a7b06822a9a1d8cc0117210dbe00e82710be50d1e2968c3e85d71d0408982eb27d9084e5938b2916622cbc4b88877165500763a0801d04260bae284808c84270074109811327d900763a082711182084c31e9211092a247c1a386bf05d61ccc9fa89870e5a0e9428486df0c96241405893ed229a42cc0eb810b091a0a442c585db0b4e054c1b783b1184200741e9cb970756471467a43b1a72a33c200ec8fd0a6a07a45ec8b57003a2f721b7cb27165e28f456981e916550bae3a082711182084c31e9211092a247c1a3836f04ca0a342c582ea86df23043a082710762162c1b743b18c7a1d049088213092a247c14882af021622f21b7c2af0e850d1e1b9825104aa17342e9843304ca0abc1d9421391824844138863d0e821afc1b783b104260dcc12885cd0ba60d9c3a183b307aa189c86384ad0d8a0c141a3801308320abc24183d287ab17c42f2826487a7247c132421387620dbc4608213120a194a109c3b106de230432983b106de2304138863d0e82142428b93ed042623e41e942138a124fb41ea82128ca718f43a0913f130e425c47283d7855e09921e9c7e5212e239414882650562026c32984a101761fc40f043b186de23043a086bf07a64a5c2c4808d0a12144c28b890527da0f5c0f0874104e218f41e783b10fca1284152846920461eca1e9c8c106de09c431e87410d7e1d0ca1b83d3210a16a41e7850927b24fb40c181e086df230413887410c96023431e88c10ba2172c13887410e860ecc15785d92422123c48f8265051a0bae4e4831f129d09c631e8741036609c4247836f09360baa1b7c6a924210bae0f781eb001a006c48f82ea84e306cc138836f218e1f1a1b7c36f036518f6253836f093e1cfc31e464187360e7c58b463d8e8218f44e192fc8c7b190431e86690cde19b23a7c37503c119b624989c7118119a632086690cda230447986a10e9d27269a687531181271e196856f003600340f782ea938714241ba916c937f069c4df44218332444c3cd8421117228624e0d063074526f616993428197032c65b49b385a61f2a4d4cbdd059233d24d2c1a71661267613380228783144428784ad095e0e4c1ca83c106110346a1080d0842f085c598499581962a8a4c9c321268126461a292c8868f13a41a38ad892e7032c637455f834e157a33ec67d0cee0a422afc75709161264636849318d62bec63489910abe2dd48b891490c0d157e204855f245e25cc03b815917760d94627499198d231b457d855f092631ac05480eb14f601d457189a918dd00760c9801d1881157e24f855e931b0b0c1df925293170da4627455f834e27fa16ec2dd0abd1cde39b88ee931302c44c3c74115cd26161b481e092f70efc996497783661d2a458c2d311611ffe053829089b7056426d46178a522e022f7c5530c2d003e0f7800e87df0da41f742dd8ac20b7206ac0d50bdd186e0ab87fe87f3)) (q (ReplayFast.packedGroup 6 0x1c340fc88ef03b202ec05a80b904ca069c24987b5091e4804123826f06ba07348f882a506b60b4c4ac8df31c9e047c70d435d834e1c7c2b090450de60f2c1ad426f834e0784792835d06323b9a123c1a711de1bf42268379003e015c123853300e245bc1b48af6848f3c047d08fcb023e3fea02bc071034e14cc3a688ef00ae45bc8bf405786f21d34477849303b21c34247801f0f6a48040d380570172113413282a30dfa0d6c1e5841707f21bf47868615118e091c4308ef104de08ac113942c882f1bf47d28fad11f621843e790b505423aea1fcc319023e400c49d87bb0f9e42d41508ed087973ebc807811f1e1d0d6e1ad8fd286bb3dc47a28f7d1276414447d435b9f223bcc7e78fd1109215ec2ef860282bf219c1d1411f86ba212200fc37903b2007c0af81b3106e02ec0a786a7023e1152197c4eb089d057e19785f2823f1bb40a790a707f2057c20b85c6803f120c08f81a706f2048408e826503b202e485e801f130a0f2c8d1829d0d860d6a00fd0bd023e007c25785ef06f20d1c24981210f26076405c8265034e14cc16985ad03a614fc24982e5117205322d6c11d023e12bc00992ad07a210541628655120e16b2378c6d921551b260d3824b06c20d2c1a2861f0ca5003e0d3801d001d1b1608492a305211a8608585408d3f1bd4296873b21da30fc2c686c88cdb0f1c9d486c88cd345ac0a646538be2181a326c2d90521192e20d91b2804f024401389288c931f4495d424f849e2b5a0e5c2b1055e072a31ec63d2016402432d8fe48c8300c449345698b5e15a231ed4111fd2196432f8fea8c2b3c3478786591e1117ce3a683790e1917c632093a51661176e2ac85670c4606ea2e9cfbd0a7e3ca22e1c6c326cd160e296896c8a6b0c949da4271a512388c32c82711e3d146e42786e7197514267568eb10cb23aba1b5c29306d5136e3ac80f88337066c0cc8b528337066c56044b5869248120efc55f03bd11764d189e68887128c0d489ac886722d482243f58dc217f41fa44218e3e1d52016c41d0aea170c016441f83b226f41464415802612bc08e934a87d708fc9a1416582ca0d6a060c70d01821c3a16fc0a905bd0f4e0548525114213d41f48bea879b22dc1bc8a9485972f9416543c9917640eca2c439780024b92175cdad1b6219646d741f38592003a0ddc1eb03de099209ec2eb03e5003e09e88b3001e19343a583cc801f273c00789e1144642f40dd81e114360f2450b8499143e18dc4848396879306ec50d800f217a07844f08a2309d6102426d83968377003c24583cd0c9a42f4243848303c2285c50c81bb072f0da450341bb801e27844e78a23071247445078831118613d409a89fe81bf037c20a802282a718bc421413d939e28841cf89ff0842288c51089cf07d6003e4e7800f141e04f40e990bd186504f60078a0f003a107c0a9400f984645244e7800f0c9a00745118a21073e27fc1b08a070d76128c4df84ed025e055c09e84930916126450c8a1b142e13d46258830827b273c007864d003a288c510839f13fe0d8450384430865003e1e98397139e003c0dd8a0e801f281c38b83c9027a12d45ac8a1f144226fc0078433886611721e4c3c9139d0e5e4e78397141e0d841e4c9ff073e22b45104397939e06ee623813d02a5003e1cb83fb0a12288c0dd86f5079250e439e800e8a130e5c09e8a210dc2120c2478b66896b273c510839f13fe13c40e984b5137d13c633f80e2896b28841cf89ff02de1abc1b984990916256450b88c51435110e25889cf03a626fc3268a210dc20cd453e86bb0e2e14dc27684a302ae0e743c49113141e1a443cc89e5107a47748dc84070c5a0e942788a1f136e286c22184b489e31d5c8a2837305b2216a1cbc39707a7007451141bb939e283c0dd92110d6a311a1cbc1d314321c5c1cb8a1b07a61fec507895314410e5e0e98487137e273c50b84ef072e226c88489370c3627fc1b989e6872f1aec294917d141e0f142788a21027a0e5c47b44f181ce0f148ee862d1102144c46644b59432288c50f89cf073a283c35d85fd0dc219348a489bf025e12d438d91b90c5a0e940738881090e10e44558a16896b193444c85c51192121c495445d9432288c50f89cf073a283c37090df140e288c8f38a2b018a286c4dc911b136d10ce50f89bf139e28841cf89ff14461b84241848f1436285c27b82f7140d1086503839d05ee283a20fc74d137e288c4e78c470dce14dc0a98361027a281c326815708410f4e4df8a1b144618dc37389cf0332311c1b08a070d7613dc1d48a17091e286421d852521aa133c237413d8d6a130c99183d3028e04f450f43eba2ca27821e9c657079b22cc172413d893218541e640dd8a52157c0ef8afb01ba31b409e849b232e27fc2478c6b07d62dd40e990bd18e61fec1e98c7487d714940549445247e04a440d8998827b157c0d982e518e631a406e8c6d15f60da462783eb16ea459409e43eb98e6157c0ef801d18ea181c37086bb1402031442c413d803a31d206ec1b30abe0b9457d80dd16ea31cc0c9801d18ea2ebc4c540dd836614a40e9815d090e120c0a1937f027a037450090bd0c0d0f4e0d98794879b1d4438643b1962233fa1d7c27322d90dbe1198f8286830dd452e4337866e3ed41158e2c866f08e41168e1c85d70bac7df822b1c7d0bae11c896884e3) (ReplayFast.packedGroup 6 0x5ec4299145044905c60d384f3171e337c4ba8cdd0aea285c0b881cd003a3384281845d0b0632c4161853f23ce28ac36380c505ba128405d9401114a23643c282c709b5160e0d3858288bb069c2798b8f164e0f1461041cd834e11720b8c1a7164e30840d38cdf164e00741cf8c6919c21b842ba8a1719ba13cc5c78975078a06848a4861f119a1be417b8a9d0d1a144c64786bb02e2335c25085fd01ce22040e6862d0ca2139c1ec87ef0ade42cc46a85b9252e08142cc4171834e0f1430f82fb058645240d084830f660b7446c89b70eb2022c44d8ddb221206ac0b84583873a2c9a2bac1a709e62e3c593854393e63082281c1a709e62e3c66f8b2722924e32279c1a719be2c9c1cf8c69034e00746708b27034e459464782f72719117638f8c6888870dd403243eb83fa229a1d7c1fd05a60a4216ec1a719b1047e2de93ca819b0dcc4bb40c1834e047c060848b17b503060d383af01822f841cf8bbb0a86047c249845d17b2149c4f380cd05ba2f5c4d884ef231a2b8c1f38bdd076f1abc71342dd8932047e0d383af01822f841f58bdf023e121c2478bdb08862f6208fc1a7075e03045f0839f17762f7c2a189e7019a05bc4d8808b023e2f6c2418bd908ba17f428184f31bb6393c16e8b5710a64cd413f810d078a0bdc07383b68a07069c1d7811f17b603041f58be10a0614fc5e2916505ba28ac5ab4503834e0ebc0608be1073e2eec17b82dc823f069c1d780cd17ae0fac0608be1073e2eec5ef86e109ee140c17b92a68183069c1d7854313ce03340b783eb124a03045eb89b1011613bc08f8bdb081215d43a682e51a6a2f740978df3097e05341b085028aeb069c1d7811f17b603340608bd70a86279c4d8892509262f6422e8ae30e962f721a0c12f07a5047e0d383af0a86030406689e717ae047c5ab89250916120c5ec88ad1792215c1728bdc8183121c0d383af023e2d5c2a189250e9a123c45680c10c9d047e0d38543019a05bc0d788e2819b069c2a189e707d6297408f8bdf09262f641a08bd70aea2f84296875122de122c5ab8bdb019a083c5e44575834e0ebc2ba8a5c8683069c08f849917bd047e0d383af0a86279c1f58a5d023e2f642c181d316ae0d045dd81b506d2140a1a0c1a70681160e0d390bd0b05047e0d383af023e1d342c1cbe10aeb0e7c1ba8bba823f069c1f5848317b618dc295871722de2d5c1b4811e8a87069c2a18575289a29722bac1a70aea127c5ef4575834e0ebc24a8bd90a86249432b82e5093612345ee8bd7204e2f6a2a1c495034e2f842a18bd88887069c2fe86e10a4e10ec5f987fb10362f7422184588a87069c1f583af0936123424f8bd717b6505c5ef44f3834e0ebc1f58be122ca0e7c2818bbb05ee4a921f5c1a7003a2f8a174c52901c61a840898808818314b435480170182128216ec1a7254e2b4a167cf5310da3b620adc75700c902fe07e8249057d01960d380bf0b92019416c81b3059e19dc0ad8264859f0b6416b82cf04d20ba205fc1a705ba019416c855f036602fc16b87e9057611d432982c305120fac36e84f306fa127c29790af04e6126482384670c8a06242d693fe89e70b643358a1c87d7069c4b283af834e2b4a05fc1a700ca0b640d980be85bb069c2eb806505b206cc16e80bf84ca1a04321863f017d0b760d385d7044e019416c81b30cae0b5c2d082bb0ca60dec1bf82c305ba0a241d783eb1f523e447d785e30b3a097c3e9885d0a8616fc20d857508ce3e921f5c1a70abe0c6418d916b029a3e749eb8f10875f01942af81b30c86191c517814d1f3a07c430185ee83870d145da82248383069c0ad40bf8586070a032c0650366124c05f852909321f842eb8201145e1bea05fc1a70926019416c81b3017e234c340849f0c8618fc24c82e9049e0804322828d02b70b0c32940bf8926019416c81b30932070448c814d0c4a1ca4024849f017e008c146815b04d20b0c24583eb09d20ebc2d486308383069c03282d9036607042eb82010d021bec321863f0d7a204c1bd86dd03e213cc16e865289e7069c8b6868b094f069c32941c18926126403282d9094e157c0d981c10d7a1b0c1f584f30c6a0a3437586810dea127c31687dd0a5e003c184871f0b0601dc4d04583834e2d5c0d3811e883301dc4ab43eb80ca06cc13482c30eba173c1d741c1834e019416c81b3038209a416183af0b9e17242c18652875f069c16c81b30d02190c0e1c2e90ca5070627986350db9019603281a705ae07040d987e90cee1b7480e82bb04fa0dec1d7865280cb0b5c0e081b30fd219dc36e93cf0aba0aec23982d9091609f424c9339000e002420c84e911a219ac24f82bf057a070c03241c1834e09f415d847505b214a4071849924da1f849bf866b077a0dec33483eb057e070415e43af834e0b741d7471f834e252237ac1a714e51bce15582648d170b0c139460386360c6478845ef9f620c7477742dd878a0b0c16e88cc87170e2c80e83e304c916b6256855d1dfa21422b0d3430511140e0d38bc4889f05840ad8308882f171c38743f98aa650921e5ce991da203b4727435d8b8e140c89d435b83420f141c9426f85121194132424788262e0a0fcd1bb03da1a2c0b3401f8e9a007a08fcad317c624245e2405780ae3bac1898f9880af0c6477d401f89061bf42268379003e015c29987110a1e))) (q (q (ReplayFast.packedGroup 6 0x159c3058393126a0bec1bf82890ab6158c25580bd012e258c1ea85dd0216042407f82bf044a089c294853b07163d1412f87d301fa1efc70d909f1ca103f63e987bf1e4a0f8c0fa40bf8512159c04b896307aa03f4005801302c602fa05ec56704ca0a2405e801d0026010c2f38121126a047404b896307aa02fc07ec3d101fe0b0205fc0d703ae067a05ec56707aa0a24021809701a60afc05e861300da01ac02186bf2092052c1ba9276817b02f41ea82890086159c04b80d3057e258c13285e90ac6156c2a985c900da01ac99d855704e6144444286a0817b0a240218963012e0f542b384d707a20f542b3809701a60afc14481d70c2602cc03688f50a16144434c8540812f258c13285e70ac6159c2ad8289017a25942978853012e0d6c1868803017e010c4b0814b2282074c81440bf8512099405f833306ea0dcc36c82252326180a05fd3cf07e2181a04bc28912ca214c4b183d5012e0af4132855b044a0dcc4aa40978512259442982650ab6258c1ea809701fa0afc05f8224878f19443ca94571101025e04b82650512258c4b283c712be0dcc9bb80c092bf0a244b2885312c6156c1b986db044a180a1e3c52f0ace158c2ad80bd0bce0c241e3852f183a27ec93b84bb12d50f1e47e86fb0dea193c0c9895f175e0f1c322409785122594429855b12c6078404b860306f60892401c52912d5025e144896510a6258c1ea8969012e200c15f4969851209942d081e112ca214c4b183d510060afc074848706f60fe24b2c60d04c925562f3856312aa257a07ec60d01f9258e1ea8a1d04ca0d844af472f9c961cbc7d449618086158c2b3855b012e034c3f3901492bf158c2b3855b0956129a4acc6271805254e354890a90330a9c40c49519bd23b2c20e8ece929f01d403c800f05b6030221bc43702e11d862b880550ec1253619689c481db38c474480ed1d791ed60ef82c90f6925266fe8df91892380c7048e050bc2197c0af42638126098a4a2d34312870a442c689268d331b4434c47af855a0a2208ac1150f5d0dae1b582a90f5f1ebc007493d8b3e08b48de43ab87561ec42fe87a8926312740b8419f833a067a476c00f073a05c41bf88ed094e066400e88f9127a05043e89469025244b43d289e522fa24c249ec37f126f0dd4253493186c2220a495c39d0f5124a636f9128924f0a4499b8288924b0f1430f415f862a15e4380815f0bfd247e15882a5051104ce00e8132804f289c01347dda27a226a2f7c5ef0a46231c39d410784ca041c0ec4141934a1f141a087a882771f7409d81410045136e00784db02e12466158828c834f069c9e243b1834e0ec228dc1a70a35181e0d386068be3069c2f8419b834e066a482c1a7135107ce0d381f28597069c16540dd834e0372481c1a7131d23f60d38afa91f7069c4a848f9834e33fa47bc1a7128923ce0d389428fe7069c3f948ef834e23f2476c1a7182523ae0d38be491d3069c50548e7834e2a22472c1a711cd238e0d38af691bb069c5b548d5834e278a465c1a7155d231e0d389d2918b069c50448c1834e26ba3e3c1a70f8d05e60d38178911f069c44748bd834e4f9245ac1a7130122ce0d3897c9157069c4bf48a5834e23aa1bec1a706f907860d381e09143069c465488d834e326a441c1a7193122060d38cea90ef069c671486d834e31aa433c1a7172121860d38c9090bf069c4bc485d834e2caa42dc1a719d9215e0d38c6c909f069c6794849834e2a8241bc1a717b520260d38b929003069c64947f1834e33e23f7c1a719291f960d38cf08fc3069c67d47d1834e33da3e2c1a719d11ed60d38bba8f63069c54f47a9834e2a9a3d1c1a715091e560d38aa88f27069c58b476f834e258a3acc1a712bd1d460d38c588e9f069c6444743834e32ca3a0c1a715191cfe0d389608e7b069c585473b834e2ca2399c1a714791cb60d38b328e53069c476471f834e23a237dc1a718e51bd60d38c4e8dd7069c53d46bd834e2b02345c1a716fd19a60d38b848ca7069c5cc4651834e2e6a327c1a716e9191e0d38a5287a3069c1e84645834e31d2321c1a7197918fe0d38cba8c6307b40f5860390a2096406045ef8dc23e2c8ee4213a51208e410942fd85fa0e321f1cc1d07c617bc791831d1da917be18d83191dc9175e0d3830f06f9173e33c8c608b93008c3058613239d020604081708b8317044008659110516fe0d38cb48b5b15b438745a9891e05c22cec2a905110d1e90883470e76163412d45838a7e392a2bac43b081216f43b740f7a47e03da2a5c6b51c4d150e2fb828c8787152c1e383c310b5140e1cf855e89e738fc1c18e2c89b701dc06044a18b22188a22ec2d301810c8e1b280c0860314a482342dd86e603020e6c37b018105c60d38171164e25d400e90bd19c205ec66e81cd03ae51342468105171e2a7416e838f0c6e32c44848301191d07360d38171217a0074670874d164e285c0e68c69073232c44568705171e078466b8369036a323a0e6c1a712ea05c40bd82e519b6007467083611186323c658837506e62a741bb80c082f71d3400b806482e305c40d38b2709e62e3c0bd9149184105ee0d384f3171e2c9c0bd8543142d05ee0d384f3171e337c0bd83c5271d05ee0d38b271842069c2498cd7164e02a407582d919be187c1cf8c6905ee1d5c1b980c10eb2022c6ed8323063e) (ReplayFast.packedGroup 6 0x7343a0817508360f6c3a141cd839a05d420d87430296119c2018411026616fc00e90bd03d2190a233c5bd086b100c099443386e61d42218c2d9026510be07391a2885b222404140eb81d6325a043c0eb010d10ae0758a68810703ac04140e981d603a21e0c0eb1229078607581e0801f0f0400743bd877a003a214c931001d0206040800e817302e4007441b892a003a208c48d001d0416082800e8217042c00741138226003a201c49f001d040e081800e821f043c00741118222003a084c109001d036606c800e81af035c00741d783ae003a16dc2db001d02ce059800e816f02dc007409782f6025a109c06f04250d76149836a81ab03541ae44018a662ab2177d3a905dd0ff638b851a85cb1d2c17243f98b16265a043c41b010d0fde20d83fc87eb106c201417187ee05c21f9c48102e10f8e217817087ab10c40b843c1892205c21dec48902e10e562168170871710a40b8434d8baa05c2197c5cb02e10c8e2e8817085ff10d40b8407f80fe05c2174c41102e10b7e27784be837706ec41f42bd83da2062105c41327a907ce161839483d30fd4058408d811a079e33a82391759076e7be8f551e8a192475941d5a2ca21820e8c8c907ce06641ce94590162029c3ad41cf85be0e743a141c7873a032a0dbc39f016106a632283990c8505de2ec817082eb05c424d800e82d717f421d85250dc226b45f981a92331059624c817082a305ec05841398dbe1b8430e80b0820f25745ac80b1073e0372078c5f70ffd03b627380ed01e214b43a68f850dba254c080c69d03660ee2078c1011752012c8c240ed8aa203b42e584b7213a2ea2076c4e509c2008406680ed0306030409e835306fa1d344a940ed80420b4c076810701e203cc72d41079bae03bc6f240cda3be01342cb928f129a1f2c06681eb05c901f603e8f5081173d1c18a8f5280fb381c0798e768043008421881e70a62082a010c1e700fa05440458107004202cc3538531095206cc0208713111e0df421586c306a60d342e18164804304e40a8810700420a42083c08b00fa46940e88ba88117054409c804102ee05440ba86c480fb054409c8041086210048d9816b0ab2022c0bb810711e201f404d86b682ef0b4c0bb408b811600843624151886232a209cc0410b2e4a3c8ef894d049d00de01b81388283117c83e411fa012393c20e900281ff138448940d583d607bc00f40b1803a03543f080b1090e03fa058c0b10fc903fe07f87e5091a03fc3f2811f01fe1f9424189a50c7e0544329800f003a23e43e280a9028206dc5ac86fb036a0da444141b7832605c43e8922506ea1bea0b1c6330c5e0e8c27e86e50fee17ec3154141801e26943e280a902a205c43d481e1028201d43e882c302c6374445188d90115058e4d28171001e05043e881510ca6064c00e88f91006075436f82f71376220a0a8c9a502e2003c07f87e501ce120c3e280a902a218fc8a48a2b078a1ea40a0912f00ea1f4427386170a7e42cc4d3415181fe1f9408fc48311da269207fc0d50fc2007405840d5934a122c24987570fca231c3e2849902e2127c00782d900ca03543e888e50e8e13e47ef40d5892614a4a3486af0932051c1de81cf273605da069c021001d02c64d288f901a6003c06a8883168a194c07f86fb016217c207fc9a511f2034c44180ff0c7e146c0cc917d07522274415811f02a229341b887d1091e03040b888cb065d054647c87a9025b13dc2d4411f8c6e231c3e28b61099e26b207fc9a511f2034c0078883168a194c31b865708d645240d083c50f521be416188cd0dbe26dc27b889d02e220ac3c58875023e0b1c5ce80c5137203fa08fc9a50f52003c33185f7087e0304039927f01ff123c3e240b185861bec31b865708d645240d083c5119a02c41e087a90df23094269812d2376058c3918655120e1f0206ac0ff06c226944c683bf01a6003c47c865708d61bec16180d506d21ea408f80c1127e08644bd82bd018a054432981b7237d05460d083c10865047e4d2812d001e23e431b807303e60544976879915de194a06ac9a501a6003c47c863702e2102406a87a92292194c0c98a6f28a62034266811f0645035647c863706ce03040f9881081a723e431b89a51206071c0ed81d70f52194c0aa838f121218fc44183bf093605c401082c30c3e07a417f80c1043203544bd82bd0c26034c0ff891e838f23e44d281c711061d7c3298495118e1f141b487a905d20bce0aa843b032618dc81b84ef105e20a43dc84d1243e1c6423741c791f20bcc3d484950f8a0e2c0e383a509364a540b8438b892a1f1447c865328320ba2179c8f90c6e269417994411212194a179c51b09ee0ba624d817084370dcc47e41f587e605c20cfc48702e1052e0ed800e81ff0d84253406d84d201b207ec1fd094d02fe7418e5505e639f205ec91b0d01025e144809700ca099423a885306ea0dcc1b080c1232602f433b8850817b0a24132847510a6464c06092d10932136c3978e1b046e38e204bc2890212099405e849d08ce19dc0b8810b012d02f60368265051211940858109093649ac17481712406025e49c8e0a80db007413285a1012e04cc1ea828901fe0afc08480bd0ace184c036806b0436030424d817107f216f439786d109d2125c6cd40bd84ca159c009800b095e02fc305906b04ca179c05f80130016)) (q (ReplayFast.packedGroup 6 0x3c5408d8f531e9e1c04113808b01063d1c161807f070202c47a482af09aa048e0bd813281073d1c79d920b01060f7c2c88e6b268a02443b38ed8806b0c7c03f82d107060d0c7a4400f9ad6089c01a800f068a0c7c84a87cb06fa0fbc124400f9e8e003c03f819107020d2c7a4400f82fe3b647a38313006a089c1bf81230c3e0b0c15a82b31e763d4400785e31e9e13540ef815f065a3d4a091c34b0c3d00d60bf8f4d13aa04c476c8f15063200d40308d6b044e4b2496d855d1ea2092c12e830d024616d212ecf1506fe0b0c79d938521624bba125ced91e2a0c6401a8f47023206441bf861f054e0acc79d82631d4d06467a3822700fe06441c082a71e9105fe0f68d6b044e092c4ea818b007a0974964837d064216d420a817f0d8e03848f382a703210976113824b02630d141a58f47026204ea125c24b068a0d2c7a38f490263187c098424ba68a154419587cb212a4b24124cae1086d072e0c882b3001d020e7a7884b0e022702007c1ed050e045403092c9007e18a449a860b0a261bbc052802321a6020c044800f08524cd20e2c1cb03d2071403f83bf056a0acc0f6824900c24b242a8824b051200ec49a850f1459092e03081ed007e093c49a860b0a1e144c51680a50046434c041808902e9092608a89d5008a4fec1ef84d5129208ec7ac8f751eee3dcc2f1815e839707a40e2807f077e4b2c0e58d1f0495088e40283df18c1072e11a81e9077e4b4400382b32596045415a81cb1aca092a0e5c5ab04e607b42c5880507be40bc2fa86c8838b07a41bf819104420e140e24191832207a403f920b0396312411d83851e82244412541cb80fe4b2c9e182b500fe072c1c2821f922228b20e5c28d03963d0c32e887f0265072e1c2807e832307a415a807f24163cf47ae82b31d5207140498191039642d411185ab1bfa39b43eb8f5901de1e0432e93fd0266243c76d41e9887a07361c6807e839735b40c88a2d1bf906466b68190838b3d1c6b6834b259237f406081918476092c7ac4167855201fc0c88f5902ce0a9c7ab4191838a064406041c58b56093417f8241033b0a4433e8585081d06467a38dfd022a08d413d8f1682cf0e9421e829307023d1c1d2843d05560aa47ae865d0266059c10c8221043e030411d82371bfa3c5c01f811b04fa234430c8f5f1eb61c0448780b1024f2d3c093416787023d1c1d2843d05563d7432e813305520dfc0f68191018208ec11b8dfd1e2e00fc96481670b66238c0b18739016106467a382ab1eba197411382cd0fbe1efc124823f1bfa0e1c78b416386fe0e7439e88c5074e1cd462986bc82773d8478c82371e9104c61c0807e81970e0c6fc827904ea0a4c14c8270818f11bc701407f8262058c39f807f02de1e4c06380b10e9a0b940c880cb018204bc09d85a911720f040a68df2827704ec164807f0f2604bc00e81630cae1d0c0c3927f033e1e143c388d50f4e1402063c01d02761e4c098864300fe1b841cf8751033a1d0c2fe80a9018e032c35794691c4e1fec09483e70b7e115c0cf8791103d067600e813b0cae190c03f85a9090616fc46084f70e9e0d7c06082c91021031e00e813b0c8601fc251834102d6031a098c13b003a190c098815d016206741fe80ca833b04c40ae80b1027600743218175083610443a1924d0b7d057608790bc8263058c03f816f02ba07a40658751029a04c4253874d1be5058e09d807f02c6032c0ce81e90ea204c40ba841b08221d0c2e085be833b01fc03980c102c61e4c0c880b1073e10ca0c8c07f019604bc0b7852d0e9a0dcc1b383070ea205343a78eff062a2e8a0b1c07f02c61d0c0ae817180ea16a20b1c13b003a190c39f807f05ca02c43fd85bf02ba01d40cf415d8e7e0b9405881e90ea20e7c3c9413b827614a421a8133091616fc24987430e7e01fc0b2807509de0b9405885230f2602a48c6888702b504ee09984930e8610d403f80cb0f260d040b2412b8aca0af2027d123028e225c9368171009d03460308086818f067c2df407f87b603442d487930e8211d43a7874301a20594099819f0b7e058c33481d302ba1cfc90a80c7074a1b1c003807f027642f425340c78e821d0c29281cd015203440b2813308ea1d3c0cf85bf02c619a40e9815d08761aec3b7875921aa485c39084cf081a102c06280c70f4a206c0e2945108b206441f3857b0bf226b489686e5025204ac97c80ca82c71d040e6815903621e4a0a1c493026503463a0879301a216fc20484750e9e1c5c0e681430266124c3a181630cd2238c6e241638e82073424987430152074c44a80b1073e1d441b884f101822f1c06541438e821e4c3a781cd168a19a40ae81d3020e42f406580b109d60e7c9108751101a0dc44da80c081a31d0439f81cd08d6122c24181330e861e4c0b1815d03a6485407382e1033a071429d851503960304164818701a2032c0a180de83971d0407382e106e21d3425341638e821e4c29284750e9e1dbc3ac81cd0cd2066c8e8890922ca26ec40d81b502c503463a093f703a605740d781cb05460ad479d85d31d4e024c02c80d104b911d61b4874088df01dc2c143fd8822106c2df87fb0e8507a600e864303d21cfc06586af05ca389c1fe81750806104420d85bf039a1d0427783e706e6030446a80791779119e20d918483d307a416e43db803a190a0f4c4350f26) (ReplayFast.packedGroup 6 0x30ac03787bb20e2085402880608143045400180c10b3a024e0fe81ff01420944049823f1bed02867058e05051a37ec08a80a1056219ec03e865b026502867028dfb0006380c32f81330ce201f42ef865f026615c483b86d70b9d024e7018dfb1ba2000c13e8df91c1602442cf8115051619e4099865d00fa11f415c8b2d070601fc42690fd0fa60cd43b2826b255201440118083a37603a2037d09f0dae3822030c115055a2cb46fd82c300fe0e046fe8df7056201f42d180a1000603040378deb010607f40ff827d03ba381432d8060810737440d58003018237d418c821a80df000c0608df70b46079414581210652008c70481ff00960a443018df51c0219dc4c983210692160418d909f07ba04cc341868d0e6a19140a987ba80c3077c00181211bd60c7470482c309720cd4a0440358b4a103a017c0fd0f5d00a606181e2804f0e0c03f400f8182000e007800302a2089c0498027005e01fc01486351e9e0cb418f8f5304e61c0481780b08053009c017807f0006003c0a883f91db200a40308f2900aa07940498f3b044e0f7c7358091035600d47a382730626046447e8203065a3d4c87a831702821fac7a583dd0ed100d6007800302a20fe476c831f0db223f418e8f52805f024c79d800302a2089c1bf80352415009e007800302a20fe40378227012601841178f271dae00bc799867707be04cc08a8e69059202440d593fd004e1de41c187cf1e5a4ae415c8f34805f0184007800302a20fe476b80931e4e089c2fb8635051a0c3c196831f12de3cdc7958f2f0af21c0425983850d0a1a6c43e83168007003c36d802f001e0bfc00780930006099401782271ae2020a001c22700060f7c0934003801e00bc049828911a6089c001402f82c604cc113809300c2003c6fc815f1bf60b241fc8deb02ce0f7c08a8dd1012200bc0d580ab0ef21f3c42692b90706381c15c8dfe82cf0184007815f044e024c31a828d0406088c37880b082c7089c049800f0cde19dc33d828d14aa382a049c061001e024c0af827b022a058c6fd827d1c0a0ac4703865b026619ec70541638126003c030815f04f604540b18f2904fa3ccc1588f350cb604cc33d8f3882c708bc7cd800e82bf25040a8c151045608bc78a415180c23edc794413b81364ada049c093024f018439586db001d024e00788d3044e09ec001c3f90006022617f808391a600fc369837511120222001cd6b000634e2030c00f00c2090403082270276003c08a8061044e09ec1ef8083012619ec93a865703b5024e113858b0b5604cc20782c902e9020e00780610b56089c6b5808302a23a9c08a83df04f61d4c7a78f3b061e024c09392c70faa1fe40af83a306fe482c1ac8efc82bf003c3808f550daa3d4a093c12705ee01fa0a8c061044e04ee15482b3011607a2041c061001e16ac11392cb11a60bdc03f812704f63ba415381bb1e920be404141279e76482c1c183551e910186007812700c20a22093c00f0b56089c1548127022a067417f4127801e0186126800f0db64dda007c00f006e049c9ac89d500c20a2409d82371aca28b209dc03705122754007812726b235bc5164127846208a478e41178242062c190860080c30a9c1138061006e04ec161808380fe0e040b34061806e27541138991054e0d142ae85b30b6204ec15482c3061a01fc8dd816311c602c43748734806f00dc0418061044e09f40f4834b03950186041803700c2135415a82ab03d101860418037001e089c08b806104f6071410f4061822e04cc0418037001e089c1468061007e07ac0a8812713390546146811b25920aac15482c3054e154403f8167268a0e0476e8f611ece39bc7b18f651d5600bc0d5870110aa416c84d4127851a046c161835106960a3403f816707023d9c7b183150e02157c058832b024d045e0418037001e045c098c35d0519045e113804504f64fec4a4823b1ee63ddc7ac815f1e81020e0a8800f006e04c4041811b022e089c3e5817f1ee63d647b58701062a1ed437d81091ce61d6c228886c82ff08c47958f33062a197c0ef4151801e00dc09880830236045c1958205108a05fc1188f330e02197c0a8813282bf0e142f0815e82ff3dcc7ac817f04f63d041c28547109505fe7b987010af200fc739802f0356201c3b58f6b0962245a098c0830236045c01f822707be164499c9345061e211413e8131046239cc7a08f5901220e143b341319e5639a47938685023206ac1c2871505e900de0078227063e022c041811b007e045c99c8036822f3cdc1188f7681170c7c1a2808b27e500de18f800f044e00dc1468117068a0b0c16841178d22089c18f87cb010600fc08b8f731ce63dac380845101621d6c0988edf098e085a098c1212519045e1188e691e5e3ccc3808605096212cc29a8844806f089c18f800f008a08342a880370116020e041823b18f1022e2aa85510385020e798822f1c0500de0078227006e2644422831d0f6a042201bc18b2151003e1138f4d1ad6003c3858f29045a3c5408d803f1ea615cc041831f049e4ce42aa8f4f0e0200dc79d80350bc20dfc12f87d90faa1db43fc85ff074616f418e83951db2170c99d40378f963d2c7a982c304f611b41858e6b1db20b3c08b845103560c7401b40839e9a003c3858f29045a3c5408d8f53044e022c041827d001e1c2c7a68f29045a)))) (q (q (q (ReplayFast.packedGroup 6 0x223492d881e826f02a429080690262046400b865706c21e8c09b87950d76059c45688cd07561b7c411815e82cf1484251807f03321b9c4d6815f833e212209bc119114247ac1e7807f068e24aa07ec07f115a02c2034c01701fa04c408c836100d2057c251813707a621843d8888102ae01d416f817308121e6401289e501ce45f403f88cd0dbe144c832415f84121fbc4ca84ef06e603048af91531219054e03a815717621e643cd879f13ca1e9c40e878b22fa44b4486927f00fe13fc06082c705860faa09bc12f06e61ec4055c187018101a60348691242247ac05540fd80d21a4400b8131023214a487a8e27028e031e2948a67026e03f416980c1078216f403b80c680d304c400b815300fe01a40af80b1039e071a0afc6a9002e057c00b81310cae256c3a6850714ae10ac1b980e70416103a034c0690d6a130c713814714ce1d343584163834222b44a3843e82a723342898373078a4ea40d086f9002e04c408c865701820f0403b842b01ce28ac105853f0ade3942098c119002e04c42d4815306e603041e085bd00ee11bc29f86d91ca1054e00b81190262054405885a902a604a41b0837301821c0437f801d059216f403b866710de21e44f287a1102a460c5d887a30f2a120c4db802482a70dcc06083c1059216f403b87010cce21e43c680fb035614fc6f941518e9a22e2098d0bd0232120c0128131023216a4058815107760fec357815311421b1c1ce88a882a7117c2d4807518c20f0416981fd10d5054600b811906c2054c0a8815f8b7a0b720a8c07509de102421288170ee2054444687f102ae05ca0a8c40909de01d4212880d073a05448d841538f461e5435d86e1073a21640a8c98300fd04c6058901f00f904660e9914900fe42f403440178266005c0e988950162452403e40fda736165c132813b052102b62a8855511bd025e00d800d256e0a2a00bc133002e02c407e83730182046416c801701621d5c19680ad012d049e161807e82331d5c08c834d00ee19dc4ab411985b21d5c36e86310fd210640b240fd82660dcc1e0816481e702c405ec2f700f902b6161807c815701f405840a3a56e034a050c3690de9027e21f807e812b22b403f408386d21fba034c39d016101863ee917c80b7183c03f4025909201a4455801d004a215c1cf81a705861f9437788ad05ca42f4296874d0e22202442d81e1020a182451480d3074a2e72012c01d109e22ac041880900c200943f288ad05ca0d841b9807f10b620041bb8836804b025427f88ab073a01fc1b0880102ae007442786bb010620241e2852700c201a4099802510ee02a492b881b103e0b0c310861f0fda279488482ed05f60cfc8ee9113222e0844316885b009e03841624025812a065c0ca84fb11560e7403f83611002055c00e884f0d76020c40483c50342018429b8069026622cc45a82c3119a187c17e850f0a260bb417d87b30996027c41b87e700e6166c36080a1004a0fec42d84ed0f1205cc3ed857f0d261e643f689e5107a0cfc8ee805b24a902561b0880102ae007442786bb01062024030809523ba226c88480a32226445c43b81f510b502561ce807f01560252051c083101201841ce80a300fd02ae041880900c2028e1e2861f06c220040ab83ed10b60c84a344095803a213c03481330c6618bc1ce807f010620241e280610dc2187c17d88cd0a26143c16182fd11560d8440081570342149c29b88b3116a21dc3d984cb106e01cc04f87e70d82028401283fb10b6128c3c481730fb615fc34987990f3e18ac555880b0f162b9404a844081430f140d087550d8e13941f2409f8f2e0764192946280c3075c06b90bd23ce0182041c01d109e22ac04187e505ca230c42d88bd238901a60ad840300d221240bd87e509261d5c43b8165068201d442d94690a521abc0a3837321e60f0453382bb12ad024e00e884f00d206bc0f090bd0fca0e7c42b8083a2ca0d84400407d873a01fa034c37510ae007442781a7073e45243f288090dde1d3445b8877036a0da4400406180fe0e743f240518c8a18dc42b402d896200b2011c07d0006014403080a1004601a40418f4f1e52195c615867b0ec23d32041c003018207fc0fe865701e639d473480bd0cf6027a03ec08300d304cc011806100060304034827d04a21352034c02300fa02840308003018201440348251012501a60018068813f1d8473940838cf230aa034cf3b1e52235c735402380c2000c0608051022a0a2c055859103fa07fc13e8c2b057207a4176811900d20ae433585e508fa008c07e914f0caa16bc21b40698cd6164422f80cd2539008e0f4847d00d2008c00c8082804702b4335830b00461a3404f80a308c6236c28c4069815a004c03485c30609046608a866b04fa07fc0fe847d051601d42158379057202c425380fd0d8e0d9c1bd86470f4620ec3ca40fd8e4a1c9c1778b3f072502ae48c81148143045415b8c2b022a000c06080610486014403e81310552164433c813303fa07fc0498f3b022a019c14582b3043a08645968303004d024e079865d1ce501be31e86810265018608a8289055204541448003056201f40308f291e2a01446158cad0006427c36b8f5280c304541448003056201f402880f31cce39a461592b30f921ef484f86d71cf1014600180c101260a240508df7022a0ac403e85a31bea) (ReplayFast.packedGroup 6 0x5ea041c0b1002e01f4007886d008604cc04e88570106067a04ec00f17fa193c07b81b10f6a05641b286f481271d348b74083802e01f4007886d12e6010c099837b015501f6007886d12e6010c099852d001e1d34049817508220b2c2e08024802f14b4021813313360e6403f801700fa082400e874d115a02a43f8809302ea104456a899505e6009203ec0170356029c1cc807f008604cc03e82c3115a0e6403f86ef0a5a003c0d9874d217a1c3c98381e10d3a12ac1bd80c10592020c14181891ac63e7477791a70db206342da81e68107158477c407d8a5a04cc00e874d217a4c1c04981750226104408281d70c1200942e088670f620b0c5ce83a51451005e1cc807f0dde005c3a690ec802f0e6403f80170412007485e88ad0fe22b5403e81e1036a020a03ec74d0a5a003c049809d029a05e4732401780fa005c04ec10b2179005e03e809f021a0a1c38382e30c1204d4377852d008604cc00781b3002e358c7ce8ef9013a07c434482c9256e030401d8958813f14b43a69306808b011495b407d80fa1d3409a852d001e024c0a68e648127052c2a0407d826a1a4429680430266266c00781b300fa1a7c456888110ce064c3d681ad0f621e943a6869d217a413c41291d1260e34ec73284ab01ca21840be86cb10ed01f63a681350d2214b400781b3260e17dc30482e3188a442c2b6875d05d234ec7328a110299010e007855f07320e7c03f820f0161005e007862500864ada007c07d0b52024c03e80a5001e005c1ba81e10c8e1ec40cf8003109203041af87a302ca05640d8813281270dd404f82c7014a024c3d8409f80fa16a2049c07d014a003c00b864701ee057a03ec09f05a601f41db807d0a52003c00b8093028a07842a0867f0266051c04f81fd10d6031a04fc00f00fa005c060809f00062d640f0409f801e030403b807d0a52029400b8093028a051c0f083c10a820b64357813311ba389c63089db018d024ea34807d802e01f405283750c8d01f6007801700fa02c485e837503c101f61b980d7013e0304049800f01e601f2049c00f00ee48bc049848b0266061c05e87ee80fb027c03e40f38326124c09984d90906024a06bc09f003a02f4446409f81ae0074052809e81af45941c480b1118601fa052c00f002e05bc0f080a501e60d040948ad5003a42f406b87f1016245943f74129802e0554007816f03c20294079834100ea04bc09881330a4a0074a3481370ca204a40a9415581e6003c05280a90a4a064c0aa946902521e745d84131891613c442d412f889a003c00b846b245e10ac2788ad481e7003c05280a90a4a113400b816f03c2067c012801d217a10ec058816502660f1c92b86e117e6206a052c16f014a03cc2498483026600940988137001e005c0b781e1217a02c400e8193119e13640974137802e035c3454131801e005c0b781e1217a02c400e8131174a1942098c01d001e2d14467812f825204bca3487f081e7003c00b816f03c242f4058801d10ce22040ea80d7801e005c0b781e1217a03ca052c017001e05bc0f085a910ce007444090bd014a02c203ec0bd10c1003e007817480d31d5c099400f88060b7409985bd01ae106c03485f701a6089c235800f02960074098874d00fa02c2098c01d00d2034c16e80d708d6003c00b813101621824461815d06c2041447183d11c823f6c5ce823504fa3e82098c133003a0b742de80d7083601a42fb80d3044e11ac007814b00fb01f43f1881722ea1dc4439861b0cc218dc1b0888c80d3034c16e82270836035c235800f029604c40588137080604cc03e80790fc6203c2e28069021e255a034c41b01ae11ac34886af117601a410441378a7e003a03ec07d0f6104c63a68932823315442aa83310375038641a81d081af003c0a584110049003e027841b001e0074440801710ce02968b2836110c1003e208800f06ea0092007c403026605d4208800f00d20074a0b9027013f0dd43ca40698266216c00e94170fe1003e20d840301a601a4007407d818204cc2fe86fd1092505c2ba87950c5a0f0c47740698a521bf40fe806d04ae0e7404f4061891604ca027d0bd0161005e00b81d7217a02c406b91e700f9005e098813700c2217c104801705ca02c200bc13100c2007444086e100fa01a4098813700c20824294804f02321ec400e888106c2218442f80170cae06841e288cd058624940b1851305f603040cf80e108420b240398877014a26dc05388651139018600b801d026e01a41b080a900c202c41ce807f02ce51a446686f7267624920b3c5fd0a4a1fbc3f886bb0dc2208c0cf885a80c3005c00e813700d2195c1b080610252130c3f787f1115a1aa43a6837300fe1c340cf8905075217dc26e885a80c30d84034801d02ce0f9c2a5801d026e04641b087ef132a1fc4456837300fe0304039806082cf02a48ea8899115a01fc0cc912d0f562084a288172826f007408c8131026e1ec41b0886102ae01a400b888102ce02c4370819f10ee20cc4db416789da22b403f891d05b904de09b80a902ce47ac03f839d033202c4a1883c882cf04dc0548521094601a41b0816700fe06641ce9459079202c43d287ab0d2214b44f2882102f605ce0cf817282f710ec497892908b105ce427917d1001059e00b813701521484251806902320d8445680b1033e009421d816b24ae)) (q (ReplayFast.packedGroup 6 0x25e078892680fb15ac2ae85550b8e1c3c3438a1080af00940ba819f02ca16a41f183d5009a0b4c9b48c0300da180c04b804106e2163c31180c708b614b42e384ad028e0a2403e82c3054e04ac29f81d30312238c1838056828f011c95b8099089504ae0f7812a828b3fe47fe86591ff504ee2c782f0826f0cdc707836f1f1d03fe14e829b01fd04d611c8d1d063204c61ba80c6825f366c6ba82391a49042e94482130a9103c614981d881370dec854407d86d60a22020c04d10d603c2012c04d013604bc099802510d6008402080f10522099405b8467021604c2020c0410135009604d80250083163c1bc8a6707ee012c5d4402581360104012807c8083034c04d80410197054400b4041809a011c0ec804b0082002c04d812f02660a4c14a82c305a601fc060807701960fdc2618acb018e41543a689a08197010402685891f0a04f429f80ca825f026c026849305ae100c16c80f185220994023813a8137026c09980f1021b0dcc0ad40f1813604cc16c84030916124c058804d07ce030403b87570126027c29180f11036207c4129175236a259c85c801f018a13bc170808281e310ec41680f108a5026e1f3865701360b1c09a841b090604bc06085bd00ee04348ba88730cca007405c41358136034c04d82c701620f9c09780c10b7a01dc086917510e6199c2fe8092825f0b4c04d40cd85ba031a04dc657009a21ac097858f0b120a44132804701364adc06681090263180c15584d4825f299c023892681eb0aac30140cd8216044c148858f124d01362cb804d01ea1f2c066812f14ce117c23088b1094d04be07a80cd0b5205940cf91df003a04cc058807101261fec04f412d83820a32066c017019904a6139807e81eb03d48ef85291299049613a82c481eb165c02681fd01ea0fd42d4410d8846132421341078e023f8a07cc01d00e103de3ae888881eb4fec9a290f681e74f7471a40e581820b24070c1650265003e00792ea81bb003c96b40d7801e190206ac00f20c1031e00788fc817b003c3f940b9801e23a205ac00f050902be00788c48157003c84d40a9801e211a052c00f1149028e00783a08143003c057409f801e217204ec00f0e79024e007873a810b003c4b84083801e1cca038c00f0e59014600787288087003c38f401f801e1af200cc1cd05aa0e0c1c08fc8802f00642f9801f002e09ec3e58042802f005c2f986a7029a062485e40178be6005c0078c2711f9007e028800f0be61a9400b833d0d4e1cdc00f88fd00320de438280d50b9a0dec0a68367118a015c16982af00dd014636b85f280871b5c1e6401f803209ec02181ff0be6165400f85a917520fd200fc5f3097a248a00cc5f3003e00649a687cb00871d341e64019803e165400c85a903fe0fd40218017067a1b5c0ff859506f206cc45b80d506f610042e686c1016a0a0403782e703c242f200cc01f06f21a9c99184610031010e1bc80b905b60a32012c5930d4e0fd200bc37900fa06cc1728016803326cc14640178b52005c2c983f500161d343829054802f14cc1bc80170e9a1c14183840106ce4d3200bc533003e005c22286ed04da049200bc5a90836007c299837903661d342b68705060e10041b39055017609dc06080130442021c260400f803a009403f8019002e124c099800f03520e6437389730086239c37580710f36226420d85a909062ec4028920e80fb1d343864071801e0064012807f002e0e644b987a70b8a0382021c02500fe003c00b83990352129c29583690dea45f444f87b72446024c3274025802e01f4012800f0dfa01c41cf804311e501c61478025802e124c099800f004a106c00e914900e202c4479839f11ee064c26c848310ad01c60388016804b007400b802500fb01c40584025802e120c0078017092604cc37e88f3004a23dc0c98082804b005c2498133001e00641cf89730dd61bf447986e10836120c46681a1078a009402886f7010a03148d8883110de22ec38086630f6a0d9c09686f48033005c24981330a56003c00c80b10a4e0074083839f0c0e23cc37586e1058601f492e8691013a193c20d8483078a0ffc0b88025018a46c43c2888b01ea03e438180a7058e150a04ec00f003202c400b8493003a23cc09981070326120c041c02509b2106a03ec00f003202c400e839f11e6181c021c9250c3e23dc1df91650de9006600781b305c9005e00781b3002e0b9400b80b10032010c03e8133001e00740838025073e1fec322407d8162003c2814043801e23ec43640198162003c021819f002e14a400781b3036e037425382c300fa020c04e80190346027c0508a6725f2389c20f8121256e07cc2ab80d90a26082a050c6ab1295027e00b8529010607640518264813b005c294800f24b2052432592f8810749b4351407d801e122c00b81b701ba129c375819f0a5206cc9cd894704ae4a7428a81a50342068c06f926d2246225c03680d3129e02a40f08dd080870e7c4364017801e010c099801700fa25cc43684a3003a19140b58857033e01f400780430266005c37e886d094e00744b984a30c8a05ac42b80830dd60d042084083801e19148a488f703262ebc050407d873e005e058899b001e005c4b9886d00fa020c47386eb07a613b404e819f10ad027605484a3001e14b4a22864f115a01fc0cc9299225a1a443d287ab1042) (ReplayFast.packedGroup 6 0x4e00580bb0836017404385a88017002c2ac8331002602b416c80170259004e009800500160cc46028a95026616a4198841b00460a5c16181190095008e14681d905a60a842c5820701820e4c03b85bd00fe019c2794013800a002c1988a950836008c14881d9002600bc09985a9090614fc1e680b105a6030403b85bd052a0a6439880350b0e02e480540358b32255c0c68ab4805f002c19880230c99004e005833100460a4416c800b0662008c0ec8291000a301454a841b0a56120c23484390026161c22a8e270162027c04284a30a3e0a5416181c900fe066c00f86e30a71004e24185a900160cc401181d905220014602841b013e0b4c09980c10b7a0a5475681c90025008e01184930016081400b80b1040203042ca858b066204cc2d4853f0b7a1aca011c00b040203042c58331000a113401b827500460fcc24281330b7a39cc7b58f41005e3dca011c00b0ab2081c0028331180a0804060858b006e09d422388f5040a0b6400b8c05152a106c01184a6805f00cc06a402382660e4c151809f0a12004e064801e8017001420d84930b52120c0058013004614fc1e680b102660b4c1b680c5005e027c03880b90a9a1b84415889d06ce0052017c2d30516096c336802e8047004c005841b05a6008a009c41b092604cc06082c90b5201dc005852b000a1134009803d0a7e078469b93d11bb638e40578035081e06f40b481bf0b5637a42eb81250142386a01ec133018216f403b85410db6380a009c41b092604cc06082c90b5216f4241801d002602e43324013883616a400584930a56004a00ac09f00e226dc04e401390e61f3409980c1059216f403b801302621b6c36b823d06363922009c0c100ee04cc69b93d10a82060c057400b8b5214ac20d800b002603b41e040138016015c1bc860d05a60a2c071875d06f616a420d806b007e036c009400b80ae002c01e837b0029011e5c48070802b124c30680150bee04cc24185a90a56106c06085bd0592199c43c8815013e26d42758087112e021200ac01501ed00f602b800b0b52124c20d803d007e09f4141837b0266030404385bd05924b3c01a8d9a807b015c00584ad095e062c1ba813106d20c24067400b8b52106c1e0800b095e0dcc300824f008d002e306841b0b5203a43ae83c100d6002c01e803f008f036c1b986d706ce011a02bc41b0b5214ac00284690a1a01f407580f1088a301454a874d00ae4bd43e340578eba2224043803f00ae0762078c07d0a5603b60c6854081d70b4c1468291058607f4025407d8b52106c1e0807d075e005a03ec5a908360f04169807c81d3005400680ea81c712b431383388143023c01880a10efa1de43df87cf127607ec2a2857d04c2390c13c8e2a81b70b0c169826e815f169c20740999bc63afc20e8ec080fb0a4414681fd038101ae44480ea80cf0174043405786ea0702025c017094d011e063830507e1009e0638025873602c2009c373094d004606d8267058100160028012800f0a8c1eb4005800e00941f183d5009a0044002807f00822144151802680830a7c379402790a204f414c8383026d00160088025000a14fc00383e307aa01341618265053e042a008c02502ca04cc002853f000e0f8c1ea804d04e2001c01281750082001c012816502660f8c14d82930022143c28882eb12220e4c0134011800a14fc14d804d000e0a4c0ec804703f2089c008802507160d4c1be86d70da213a40358057181e0cca002c007004a059409983e307160f5402680050026019c03e808d053a0a6c149808d044e1c740a2801906a60074025870d0dba242c8258359225e1c041d8407d80ce0a7c0464067826618f413282ab10a1004e0038025002605d2002c007004a05d4002801388ba0102002c505004a15040088165026605d41f183d5009a0b2409781e101fe0012003c04d004a16a40b28175000e004c16980c1003a01f2003c007095200942d48b69002205d41f1804d095e137c3a680670dba1aa40639055019d001e2c7802502ea05942d483e307aa013400382d3180649bc03680130e9a204a003c01d002200940ba85a907c60f5402680c1000e01f485e874d03c202343a690bd0c1200742c781ed05ca204c20282210b6a02bc0df81bd01d901f60128165026605d4164819f0b5202c4004c093013e27d403840078b1e0044012816502ea067c2d483e307160f5402682c300ce188c99a85e706b60784033813b018201f40a080070012002c074809909d20d3c368822501190266468816d077e0b1203ec0c101c61b4427488d10215019e85e88ad03c1015e03583570f05012e8d386cf09d1004e2c78927008e101495b80990a52251a008c011217a009400883d5009a012c0c78013234e309c0984013802200941ea804b031e05840b283e30b52004c0ba819f009a04c41ba890b07e214eca07844f05861bdc2b1932b028e0762025c02507aa16a40088013071601342f68181096a04c436889f0802712bc25493110096053c18781308023009402b80c107c60f54026853f0022370c6c281890269004629f8057004a05d42d483e307160f54026807d018202341a981832696001c008801300ce4adc1b68293053600641ba830880fb14f429f8057018200940b2813302ea16a41f1838b07aa013403e80b12656023438e870100820a7c50886872095))) (q (q (ReplayFast.packedGroup 6 0x848018fe91e1a393c8048065044e08fc1bd8fc702f2167c0164029823e0086064801680371b5c36c806f03661b3c024934306f611dc0a4814d023a12ec2b49048801f163405d4001803600842bb800f046e000401580f704fe09f413c80af1d36001474b82ab00720164743401b80360014014401b80420c6c00d4029804215dc0078237000200ac13f80288057023c06b402980523a5200dc00f004208dc2bb801a800300040078021046e043c08185771d6609e413e827f015e040c00d831906220c6c75081171d89006e06181f68003000413c827f0066045400285b90a7e2542000c27f001e03dc0108237000a00cc02985770556006c6e78de10062035c000893c803715dc1c3802b0f861ddc00d807b00aa395a029c5b91bce3b247668e5d072e02d2019c00f004208dc13f827d04f216e406e402180a6003c07b827d021e3c84029810f0bd6008413e8f1b0556014c087800f04fe09f403b8f130066399a03bc27d00a6043c0818ea480a7003c07b827d04f2014c00280771259014e00780f704fe09f413c85b9000a014c04082ab1c3e02646ef8e151ba63834019c0330efe02aa04cc5b9117e026472a8eb506763ada04cc8ff0ee61dd4838877b015602fa040c0f71f46386475c8e85006608ec47f87450155014e13e8279020a180c15b8f20801f09f413c800f00a600147c98e11083a05d2029c279001e09f40878f14801f09fc007827900a637540878e6a80a709e4007827f000a3a2c20e823925ca014c72c81051cd5003e040827d04f202642bb85b9016a035c007885106320c4418d8ded1c5e38dc0908345215d026613c8081000a023c07a80991d7e04147a540f584fa09e42dc823910a20aa46f14099811e00042dc82790102001407a841d013204146fd40f584fe09f413c92e51bc6037608280c106ba0962040c2790102023c07a408184f209f413f80dd015e03a4384857701ae003c1138061045a0c3c18880811f7a16e41be86c3068a0d440808d9909d103762bb8279028a023c06e80d7061e089c030822d01020df418d83111f760d147ec414584f203d6081810f1d4d02be38380e880ef16e407a405980b224f2010c0210b1e02ea00dca4501ad00362ac801b001a07bc2b381450176076201ec37503661d3485e852d029e00f403b800b1a6e295c0c180ae807b054401e8323065e105a0a8c101086d053e0c690bc8203329c17486a90d4a040200ac5f70125000e00a8002815f02bc001400ba7a2000a004c0030016002204bc0030016025a0a3d257000503c6078800281db000c00580ec828b002c95b402180160082075c003001603aa074c003001603a20a1c00b0bdd038e001800b01c50356001800b01a9050630a800281a3000c00580d0819f000c00580ce827b22bc00140b98172000a09dc38f000504e65f98002826f002c5ae41359372000a099c4f7000504be3f18002825b5064001412b87b2000a050c0030016028203ec00b00fa000a092c9f50005019e001800b00cd018e00580630005048e001800b1241017e005805f0005017602e80028097000c005804a8233000c00592b0821b40dc001410b801617b2083c62f000503fe2dd800281ef197400140f38592000a070c6330005036e32c8002819317f400140bb8016426400140ad8cc2000a049c663000501862de800280af199c001404586c2031a01eca570d3a0cbc1dc40178016024a008c00b1835000e0058435003a024c0388061013e005c04e80f301c2000c00f936d21c5000e064862d086a10c405280030046015c06581270022143c01e8045058206f405d40578016038421a809300c2027c00180ad010601d402b80c508e2036c042400381ee020c0e9800281ef00740388017013a45f444d910922ea018404f80e10812032431d863900a2010c21a84ef00ea26ac8af84a50721000e218800301ee030207ec6e70dc203f2064c123001600740388017013a1aec0498061013e10ec05886e126c20382022c00b04ca0114146406980162382032c23b0181005e034836100c9004e84a92c9086d002e00b80c10026005c005841b0b520b1c2418143014e03042de807701f61e3c43d8665003a02e2023c08d086e0a6c84a83450031005e00e8047028616a4241801701620dcc041809f11e61b8427b80fe808f050c2d48483002e106c1b8801d0162009c04f88f30dc200740568365003e0274064804681ff0d9c04e401786e6005a057c657015d025e32b809681ef043409940f3827204ca078c657081d03b632b842a81d7195c4a240e98cae250a071c657124d036e180813280cb019409940d58cae1282068c6570bb501fe4bd807e817b0dfc05e40cf8cae251a065c8cd00fd02ee48081328173195c05c40ada29201fa050c65720d9021e85d807e80fb195c935406ba25e01fa033c6572669018e32b932a80bf195c997405d8cae411202bd1e700fd012e32b92fa807f494c03f403d8dee01fa01bc1a300fd00d61df807e80470f1403f40138026008a017cfe90e023fb2011c00b08ca106c24985a9026601dc2de82c91c66032c05880f30daa38e2009c013019602c2009c5a9002609bc161822708360f0437e89368027089c009800b08ca02ec20d827b0b520f040688087057e017c0318253004619c4221402382660b242de8d9b1fc23f9408386cd09d1) (ReplayFast.packedGroup 6 0x1d8c0bc80450139004e00b808509de05bc0098ba710622794832401985ca0002009c017010a0fa427a813d02f20332008c07f0139003e00b843b0a4604940778146801b013c003c6fd0003001c0588001001a003c06380170192004436d800c801f003436d80010162005c064800d001e095406083750106034c0398e4f07820022007c00d000202c400386db005e004c06380170192003a009c00d0db600040588007002e0324008d01106360c747d683f91e19003e36d8dc90da60dcc1b080c128463f1c114822f1f5a0224727400d800a0034008800f0181004600880010162005c064801310d2021400d8009803a05d40cf80f30011004e06382270022000405880170192001c0099007062a0c747f98f07024201249a281490aaa0da499d4013800e02c40008027018e089c0088013010a13149a28555024e0082009c061018e089c00b80c909621a5c80886d10026393411d82331fce3f1413a808b05360732009cdc7018e4a147858179030a0e542744011800202c400b80c9000e0044060800d0962004c06386971f56401c11c83191c9a4a1478540138002005c05880c900220304006801b002603cc00c401b80c23e22009c361013a0dd404180b1003a01c43708411013e04cc0ba400d800e0032008c007001a003e00080b1002e032400384b1004a12c41bd8373029a020c5a180c68003000406a85dd0b220464026828304fa0a1c0f5801b0022019c0588007008601440148025010a03049a286950d261a5c0078131018e18440418203063e0d8403080ff002613b42a787f901463ecc11982bf018a0d8c8c8801e8053000402680071c4d003e00b804d09621a5c01280c7026203041b0831f010603cc04e815702ea01841f48b3b1d223f349618ff0800300140078001003a104405c400f801e000400885f70162001c021805100520304079805710de2794713801d010a01c434a86930d2e041c07080c710860d843fa809d22fa028a014c0b10022001c7138025810a0dcc34b80c6801f003c063800106e6030403080f7003202c2010c30f000e009c04284c521e600fc09483432675000600280110bee02c4003800100520094063400181a6001c0588011004209fc071858f004a031c2fb8001005300a41b980c101e6018400cc01d003100a61b0809d003a01c435d812a8003009406385f7000202b443c881502620dcc041817508220304097809e804b1a5c00640218042003e05880110d2e001c0074021818e006c03380b1004204642c78029002e148c00b828906e60dd41b080c1010600ac96488d1212a10dc012807900c2027c7258d2d0da211ea015c1090c0500a614480a70bee001c014802d103a00aa016c0170162148c01640218162005c2918289014e17dc0038021005200ac40e802d914e10ec0cf809e805721c404980f305b900a6014881d10e202b403082dc8053005c3478457010a0f9c713402181a202c40038021002e148c012809f051202dc05980d905820e94014881b13ca4f3407c4029802e01a414480a70bee1a3c45380850872037c09f84c4804b10ec8fe8863114d008605880170a46006c03383bd013e10ec00288a71036209489c80c506e60d8400982be803701f400d805f024601b200dc07d0bca17ac2b3858500ce02c400d80f10db60ecc01082c700310086033807d0bd617942b385850db60ecc2ee80110162001c07183f9009a1314042804300a201c434a869303720ed41f080e10c5602444cf401b84a209541444011802e007400380110036031c1b080b10a4617dc04e80710d761b840a187030172224c00288391c4e02143a4819e803717dc0588007061e0094041801d00e21b841d6808524ca14a401b80ce802302c429185f7003a0da41ba81310162009c038809d0ffa02a4043801e801f0014006ce270109001e003832d06c20dcc36b86d90d9e003c00680b10182023477e806700421c72006c00f000e0cb41b986d70db21b3c1ba800d007610b4084400d81d2044407482c701621ab41ba83c1001a00440258019833e0022008c0e90d5a076404b829904d215bc1ca85b6801f001c35686af065a0d841b986d70db20dd46c2800f002203046e18d85046e08b40308d9f1b2a004c1228067012d003e6e18d3704720302003c00700361b5c05880c7001e0a0402f8018801f031c0588029000e006c36c86d7005a19cc007803102820c6418980170056032480e8ff4806300c4058402d800e00b2018c0d3054a005c06483ca805b001497c402b9f523ebc06d8fac805300a436b800702361b3c0638f9d234e04da014c6d7000e046c339800f0162031c00cc01701923eb418c8f0c800f006c16986d70db2006c4de80070d56163408580b101824a14014808d0526011a003c0c70dae1b6400d89bd0056046401680c10532001c020808d022e0062016c2d3003500ae00d82d30dae1b6401580bb003626f405880c1002e03247d6871d0622045c7fa402b803606cc36b86910ab60ecc16982c70162030400b80c90a4601c400486e10e06224443a805700c2067a00dc01b0b1a02ec015884100d900ae00d800500c64f3c97c80e90036163403193cf08e612ec075804901420dec23b401b8db21b5c00d82910162031c0108fe91f5a402418c8311046e3c347fa809b0181006e36c86d70236006c05880c7009a)) (q (ReplayFast.packedGroup 4 0x4f6400980c080131c5c006816f00120054007801103c20d9c00c80ca8023005c005809f001a075c0898175003e04ec09681270021003e00a800d0a7a002c04f87170172029428786df0a2e0174769800f03ae05d400f81330276027401a805a801f005c36f8139103603b4007817705a602c403782e30b8d005600b800d0a7a002c04f871701720304009850f0dbe145c02e8139101a1e14437812f02ea03940398093000a03ec22890048013005c005809f001a05bc38b86c1002a030400986df0a2e4f6409c880d025e05d4004832f03c202c404a91a312a602f200ac0170d8205bc2e683670dba0dcc000809d0d221a9c0638157010a23ac5b14013802e002c04f801302ea04348bb812e8027005c006853d0016027c38b80b902de078407680f301fa002409c80b110de0054388400b801a05bc009853f0a7a10440cf81e109de039c005847f0892144c28a842f013a006c00e80c1123a032a00ec6c10b9a091a00dc0a50b5a0002005c00d02de07840738413002e00340b781e109ca0074271807509de006c1b380c10782002c00280f11c8a0c9c1f480848037027400d891d01810076011806a803705bc38b801986e602f2009c0170c5a0294006816f0822067c23c847d03c213bc07e8019010a128c009880d101e27942e2906509ea) (q (ReplayFast.packedGroup 2 0x20c0a58001000a0dec01e80c080071c5c00580b9013e000c00080170a5a101c5b088270b8a02943a682e5010a00242fb870d12661a444fc80c68013005c2038b61104a21bc056851d0b720402001c00d0a7e005c38b800b0172027c006816f00120314082813503c220ac07e81bd113a1c6c00186b906ce) (ReplayFast.packedGroup 0 0x1f2001c05890bd0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29407 : (runProg 6 (evenMask 217) (s29407,get4 s29407 0) p29407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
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
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h64 h78 h87 h92 h104 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29407 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,Z7823,(R u1 Z8 1)⟩,⟨Z922,Z4832,Z922,Z922⟩,⟨Z1780,(R Z5443 u22 22),Z1780,Z1780⟩,⟨(R Z2757 u22 22),(R Z6772 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z185,Z3848,Z185,Z185⟩,⟨Z1133,Z4990,Z1133,Z1133⟩,⟨(R u104 Z2076 104),Z5639,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2888,Z6939,Z2888,Z2888⟩⟩,⟨⟨Z384,(R Z4183 u78 78),Z384,Z384⟩,⟨Z1293,(R Z5120 u78 78),Z1293,Z1293⟩,⟨(R u45 Z2311 45),Z5790,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u30 Z3176 30),(R Z7271 u64 64),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4563 u32 32),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u30 Z1467 30),Z5252,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u49 Z2531 49),Z6338,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3378,(R (R Z7397 u16 16) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z980 87),(R Z4866 u32 32),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1859 u40 40),(R (R Z5465 u22 22) u32 32),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2780,Z6798,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1182 87),(R Z5014 u32 32),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u104 Z2098 104),Z5681,(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R u124 Z2976 124),Z7051,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4252,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1336 92),(R Z5144 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2336 45),Z5970,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3236 u64 64),(R Z7304 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4626,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R u30 (R Z1540 u22 22) 30) u32 32),Z5292,(R (R u30 (R Z1540 u22 22) 30) u32 32),(R (R u30 (R Z1540 u22 22) 30) u32 32)⟩,⟨(R u49 Z2587 49),Z6502,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3437,(R Z7467 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R Z4913 u78 78),Z1018,Z1018⟩,⟨Z1913,(R Z5493 u22 22),Z1913,Z1913⟩,⟨Z2818,(R Z6862 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R Z297 u78 78),(R Z4052 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1198 87),(R (R Z5063 u32 32) u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2203 u108 108),Z5723,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7113,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z499,(R Z4432 u32 32),Z499,Z499⟩,⟨(R Z1385 u28 28),(R Z5176 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u112 (R (R Z2484 u108 108) u111 111) 112),Z6114,(R u112 (R (R Z2484 u108 108) u111 111) 112),(R u112 (R (R Z2484 u108 108) u111 111) 112)⟩,⟨(R u124 (R u112 Z3296 112) 124),(R Z7327 u16 16),(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩,⟨⟨Z758,Z4745,Z758,Z758⟩,⟨Z1610,Z5351,Z1610,Z1610⟩,⟨Z2651,Z6682,Z2651,Z2651⟩,⟨Z3493,Z7558,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4953 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u104 Z1982 104),Z5602,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6901 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4142 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1236 87),(R (R Z5089 u22 22) u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2234 107),(R Z5760 u32 32),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3108 45),(R Z7184 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4514 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5212 u22 22) u32 32),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u113 Z2514 113),Z6226,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3318,(R Z7372 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R Z824 u78 78),(R Z4774 u32 32),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5380 u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2688 49),Z6734,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3550,Z7678,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R Z7845 u64 64),(R u65 Z20 65)⟩,⟨Z931,Z4843,Z931,Z931⟩,⟨(R u43 Z1789 43),(R Z5447 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2764,(R Z6777 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨(R Z1142 u94 94),Z4998,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z2082 104),(R Z5653 u32 32),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u113 Z2928 113),Z6974,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4206,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1304,(R Z5127 u78 78),Z1304,Z1304⟩,⟨(R u109 Z2316 109),Z5817,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3201,(R Z7286 u64 64),Z3201,Z3201⟩⟩,⟨⟨(R u92 Z603 92),(R Z4573 u32 32),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u30 Z1473 30),Z5262,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u113 Z2551 113),Z6370,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3394,Z7406,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,Z4883,Z990,Z990⟩,⟨(R u104 Z1864 104),(R (R Z5471 u22 22) u32 32),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2784,(R Z6805 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z262,Z3984,Z262,Z262⟩,⟨(R u87 Z1186 87),(R Z5020 u32 32),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5694,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2985 124),(R Z7057 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z459,Z4280,Z459,Z459⟩,⟨Z1343,(R (R Z5149 u32 32) u78 78),Z1343,Z1343⟩,⟨(R u112 (R u109 Z2356 109) 112),Z5998,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3246,(R Z7308 u16 16),Z3246,Z3246⟩⟩,⟨⟨(R u30 Z679 30),Z4648,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1585,(R Z5314 u22 22),Z1585,Z1585⟩,⟨(R u113 Z2604 113),Z6522,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3454,(R Z7482 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1023 92),(R Z4919 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u109 Z1930 109),(R Z5504 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2827,Z6876,Z2827,Z2827⟩⟩,⟨⟨Z309,Z4080,Z309,Z309⟩,⟨Z1220,(R Z5072 u78 78),Z1220,Z1220⟩,⟨(R u43 Z2212 43),Z5737,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3044 107),Z7155,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z506 u78 78),Z4448,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1390 92),(R Z5188 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u49 Z2496 49),Z6150,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u112 Z3300 112),(R Z7335 u16 16),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R Z774 u111 111),(R Z4755 u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1614,(R Z5363 u32 32),Z1614,Z1614⟩,⟨(R u124 Z2659 124),(R Z6698 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3500,(R Z7587 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1072 87),(R Z4957 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1994,(R Z5608 u32 32),Z1994,Z1994⟩,⟨Z2867,(R Z6918 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z348,(R (R Z4149 u32 32) u78 78),Z348,Z348⟩,⟨Z1247,(R (R Z5093 u22 22) u78 78),Z1247,Z1247⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R Z5766 u32 32),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨(R u109 Z3134 109),Z7191,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z557 107),Z4524,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5216 u22 22),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u113 Z2518 113),(R Z6242 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,(R (R Z7376 u16 16) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4791,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,Z5404,Z1742,Z1742⟩,⟨(R u113 Z2713 113),(R Z6747 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3559,(R Z7684 u64 64),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R Z7851 u64 64),(R u65 Z24 65)⟩,⟨Z936,Z4853,Z936,Z936⟩,⟨(R u107 Z1818 107),(R (R Z5454 u22 22) u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2771,Z6781,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z200 1),Z3877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1147 u94 94),Z5004,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 Z2088 104),(R Z5664 u32 32),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2946,Z7017,Z2946,Z2946⟩⟩,⟨⟨(R u104 Z398 104),(R Z4216 u32 32),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u30 Z1312 30),(R Z5134 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 Z2324 109),Z5839,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3208 u94 94),(R Z7292 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z618,(R Z4584 u32 32),Z618,Z618⟩,⟨(R Z1515 u94 94),(R Z5269 u32 32),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2555 113),Z6390,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3403,(R Z7422 u64 64),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,(R Z4904 u78 78),Z996,Z996⟩,⟨(R u104 Z1876 104),(R Z5479 u22 22),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2790,Z6821,Z2790,Z2790⟩⟩,⟨⟨(R Z273 u22 22),Z4008,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1190 87),Z5043,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2155,(R Z5708 u32 32),Z2155,Z2155⟩,⟨Z2989,(R Z7065 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z475,(R Z4344 u22 22),Z475,Z475⟩,⟨Z1353,(R (R Z5155 u32 32) u78 78),Z1353,Z1353⟩,⟨(R u109 Z2361 109),Z6018,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3261 u111 111),(R Z7315 u16 16),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z746 u16 16),Z4680,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1601,(R Z5321 u22 22),Z1601,Z1601⟩,⟨(R u113 Z2614 113),Z6618,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R Z7488 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,⟨(R u92 Z1030 92),Z4926,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1962,Z5592,Z1962,Z1962⟩,⟨(R u87 Z2832 87),(R Z6883 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z326 u23 23),Z4092,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),(R Z5077 u78 78),(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨(R u43 Z2217 43),Z5748,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7169 u64 64),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4474 u32 32),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1394 92),Z5195,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u113 Z2506 113),Z6174,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u112 Z3304 112),(R Z7340 u16 16),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z809,(R Z4760 u78 78),Z809,Z809⟩,⟨Z1621,Z5369,Z1621,Z1621⟩,⟨(R u124 Z2668 124),(R Z6715 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3519,(R Z7629 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z146,Z3827,Z146,Z146⟩,⟨(R u87 Z1083 87),(R Z4962 u22 22),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z2018 u40 40),(R Z5613 u32 32),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u104 Z2874 104),(R Z6925 u16 16),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z359,(R Z4156 u78 78),Z359,Z359⟩,⟨Z1275,(R (R Z5098 u22 22) u78 78),Z1275,Z1275⟩,⟨(R u45 Z2299 45),(R Z5772 u32 32),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3143 109),(R Z7214 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4548,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1453 92),Z5235,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u49 Z2523 49),(R (R Z6290 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3339,(R (R Z7382 u16 16) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4802 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R (R Z5433 u22 22) u32 32),Z1756,Z1756⟩,⟨(R u113 Z2720 113),Z6761,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3578,Z7713,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z967 87),(R Z4860 u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1833,(R Z5460 u22 22),Z1833,Z1833⟩,⟨Z2776,Z6790,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1178 87),Z5010,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u112 (R u104 Z2092 104) 112),(R Z5670 u32 32),(R u112 (R u104 Z2092 104) 112),(R u112 (R u104 Z2092 104) 112)⟩,⟨(R Z2968 u60 60),(R Z7033 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4232,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1324 30),(R Z5139 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R (R u109 Z2328 109) u111 111),Z5859,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3224,(R Z7299 u16 16),Z3224,Z3224⟩⟩,⟨⟨(R u45 Z628 45),Z4600,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1525 30),(R Z5275 u32 32),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2574,Z6450,Z2574,Z2574⟩,⟨Z3432,Z7436,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,(R Z4909 u78 78),Z1005,Z1005⟩,⟨Z1890,(R Z5486 u22 22),Z1890,Z1890⟩,⟨Z2801,(R Z6828 u64 64),Z2801,Z2801⟩⟩,⟨⟨Z289,Z4020,Z289,Z289⟩,⟨(R u87 Z1194 87),(R (R Z5058 u22 22) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2178,(R Z5713 u32 32),Z2178,Z2178⟩,⟨Z2999,Z7079,Z2999,Z2999⟩⟩,⟨⟨Z484,(R Z4368 u22 22),Z484,Z484⟩,⟨(R Z1381 u28 28),(R Z5164 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3292,(R (R Z7319 u16 16) u64 64),Z3292,Z3292⟩⟩,⟨⟨Z750,Z4720,Z750,Z750⟩,⟨(R u87 Z1606 87),Z5341,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2628,Z6646,Z2628,Z2628⟩,⟨Z3467,Z7507,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1038,Z4939,Z1038,Z1038⟩,⟨(R Z1967 u40 40),(R Z5598 u32 32),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2841,Z6889,Z2841,Z2841⟩⟩,⟨⟨(R u87 Z336 87),Z4116,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1231 87),(R Z5082 u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2224 43),(R Z5754 u32 32),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7176 u16 16),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4492,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1401,Z5202,Z1401,Z1401⟩,⟨(R u113 Z2510 113),Z6206,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u124 Z3308 124),(R Z7348 u16 16),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u112 Z813 112),(R Z4767 u78 78),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u92 Z1670 92),(R Z5374 u32 32),(R u92 Z1670 92),(R u92 Z1670 92)⟩,⟨(R u124 Z2674 124),Z6724,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3525,Z7641,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z161,Z3831,Z161,Z161⟩,⟨Z1125,Z4980,Z1125,Z1125⟩,⟨(R u104 Z2025 104),Z5626,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R u104 Z2880 104),(R Z6930 u16 16),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4166 u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1284,(R Z5116 u78 78),Z1284,Z1284⟩,⟨(R u45 Z2307 45),(R Z5778 u32 32),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3151 109),(R Z7237 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4558 u32 32),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5241,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u49 Z2527 49),Z6318,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3372,(R (R Z7391 u16 16) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z906 u22 22),(R Z4811 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1774,(R Z5437 u22 22),Z1774,Z1774⟩,⟨Z2737,(R Z6766 u16 16),Z2737,Z2737⟩,⟨Z3602,(R Z7811 u64 64),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R Z7829 u64 64),(R u1 Z9 1)⟩,⟨Z926,Z4836,Z926,Z926⟩,⟨Z1781,(R (R Z5444 u22 22) u32 32),Z1781,Z1781⟩,⟨(R Z2759 u22 22),(R Z6774 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z188,Z3854,Z188,Z188⟩,⟨Z1134,Z4991,Z1134,Z1134⟩,⟨(R u112 (R u104 Z2077 104) 112),Z5641,(R u112 (R u104 Z2077 104) 112),(R u112 (R u104 Z2077 104) 112)⟩,⟨Z2893,Z6941,Z2893,Z2893⟩⟩,⟨⟨(R u104 Z386 104),(R Z4184 u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1299,(R Z5123 u78 78),Z1299,Z1299⟩,⟨(R u45 Z2312 45),Z5803,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3179 u64 64),Z7276,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4564 u32 32),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u30 Z1468 30),Z5254,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u49 Z2532 49),Z6342,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3388,Z7398,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z981 87),(R Z4867 u32 32),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1860 u40 40),(R (R Z5466 u22 22) u32 32),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2781,Z6801,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3976,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1183 87),(R Z5015 u32 32),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5683,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2978,(R Z7052 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4264,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1337 92),(R Z5146 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2337 45),Z5974,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,(R Z7305 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u109 Z663 109),Z4628,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u32 32),Z5299,(R (R u30 (R Z1541 u22 22) 30) u32 32),(R (R u30 (R Z1541 u22 22) 30) u32 32)⟩,⟨(R u49 Z2588 49),Z6506,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3439,Z7471,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R Z4914 u78 78),Z1019,Z1019⟩,⟨(R u109 Z1918 109),(R Z5495 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u87 Z2820 87),Z6865,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z299 u78 78),Z4056,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1199 87),(R Z5067 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2204 u108 108),Z5730,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7117 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z500,Z4436,Z500,Z500⟩,⟨(R u92 Z1387 92),(R Z5179 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u49 Z2490 49),Z6126,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 Z3297 124),(R Z7329 u16 16),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z767,(R Z4751 u78 78),Z767,Z767⟩,⟨Z1611,Z5352,Z1611,Z1611⟩,⟨(R Z2652 u60 60),(R Z6686 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3495,(R Z7560 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1068 u23 23),(R Z4954 u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u104 Z1983 104),Z5604,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6906,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z344,(R Z4144 u78 78),Z344,Z344⟩,⟨Z1239,(R (R Z5090 u22 22) u78 78),Z1239,Z1239⟩,⟨(R u107 Z2238 107),(R Z5761 u32 32),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3115 45),(R Z7185 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4515 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 (R u92 Z1446 92) 124),(R Z5213 u22 22),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u113 Z2515 113),(R Z6230 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,(R Z7373 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4778,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5381 u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2694 49),Z6736,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3551,Z7680,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7847 u64 64),(R u65 Z21 65)⟩,⟨Z932,Z4845,Z932,Z932⟩,⟨(R u43 Z1801 43),(R Z5448 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2768,(R (R Z6778 u16 16) u64 64),Z2768,Z2768⟩⟩,⟨⟨Z192,Z3873,Z192,Z192⟩,⟨(R Z1143 u94 94),Z5000,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u112 (R u104 Z2083 104) 112),Z5659,(R u112 (R u104 Z2083 104) 112),(R u112 (R u104 Z2083 104) 112)⟩,⟨(R u113 Z2934 113),Z6975,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4208,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1305,(R (R Z5128 u32 32) u78 78),Z1305,Z1305⟩,⟨(R u109 Z2317 109),Z5824,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3205,Z7288,Z3205,Z3205⟩⟩,⟨⟨(R u92 Z605 92),(R Z4574 u32 32),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1503,Z5266,Z1503,Z1503⟩,⟨(R u113 Z2552 113),Z6374,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3395,Z7408,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,Z4890,Z992,Z992⟩,⟨Z1867,(R (R Z5472 u22 22) u32 32),Z1867,Z1867⟩,⟨Z2786,Z6811,Z2786,Z2786⟩⟩,⟨⟨(R Z268 u22 22),Z3988,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u87 Z1187 87),Z5023,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5696,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2986 124),(R Z7060 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z466,(R Z4318 u22 22),Z466,Z466⟩,⟨(R u92 Z1347 92),(R (R Z5150 u32 32) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6002,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨Z3248,(R Z7309 u16 16),Z3248,Z3248⟩⟩,⟨⟨(R u30 Z688 30),Z4652,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1588,(R Z5315 u22 22),Z1588,Z1588⟩,⟨(R u113 Z2605 113),Z6526,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3455,Z7484,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1024 92),(R Z4920 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1939,(R Z5508 u22 22),Z1939,Z1939⟩,⟨(R u87 Z2828 87),(R Z6877 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z315,(R Z4082 u32 32),Z315,Z315⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R Z5073 u22 22) u78 78),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨(R u43 Z2213 43),Z5739,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),(R Z7157 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4456,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1391 92),(R Z5189 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u49 Z2499 49),Z6154,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u124 Z3301 124),(R Z7336 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4756 u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u87 Z1615 87),Z5364,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u124 Z2662 124),Z6702,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3501,(R Z7611 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,(R Z4958 u22 22),Z1076,Z1076⟩,⟨Z1996,(R Z5609 u32 32),Z1996,Z1996⟩,⟨(R u104 Z2869 104),(R Z6920 u16 16),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z353,(R (R Z4150 u32 32) u78 78),Z353,Z353⟩,⟨Z1253,(R (R Z5094 u22 22) u78 78),Z1253,Z1253⟩,⟨(R u43 Z2244 43),(R Z5767 u32 32),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3137 109),Z7194,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z558 107),Z4528,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1450 92),(R Z5218 u22 22),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u113 Z2519 113),(R Z6246 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3326,(R Z7378 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4793,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1743,Z5407,Z1743,Z1743⟩,⟨(R u113 Z2714 113),(R Z6748 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3560,(R Z7686 u64 64),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R Z7852 u64 64),(R u65 Z25 65)⟩,⟨(R Z958 u23 23),Z4857,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1827 107),(R Z5456 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2773,Z6785,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),Z3878,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1175 87),Z5005,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u112 (R u104 Z2089 104) 112),(R Z5665 u32 32),(R u112 (R u104 Z2089 104) 112),(R u112 (R u104 Z2089 104) 112)⟩,⟨Z2952,Z7018,Z2952,Z2952⟩⟩,⟨⟨(R u104 Z399 104),Z4220,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u30 Z1313 30),(R Z5136 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 Z2325 109),Z5841,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3209 u94 94),(R Z7293 u16 16),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4586 u32 32),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1516 u94 94),(R Z5270 u32 32),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2556 113),Z6394,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3415,Z7427,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,(R Z4905 u78 78),Z999,Z999⟩,⟨Z1879,(R Z5480 u22 22),Z1879,Z1879⟩,⟨Z2792,Z6824,Z2792,Z2792⟩⟩,⟨⟨Z276,(R Z4010 u32 32),Z276,Z276⟩,⟨(R u87 Z1191 87),Z5045,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2175,(R Z5709 u32 32),Z2175,Z2175⟩,⟨Z2990,(R (R Z7067 u16 16) u64 64),Z2990,Z2990⟩⟩,⟨⟨Z477,(R Z4356 u22 22),Z477,Z477⟩,⟨(R Z1358 u94 94),(R (R Z5156 u32 32) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2363 109),Z6022,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3262 u111 111),(R Z7316 u16 16),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z747 u16 16),Z4688,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1602,(R Z5325 u22 22),Z1602,Z1602⟩,⟨(R u113 Z2616 113),Z6634,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,Z7489,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R Z4927 u32 32),Z1031,Z1031⟩,⟨(R Z1964 u40 40),Z5594,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u87 Z2833 87),(R Z6885 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z329 87),Z4096,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1228 87),(R (R Z5078 u32 32) u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2219 43),Z5749,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7171 u64 64),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z512,(R Z4476 u32 32),Z512,Z512⟩,⟨(R u92 Z1395 92),Z5196,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u113 Z2507 113),Z6178,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3305,(R Z7341 u16 16),Z3305,Z3305⟩⟩,⟨⟨(R u112 Z810 112),(R Z4762 u78 78),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u92 Z1656 92),Z5371,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u124 Z2669 124),Z6716,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3521,(R Z7631 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3828,Z158,Z158⟩,⟨Z1093,(R Z4964 u22 22),Z1093,Z1093⟩,⟨(R Z2020 u40 40),(R Z5615 u32 32),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u104 Z2876 104),(R Z6927 u16 16),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z365,(R Z4160 u78 78),Z365,Z365⟩,⟨Z1276,(R (R Z5100 u22 22) u78 78),Z1276,Z1276⟩,⟨(R u45 Z2301 45),(R Z5773 u32 32),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3145 109),(R Z7226 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4552,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5236,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u49 Z2524 49),Z6294,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R Z7388 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z883,(R (R Z4803 u22 22) u32 32),Z883,Z883⟩,⟨Z1768,(R Z5434 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2725 113),(R Z6763 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3579,Z7723,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z968 87),(R Z4861 u32 32),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1837,(R Z5462 u22 22),Z1837,Z1837⟩,⟨Z2777,(R Z6792 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1179 87),Z5011,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u112 (R u104 Z2093 104) 112),(R Z5671 u32 32),(R u112 (R u104 Z2093 104) 112),(R u112 (R u104 Z2093 104) 112)⟩,⟨Z2971,(R Z7035 u64 64),Z2971,Z2971⟩⟩,⟨⟨Z429,Z4240,Z429,Z429⟩,⟨(R u30 Z1325 30),(R Z5140 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2329,Z5862,Z2329,Z2329⟩,⟨(R Z3232 u64 64),(R Z7300 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4608,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1526 30),(R Z5276 u32 32),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2575,Z6474,Z2575,Z2575⟩,⟨Z3433,Z7442,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R Z4910 u78 78),Z1008,Z1008⟩,⟨(R u45 Z1892 45),(R Z5487 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2804,(R Z6838 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z292,Z4036,Z292,Z292⟩,⟨(R u87 Z1195 87),(R Z5060 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2200,(R Z5715 u32 32),Z2200,Z2200⟩,⟨(R u43 Z3018 43),(R Z7081 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z488,Z4426,Z488,Z488⟩,⟨(R Z1382 u28 28),(R Z5166 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u112 (R u104 Z2475 104) 112),(R Z6098 u64 64),(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨(R u112 Z3293 112),(R Z7320 u16 16),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z753,Z4732,Z753,Z753⟩,⟨(R u87 Z1607 87),(R Z5342 u32 32),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2635,(R Z6650 u64 64),Z2635,Z2635⟩,⟨Z3488,Z7510,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,Z4941,Z1042,Z1042⟩,⟨(R Z1969 u40 40),Z5599,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2844,Z6893,Z2844,Z2844⟩⟩,⟨⟨(R u87 Z340 87),Z4120,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1233 87),(R Z5084 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2225 43),(R Z5755 u32 32),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7177 u16 16),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4508,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1412,(R Z5209 u22 22),Z1412,Z1412⟩,⟨(R u113 Z2511 113),Z6214,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 (R u112 Z3309 112) 124),(R Z7349 u16 16),(R u124 (R u112 Z3309 112) 124),(R u124 (R u112 Z3309 112) 124)⟩⟩,⟨⟨(R u112 Z821 112),(R Z4769 u22 22),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R Z1675 u94 94),(R Z5375 u32 32),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2677,(R Z6730 u64 64),Z2677,Z2677⟩,⟨Z3545,(R Z7666 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,Z3832,Z164,Z164⟩,⟨Z1127,(R Z4981 u32 32),Z1127,Z1127⟩,⟨(R u104 Z2028 104),Z5630,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R u104 Z2883 104),(R (R Z6931 u16 16) u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4167 u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1286,(R (R Z5117 u32 32) u78 78),Z1286,Z1286⟩,⟨(R u45 Z2308 45),(R Z5784 u32 32),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3153,Z7240,Z3153,Z3153⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4560 u32 32),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1459 92) 124),Z5245,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u49 Z2528 49),Z6322,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3373,(R Z7392 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z908 u22 22),(R Z4812 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1775,(R Z5439 u22 22),Z1775,Z1775⟩,⟨Z2746,(R Z6767 u16 16),Z2746,Z2746⟩,⟨Z3603,(R Z7814 u64 64),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7831 u64 64),(R u1 Z18 1)⟩,⟨Z927,Z4838,Z927,Z927⟩,⟨Z1782,(R Z5445 u22 22),Z1782,Z1782⟩,⟨(R Z2760 u22 22),(R Z6775 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z189,Z3861,Z189,Z189⟩,⟨Z1137,(R Z4992 u32 32),Z1137,Z1137⟩,⟨(R u104 Z2078 104),Z5642,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u49 Z2902 49),Z6943,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u104 Z388 104),(R Z4188 u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1301,(R Z5125 u78 78),Z1301,Z1301⟩,⟨(R u109 Z2314 109),Z5805,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3189,(R Z7277 u64 64),Z3189,Z3189⟩⟩,⟨⟨(R u92 Z599 92),(R Z4566 u32 32),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u30 Z1471 30),(R Z5258 u32 32),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u113 Z2549 113),(R Z6346 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3392,Z7399,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨Z986,Z4870,Z986,Z986⟩,⟨(R Z1862 u40 40),(R (R Z5467 u22 22) u32 32),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2782,Z6802,Z2782,Z2782⟩⟩,⟨⟨Z244,(R Z3978 u78 78),Z244,Z244⟩,⟨(R u87 Z1184 87),(R Z5017 u32 32),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5687,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z2983 124),(R Z7053 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4274 u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R Z5147 u78 78),Z1341,Z1341⟩,⟨(R u45 Z2338 45),Z5982,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3239,(R (R Z7306 u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u109 Z664 109),Z4636,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,Z5301,Z1572,Z1572⟩,⟨(R u113 Z2602 113),Z6514,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,(R Z7473 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,(R Z4915 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1924 109),(R Z5497 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u87 Z2822 87),(R Z6868 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z300,Z4072,Z300,Z300⟩,⟨(R u87 Z1200 87),(R Z5069 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2205 u108 108),Z5732,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u107 Z3037 107),Z7126,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z501,Z4440,Z501,Z501⟩,⟨(R u92 Z1388 92),(R Z5181 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u49 Z2491 49),Z6138,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u112 Z3298 112),(R (R Z7331 u16 16) u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4752 u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u87 Z1612 87),(R Z5353 u32 32),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2653 u60 60),Z6690,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3496,Z7562,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1070 87),(R Z4955 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u104 Z1985 104),Z5606,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6916 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4146 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1241,(R (R Z5091 u22 22) u78 78),Z1241,Z1241⟩,⟨(R u107 Z2239 107),(R Z5762 u32 32),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3117 45),(R Z7186 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4516 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1447 92),(R Z5214 u22 22),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u113 Z2516 113),(R Z6234 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,(R Z7374 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4784 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5384,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2708 113),Z6740,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3553,(R Z7681 u64 64),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R Z7848 u64 64),(R u65 Z22 65)⟩,⟨Z933,Z4848,Z933,Z933⟩,⟨(R u43 Z1802 43),(R Z5450 u22 22),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2769,Z6779,Z2769,Z2769⟩⟩,⟨⟨Z193,Z3874,Z193,Z193⟩,⟨(R Z1145 u94 94),(R Z5002 u32 32),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u112 (R u104 Z2084 104) 112),Z5661,(R u112 (R u104 Z2084 104) 112),(R u112 (R u104 Z2084 104) 112)⟩,⟨(R u113 Z2937 113),Z6978,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u104 Z395 104),Z4212,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1306,(R Z5129 u78 78),Z1306,Z1306⟩,⟨(R u109 Z2322 109),Z5826,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3206 u94 94),(R Z7289 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4576 u32 32),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1513 u94 94),Z5267,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2553 113),Z6382,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3397,(R Z7410 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,Z4892,Z993,Z993⟩,⟨(R u104 Z1870 104),(R Z5475 u22 22),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2787,Z6813,Z2787,Z2787⟩⟩,⟨⟨(R Z270 u22 22),Z4000,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1188 87),Z5030,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5703,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2987 124),(R Z7063 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z471,(R (R Z4332 u22 22) u32 32),Z471,Z471⟩,⟨(R u92 Z1348 92),(R (R Z5151 u32 32) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6010,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨(R Z3258 u111 111),(R Z7312 u16 16),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z693 u16 16),Z4668,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1591,(R Z5316 u22 22),Z1591,Z1591⟩,⟨(R u113 Z2612 113),Z6610,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3458,(R Z7485 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,(R Z4922 u22 22),Z1025,Z1025⟩,⟨Z1943,Z5587,Z1943,Z1943⟩,⟨Z2830,Z6879,Z2830,Z2830⟩⟩,⟨⟨Z318,(R Z4084 u32 32),Z318,Z318⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R Z5075 u78 78),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨(R u43 Z2214 43),Z5741,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3079 124),Z7164,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4468,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1392 92),(R Z5192 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u49 Z2503 49),Z6162,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u124 (R u112 Z3302 112) 124),(R Z7338 u16 16),(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4757 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u87 Z1616 87),Z5365,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u124 Z2663 124),(R Z6706 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3510,Z7613,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,(R Z4959 u22 22),Z1077,Z1077⟩,⟨Z2008,(R Z5610 u32 32),Z2008,Z2008⟩,⟨Z2870,(R Z6921 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z354,(R (R Z4151 u32 32) u78 78),Z354,Z354⟩,⟨Z1254,(R (R Z5095 u22 22) u78 78),Z1254,Z1254⟩,⟨(R u43 Z2246 43),(R Z5768 u32 32),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3139 109),Z7200,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z559,Z4532,Z559,Z559⟩,⟨(R u92 Z1451 92),(R Z5220 u22 22),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u113 Z2520 113),(R Z6250 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3328,(R Z7379 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4800 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z5431 u22 22),Z1754,Z1754⟩,⟨(R u113 Z2718 113),Z6752,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3572,(R Z7687 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z959 u23 23),Z4858,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),(R Z5457 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2774,Z6786,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1176 87),Z5006,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u112 (R u104 Z2090 104) 112),(R Z5666 u32 32),(R u112 (R u104 Z2090 104) 112),(R u112 (R u104 Z2090 104) 112)⟩,⟨Z2963,Z7020,Z2963,Z2963⟩⟩,⟨⟨Z400,Z4224,Z400,Z400⟩,⟨(R u30 Z1314 30),(R Z5137 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 Z2326 109),Z5842,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3210 u94 94),(R Z7295 u16 16),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4588 u32 32),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1517 u94 94),(R Z5271 u32 32),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2557 113),(R Z6398 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3417,Z7429,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,(R (R Z4906 u22 22) u78 78),Z1001,Z1001⟩,⟨(R u104 Z1882 104),(R Z5481 u22 22),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2793,Z6825,Z2793,Z2793⟩⟩,⟨⟨Z283,(R Z4012 u32 32),Z283,Z283⟩,⟨(R u87 Z1192 87),Z5046,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2176,(R Z5710 u32 32),Z2176,Z2176⟩,⟨Z2991,Z7068,Z2991,Z2991⟩⟩,⟨⟨Z478,(R Z4364 u22 22),Z478,Z478⟩,⟨Z1360,(R Z5159 u78 78),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6025 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3263 u111 111),(R Z7317 u16 16),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z748 u16 16),Z4692,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1604,(R Z5326 u22 22),Z1604,Z1604⟩,⟨(R u113 Z2617 113),Z6638,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,Z7496,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1033 92),Z4931,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1965 u40 40),Z5596,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2834,Z6886,Z2834,Z2834⟩⟩,⟨⟨(R u87 Z332 87),Z4100,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1229 87),(R Z5079 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2222 43),Z5752,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3089 124),(R Z7173 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4484,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1397,Z5197,Z1397,Z1397⟩,⟨(R u113 Z2508 113),Z6190,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u112 Z3306 112),(R (R Z7342 u16 16) u64 64),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨Z811,(R Z4764 u78 78),Z811,Z811⟩,⟨(R u92 Z1657 92),Z5372,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u124 Z2671 124),Z6719,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3522,(R Z7632 u64 64),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z159,Z159⟩,⟨Z1122,(R Z4965 u22 22),Z1122,Z1122⟩,⟨(R Z2021 u40 40),(R Z5616 u32 32),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2877,(R Z6928 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4164 u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1279,(R (R Z5101 u22 22) u78 78),Z1279,Z1279⟩,⟨(R u45 Z2303 45),(R Z5775 u32 32),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 Z3147 109),Z7230,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4554 u32 32),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5237 u32 32),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u49 Z2525 49),Z6302,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3352,(R Z7389 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z904 u22 22),(R Z4807 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1771,(R Z5435 u22 22),Z1771,Z1771⟩,⟨Z2731,(R Z6764 u16 16),Z2731,Z2731⟩,⟨Z3598,(R Z7729 u64 64),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z969 87),(R Z4862 u32 32),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1853,(R Z5463 u22 22),Z1853,Z1853⟩,⟨Z2778,Z6793,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1180 87),(R Z5012 u32 32),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u104 Z2094 104),Z5674,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R u124 Z2973 124),(R Z7036 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1326 30),(R Z5141 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2334 45),Z5962,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),(R Z7302 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4616,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1529 30),Z5279,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u49 Z2576 49),Z6478,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3434,(R Z7443 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1015 u28 28),(R (R Z4911 u32 32) u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u45 Z1898 45),(R Z5488 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2815,Z6856,Z2815,Z2815⟩⟩,⟨⟨(R Z294 u78 78),Z4044,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1196 87),(R Z5061 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2201,(R Z5716 u32 32),Z2201,Z2201⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7110,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z489,Z4428,Z489,Z489⟩,⟨(R Z1383 u28 28),(R Z5170 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u112 (R u104 Z2476 104) 112),Z6102,(R u112 (R u104 Z2476 104) 112),(R u112 (R u104 Z2476 104) 112)⟩,⟨Z3294,(R Z7321 u16 16),Z3294,Z3294⟩⟩,⟨⟨Z755,Z4740,Z755,Z755⟩,⟨Z1608,Z5346,Z1608,Z1608⟩,⟨Z2647,Z6674,Z2647,Z2647⟩,⟨Z3489,(R Z7511 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4942 u32 32),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u104 Z1972 104),Z5600,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2847,Z6898,Z2847,Z2847⟩⟩,⟨⟨Z341,(R Z4124 u78 78),Z341,Z341⟩,⟨(R u87 Z1234 87),(R Z5086 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2232 107),(R Z5757 u32 32),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7180 u16 16),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4512,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1440 92),(R Z5210 u22 22),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u113 Z2512 113),Z6218,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u112 Z3310 112),(R Z7350 u16 16),(R u112 Z3310 112),(R u112 Z3310 112)⟩⟩,⟨⟨(R u112 Z822 112),Z4771,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5376 u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2681,(R Z6732 u16 16),Z2681,Z2681⟩,⟨Z3546,Z7668,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z173,Z3842,Z173,Z173⟩,⟨Z1128,Z4985,Z1128,Z1128⟩,⟨(R u104 Z2032 104),Z5632,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u104 Z2885 104),Z6932,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z380,(R Z4168 u78 78),Z380,Z380⟩,⟨Z1287,(R Z5118 u78 78),Z1287,Z1287⟩,⟨(R u45 Z2309 45),(R Z5785 u32 32),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3158,Z7246,Z3158,Z3158⟩⟩,⟨⟨Z592,(R Z4561 u32 32),Z592,Z592⟩,⟨(R u92 Z1460 92),Z5246,(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u49 Z2529 49),Z6330,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,(R (R Z7394 u16 16) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z920,Z4827,Z920,Z920⟩,⟨Z1778,(R Z5441 u22 22),Z1778,Z1778⟩,⟨Z2748,(R Z6768 u16 16),Z2748,Z2748⟩,⟨Z3613,(R Z7816 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7844,(R u65 Z19 65)⟩,⟨Z928,(R Z4839 u32 32),Z928,Z928⟩,⟨Z1784,(R Z5446 u22 22),Z1784,Z1784⟩,⟨Z2762,(R Z6776 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z190,Z3866,Z190,Z190⟩,⟨Z1140,Z4996,Z1140,Z1140⟩,⟨(R u112 (R u104 Z2080 104) 112),Z5652,(R u112 (R u104 Z2080 104) 112),(R u112 (R u104 Z2080 104) 112)⟩,⟨(R u113 Z2921 113),(R Z6958 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z391,Z4204,Z391,Z391⟩,⟨Z1302,(R Z5126 u78 78),Z1302,Z1302⟩,⟨(R u109 Z2315 109),Z5806,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3195,Z7283,Z3195,Z3195⟩⟩,⟨⟨Z602,(R Z4568 u32 32),Z602,Z602⟩,⟨(R u30 Z1472 30),Z5260,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u113 Z2550 113),Z6358,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3393,Z7403,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z4877,Z989,Z989⟩,⟨(R Z1863 u40 40),(R (R Z5469 u22 22) u32 32),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2783,Z6803,Z2783,Z2783⟩⟩,⟨⟨Z247,(R Z3980 u78 78),Z247,Z247⟩,⟨(R u87 Z1185 87),(R Z5019 u32 32),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5689,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 Z2984 124),(R Z7056 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z455,(R Z4276 u32 32),Z455,Z455⟩,⟨Z1342,(R (R Z5148 u32 32) u78 78),Z1342,Z1342⟩,⟨(R u45 Z2339 45),Z5986,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3242,(R Z7307 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R Z665 u78 78),Z4644,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1584,Z5302,Z1584,Z1584⟩,⟨(R u113 Z2603 113),Z6518,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,Z7480,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1022,(R Z4917 u78 78),Z1022,Z1022⟩,⟨(R u109 Z1925 109),(R Z5498 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u87 Z2823 87),Z6875,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z304,Z4076,Z304,Z304⟩,⟨Z1201,(R Z5071 u78 78),Z1201,Z1201⟩,⟨Z2206,Z5736,Z2206,Z2206⟩,⟨(R u107 Z3042 107),Z7147,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z505,Z4444,Z505,Z505⟩,⟨(R u92 Z1389 92),(R Z5182 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u49 Z2492 49),Z6142,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3299,(R Z7332 u16 16),Z3299,Z3299⟩⟩,⟨⟨(R Z773 u111 111),(R (R Z4753 u22 22) u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u87 Z1613 87),Z5362,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2654 u60 60),Z6694,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3498,(R Z7563 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1071 87),(R (R Z4956 u22 22) u32 32),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1988,Z5607,Z1988,Z1988⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6917 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4148 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1242,(R (R (R Z5092 u22 22) u32 32) u78 78),Z1242,Z1242⟩,⟨(R u107 Z2240 107),(R Z5764 u32 32),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3121 45),(R (R Z7187 u16 16) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z556 107),Z4520,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z5215 u22 22),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u113 Z2517 113),(R Z6238 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,(R Z7375 u16 16),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4789 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z5397,Z1731,Z1731⟩,⟨(R u113 Z2712 113),Z6745,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3557,Z7683,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R Z7850 u64 64),(R u65 Z23 65)⟩,⟨Z934,(R Z4849 u32 32),Z934,Z934⟩,⟨Z1807,(R Z5452 u22 22),Z1807,Z1807⟩,⟨Z2770,Z6780,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1146 u94 94),Z5003,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u112 (R u104 Z2086 104) 112),(R Z5663 u32 32),(R u112 (R u104 Z2086 104) 112),(R u112 (R u104 Z2086 104) 112)⟩,⟨Z2942,(R Z6981 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u104 Z397 104),(R Z4214 u32 32),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1307,(R Z5132 u78 78),Z1307,Z1307⟩,⟨(R u109 Z2323 109),Z5827,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3207 u94 94),(R Z7291 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4582 u32 32),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1514 u94 94),(R Z5268 u32 32),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2554 113),Z6386,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3399,Z7418,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,Z4893,Z995,Z995⟩,⟨(R u104 Z1875 104),(R Z5477 u22 22),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2789,Z6818,Z2789,Z2789⟩⟩,⟨⟨(R Z272 u22 22),Z4004,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1189 87),Z5036,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5704,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2988 124),(R Z7064 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z472,(R Z4340 u22 22),Z472,Z472⟩,⟨(R u92 Z1349 92),(R (R Z5153 u32 32) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2360 109),Z6014,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3260 u111 111),(R Z7313 u16 16),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨(R u87 Z1600 87),(R (R Z5317 u22 22) u32 32),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2613 113),Z6614,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,(R Z7487 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z87,Z3765,Z87,Z87⟩,⟨(R u92 Z1029 92),Z4924,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1950,(R Z5588 u32 32),Z1950,Z1950⟩,⟨(R u87 Z2831 87),(R Z6880 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z321 u23 23),Z4088,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5076 u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u43 Z2216 43),Z5742,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7166 u64 64),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4472,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1393 92),(R Z5193 u22 22),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u49 Z2505 49),(R Z6170 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u124 Z3303 124),(R Z7339 u16 16),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z808,(R (R Z4758 u32 32) u78 78),Z808,Z808⟩,⟨(R u87 Z1618 87),Z5366,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u124 Z2665 124),Z6713,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3517,(R Z7617 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨(R u87 Z1082 87),(R Z4960 u22 22),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z2017 u40 40),(R Z5611 u32 32),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u104 Z2872 104),(R Z6924 u16 16),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z356,(R (R Z4152 u32 32) u78 78),Z356,Z356⟩,⟨Z1255,(R (R Z5096 u22 22) u78 78),Z1255,Z1255⟩,⟨(R u43 Z2251 43),(R Z5770 u32 32),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3141 109),(R Z7201 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z565,Z4540,Z565,Z565⟩,⟨(R u124 (R u92 Z1452 92) 124),(R Z5221 u22 22),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u113 Z2521 113),(R Z6274 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3337,(R Z7380 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4801 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z5432 u22 22),Z1755,Z1755⟩,⟨(R u113 Z2719 113),Z6757,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3575,(R Z7711 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3660,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z962 u23 23),(R Z4859 u32 32),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1830 107),(R Z5458 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2775,Z6788,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1177 87),Z5008,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u104 Z2091 104),(R Z5668 u32 32),(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2965,(R Z7021 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z406,Z4228,Z406,Z406⟩,⟨Z1317,(R (R Z5138 u32 32) u78 78),Z1317,Z1317⟩,⟨(R u109 Z2327 109),Z5858,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3211,(R Z7296 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z627 45),Z4592,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1518,(R Z5273 u32 32),Z1518,Z1518⟩,⟨(R u113 Z2558 113),(R Z6446 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3418,(R Z7433 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,(R Z4908 u78 78),Z1002,Z1002⟩,⟨(R Z1887 u108 108),(R Z5484 u22 22),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2795,Z6827,Z2795,Z2795⟩⟩,⟨⟨Z285,Z4016,Z285,Z285⟩,⟨(R u87 Z1193 87),(R Z5057 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2177,(R Z5711 u32 32),Z2177,Z2177⟩,⟨Z2997,Z7075,Z2997,Z2997⟩⟩,⟨⟨Z480,(R Z4366 u22 22),Z480,Z480⟩,⟨Z1371,(R Z5163 u78 78),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6026 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3291 124),(R Z7318 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4716,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1605,Z5340,Z1605,Z1605⟩,⟨Z2626,Z6642,Z2626,Z2626⟩,⟨Z3465,Z7501,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1035 92),(R Z4937 u22 22),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1966 u40 40),Z5597,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2840,Z6887,Z2840,Z2840⟩⟩,⟨⟨(R u87 Z334 87),Z4108,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1230 87),(R Z5080 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u43 Z2223 43),(R Z5753 u32 32),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7174 u16 16),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4488,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1400,(R Z5198 u32 32),Z1400,Z1400⟩,⟨(R u113 Z2509 113),Z6202,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u124 (R u112 Z3307 112) 124),(R Z7345 u16 16),(R u124 (R u112 Z3307 112) 124),(R u124 (R u112 Z3307 112) 124)⟩⟩,⟨⟨(R u112 Z812 112),(R Z4766 u78 78),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R u92 Z1668 92),(R Z5373 u32 32),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u124 Z2672 124),Z6723,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3524,Z7635,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨Z1124,Z4979,Z1124,Z1124⟩,⟨Z2022,Z5623,Z2022,Z2022⟩,⟨(R u104 Z2878 104),(R Z6929 u16 16),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4165 u78 78),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1281,(R Z5115 u78 78),Z1281,Z1281⟩,⟨(R u45 Z2306 45),(R Z5777 u32 32),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3150 109),Z7233,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4556 u32 32),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u124 (R u92 Z1457 92) 124),Z5239,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u49 Z2526 49),Z6306,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R Z7390 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R Z905 u22 22),(R Z4809 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1772,(R Z5436 u22 22),Z1772,Z1772⟩,⟨Z2734,(R Z6765 u16 16),Z2734,Z2734⟩,⟨Z3601,(R Z7732 u64 64),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3674,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z979 87),(R Z4864 u32 32),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1858 u40 40),(R (R Z5464 u22 22) u32 32),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2779,Z6794,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z231 65),Z3885,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1181 87),(R Z5013 u32 32),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u112 (R u104 Z2095 104) 112),Z5676,(R u112 (R u104 Z2095 104) 112),(R u112 (R u104 Z2095 104) 112)⟩,⟨(R u124 Z2975 124),Z7050,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1335 92),(R Z5142 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2335 45),(R Z5966 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),(R Z7303 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4620,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1538 30),Z5286,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u49 Z2579 49),(R Z6490 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3436,Z7463,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1017 92),(R Z4912 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u45 Z1905 45),(R Z5492 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u87 Z2817 87),Z6858,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z295 u78 78),Z4048,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1197 87),(R Z5062 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2202 u108 108),Z5719,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7111,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z495,(R Z4430 u32 32),Z495,Z495⟩,⟨(R Z1384 u28 28),(R Z5172 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u112 (R u104 Z2481 104) 112),Z6110,(R u112 (R u104 Z2481 104) 112),(R u112 (R u104 Z2481 104) 112)⟩,⟨(R u124 Z3295 124),(R Z7324 u16 16),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z756,(R Z4741 u32 32),Z756,Z756⟩,⟨(R u87 Z1609 87),Z5350,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2650 u60 60),Z6678,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3491,Z7541,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4946,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u104 Z1981 104),Z5601,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2853,(R Z6900 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z342 87),(R Z4140 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1235 87),(R Z5087 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2233 107),(R Z5759 u32 32),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,(R Z7183 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z547 107),(R Z4513 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1441 92),(R Z5211 u22 22),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u113 Z2513 113),Z6222,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3317,(R Z7351 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u112 Z823 112),Z4773,(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5378 u32 32),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2682 49),Z6733,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3547,(R Z7672 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z182,Z3847,Z182,Z182⟩,⟨Z1131,Z4989,Z1131,Z1131⟩,⟨(R Z2048 u111 111),Z5636,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u104 Z2886 104),Z6938,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4176 u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1292,(R Z5119 u78 78),Z1292,Z1292⟩,⟨(R u45 Z2310 45),(R Z5788 u32 32),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u30 Z3165 30),(R Z7247 u64 64),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨Z593,(R Z4562 u32 32),Z593,Z593⟩,⟨Z1466,(R Z5248 u32 32),Z1466,Z1466⟩,⟨(R u49 Z2530 49),Z6334,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3376,(R (R Z7396 u16 16) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z921,(R Z4828 u32 32),Z921,Z921⟩,⟨Z1779,(R Z5442 u22 22),Z1779,Z1779⟩,⟨(R Z2756 u22 22),(R Z6771 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3620,(R Z7817 u64 64),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29407 ok29407)
