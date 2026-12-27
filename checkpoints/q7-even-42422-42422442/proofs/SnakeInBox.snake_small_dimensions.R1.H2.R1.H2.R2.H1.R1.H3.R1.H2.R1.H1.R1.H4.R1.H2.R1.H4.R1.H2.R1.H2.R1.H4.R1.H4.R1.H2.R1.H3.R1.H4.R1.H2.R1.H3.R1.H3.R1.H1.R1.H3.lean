import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s33537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816755) (lf 1098992666878574672) (lf 57349)) (node (lf 101716168335497) (lf 7084306415907579953182) (lf 101716168335497) (lf 101716168335497)) (node (lf 1423172670715232300) (lf 9150593966940080570422) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 16711885001) (lf 6494019607249497178132) (lf 16711885001) (lf 16711885001))) (node (node (lf 900812293645844612) (lf 3506479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637904994343) (lf 9150359772062875484200) (lf 34637904994343) (lf 34637904994343)) (node (lf 8657575997) (lf 1062965519663857672) (lf 8657575997) (lf 8657575997)) (node (lf 7315693605) (lf 8560118002699601379364) (lf 7315693605) (lf 7315693605))) (node (node (lf 14295408787) (lf 3440993) (lf 14295408787) (lf 14295408787)) (node (lf 12953460909) (lf 1116987273641361452) (lf 12953460909) (lf 12953460909)) (node (lf 128107668906181) (lf 950363987328352312) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 6567833617236861780010) (lf 16040943787) (lf 16040943787))) (node (node (lf 55528894308389) (lf 878301994438541356) (lf 55528894308389) (lf 55528894308389)) (node (lf 135802505322663) (lf 7600923345159537033262) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510223433) (lf 1062924286098374664) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 9002839868166017318962) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1204363) (lf 115457138711701987074490430) (lf 1204363) (lf 1204363)) (node (lf 8560118005452542083208) (lf 9371720695450234617886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 69823216705583) (lf 7527172407557188288576) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056395) (lf 882786895388966932) (lf 2056395) (lf 2056395))) (node (node (lf 13758734469) (lf 3506487) (lf 13758734469) (lf 13758734469)) (node (lf 91276186993368266130636814) (lf 1008898681950601256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1630403) (lf 1004399484933111844) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 8781505953182282924068) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282159239) (lf 3244397) (lf 12282159239) (lf 12282159239)) (node (lf 133053390676114) (lf 8264979109117012951084) (lf 133053390676114) (lf 133053390676114)) (node (lf 13893214411) (lf 1071979319612260414) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 882798990016872490) (lf 15906676941) (lf 15906676941))) (node (node (lf 88858040197222780681601030) (lf 1008913530592428078) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66524279119913) (lf 837769590141796404) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728659) (lf 6272631653468280750094) (lf 1728659) (lf 1728659)) (node (lf 16443547861) (lf 936849882932019256) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 837765199746654346) (lf 1144001175226843166) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 140200686117023) (lf 9150593972437638709312) (lf 140200686117023) (lf 140200686117023)) (node (lf 8657838161) (lf 747687706687225892) (lf 8657838161) (lf 8657838161))) (node (node (lf 783713206178758790) (lf 3178821) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384971431) (lf 8265006128515753967656) (lf 131403384971431) (lf 131403384971431)) (node (lf 8412670170696942895236) (lf 122606687060006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738633) (lf 7010528451209908797478) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3959644171) (lf 3449251) (lf 3959644171) (lf 3959644171)) (node (lf 64325255864357) (lf 8265060173910305767468) (lf 64325255864357) (lf 64325255864357)) (node (lf 15906480331) (lf 738665114269679624) (lf 15906480331) (lf 15906480331)) (node (lf 17114718439) (lf 1044928580629102634) (lf 17114718439) (lf 17114718439))) (node (node (lf 1035923583082487942) (lf 900827140340645946) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 34638710399027) (lf 1116998268757737524) (lf 34638710399027) (lf 34638710399027)) (node (lf 581655) (lf 7010528438015769264142) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 1071961172301299772) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292645) (lf 9150449838557864919070) (lf 97318390292645) (lf 97318390292645)) (node (lf 9371806279240076607646) (lf 9150593980134220103758) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990885) (lf 7674638258362913259556) (lf 1990885) (lf 1990885))) (node (node (lf 1225023082331226120) (lf 3457359) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 3288719405) (lf 9371954888128416448552) (lf 3288719405) (lf 3288719405)) (node (lf 57730333745221) (lf 1071979318270083114) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241449) (lf 801732001727397926) (lf 15638241449) (lf 15638241449))) (node (node (lf 105014031999119) (lf 878297595452440606) (lf 105014031999119) (lf 105014031999119)) (node (lf 93696104730989123407855654) (lf 927837185984856110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131405532684431) (lf 8560081958509419560968) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906709713) (lf 882802288551755824) (lf 15906709713) (lf 15906709713))) (node (node (lf 31338833158153) (lf 927853686511222860) (lf 31338833158153) (lf 31338833158153)) (node (lf 138001528610987) (lf 1144030862041055284) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023575) (lf 1044913185855340558) (lf 2023575) (lf 2023575)) (node (lf 136905641238713) (lf 1071986461069115452) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 90119) (lf 16846250171) (lf 90119) (lf 90119)) (node (lf 97318121808009) (lf 9371702681051725103134) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356244511) (lf 7600923351756606799930) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 6789194534027151147028) (lf 1007709) (lf 1007709))) (node (node (lf 1269899) (lf 3244337) (lf 1269899) (lf 1269899)) (node (lf 61027123601455) (lf 6862972514117985091624) (lf 61027123601455) (lf 61027123601455)) (node (lf 8657575985) (lf 950352989393338382) (lf 8657575985) (lf 8657575985)) (node (lf 15906709733) (lf 828752499980042276) (lf 15906709733) (lf 15906709733))) (node (node (lf 14295408773) (lf 3162467) (lf 14295408773) (lf 14295408773)) (node (lf 32439284441139) (lf 7379517379178834346028) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311039013001) (lf 116011630624828) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 7674638261661448142890) (lf 1941613) (lf 1941613))) (node (node (lf 88255274414891845003001860) (lf 927848737165393964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9076626847213796245654) (lf 7600959373956556062766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027448521) (lf 8560145008904202862600) (lf 14027448521) (lf 14027448521)) (node (lf 66528306159701) (lf 1071954575231516722) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1089541) (lf 1148555360443547838) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 7084333437505344225310) (lf 32438747504683) (lf 32438747504683)) (node (lf 69823216672799) (lf 9150485886046581620800) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 855765301651292180) (lf 6510321749) (lf 6510321749))) (node (node (lf 5301723143) (lf 3359035) (lf 5301723143) (lf 5301723143)) (node (lf 97318524510375) (lf 7084369471799921393704) (lf 97318524510375) (lf 97318524510375)) (node (lf 97926681079912863791333380) (lf 122606552842276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 8707800041680603316260) (lf 16040927463) (lf 16040927463))) (node (node (lf 12416360585) (lf 3211631) (lf 12416360585) (lf 12416360585)) (node (lf 31339638579221) (lf 7527136367765052981292) (lf 31339638579221) (lf 31339638579221)) (node (lf 8634004080183119200394) (lf 7674485120582419595272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 1071950177185005610) (lf 1957999) (lf 1957999))) (node (node (lf 88859811120685952352403462) (lf 113262784528436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115288719529) (lf 1008906378532012084) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762089264516544363790356) (lf 7010501416418004992014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 1098979471933276216) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221798021) (lf 3293449) (lf 13221798021) (lf 13221798021)) (node (lf 1053944579064422538) (lf 9150404802561591132190) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 105015911243935) (lf 9371864833728054919240) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101313240) (lf 765702100633337892) (lf 15101313240) (lf 15101313240))) (node (node (lf 927837191354310790) (lf 3342661) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015105872015) (lf 7600959370658021179432) (lf 105015105872015) (lf 105015105872015)) (node (lf 98531217785703672605851654) (lf 1004399485335765034) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004648) (lf 6789194543922755797030) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1532059) (lf 3219847) (lf 1532059) (lf 1532059)) (node (lf 64325524299797) (lf 8265069181109560524844) (lf 64325524299797) (lf 64325524299797)) (node (lf 1062963875027697860) (lf 7674593206973476683784) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718383) (lf 6789203556619568693296) (lf 17114718383) (lf 17114718383))) (node (node (lf 26940786663461) (lf 1144021520219095098) (lf 26940786663461) (lf 26940786663461)) (node (lf 67624059232299) (lf 954873077803057204) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827033) (lf 792711603769704462) (lf 1827033) (lf 1827033)) (node (lf 70926621122665) (lf 1044942872669356092) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 8265060166213724373022) (lf 130303739125925) (lf 130303739125925)) (node (lf 4362592317) (lf 9372062998708729348180) (lf 4362592317) (lf 4362592317)) (node (lf 1892547) (lf 792723702961012772) (lf 1892547) (lf 1892547))) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 6862972516317008347180) (lf 35737416605737) (lf 35737416605737)) (node (lf 99135164195684672269221896) (lf 116010288382000) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835670185) (lf 855775192826740774) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 999903581552427150) (lf 900827138461597726) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 101717107957927) (lf 1144009971319865390) (lf 101717107957927) (lf 101717107957927)) (node (lf 8781650092566125265038) (lf 801715504489578504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130857723298000) (lf 1071953475719888944) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 57728186064937) (lf 1008919579315667022) (lf 57728186064937) (lf 57728186064937)) (node (lf 1126004372998078634) (lf 7084387493895012302902) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385289) (lf 8560145012202737745934) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521933496) (lf 134149009473596) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2048236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 6862963501421172195358) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823350956087) (lf 9371810782835944980538) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 7010564470111323176980) (lf 1007643) (lf 1007643))) (node (node (lf 11476787339) (lf 3227955) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 7600842277067709333544) (lf 61026049810471) (lf 61026049810471)) (node (lf 106115624272048) (lf 1004407180038225934) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443613413) (lf 1044925280483246116) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237139) (lf 3178857) (lf 1237139) (lf 1237139)) (node (lf 92487031319406406334308386) (lf 8264961094718503436332) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7969930299079227113608) (lf 129756532932668) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1639370194860736556) (lf 792727001495896106) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 125905424130181) (lf 1008913530458210348) (lf 125905424130181) (lf 125905424130181)) (node (lf 35737953558581) (lf 8265060175009817395246) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101206733) (lf 8560226073697495678984) (lf 15101206733) (lf 15101206733)) (node (lf 64328208916533) (lf 7674701316454277955634) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 2483200005) (lf 70927023808609) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 837756396002246686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691405487) (lf 8265060184905422045248) (lf 106115691405487) (lf 106115691405487)) (node (lf 778319) (lf 6494001601647080685604) (lf 778319) (lf 778319))) (node (node (lf 43433863667727) (lf 3244349) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155303) (lf 7084387486198430908456) (lf 105015240155303) (lf 105015240155303)) (node (lf 125907840344261) (lf 1044957720103157796) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 9003056033251550101540) (lf 16577847527) (lf 16577847527))) (node (node (lf 101165137297544) (lf 3482023) (lf 101165137297544) (lf 101165137297544)) (node (lf 64325524299827) (lf 9150449846254446313516) (lf 64325524299827) (lf 64325524299827)) (node (lf 100344827939109294114947140) (lf 6125057697579801018376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538450182222) (lf 8707718980185845383210) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 100616656707719) (lf 136352529055796) (lf 100616656707719) (lf 100616656707719)) (node (lf 136901614297257) (lf 927843783054671924) (lf 136901614297257) (lf 136901614297257)) (node (lf 1098997070630109380) (lf 6567788565847425204238) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130803) (lf 855785092860592184) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2617319431) (lf 3293461) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416811) (lf 8264979101420431556638) (lf 59926672416811) (lf 59926672416811)) (node (lf 140200551833775) (lf 9371954905720602493000) (lf 140200551833775) (lf 140200551833775)) (node (lf 876645) (lf 8707628904894762926116) (lf 876645) (lf 876645))) (node (node (lf 5435940873) (lf 3424585) (lf 5435940873) (lf 5435940873)) (node (lf 8781505959783715651750) (lf 7600977385056530694184) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15503843527) (lf 122606955495466) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757233557544) (lf 8781442903887011250214) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 12550627475) (lf 3408255) (lf 12550627475) (lf 12550627475)) (node (lf 1499191) (lf 9150539918246993887276) (lf 1499191) (lf 1499191)) (node (lf 100949364644900102929465414) (lf 765686707470549000) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407143362735) (lf 9002812845468741419056) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 31339370061863) (lf 954870336271843392) (lf 31339370061863) (lf 31339370061863)) (node (lf 94905178124558541550665770) (lf 1008918473160097844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728711) (lf 6789203537927871021070) (lf 1728711) (lf 1728711)) (node (lf 113643749955258445950943320) (lf 1044949469739221052) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 15906250925) (lf 9150593953745941037086) (lf 15906250925) (lf 15906250925)) (node (lf 70922862583865) (lf 1004393985495842824) (lf 70922862583865) (lf 70922862583865)) (node (lf 1089999768121016514) (lf 7231925407792333471780) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 9150368781461153497132) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 128106595147973) (lf 1004417077924724784) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 1062940778772791334) (lf 7315742763) (lf 7315742763))) (node (node (lf 6510092319) (lf 1008913529518686238) (lf 6510092319) (lf 6510092319)) (node (lf 105015777091735) (lf 8264961095818015064110) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750412365) (lf 828737102253850632) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857454665904) (lf 855780694814081072) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 89464347826477860678565896) (lf 1117015865977405536) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738222026805) (lf 8265006136212335362102) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901705) (lf 6493992585651732906004) (lf 8120901705) (lf 8120901705)) (node (lf 1121530463204868280) (lf 1044939575745380414) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1597573) (lf 70927023726655) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 7600833264370896437278) (lf 128105521160329) (lf 128105521160329)) (node (lf 34638576148527) (lf 8265096210403906191418) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826971) (lf 828743699323617300) (lf 1826971) (lf 1826971))) (node (node (lf 1679499) (lf 3359031) (lf 1679499) (lf 1679499)) (node (lf 34637770711055) (lf 837761893560385576) (lf 34637770711055) (lf 34637770711055)) (node (lf 12953518256) (lf 1004393987374891044) (lf 12953518256) (lf 12953518256)) (node (lf 16443547813) (lf 90168543903780) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671546515) (lf 3309929) (lf 10671546515) (lf 10671546515)) (node (lf 133603213631667) (lf 7379535393577343860780) (lf 133603213631667) (lf 133603213631667)) (node (lf 8560262142083443753096) (lf 8590712892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726093) (lf 828755793951522858) (lf 15906726093) (lf 15906726093))) (node (node (lf 125355601207428) (lf 878307492130979886) (lf 125355601207428) (lf 125355601207428)) (node (lf 66524816023607) (lf 8265096203806836424750) (lf 66524816023607) (lf 66524816023607)) (node (lf 942163) (lf 936823497874341896) (lf 942163) (lf 942163)) (node (lf 16712114419) (lf 8560226096787239862322) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 927828389891833886) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691372703) (lf 9150512907644345892928) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 7674593222366639472676) (lf 1827023) (lf 1827023))) (node (node (lf 96217938911367) (lf 3408193) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 9371783751342576058408) (lf 131404458762415) (lf 131404458762415)) (node (lf 117111747289221) (lf 950352991003951142) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 1098968477622763556) (lf 15503777959) (lf 15503777959))) (node (node (lf 118759605059720) (lf 3252619) (lf 118759605059720) (lf 118759605059720)) (node (lf 33538930286629) (lf 7822320301741961707564) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912724082885) (lf 7010501413119470108680) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538181550126) (lf 8560226092389193351210) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 127005338427527) (lf 927848737836482614) (lf 127005338427527) (lf 127005338427527)) (node (lf 16711688377) (lf 900825483422728244) (lf 16711688377) (lf 16711688377)) (node (lf 974937) (lf 8781397854696597929998) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 882809985133166652) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617434119) (lf 3195173) (lf 2617434119) (lf 2617434119)) (node (lf 33538393350181) (lf 7527136360068471586846) (lf 33538393350181) (lf 33538393350181)) (node (lf 9371810785588751548590) (lf 9371900864724097204300) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 942187) (lf 6567833613938326896676) (lf 942187) (lf 942187))) (node (node (lf 401417) (lf 3457357) (lf 401417) (lf 401417)) (node (lf 8781505959233624260750) (lf 9150512894450206359592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1646665) (lf 950373881993625642) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 7010564480006927826982) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (node (lf 34638307680295) (lf 9372062976718496792620) (lf 34638307680295) (lf 34638307680295)) (node (lf 100949364644899552838074382) (lf 8560054936911655288840) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960177) (lf 8560118009296671146032) (lf 16040960177) (lf 16040960177))) (node (node (lf 57727112241161) (lf 918844288233209928) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911276715) (lf 1117005965339246644) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 9002839848374808018958) (lf 2023647) (lf 2023647)) (node (lf 113643749955258445145505848) (lf 1062977062656868412) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13490004103) (lf 3326251) (lf 13490004103) (lf 13490004103)) (node (lf 26941189349415) (lf 6862963506918730334248) (lf 26941189349415) (lf 26941189349415)) (node (lf 4362575929) (lf 116007604027400) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 9002812838871671652388) (lf 7047258181) (lf 7047258181))) (node (node (lf 10182981059645083369476) (lf 3391835) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11879702697) (lf 864785690750517292) (lf 11879702697) (lf 11879702697)) (node (lf 128106595147913) (lf 122607358705712) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 8560145025396877279270) (lf 15906726091) (lf 15906726091))) (node (node (lf 352291) (lf 878307491728326696) (lf 352291) (lf 352291)) (node (lf 105015642841255) (lf 7822257252446690033710) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510223439) (lf 855758700152324104) (lf 6510223439) (lf 6510223439)) (node (lf 111830139851395719213236274) (lf 1062946277673500720) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 128104447402149) (lf 6420223629252828135454) (lf 128104447402149) (lf 128104447402149)) (node (lf 11658630518499585720364) (lf 9150485880549023481910) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1777877) (lf 7010501419716539875348) (lf 1777877) (lf 1777877)) (node (lf 2089211) (lf 1044942874280263748) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 90117) (lf 17114816747) (lf 90117) (lf 90117)) (node (lf 128105521160359) (lf 7600815249972386922526) (lf 128105521160359) (lf 128105521160359)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 1777865) (lf 765693304540315668) (lf 1777865) (lf 1777865))) (node (node (lf 1138699) (lf 3522863) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 9371720700947792756776) (lf 26941189316623) (lf 26941189316623)) (node (lf 4362543153) (lf 122604674351112) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 8707691955289546227748) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220741) (lf 3473761) (lf 1220741) (lf 1220741)) (node (lf 12953460905) (lf 1144008871808237612) (lf 12953460905) (lf 12953460905)) (node (lf 119310502109321) (lf 1004407182856798264) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250155) (lf 6789194546121779052586) (lf 16846250155) (lf 16846250155))) (node (node (lf 88253503491431971867082756) (lf 878307491996762156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7010591510958326464662) (lf 8265006131814288850990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912858317001) (lf 1071931485487333384) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 828760196561436722) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1597579) (lf 115457101795695841518534718) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123400) (lf 783713200071098398) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 69823216705567) (lf 7600959383852160712768) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 936830091722719252) (lf 1663131) (lf 1663131))) (node (node (lf 1679533) (lf 3522871) (lf 1679533) (lf 1679533)) (node (lf 91277957943850287122169870) (lf 1116985074618105896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663171) (lf 950360687451242532) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 855774097744314404) (lf 7449927719) (lf 7449927719))) (node (node (lf 10134659209) (lf 3309933) (lf 10134659209) (lf 10134659209)) (node (lf 1089973376620322962) (lf 9150422824656682041388) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15772278987) (lf 6051171642093026263048) (lf 15772278987) (lf 15772278987)) (node (lf 1941709) (lf 936842186350624810) (lf 1941709) (lf 1941709))) (node (node (lf 88859811120685952419553314) (lf 107214866432052) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 66524816023593) (lf 864791188308672564) (lf 66524816023593) (lf 66524816023593)) (node (lf 1744981) (lf 6493992582353198022670) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 1044936275599523896) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 1053944579064430763) (lf 6863008537417445982238) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 105015911309487) (lf 9371954901322555981888) (lf 105015911309487) (lf 105015911309487)) (node (lf 106390194929471084095537232) (lf 6494019616045590200356) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 927828394254614662) (lf 3195205) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015105904783) (lf 9150449844055423057960) (lf 105015105904783) (lf 105015105904783)) (node (lf 8412670172895966150788) (lf 1044957720237375526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738601) (lf 7674611237864660615206) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302683) (lf 3473785) (lf 1302683) (lf 1302683)) (node (lf 64325255864341) (lf 9150503889449974857772) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432133) (lf 6494001586253917896712) (lf 14027432133) (lf 14027432133)) (node (lf 16040911055) (lf 8781713122063677227050) (lf 16040911055) (lf 16040911055))) (node (node (lf 1035927981128999046) (lf 927848738104918074) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 34638710399019) (lf 1144019866924613684) (lf 34638710399019) (lf 34638710399019)) (node (lf 974871) (lf 8560054940210190172174) (lf 974871) (lf 974871)) (node (lf 9372063017957968363702) (lf 1098982770468175932) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 13355786375) (lf 13355786375)) (node (lf 11879686315) (lf 9371810767442782191646) (lf 11879686315) (lf 11879686315)) (node (lf 1581121) (lf 9371954909019137376334) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 8560081973902582349860) (lf 1876163) (lf 1876163))) (node (node (lf 1204243) (lf 3490127) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 9372062974519473537064) (lf 35737416622121) (lf 35737416622121)) (node (lf 57729259970569) (lf 1098994318964588586) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016073) (lf 828753594928267302) (lf 16712016073) (lf 16712016073))) (node (node (lf 999886538786652302) (lf 107212987334686) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 93696104730989123407855638) (lf 954858784151732270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8781650092566125297862) (lf 9002803816279254106120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709681) (lf 936845484885508144) (lf 15906709681) (lf 15906709681))) (node (node (lf 57728185999397) (lf 954875284275494988) (lf 57728185999397) (lf 57728185999397)) (node (lf 102816351084699) (lf 1117015860944044084) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002143725928598) (lf 1062927584633257998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641107641) (lf 1099008059235991612) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 155655) (lf 16846332141) (lf 155655) (lf 155655)) (node (lf 128104984289445) (lf 6420241643651337650206) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823350956091) (lf 7822284280641524072506) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 792714902304587796) (lf 761883) (lf 761883))) (node (node (lf 1400971) (lf 3326257) (lf 1400971) (lf 1400971)) (node (lf 61026184060943) (lf 7084333443002902364200) (lf 61026184060943) (lf 61026184060943)) (node (lf 96718788228421268288241712) (lf 1004396184921784334) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443580645) (lf 855774093315112996) (lf 16443580645) (lf 16443580645))) (node (node (lf 3691175955) (lf 3195235) (lf 3691175955) (lf 3691175955)) (node (lf 63225878454323) (lf 7527091331768779194412) (lf 63225878454323) (lf 63225878454323)) (node (lf 128107132035209) (lf 122609505796156) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639370194860933196) (lf 8560081977201117233194) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 88255274414894044026257412) (lf 954870334929666092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9076653869361651826838) (lf 7822320302841473335342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206735) (lf 7674728314962298044424) (lf 15101206735) (lf 15101206735)) (node (lf 64329148440629) (lf 1098976173398392882) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1409359877) (lf 1148555359906676926) (lf 1409359877) (lf 1409359877)) (node (lf 32438747488267) (lf 8264925058224903012382) (lf 32438747488267) (lf 32438747488267)) (node (lf 69823216607263) (lf 9371846814931498893376) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 9002893894868871446548) (lf 6510321741) (lf 6510321741))) (node (node (lf 3154370575) (lf 3391803) (lf 3154370575) (lf 3154370575)) (node (lf 105015240155307) (lf 8264961092519480180776) (lf 105015240155307) (lf 105015240155307)) (node (lf 97926681115941660810297348) (lf 1004407181514620964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 9002947946860493013028) (lf 16577798375) (lf 16577798375))) (node (node (lf 14563844233) (lf 3244399) (lf 14563844233) (lf 14563844233)) (node (lf 64325255864371) (lf 7600923344060025405484) (lf 64325255864371) (lf 64325255864371)) (node (lf 1679437) (lf 9002650693891923230728) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 1098971775351881770) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 100617059377319) (lf 116561319460916) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953526455) (lf 1116992771199516724) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400632852) (lf 8707601871202370748430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800691) (lf 101163660181560) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1105927) (lf 3326217) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 9371765731446508404766) (lf 1417261) (lf 1417261)) (node (lf 140200551866543) (lf 8265069196502723313736) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101313232) (lf 7010528450110397169700) (lf 15101313232) (lf 15101313232))) (node (node (lf 7600842271574514024582) (lf 3211591) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458746023) (lf 8265042157312772997160) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893181639) (lf 950357389318963242) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 792724797909237798) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671579283) (lf 3416479) (lf 10671579283) (lf 10671579283)) (node (lf 64324987297813) (lf 9150512896649229615148) (lf 64324987297813) (lf 64324987297813)) (node (lf 1695823) (lf 8560036922513145774088) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 801737494722134064) (lf 16040714415) (lf 16040714415))) (node (node (lf 31338833174565) (lf 900827140743299136) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638576115755) (lf 1008916274136809524) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 7674638246268285353998) (lf 1777863) (lf 1777863)) (node (lf 70926621122617) (lf 1062957271447273532) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 11208417415) (lf 11208417415)) (node (lf 15906218155) (lf 8265069173412979130398) (lf 15906218155) (lf 15906218155)) (node (lf 70922862583869) (lf 9372063005305799114848) (lf 70922862583869) (lf 70922862583869)) (node (lf 1990891) (lf 6789203550022498926628) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3473749) (lf 12013707411) (lf 12013707411)) (node (lf 3288703017) (lf 7084333445201925619756) (lf 3288703017) (lf 3288703017)) (node (lf 99135754527527676485877768) (lf 122607358148656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150634525732254580904) (lf 882796790993616934) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 8191210140077751713934) (lf 918841536971112478) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 101717107957911) (lf 6863008546213539004462) (lf 101717107957911) (lf 101717107957911)) (node (lf 8781650092016033906830) (lf 7674647250169005228040) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130857723297968) (lf 1098975073886765104) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 57727649128457) (lf 1117005970372755534) (lf 57727649128457) (lf 57727649128457)) (node (lf 1126004372998078618) (lf 8264979114614571089974) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901717) (lf 7674728318260832927758) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521802424) (lf 8560226103384309628990) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1106053) (lf 16779215084) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 7084324430306089467934) (lf 101716705222793) (lf 101716705222793)) (node (lf 35738356146207) (lf 8265042167208377647162) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825608356753915930) (lf 7674647256766074994708) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624270987) (lf 3277107) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743823) (lf 8264925063722461151272) (lf 34637770743823) (lf 34637770743823)) (node (lf 12953567416) (lf 1062972117136277518) (lf 12953567416) (lf 12953567416)) (node (lf 15906676933) (lf 1062939679261163556) (lf 15906676933) (lf 15906676933))) (node (node (lf 1302679) (lf 3211625) (lf 1302679) (lf 1302679)) (node (lf 92487031301390908245950482) (lf 9150404810258172526636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8560226109437932765320) (lf 129757338239036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429720636300764741676) (lf 801734196187250730) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 94569275629700) (lf 1116999921515298860) (lf 94569275629700) (lf 94569275629700)) (node (lf 31339772813353) (lf 7822347324439237607470) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101206729) (lf 8707800026287440527368) (lf 15101206729) (lf 15101206729)) (node (lf 13724918087124272316468) (lf 8707718984583891894322) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 4630683653) (lf 70927023808577) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 864777994169122846) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 106115691405471) (lf 9150503900445091135552) (lf 106115691405471) (lf 106115691405471)) (node (lf 1040479) (lf 6789149506826970382372) (lf 1040479) (lf 1040479))) (node (node (lf 96217938911371) (lf 3211583) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 7600896320263237877800) (lf 97318524477583) (lf 97318524477583)) (node (lf 125908377215173) (lf 1062965521542905892) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 1044925282094219300) (lf 16040911047) (lf 16040911047))) (node (node (lf 118757323341960) (lf 3391859) (lf 118757323341960) (lf 118757323341960)) (node (lf 29140480991253) (lf 9371810775139363586092) (lf 29140480991253) (lf 29140480991253)) (node (lf 12249052440094493458500) (lf 6272631650169745866760) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13503584176538450182190) (lf 855777396279197738) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 127005875314855) (lf 139651063988276) (lf 127005875314855) (lf 127005875314855)) (node (lf 16711622839) (lf 1008908577555300404) (lf 16711622839) (lf 16711622839)) (node (lf 972894631594852500) (lf 747675607495917582) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114800375) (lf 936849886153408568) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898341) (lf 9150422816960100646942) (lf 33538124898341) (lf 33538124898341)) (node (lf 140200551833759) (lf 7822347340931912024140) (lf 140200551833759) (lf 140200551833759)) (node (lf 942181) (lf 8781415881189735350308) (lf 942181) (lf 942181))) (node (node (lf 401423) (lf 3457353) (lf 401423) (lf 401423)) (node (lf 8781442908838841073806) (lf 8265060171711282511912) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893165191) (lf 950363986388828202) (lf 13893165191) (lf 13893165191)) (node (lf 16712016103) (lf 9002803832771928522790) (lf 16712016103) (lf 16712016103))) (node (node (lf 12550627467) (lf 3441023) (lf 12550627467) (lf 12550627467)) (node (lf 34638441930803) (lf 9371900847131911159852) (lf 34638441930803) (lf 34638441930803)) (node (lf 100948774286038799349235726) (lf 7010528434717234380808) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9372022478413690945710) (lf 828759092486406192) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 26940786663433) (lf 1008913531800387648) (lf 26940786663433) (lf 26940786663433)) (node (lf 94905178124558541550665754) (lf 1144026463994478644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023635) (lf 8781451897892126474254) (lf 2023635) (lf 2023635)) (node (lf 113643749955258445950943288) (lf 1062963868517138492) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 4899282953) (lf 3195179) (lf 4899282953) (lf 4899282953)) (node (lf 15906218149) (lf 9371954882630858309662) (lf 15906218149) (lf 15906218149)) (node (lf 4362592305) (lf 950352988990685192) (lf 4362592305) (lf 4362592305)) (node (lf 1876069) (lf 7674647265562168016932) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3424599) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 9371729710346070769708) (lf 106114751783085) (lf 106114751783085)) (node (lf 110514274869385) (lf 1044957720908464176) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 1071947978161750054) (lf 7449960491) (lf 7449960491))) (node (node (lf 794689) (lf 1116999920575774750) (lf 794689) (lf 794689)) (node (lf 135802505339063) (lf 9150404811357684154414) (lf 135802505339063) (lf 135802505339063)) (node (lf 5436465229) (lf 7674674271766769500168) (lf 5436465229) (lf 5436465229)) (node (lf 129757943038128) (lf 7674728336952530599984) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 97318121824421) (lf 1144037463741677664) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738222026797) (lf 9150449851752004452406) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272277) (lf 6567779561946705330196) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 1071961173509652542) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138823) (lf 115457138711704186634747998) (lf 1138823) (lf 1138823)) (node (lf 6789194545579406164104) (lf 7822194193255813709854) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 34638576148511) (lf 9150593969139103825978) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 9002839851673342902292) (lf 1728715) (lf 1728715))) (node (node (lf 13758734475) (lf 3408183) (lf 13758734475) (lf 13758734475)) (node (lf 61027123585063) (lf 864783491727261736) (lf 61027123585063) (lf 61027123585063)) (node (lf 1597507) (lf 950352990869733412) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 7674701308757696561188) (lf 15369543845) (lf 15369543845))) (node (node (lf 12282159251) (lf 3342697) (lf 12282159251) (lf 12282159251)) (node (lf 102266796662930) (lf 7527109346167288709164) (lf 102266796662930) (lf 102266796662930)) (node (lf 1663051) (lf 14966325308) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 7010591503803715354666) (lf 15906726061) (lf 15906726061))) (node (node (lf 125355869642884) (lf 927848737299611694) (lf 125355869642884) (lf 125355869642884)) (node (lf 66524279136297) (lf 9150593962542034059310) (lf 66524279136297) (lf 66524279136297)) (node (lf 1745107) (lf 8707908112678497615880) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 1098976174204158002) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 954849988058710046) (lf 102815948431499) (lf 102815948431499)) (node (lf 140200686117047) (lf 8265096213702441074752) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 8560036937906308562980) (lf 2089183) (lf 2089183))) (node (node (lf 113810124955783) (lf 3440961) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403519221903) (lf 7379562412976084877352) (lf 131403519221903) (lf 131403519221903)) (node (lf 8412670172896167502018) (lf 950356289538883622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 6494019617145101828134) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118759605043336) (lf 3375481) (lf 118759605043336) (lf 118759605043336)) (node (lf 33538930286613) (lf 8265042159511796252716) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027432139) (lf 7674584199774221926408) (lf 14027432139) (lf 14027432139)) (node (lf 17114718443) (lf 8707800044979138199594) (lf 17114718443) (lf 17114718443))) (node (node (lf 127005875298439) (lf 1008913531129298998) (lf 127005875298439) (lf 127005875298439)) (node (lf 16711622825) (lf 927847081589604404) (lf 16711622825) (lf 16711622825)) (node (lf 729111) (lf 6494019603950962294798) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 936853181466918972) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 7600923336363444011038) (lf 59926672416805) (lf 59926672416805)) (node (lf 9371810785588751548574) (lf 9150593979034708475980) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 106994141370981130044981282) (lf 6789194542823244169252) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 663561) (lf 3359055) (lf 663561) (lf 663561)) (node (lf 1450033) (lf 9371873823335123632168) (lf 1450033) (lf 1450033)) (node (lf 57729259987013) (lf 1044951123436044330) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 7674647266661679644710) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 4228112399) (lf 123158389325859) (lf 4228112399) (lf 4228112399)) (node (lf 30239992635415) (lf 819750793317351470) (lf 30239992635415) (lf 30239992635415)) (node (lf 131405666967695) (lf 8707628889501600137224) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040927441) (lf 8707691961886615994416) (lf 16040927441) (lf 16040927441))) (node (node (lf 31339370061861) (lf 927851487487967304) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911276699) (lf 1144027563506122804) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826967) (lf 855761998687207438) (lf 1826967) (lf 1826967)) (node (lf 113643749955257345633878072) (lf 1071984262045827132) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 110512261111943) (lf 3359023) (lf 110512261111943) (lf 110512261111943)) (node (lf 34637904994347) (lf 7084324435803647606824) (lf 34637904994347) (lf 34637904994347)) (node (lf 70922862567481) (lf 122604673794056) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047258149) (lf 801730902215770148) (lf 7047258149) (lf 7047258149))) (node (node (lf 1243039680132456452) (lf 3318163) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 12953460911) (lf 900814488306352172) (lf 12953460911) (lf 12953460911)) (node (lf 119311039013061) (lf 950360688390766642) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726059) (lf 9002866883166711824422) (lf 15906726059) (lf 15906726059))) (node (node (lf 417827) (lf 927848736896958504) (lf 417827) (lf 417827)) (node (lf 105015642841239) (lf 8264979110216524578862) (lf 105015642841239) (lf 105015642841239)) (node (lf 53331750395977) (lf 882780298319200264) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 828760191998033970) (lf 16577896691) (lf 16577896691))) (node (node (lf 101716705222823) (lf 756691602306826270) (lf 101716705222823) (lf 101716705222823)) (node (lf 11658630518499585720364) (lf 8265060179407863906358) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15101272265) (lf 7674584206371291693076) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 8707908152260916215888) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 155653) (lf 17114816699) (lf 155653) (lf 155653)) (node (lf 128104447402121) (lf 8264898036627138740254) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356244535) (lf 7379562422871689527354) (lf 35738356244535) (lf 35738356244535)) (node (lf 2040025) (lf 765693309103718420) (lf 2040025) (lf 2040025))) (node (node (lf 2885804043) (lf 3178801) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060967) (lf 783718697629237288) (lf 61026184060967) (lf 61026184060967)) (node (lf 70922862534705) (lf 950349690858405902) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564517) (lf 8781478931584518651940) (lf 7852564517) (lf 7852564517))) (node (node (lf 1745045) (lf 3490145) (lf 1745045) (lf 1745045)) (node (lf 864788446912544936) (lf 6863008545114027376684) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 128106595131529) (lf 1044957721445335096) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 792726996932493354) (lf 15772246187) (lf 15772246187))) (node (node (lf 88255274414894044227608610) (lf 900827139401121836) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9076653869361651925158) (lf 9150449847353957941294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085573325) (lf 74775381114888) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056519836713138) (lf 855781789896507442) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 140204310388927) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034107016) (lf 6715398556030482104350) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 34638307647519) (lf 7822320312737077985344) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 1098959680723976212) (lf 2056347) (lf 2056347))) (node (node (lf 112161729888388) (lf 3211577) (lf 112161729888388) (lf 112161729888388)) (node (lf 91277957943850287122137102) (lf 1144006672784982056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1613893) (lf 1004403882979688484) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 9002893903664964468772) (lf 7986798631) (lf 7986798631))) (node (node (lf 12416376981) (lf 3342701) (lf 12416376981) (lf 12416376981)) (node (lf 33538930286643) (lf 9371783753541599313964) (lf 33538930286643) (lf 33538930286643)) (node (lf 13893197963) (lf 6272532570977943535624) (lf 13893197963) (lf 13893197963)) (node (lf 1941677) (lf 1044928579018129450) (lf 1941677) (lf 1941677))) (node (node (lf 88859811084653856798556166) (lf 107215269134388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11511056563710617616424) (lf 900819985864507444) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 64327135043605) (lf 6567779558648170446862) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1062950674377441336) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981860438154) (lf 7084369466302363254814) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 105015911309471) (lf 9372062987713613070400) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709958062288) (lf 6567806592340562624548) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 927837190347636870) (lf 3227973) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458746027) (lf 9371810772940340330536) (lf 131404458746027) (lf 131404458746027)) (node (lf 1630279) (lf 122606687617062) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 8560054953404329705510) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1269907) (lf 3506553) (lf 1269907) (lf 1269907)) (node (lf 33538661720085) (lf 9371864818334892130348) (lf 33538661720085) (lf 33538661720085)) (node (lf 15906513101) (lf 747672308961034248) (lf 15906513101) (lf 15906513101)) (node (lf 16040911023) (lf 1062942979138617386) (lf 16040911023) (lf 16040911023))) (node (node (lf 1035927981531652230) (lf 1008913531397734458) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 34638710399003) (lf 918844280247222324) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038938879508502) (lf 8707628892800135020558) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2039929) (lf 104462195081276) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10134610055) (lf 3211559) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577771) (lf 8265042151815214858270) (lf 130304007577771) (lf 130304007577771)) (node (lf 35738356260921) (lf 9150593983432754987092) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925351) (lf 8707655926492527198244) (lf 1925351) (lf 1925351))) (node (node (lf 3422724115) (lf 3539279) (lf 3422724115) (lf 3422724115)) (node (lf 3288719401) (lf 783720896652492844) (lf 3288719401) (lf 3288719401)) (node (lf 57729796874249) (lf 116009886285866) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016041) (lf 8560118003799113007142) (lf 16712016041) (lf 16712016041))) (node (node (lf 999903581552459926) (lf 878304192522305566) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 93696104730989123407757334) (lf 1008901980485484590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191291231262545068174) (lf 792708309798223880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906513073) (lf 1044931877553012784) (lf 15906513073) (lf 15906513073))) (node (node (lf 57727112224777) (lf 1008918479804039244) (lf 57727112224777) (lf 57727112224777)) (node (lf 138001260109995) (lf 1144037459110920244) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777753) (lf 1071934784022216718) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 129750962896956) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 548875) (lf 16779215084) (lf 548875) (lf 548875)) (node (lf 101716168319113) (lf 774706000816341022) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356211759) (lf 8265006138411358617658) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007691) (lf 6789203541226405904404) (lf 1007691) (lf 1007691))) (node (node (lf 1663115) (lf 3162419) (lf 1663115) (lf 1663115)) (node (lf 34637770743847) (lf 7379481348182792060968) (lf 34637770743847) (lf 34637770743847)) (node (lf 106115691389105) (lf 116008006680590) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241477) (lf 882795691481989156) (lf 15638241477) (lf 15638241477))) (node (node (lf 3691241495) (lf 3228003) (lf 3691241495) (lf 3691241495)) (node (lf 63225878470707) (lf 7600878308063751618604) (lf 63225878470707) (lf 63225878470707)) (node (lf 128107668906121) (lf 127557509644348) (lf 128107668906121) (lf 128107668906121)) (node (lf 1639370194860933164) (lf 8707655929791062081578) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 95119098552453) (lf 1008900880973791267) (lf 95119098552453) (lf 95119098552453)) (node (lf 9076653868811560468630) (lf 8265042160611307880494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085556937) (lf 8560172030501967134728) (lf 123709085556937) (lf 123709085556937)) (node (lf 66528306045013) (lf 97865125298226) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 2483101701) (lf 1148553160883421374) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 9371729702649489375262) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 96111964126363120197550110) (lf 7600977398250670227520) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241820749) (lf 936830094944108564) (lf 6241820749) (lf 6241820749))) (node (node (lf 5301854223) (lf 3178813) (lf 5301854223) (lf 5301854223)) (node (lf 97318524510351) (lf 9150404808059149271080) (lf 97318524510351) (lf 97318524510351)) (node (lf 97926681115943859833552900) (lf 950373881590972452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 936838891037130788) (lf 15638257863) (lf 15638257863))) (node (node (lf 14564139157) (lf 3285391) (lf 14564139157) (lf 14564139157)) (node (lf 33538661834789) (lf 7822284272944942678060) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535388921925) (lf 639585922467348488) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 93467078787114) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 96218610196615) (lf 123151745310772) (lf 96218610196615) (lf 96218610196615)) (node (lf 136902151184567) (lf 1144014369366392884) (lf 136902151184567) (lf 136902151184567)) (node (lf 102762974708232082422267924) (lf 6272640660667535507470) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896951) (lf 7674701319752812838968) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 7084387480700872769566) (lf 26941055131685) (lf 26941055131685)) (node (lf 140200551866527) (lf 8265096218100487585864) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709958062288) (lf 7674611236765148987428) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 122889) (lf 3375433) (lf 122889) (lf 122889)) (node (lf 131403384938639) (lf 9150485872852442087464) (lf 131403384938639) (lf 131403384938639)) (node (lf 15503794375) (lf 950360687853895722) (lf 15503794375) (lf 15503794375)) (node (lf 108807751456828358694338600) (lf 7674638259462424887334) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10671579275) (lf 3359103) (lf 10671579275) (lf 10671579275)) (node (lf 93091568025198314593337380) (lf 9371873825534146887724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028331806735) (lf 747672313524437000) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485231) (lf 8560090987698906873904) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 22542605918217) (lf 918841539252813888) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576115739) (lf 1144024264971190324) (lf 34638576115739) (lf 34638576115739)) (node (lf 2023641) (lf 9002803819577788989454) (lf 2023641) (lf 2023641)) (node (lf 66528306077753) (lf 1071964470836232252) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 13356032135) (lf 13356032135)) (node (lf 11879686309) (lf 9371873817837565493278) (lf 11879686309) (lf 11879686309)) (node (lf 35738356228145) (lf 950349690455752712) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925315) (lf 801730897652367396) (lf 1925315) (lf 1925315))) (node (node (lf 12013723795) (lf 3490133) (lf 12013723795) (lf 12013723795)) (node (lf 4362477613) (lf 7600842279266732589100) (lf 4362477613) (lf 4362477613)) (node (lf 99135754527527676485861384) (lf 950363986791481392) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 936839987327369254) (lf 1925227) (lf 1925227))) (node (node (lf 532511) (lf 927848736225869854) (lf 532511) (lf 532511)) (node (lf 135802102669491) (lf 7084369475098456277038) (lf 135802102669491) (lf 135802102669491)) (node (lf 1712209) (lf 9002812823478508863496) (lf 1712209) (lf 1712209)) (node (lf 1071986469257216176) (lf 96765613670448) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 57728185999369) (lf 1144027568137027662) (lf 57728185999369) (lf 57728185999369)) (node (lf 1126004372998013082) (lf 9371783759039157452854) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288969) (lf 936826796409225230) (lf 6510288969) (lf 6510288969)) (node (lf 9187586568371679461560) (lf 8781587032269226901566) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1138821) (lf 1999084) (lf 1138821) (lf 1138821)) (node (lf 128105521225897) (lf 7379472335485979164702) (lf 128105521225897) (lf 128105521225897)) (node (lf 69823350956079) (lf 8265060181606887161914) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827019) (lf 9002812830075578630164) (lf 1827019) (lf 1827019))) (node (node (lf 13624500363) (lf 3391797) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585067) (lf 9150368779262130241576) (lf 61027123585067) (lf 61027123585067)) (node (lf 12953567408) (lf 1071979316391034894) (lf 12953567408) (lf 12953567408)) (node (lf 15906676901) (lf 1071946878650122276) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237127) (lf 3228009) (lf 1237127) (lf 1237127)) (node (lf 92487031319405306755432466) (lf 9371765739143089799212) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8560262138234951729288) (lf 8590614588) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1639370194458083372) (lf 7010564482205951082538) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 125355869667493) (lf 1144021519279570988) (lf 125355869667493) (lf 125355869667493)) (node (lf 66524279136309) (lf 8265069182209072152622) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008921229322191048) (lf 8781587002582412951560) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13724904574675183108148) (lf 9002866889763781591090) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630814725) (lf 70927023611969) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 900806791724957726) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200686117051) (lf 9371864829330008408128) (lf 140200686117051) (lf 140200686117051)) (node (lf 778271) (lf 747687702123823140) (lf 778271) (lf 778271))) (node (node (lf 113810124955787) (lf 3350935) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403519221927) (lf 8264979106917989695528) (lf 131403519221927) (lf 131403519221927)) (node (lf 117111478853765) (lf 1062972118612672548) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 8781713118765142343716) (lf 16040911015) (lf 16040911015))) (node (node (lf 118759605059732) (lf 3195253) (lf 118759605059732) (lf 118759605059732)) (node (lf 64324987412517) (lf 7527172396562072010796) (lf 64324987412517) (lf 64324987412517)) (node (lf 12249124504285802504266) (lf 6493992579054663139336) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503516619794991923246) (lf 7674728333653995716650) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100617059360903) (lf 878304194132918326) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526441) (lf 1116994970222805044) (lf 12953526441) (lf 12953526441)) (node (lf 1098997070630109332) (lf 7010510423617259749390) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16712130791) (lf 1044936277210497080) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 9371783745845017919518) (lf 59926403964965) (lf 59926403964965)) (node (lf 140200551768223) (lf 8265096220299510841420) (lf 140200551768223) (lf 140200551768223)) (node (lf 876647) (lf 9002776810074652622884) (lf 876647) (lf 876647))) (node (node (lf 663567) (lf 3375437) (lf 663567) (lf 663567)) (node (lf 8781505959783715651726) (lf 9371864816135868874792) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15503777927) (lf 1004407181917274154) (lf 15503777927) (lf 15503777927)) (node (lf 15638257865) (lf 792724802472640550) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269909) (lf 3473791) (lf 1269909) (lf 1269909)) (node (lf 31339772796967) (lf 9150593961442522431532) (lf 31339772796967) (lf 31339772796967)) (node (lf 100949364644900102929465358) (lf 7231889363602151653384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960233) (lf 7010591507102250238000) (lf 16040960233) (lf 16040960233))) (node (node (lf 57727649128487) (lf 1116999922857476160) (lf 57727649128487) (lf 57727649128487)) (node (lf 94905178124558541550600218) (lf 954876376337989684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728663) (lf 828740400788733966) (lf 1728663) (lf 1728663)) (node (lf 113643749955258445950812216) (lf 1071971067906097212) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 9740205152082650513412) (lf 3244331) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693907620) (lf 774711498374479912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 70922862583857) (lf 1004399483054063624) (lf 70922862583857) (lf 70922862583857)) (node (lf 7315726437) (lf 8707664933691781955620) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801122309) (lf 3490135) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 819749693805723692) (lf 11879702701) (lf 11879702701)) (node (lf 128107132035271) (lf 1062965522348212272) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 91268055531558) (lf 16040960235) (lf 16040960235))) (node (node (lf 303139) (lf 1144021518340046878) (lf 303139) (lf 303139)) (node (lf 101717107859607) (lf 9371765740242601426990) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750412361) (lf 9002839845076273135624) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 8707908134668730171440) (lf 1990771) (lf 1990771))) (node (node (lf 101716168335525) (lf 1144050657881211000) (lf 101716168335525) (lf 101716168335525)) (node (lf 33539064504365) (lf 9371810780636921724982) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564368585) (lf 6789140490831622602772) (lf 14564368585) (lf 14564368585)) (node (lf 8523833459) (lf 8707800059272789360708) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1204359) (lf 115457138711704186634616894) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 8264916051025648255006) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 69823216705591) (lf 9371954898024021098554) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 828743703887020052) (lf 2056403) (lf 2056403))) (node (node (lf 1417349) (lf 3424567) (lf 1417349) (lf 1417349)) (node (lf 61026049777679) (lf 900812289283096616) (lf 61026049777679) (lf 61026049777679)) (node (lf 565315) (lf 1004396186398179364) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 8560145024297365651492) (lf 1892455) (lf 1892455))) (node (node (lf 10671546503) (lf 3178861) (lf 10671546503) (lf 10671546503)) (node (lf 133053390700723) (lf 7600896322462261133356) (lf 133053390700723) (lf 133053390700723)) (node (lf 5302231115) (lf 1044951124778221630) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 8707691958588081111082) (lf 15906726061) (lf 15906726061))) (node (node (lf 1368103) (lf 1008901980485435427) (lf 1368103) (lf 1368103)) (node (lf 35737953542185) (lf 9371954891426951331886) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728707) (lf 1044909888931430408) (lf 1728707) (lf 1728707)) (node (lf 16712114405) (lf 855785088431390776) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 1008893184392462366) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115691307167) (lf 9150539929242110165056) (lf 106115691307167) (lf 106115691307167)) (node (lf 1826975) (lf 8707610890496253411364) (lf 1826975) (lf 1826975))) (node (node (lf 113811198697607) (lf 3522881) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015105904807) (lf 7527136365566029725736) (lf 105015105904807) (lf 105015105904807)) (node (lf 7822338331541218279556) (lf 1004399485067329574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 6789167522324991524902) (lf 1908841) (lf 1908841))) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 64325524332597) (lf 9150485875051465343020) (lf 64325524332597) (lf 64325524332597)) (node (lf 130305886871749) (lf 8560027915313891016712) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 936842189572014122) (lf 16040943823) (lf 16040943823))) (node (node (lf 819750800968704134) (lf 1144021519950659638) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1116998273120780456) (lf 954868679756480564) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 680007) (lf 6789167509130851991566) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 1044939574134423612) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 9597689991) (lf 9597689991)) (node (lf 59927477755949) (lf 7822284265248361283614) (lf 59927477755949) (lf 59927477755949)) (node (lf 9371810785588751483038) (lf 9371954907919625748556) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892581) (lf 792723698397610020) (lf 1892581) (lf 1892581))) (node (node (lf 5436219401) (lf 3408207) (lf 5436219401) (lf 5436219401)) (node (lf 26941189365801) (lf 8265096200508301541416) (lf 26941189365801) (lf 26941189365801)) (node (lf 57729796874309) (lf 1062965521945559082) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016101) (lf 8560090982201348735014) (lf 16712016101) (lf 16712016101))) (node (node (lf 86441664369572064459407374) (lf 878294296917508126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638307581975) (lf 837765192095268910) (lf 34638307581975) (lf 34638307581975)) (node (lf 113813078204559) (lf 792708305234821128) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040927409) (lf 828759097049808944) (lf 16040927409) (lf 16040927409))) (node (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 138001528610995) (lf 1008922871206674484) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023623) (lf 882783596854083598) (lf 2023623) (lf 2023623)) (node (lf 136905775554745) (lf 1099005860212703292) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13490004101) (lf 3440943) (lf 13490004101) (lf 13490004101)) (node (lf 26941189349391) (lf 7822194198753371848744) (lf 26941189349391) (lf 26941189349391)) (node (lf 4362575921) (lf 950373879711924232) (lf 4362575921) (lf 4362575921)) (node (lf 7852630117) (lf 828752495416639524) (lf 7852630117) (lf 7852630117))) (node (node (lf 1220755) (lf 3375457) (lf 1220755) (lf 1220755)) (node (lf 106114751766697) (lf 954857684640104492) (lf 106114751766697) (lf 106114751766697)) (node (lf 128107132035269) (lf 122607492366386) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 8560226090190170095654) (lf 16846282987) (lf 16846282987))) (node (node (lf 1351717) (lf 1008913530189774888) (lf 1351717) (lf 1351717)) (node (lf 100617327796375) (lf 9150422825756193669166) (lf 100617327796375) (lf 100617327796375)) (node (lf 5436448841) (lf 936823494652952584) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 7231952437086679138354) (lf 16846332147) (lf 16846332147))) (node (node (lf 97318121824393) (lf 6715371534432717832222) (lf 97318121824393) (lf 97318121824393)) (node (lf 1423172670715281452) (lf 8265069186607118663734) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16711950553) (lf 9002749779680795328532) (lf 16711950553) (lf 16711950553)) (node (lf 2056427) (lf 9003056057440805912656) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 548869) (lf 16846315707) (lf 548869) (lf 548869)) (node (lf 101716705222821) (lf 9150341752166807830558) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356244527) (lf 7527136375461634375738) (lf 35738356244527) (lf 35738356244527)) (node (lf 761931) (lf 6567833605142233874452) (lf 761931) (lf 761931))) (node (node (lf 1171595) (lf 3211569) (lf 1171595) (lf 1171595)) (node (lf 34637904994319) (lf 6715398561528040243240) (lf 34637904994319) (lf 34637904994319)) (node (lf 8657575993) (lf 1004392886386851854) (lf 8657575993) (lf 8657575993)) (node (lf 6778560549) (lf 9002839860469435924516) (lf 6778560549) (lf 6778560549))) (node (node (lf 14295408773) (lf 3514795) (lf 14295408773) (lf 14295408773)) (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 128107668971721) (lf 122608297689148) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234301610) (lf 7010555475006696325162) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9076653869361651925142) (lf 9371810776238875213870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027448525) (lf 7674701293364533772296) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 936846584397135922) (lf 2007157) (lf 2007157)))) (node (node (node (lf 873778601320824964) (lf 1148555360443678942) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1400875) (lf 6862972508620426952734) (lf 1400875) (lf 1400875)) (node (lf 69823216672815) (lf 8265042170506912530496) (lf 69823216672815) (lf 69823216672815)) (node (lf 1126021966727823514) (lf 81372450881556) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 1171471) (lf 3277113) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 6863008542915004121128) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734412161093) (lf 116009483075620) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 8560226089090658467876) (lf 6912794663) (lf 6912794663))) (node (node (lf 12416376969) (lf 3162479) (lf 12416376969) (lf 12416376969)) (node (lf 31339638579237) (lf 7379562415175108132908) (lf 31339638579237) (lf 31339638579237)) (node (lf 15772246155) (lf 639585917903945736) (lf 15772246155) (lf 15772246155)) (node (lf 15906676909) (lf 1062942977796046890) (lf 15906676909) (lf 15906676909))) (node (node (lf 88859811120682653817520134) (lf 109964249595956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11511308769138242388008) (lf 927841584031383604) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 102762974726248130400632900) (lf 738668408241160206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523817079) (lf 1071957873766400056) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578930204810) (lf 8264961087021922041886) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 140200551866551) (lf 8265060189303468556360) (lf 140200551866551) (lf 140200551866551)) (node (lf 123709958062288) (lf 6789167521225479897124) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 927837191354310794) (lf 3293509) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131403384971407) (lf 7527172394363048755240) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302198343) (lf 950356289807319082) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004680) (lf 765703204708368422) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 64325524299813) (lf 7822347323339725979692) (lf 64325524299813) (lf 64325524299813)) (node (lf 15906480325) (lf 7010510420318724866056) (lf 15906480325) (lf 15906480325)) (node (lf 17114718415) (lf 1071950178393374762) (lf 17114718415) (lf 17114718415))) (node (node (lf 1384489) (lf 1116999922454822970) (lf 1384489) (lf 1384489)) (node (lf 33539064487979) (lf 927851479636181044) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777875) (lf 6567833601843698991118) (lf 1777875) (lf 1777875)) (node (lf 70926621139049) (lf 936856480001851452) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 11208351879) (lf 11208351879)) (node (lf 11611234469) (lf 7822338308443889827870) (lf 11611234469) (lf 11611234469)) (node (lf 35738356260913) (lf 9371954912317672259668) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990887) (lf 9002803831672416895012) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 4362477615) (lf 6715398563727063498796) (lf 4362477615) (lf 4362477615)) (node (lf 99135754527527676485877828) (lf 1004403883784994864) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638012073) (lf 8707691956389057855526) (lf 15638012073) (lf 15638012073))) (node (node (lf 999903581552459918) (lf 878307491057238046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015777091763) (lf 1116988373152989230) (lf 105015777091763) (lf 105015777091763)) (node (lf 8781650092566125297806) (lf 6789203534629336137736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15638077617) (lf 1062946276330930224) (lf 15638077617) (lf 15638077617))) (node (node (lf 31339370061833) (lf 954876383787122766) (lf 31339370061833) (lf 31339370061833)) (node (lf 855786745484361882) (lf 1144050653250650164) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288981) (lf 78073915998222) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521933528) (lf 130850474541116) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 548883) (lf 2048244) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 6715389548831227346974) (lf 128105521160357) (lf 128105521160357)) (node (lf 35738356211743) (lf 9150449853951027707962) (lf 35738356211743) (lf 35738356211743)) (node (lf 614427) (lf 801722101559345172) (lf 614427) (lf 614427))) (node (node (lf 10403045515) (lf 3195187) (lf 10403045515) (lf 10403045515)) (node (lf 25841409253391) (lf 7527055300772736909352) (lf 25841409253391) (lf 25841409253391)) (node (lf 106115624272048) (lf 122605076447246) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638241445) (lf 936838887815741476) (lf 15638241445) (lf 15638241445))) (node (node (lf 3691175943) (lf 3342691) (lf 3691175943) (lf 3691175943)) (node (lf 92484965266054652776169490) (lf 7822239236948668891180) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8560262142083443769540) (lf 127558314950716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429720636300764741676) (lf 9002803834970951778346) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 125905692598437) (lf 1008900880973979692) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515577) (lf 7600977388355065577518) (lf 1515577) (lf 1515577)) (node (lf 14027432137) (lf 8707745983091911983112) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 7231979458684443410482) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 4630585349) (lf 9408965512754617893054) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 819741997224329246) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 106115691405495) (lf 7822338327135587500096) (lf 106115691405495) (lf 106115691405495)) (node (lf 794719) (lf 6272640672762163413028) (lf 794719) (lf 794719))) (node (node (lf 5301985295) (lf 3195197) (lf 5301985295) (lf 5301985295)) (node (lf 131403519221931) (lf 9371765736944066543656) (lf 131403519221931) (lf 131403519221931)) (node (lf 117111747322053) (lf 1004417077119418404) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 8707908128071660404772) (lf 15638257831) (lf 15638257831))) (node (node (lf 14564139145) (lf 3342703) (lf 14564139145) (lf 14564139145)) (node (lf 33538661834773) (lf 8265006130714777223212) (lf 33538661834773) (lf 33538661834773)) (node (lf 59928820162629) (lf 7674512142180183867400) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 7674701312056231444522) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 127005338443943) (lf 123158389325876) (lf 127005338443943) (lf 127005338443943)) (node (lf 12416639145) (lf 864793387331960884) (lf 12416639145) (lf 12416639145)) (node (lf 134704470204565) (lf 6494001589552452780046) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 8707718987882426777656) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1543577607) (lf 3277077) (lf 1543577607) (lf 1543577607)) (node (lf 33538393350187) (lf 7527109338470707314718) (lf 33538393350187) (lf 33538393350187)) (node (lf 105015642808479) (lf 9150593976835685220424) (lf 105015642808479) (lf 105015642808479)) (node (lf 843877) (lf 8560054952304818077732) (lf 843877) (lf 843877))) (node (node (lf 3288457225) (lf 3408201) (lf 3288457225) (lf 3288457225)) (node (lf 131404458745999) (lf 9371846801737359360040) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512007) (lf 116009885728810) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757367775272) (lf 8560081975002093977638) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12550660251) (lf 3383707) (lf 12550660251) (lf 12550660251)) (node (lf 93091568025198314593337364) (lf 8265096202707324796972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028197556295) (lf 6494019600652427411464) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773452463) (lf 8707664940288851722288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 57727112241189) (lf 927848738507571264) (lf 57727112241189) (lf 57727112241189)) (node (lf 94902964506261946789871642) (lf 927853678659469364) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777815) (lf 792711608333107214) (lf 1777815) (lf 1777815)) (node (lf 70926621024313) (lf 107760730013756) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577765) (lf 8265096195010743402526) (lf 130304007577765) (lf 130304007577765)) (node (lf 4362592313) (lf 1004392885984198664) (lf 4362592313) (lf 4362592313)) (node (lf 1990851) (lf 7010564478907416199204) (lf 1990851) (lf 1990851))) (node (node (lf 12013756563) (lf 3359063) (lf 12013756563) (lf 12013756563)) (node (lf 4362477609) (lf 8264925065921484406828) (lf 4362477609) (lf 4362477609)) (node (lf 114912455614661) (lf 1004407182319927344) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 1044926379994873894) (lf 7449976939) (lf 7449976939))) (node (node (lf 794655) (lf 954870333990141982) (lf 794655) (lf 794655)) (node (lf 105015777091751) (lf 7600878309163263246382) (lf 105015777091751) (lf 105015777091751)) (node (lf 44535523156041) (lf 801715509052981256) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857723101360) (lf 8707718983484380266544) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 89464347826477860678582280) (lf 1008922877850550356) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1126002723126591642) (lf 7379562420672666271798) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120967257) (lf 6272631656766815633428) (lf 8120967257) (lf 8120967257)) (node (lf 1121531562716496056) (lf 9002947961154144174142) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 7527046288075924013086) (lf 128104984289417) (lf 128104984289417)) (node (lf 69823350956063) (lf 8265069188806141919290) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 801722106122747924) (lf 2056415) (lf 2056415))) (node (node (lf 1417355) (lf 3506485) (lf 1417355) (lf 1417355)) (node (lf 61026049810447) (lf 9371729708147047514152) (lf 61026049810447) (lf 61026049810447)) (node (lf 106115624272048) (lf 950352989795991572) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547845) (lf 1098968476816998436) (lf 16443547845) (lf 16443547845))) (node (node (lf 1499287) (lf 3260777) (lf 1499287) (lf 1499287)) (node (lf 102816619585683) (lf 7084387488397454164012) (lf 102816619585683) (lf 102816619585683)) (node (lf 8560262142083443769480) (lf 14161018940) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941739) (lf 8707664936990316838954) (lf 1941739) (lf 1941739))) (node (node (lf 1026915284316102788) (lf 107214061076526) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 35737953558569) (lf 9371873826633658515502) (lf 35737953558569) (lf 35737953558569)) (node (lf 696403) (lf 9002947931467330224136) (lf 696403) (lf 696403)) (node (lf 13724918087123332661300) (lf 8560172053591711318066) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 1122437) (lf 70926620958785) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 918821190502875166) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691372719) (lf 8265069192104676802624) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843423) (lf 7010510435711887654948) (lf 1843423) (lf 1843423))) (node (node (lf 113811198697611) (lf 3375425) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155279) (lf 9150422822457658785832) (lf 105015240155279) (lf 105015240155279)) (node (lf 125907571875973) (lf 122606553399332) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781927) (lf 1062939680603734052) (lf 16577781927) (lf 16577781927))) (node (node (lf 972878684649324680) (lf 3277173) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 64324987412501) (lf 7600959372857044434988) (lf 64324987412501) (lf 64324987412501)) (node (lf 12249124504285802504260) (lf 738665109706276872) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13503584176538449985582) (lf 8560172049193664806954) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 127005875364007) (lf 878307492667850806) (lf 127005875364007) (lf 127005875364007)) (node (lf 136902151184553) (lf 1144016568389681204) (lf 136902151184553) (lf 136902151184553)) (node (lf 729159) (lf 8560036925811680657422) (lf 729159) (lf 729159)) (node (lf 16712130743) (lf 1098979472739041336) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723179) (lf 7379562407478526738462) (lf 59927477723179) (lf 59927477723179)) (node (lf 7084410014100092207262) (lf 9150539935839179931724) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 942183) (lf 765702105196740644) (lf 942183) (lf 942183))) (node (node (lf 5436219407) (lf 3391821) (lf 5436219407) (lf 5436219407)) (node (lf 8781505959783715618958) (lf 8265069178910537269288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8486430125394151096454) (lf 950367284923760682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 6789203551122010554406) (lf 15638257833) (lf 15638257833))) (node (node (lf 1261716) (lf 3506559) (lf 1261716) (lf 1261716)) (node (lf 34638441930791) (lf 9371954890327439704108) (lf 34638441930791) (lf 34638441930791)) (node (lf 100949364644900102929432590) (lf 7674611221371986198536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960209) (lf 7674674293757002055728) (lf 16040960209) (lf 16040960209))) (node (node (lf 57728185999399) (lf 1144021520621748288) (lf 57728185999399) (lf 57728185999399)) (node (lf 94905178124557991190806554) (lf 1008919572671742004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827015) (lf 8781478919489890746382) (lf 1827015) (lf 1827015)) (node (lf 113643491687329514818043960) (lf 114357799878716) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 11342520455) (lf 3260715) (lf 11342520455) (lf 11342520455)) (node (lf 1433647) (lf 6715389554328785485864) (lf 1433647) (lf 1433647)) (node (lf 35738222010417) (lf 1004403881100640264) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852597349) (lf 8781451909986754379812) (lf 7852597349) (lf 7852597349))) (node (node (lf 1243022085866012676) (lf 3359067) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 106114751783081) (lf 837764092583641132) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912455614601) (lf 1062972119417978928) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 7674701309857208188966) (lf 16846266603) (lf 16846266603))) (node (node (lf 319523) (lf 878296496611885096) (lf 319523) (lf 319523)) (node (lf 135802102669479) (lf 7084387489496965791790) (lf 135802102669479) (lf 135802102669479)) (node (lf 5436465225) (lf 828737106817253384) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 9003074054247129382960) (lf 7852679219) (lf 7852679219))) (node (node (lf 92919941079177) (lf 6346436652957855711262) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738221977645) (lf 8265042165009354391606) (lf 35738221977645) (lf 35738221977645)) (node (lf 16711885013) (lf 738671706776043540) (lf 16711885013) (lf 16711885013)) (node (lf 8523833403) (lf 8707908145663846449220) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1597575) (lf 115457138711704186097745982) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 9150359766565317345310) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 34638576082975) (lf 9372062984415078187066) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 855765297222090772) (lf 1728667) (lf 1728667))) (node (node (lf 1679493) (lf 3473719) (lf 1679493) (lf 1679493)) (node (lf 61027123585039) (lf 918826688061014056) (lf 61027123585039) (lf 61027123585039)) (node (lf 1614019) (lf 950356289404665892) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 8707718976887310499876) (lf 7449944167) (lf 7449944167))) (node (node (lf 12282224791) (lf 3195245) (lf 12282224791) (lf 12282224791)) (node (lf 133053122240658) (lf 7822257251347178405932) (lf 133053122240658) (lf 133053122240658)) (node (lf 7181279307) (lf 1044957721847988286) (lf 7181279307) (lf 7181279307)) (node (lf 1941733) (lf 855777391849996330) (lf 1941733) (lf 1941733))) (node (node (lf 30239724216359) (lf 1008901980485607470) (lf 30239724216359) (lf 30239724216359)) (node (lf 66524816023605) (lf 9372062977818008420398) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990867) (lf 6125057700878335901710) (lf 1990867) (lf 1990867)) (node (lf 16712114389) (lf 882806686598266936) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1220741) (lf 3293443) (lf 1220741) (lf 1220741)) (node (lf 129205167055019) (lf 1116979577059967006) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200686117039) (lf 9371900858127027437632) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 8781397866791225835556) (lf 1843297) (lf 1843297))) (node (node (lf 113811198828687) (lf 3547567) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218744414351) (lf 7600923341861002149928) (lf 96218744414351) (lf 96218744414351)) (node (lf 8412634141899923931268) (lf 1004403883113906214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 765703200144965670) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3959676955) (lf 3424633) (lf 3959676955) (lf 3959676955)) (node (lf 31339638464533) (lf 9371846803936382615596) (lf 31339638464533) (lf 31339638464533)) (node (lf 13758980293) (lf 8707601867903835865096) (lf 13758980293) (lf 13758980293)) (node (lf 16040943791) (lf 8707908131370195288106) (lf 16040943791) (lf 16040943791))) (node (node (lf 1035927981531660455) (lf 878307492936286266) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1531963) (lf 1008911876090232884) (lf 1531963) (lf 1531963)) (node (lf 974919) (lf 765690006005432334) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 1062953972912341052) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 8265006123018195828766) (lf 59927477723173) (lf 59927477723173)) (node (lf 9371810785588483047582) (lf 8265096221399022469198) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925349) (lf 7010555471708161441828) (lf 1925349) (lf 1925349))) (node (node (lf 663601) (lf 3440975) (lf 663601) (lf 663601)) (node (lf 35737416622125) (lf 9150593959243499175976) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535120437257) (lf 1071972721200316458) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 9002812839971183280166) (lf 15638241481) (lf 15638241481))) (node (node (lf 105014032031887) (lf 878296495940796446) (lf 105014032031887) (lf 105014032031887)) (node (lf 93694038668630720082395158) (lf 864786790262145070) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 131405532717199) (lf 7674638242969750470664) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040730801) (lf 855780690384879664) (lf 16040730801) (lf 16040730801))) (node (node (lf 57727649128485) (lf 1117002671837872200) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911211163) (lf 1117009263874179124) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 936826793187835918) (lf 1630359) (lf 1630359)) (node (lf 136905775456441) (lf 127551939608636) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13490266249) (lf 3457327) (lf 13490266249) (lf 13490266249)) (node (lf 61026184060971) (lf 8264916056523206393896) (lf 61026184060971) (lf 61026184060971)) (node (lf 70922862567473) (lf 1004417075240370184) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315693637) (lf 7010591500505180471332) (lf 7315693637) (lf 7315693637))) (node (node (lf 14295408787) (lf 3408225) (lf 14295408787) (lf 14295408787)) (node (lf 11879686313) (lf 1008900880973856812) (lf 11879686313) (lf 11879686313)) (node (lf 114912455598217) (lf 122607492923442) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 1044926381605847078) (lf 16040943819) (lf 16040943819))) (node (node (lf 29140078370853) (lf 1116999921246863400) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015642742935) (lf 9371783754641110941742) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223437) (lf 1044909887320457224) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 8781478939281100046386) (lf 16443662515) (lf 16443662515))) (node (node (lf 128104984289447) (lf 6862945487022662680606) (lf 128104984289447) (lf 128104984289447)) (node (lf 1423171021246464044) (lf 8265096208204882935862) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1843417) (lf 738671711339446292) (lf 1843417) (lf 1843417)) (node (lf 2056379) (lf 1044949471350030416) (lf 2056379) (lf 2056379)))))))
set_option maxRecDepth 524288 in
private def p33537 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4419e8d7303ea083c1b38d491b2222266c386a10502222417850cb928e218a85cc17702f205ec6a48d571ad643740fa8d732196063c6be833b067a34bc6cb80eb21121dfc11d823d07b20f941f190b8a19705dc6a490dd03ea35cc85b8d2f008a066c34c90caa1bb05e46ab867d84ce42aa0c8c1910cfa42ce12590aa8cfb06443cb8d5f0cfa1a540ca819904d2005c0228d7d1aae34bc1a4832f1b2e35ac3bf831f219242cc858467d832211fc0c890c31b2e42ac1338d571b2619f43cb86611afa0cc41a48d6b1a5e4084802891d219220e443890b0a1b7012434d8198a1871a6423fc041033106460c88267218606446ab90b110e220e445787971abe11fc6be4191808206446b5819b0d32365c1988d7c911322240d1883d907a219a487c8790cb6210c48748af84961e5c6af804103361a544578d92a1b30ca41958d2f2096365a861c1911ad61e5c86c905503ea430c6b950d984ee1e5c6af90c31ae607d46a48285050636546948701012243461338244a1870c946be504b808a158634c819a87fb128403485610d66135a0c8c7971abe0644697804501d6430c805819b0cc21a548028d9321a222bc1fe82772192091482580911b0e0a1c69448af84ba35f21fec1c705e2221c41d88af07fa35f286bc6f1045d43460c88d2f008a430c0cd8661200a1a646cb87971abe35f419e84671ae60d9c6c350c3838e1e5c6af824b2186355c8688d7303ea41548588871107222146be847d05e143460c88d2f21a240143bf90cba196365a86ac6f721a71be431350d1a186355c3cb90c9216221c441c88851afa092c867c1c70f2e357c866c47705e142c612590b0a193355c8648d5ea1970cf46be50c9a0aa09ec1bc8d86a18f361c23682f0a187064469780eb04d2430c8448321218b1e0c40950c39afa063c12580eb008a071c3cb8d5f07b20f941f1823b047a361c23390b90cde1dfc0138d9700960cf46b981f5041e35246c882810d420694860c2f1217f218c4a38884a1734014075804518fa31fc85c90bb217b128c31350bb8ce2009c0dd8671004e1f04090838aa1730ebc80241918322355c13390b7a1421a646cb83491af942461908021048d06463cb8d5f2122064412890859b2641be0209096832342141a89091216a365c1a18d73044e1e5c0fa9055214219840c8906f063e14ac01080a4a16b1a643bf819b002e0c7a848c2270f2e092c8488d7303ea083c82a8d9104e6364c3788675045e21c441c891d204142ce438883908ff22b41fe847f1b31421611381c70f2e421412590911ae607d41078d4920aa364435081a310ca20ec43990b1845e429e37882731b25424619d8d7ca10b42148538d72a10b089c0e387971abe07d41078d4920aa364435081a310ca20ec439804103361a546c986f104a208ba3cbc26d210a35cc8488d2f0f2e429e1a190a68f2f1e5c856c1f32159423e0f982a92162065c32e865f211d42c60098015038242be3328244a15b09b4855c041032542a6072830ea0e70a346ab827705360a6483950a79b2e429634c90a0a1470fe4116909911591e5e3cb8d970d3209b4850c04103351e5e6a4826d0f2e364484fc20b21351e5e13690851ae61f3433b81d70d421e5c364503f893e012434d84be926b127c024869b09811e5e13690851ae61f3433b90911a5e244c41d89350f2e169481f509d8df6091a81fcd8b10a3012481f48419082214284dc68f032942664a38870a12309b402290911b26425e34a819aa12b21944a4888ea1230114136819b0d324242849c5f9027142463848814a11f070400d8244a11b133c3018516a11724e446250898efe0c82842c0412109421e1558240a10b081c0c9508380921a6c0cb43df87be189a840c92120ff24e442d507d8e0a0254123507b8d321dfc1908017033541e60758320a0ef20f4486865aa0eb0a0c14290739a52365404890718e020912837c6730d2a364c378822f20db1c3c835c871128e2472834c31b063a005c330819aa0cf17cc323485382f2015414781a48193253c42940c7818e006c06450658efe1e8a831cd3b1afa0d146974fff9fd63ffc2358fd0a0c305140a48320a0bf014435081a4a0bb0254313505b81221bec1245059927e250445d50578fb613b44a188d39262234a82acd491abe09e46ab4d3d83aa072469e50538c6e41462fe8648a09f050c0b1502b8c7240aa826c50109e2178a825c3d9064219ac12150498e060912823c3ef208b20244038670a03b40740b59043829a009a28cc6a1034d144e28c85cb0a25410624f85af0d2e130a81fc69b03351bfe37f86fd0c4d40f63018136a07705140a38026a073180c09c503791fe1b464a588e88d9f1b4432786cea06b14742994845908a238a819cc1308922e32818c639099614842c18564a05f1ffc816c23707d940ae2658568a053201441550278ffe204a812c5210a91408e380824887d30ecc30281388277090412281490e061c1431341318276173c09843e787d218941f350218de21c3280fc69f0de61cd280ec119029605aa393c2cd03891c7638e87270ce1406e0a78164a0330e44202901786120d8a80ac07f0a29404e18483f1069d4046808817302da29c2808ca6102de3102807c14302c94036044808d0c4d402e32f9009808a066a803c179052a0f0c117500581d60c7a801c175030d) (ReplayFast.packedGroup 6 0x92c12682471aad43260258d3b2192433612c8d7ca1930efc0258d3b1a5e00c40ba822f1aae0f646c38d7d20c6119c86381829533012c69d80eb1a5e00c443888631a92357c0ba86510caa068c0d2800900aa34a454c83bf2142355c1ec8d871afa418c12c84670312431e42d90b19272429e45883f8a14305d4126822c95331944376804b1a7603ac697803101da03bc0108d5f02ea31fc18e87830f021dfc6cb834b0312216c49c88b12142364c858821f150a2a648538d570de636541678d87083605944fd50a18dda1bc485090b78492355a858c04b1a760d2c37690b10492355c37987551b2942c60258d3b006205d4328818910b624e445886ed18fe429c6ab86f3049a365411682cf1b0e106c20e882902ca2902853c2c3048e361c1258d7d08ce1002850c6f10dde355c1638d94a10b012c69d817506a20da46a481c9034541be00e831aa0d30dac076831e95cb1a341de836b06da04b4457d04d0bc61ab437548858bea178a41dc06d03851fc602390408f2f012c69d8d7d20c60cb41a38d6b1b2e0da40c8c77f2009012e3cb8d5f21d6012c0fa8d731afa11dc0c887f103f236448378d57115e071c1398d930de219d485b41b18efe0c720c8d06f1aae1e5c44290c91ad6437441d906f1aae1e5c6af827b1b0e43ac0258885036209f4694827703222b945d7843915ef021c0604ae5907643ac0258885036206cc3cb906f2192355c6af827d1a5209ec6c387f1031a063c0c8842f134a021c57b904690771e5c6af90eb009607d42418d728fe341bc6ab883b15c91fa63f485cd0fe12b965728d7c801b08c4006865a922b24e448a4885809641bc6ab8797110a357a0a9c15315ef05440134ae58f2e357c875804b03ea35cc23b906f1aae22bc0c88af920d235ac1e38af707ce10bc218888515c941a63cb8d5f21d6012c0fa8d7308ee41bc6ab8179115e06448348d8704f60f0c871822ea0d3012c8378d57115e06443cb8d5f20d20de4442c27f04fa365469488398d6a019c393404b8f2e357c6be847d21d6071c457906f1aae35243cb90550096083c6c886a1210a433c41c8885218d42168378d570de2364c34a90a120de429c6ab483b8de24212025d06f0f2e41546a48d5702f243ac0e38d7304461a3c02590cd1ad60d540d18865107621cc850906f1aae05e486e90b0a0d341a457c50cda19a4422867c17910c621c40d28009046141a65728437086241a2866d0eb00961e5c6b9906f20aa35246ab8179038e433c1a881a310c620e444290eb20de1e5c82a88af038e4332867c79720de415487a87971ae641bc82a90cea19b357c24182f080971e5c6b9906f20aa35246af910900960d441aa8d6b21ea21c441c8885219a11dc6be50f5a0de355c0bc90b1077e0c743bf827310294336875906f0f2e415445781c7218f0bc46af404ba1d635243cb8d7320de41546ab8179115e071c6af804b0012068443188391afa2214866404ba1d635243518d950caa35cc837879720aa355c0bc88af038e357c118887110e620e441d888510ca068402580551a52431c87a906f0f2e41540c88d5f059e2d6c2418b5f08720302884c0410f2e43ac111868f0335441e6ca82cf1a5144164a7893aa20721d441e8852a1eb1e5c87a8d5ea2031ffc1f750ff8de63652867c871107222146be88af219e43aa87dc28905e141be133906f20eb1a3c850506fa0ea41bc875879704460b043b8507584ce43ac3cb90751a9207e404582450df61c043b650e984ee43e402a8d8721f60692837c26721fe1c04874906ea1ff43ac107879720de0efc133876d0d2a1bec0cd8015048d43463bf8d96a0df43ac868820f0f2e41bc134876ca0df43ac107879721a241bc3b650d1a1d6083c6c881f51a921a840bb88af038e06443cb8d5f21a234a402a8283034a218c41c88ad21fe0b146c38d7d08ce0fea868c70101220b1c86850ff84ce41d645781910f2e357c83a8ae482c3058406050fd82ee09dc0d181a506b201546c382c31a5143ee35182c51b2943e613b817706ae068c0d086a300aa36541638d28a1ef24e449050f5810e43ce0698d28a1e3127c877c54709851a0e24e86830b4a12b229ec53d0c4d43ae02090eaa1b3251c44647958f2a14ac86c50ed8d1e0662875c79703321a3c34a8772a1cb0b2c6c350e390e220e445683f8a1b3168c2d284c31b1542e624f84c2a16f1c34178900b123d41ee03381c0a017252444348899b2a34a433ec091204511fe3578d9086171a640ca4191861611fc18590b903221a6433e8d971aae35f41e3833d1ad6438c6b9430ba17206441df8889061635cc86c8d6b20f6365c1a190e4861722248528d97061642dc6b5430b841e364433b81f51a921a8444481c7217206443cb830b06120cdc697804503361a5434d8d931b1612748058d5720aa1bc40d1865b10ca2524485500ba01642e40c890e9877e439e0458246a16f222485c8191077e42dc872cd2f008a03ac0cd86610641438e1df83c31b0e0d9c18e831b0efe03ac6cb83491a5d43866978d9721bf03ac8444889a1be35ac12588891af9437e85c82670322355c86ec3c71af91c5638a884390862492444d0b903220fc40e383bf0f2e357c86e80eb1a5e0d2419d8d971ae61dfc0fa820f063a35246c8835106ce222286ed0b903220fc40e383bf0f2e357c844831b1b2e)) (q (ReplayFast.packedGroup 6 0x71c6c88d9715cb1f8457251298c8e35f407783691a920d9c6c38351001a012c69d8175006a44a46ab8253225e215c4a390e390c621c4871512fa23a44b63b18d90a257012c69d825302ea401c1168d95010a0aec69451298c8e038c63e8c7f07c60f9488d803f2189191e3238d92a24f19540d4464781de038c1b3836b001a35f4323826321a305243ff83ec8c8f012c69d825f1b0e31fc80d8469142605bc597812d0c8d431604580a4915f00fc05280871a5211a4216c15b0859213e345884e81df012c69d88af1b2603bc12f8d7c81df22bc0779125009634ec86880311a5e431480250d181de449c8688d7ca24f012c69d80ef224a365c34280e3077e05d40c5885b127222c48938d5707b235f46c3846907f5449e42d8939124222bc6c9804b1a7603bc8928d970d0a4082891d09910ad22be0719123029222ba892c77f063d448e0778783063d22be63e8c7f223622ba463c8fb118d44861568244915f003413888aea1a3012c69d834721a20c7a457cc7d18fe22bc37d912120ba0912890c0e31afa0f6400682a9055e11ac6a4511fa196215a235cd951b0e012c69d8c7f0ec60bec17c8d911b3240a40e7846b10322b12457c04b1a76355c886911f0052004c6ab80e3077e00340258d3b02ea1d8c3ac8d911b2a44743798857128e21c41178277052222ba88ec04b1a7619ec0ba911ca23f029463e8c7f201944760c581870f2e444a88dc5410c4d4466266851687ff216c49c88b107fd444e0e78d48915f35240fd81bc909f08543f088ae81c7444c0258d3b02ea038c1a8836706d2361c6a4884f2232446c6c8867b0d42073c0c38857128e218c0d381a300aa09dc146829b1a52355c33e8d94a237038c1b6836b001a31f463f82152236365c3bf90890fc21a2c07588af8f4617e445785b2a237213c0258d3b068e35f288cc04b1a7600c469780eb211235f41a38d96909f038c1b48d4906ce361c1b6836b06a2444c006804b1a7605d463e8c7f01de0c8484486610cde1e0c6cb8685109e062c0c28029006a00c40e78d8b1a5e36448268155097e445e29f8626909f19ac0258d3b02ea215c4a38863109e364435081cf0a32068c02a8277051a34a46ab911581220922427c857128e249c3ae87631b2a364c6cc86a30dde0a6c07bc8190e6503be07780eb02ad038e889804b1a7605d418e831b0efe038c0758d971a5e1a14018834b03162174496884f01ed444e0069111809634ec8848d57221b094c6be51099afa012c69d825f2211442e129825f1aae44266c9808b0df61c9a875c0550351438e14683c3045e08b432a8009035141be37887128fcb1aac338472784c6091a07cc4cf004d00366af804b1a7600340e48d49038e0da40ef8d910d5e070c035806d003a31f463f831f0cc21e042f187e50c061baa006cd5f01f20da400683bf21c609dc8758d5720de44243938d7ca213012c69d86670d6a1abc6ca8d910cf64432837c3bf00ce41bc69450eb9abe03e400690e304ee442a871c3bf06d2012c69d90e321d606f40e282030d6a36446ca867b221a355c1ec8d7d1b0e09641449108a21b012c69d8175049a09fc379822f10ea24e442d81870062401469750eb86d2439600e831ea1c70efc1b48c7f0cce071403580671a5241bc6ab83d907c61e5c6c3816b050e056c511506f809634ec0ba827d049a021411688751272216c875400d81f20da400690e30cce41bc0e250e386d20c72850c81708b11dd6332866b038a0074191400d81f20da43ba906f00191dd607c83690cce0c72006cd5f01f20da4140804b1a7605d463f81c30406364433d910d1aae093418e831b0eea1dfc07780ed01d6365c69780310696060c42b8859128e25244388909110e00346ca82cb059a361c0b58d29010a42841788409080a28ba006c6f30d3e0032393c04b1a7609341b490e310ae251c43890e5010a34a439382c9221f36546c390078de6401a886cd5f01f20da4140910b809634ec15e8d871afa0964884d0e308ce43d642c900b05e143960258d3b04b205d411890a10de60f0c8728d94850309dc14090b7803600840e2866706450a0613b8281038a007403383231a5219ac13e90b6850309dc33286b50492365413f8d5681f3357c6a480f904ee0a0c82a8285050234a46ca8d87012243be38083d9049103e66af80f9128e215c875cd7d21c7012c69d817504b21e546cb877f20d2438c6c98681030a061c8318035200a362c34b85af07d21e8a871c77f20d2012c69d817518fa31fc34890c90306061c83186870cf640146c58d9106da127c02385af209a1302864c691009634ec01480350062362c697849f0b5e43ba3cac1750d0a0d1c0c240f99a92357c3ca80f8a10b364c6ca8a998dde1c323cac863009634ec0ba8351210a0d9c0d0864f1b0e0004261818710b225244438d7d08ce0bc2261c04b219a34ea07ccd491abe012c69d80f906360c7c3bf8d97219a012c69d8685077e05d42618d5707b2361c6be8467068e431c0c244c390e2218c117822d0caa00240d240f990e2357c0258d3b02ea008400b802501c603bc0758d2f00622a64864831d0cc219ac3ba87830efe365c342834b0312216c42e8939125a2484427893721c6012c69d834b0d0a03e46c987950e2503e60258d3b069600c463e8c7f01f2168c2d28d8b0a7a130a871c04b1a76) (ReplayFast.packedGroup 6 0x91a1eec53d04ee00346b980291abe11b40c1884f009634ec0ed824d07b914f60068d730052357c2368183109e012c69d81db050e355c126827b07b90a1e0068d730052357c23682870116060c427800d1ae6012c69d80291abe076c29e48898306213c0068d73009634ec0148d5f03b6024429ec24104960f7687a84008513402c42c4287830600a46af8289050e22220c1c00d1ae6012c69d80291abe0efc1ee8d8708da35f419c8259218e060a1f1c3570d460f8a23fc6af221d10b644382f0880300346b9804b1a7600a46af81db20c5060e0068d73009634ec0148d5f03b60ce40c143dd877e0f640068d73009634ec6be83390052357c6ab824d08ee076c863818281df1bec1214029805244440778d7c87b7022c843422d857243fc0258d3b02ea09dc15b8231010a34a2077c00d08fe00a4427818310b624e44588d7308f21002014c47f005203bc0068d73009634ec0ba83bf07b2355c6be833904a6060c42b885b128e24e44388921045a364c34086f10466020c216852b0e2508b601483d91aae012c69d8d7d04a60efc0068d73067211fc0c18857128e21c41ed83dd01de05d463e8c7f223614f41168083085911fe014800d1ae6012c69d81cb03c6352423f8d908a7b31fc63e802907ba0f6c88d83d91aae03bc0068277085a006c0438d29052e0a3c6ca8d490d6a0de40e2442d814a0df601f813086d7022c1224029885a0df40258d3b18fa31fc0a48d7d04be094c6c98d5707ca446c1be80ef001a35cc0258d3b02ea022c6be80a50672097c01480431b26362c37d8687048a0aa41b58d4910c6072c29e437d801a35cc0258d3b11660df21fcc277055244ac6ab437d885a40748038463077e361c077800d1ae6012c69d8c7f029235f41fc88b11272216c83181cb03c635246c8837d21c634a40b5815b14194076803842d219e071c23183bf203a418c42d8939214e35f280ec00d1ae6012c80e8d3aa19f401c07790cf001a35cc0258d3b203a29d2867c00d1ae6012c69d81cb03c635246c886af05f606fa831c1831af9407619f834120c634ba803c04b1a76361c077800d1ae611bc57c88b3867235f2452c701048510b64278d871afa43e4452842d1aae442c077800d1ae6012c69d81cb03c635246c886af219d10b687c800d1ae61194077804b1a7605d463e8c7f078629e40e581e31a92364435790e31a520a4c042822d10e62524459900706a210b2803ca79160a070c1cd801d00da01ac59183230c0a1e042f148a5a1c235f487c800d1ae6361c232884f01de071c17b818310ae21644a3894910c621c445283a5203a0d441ab8d571a920f0c8038ae91b2a0a4c35a8d29221f019c0e250e19afa43e40068d731b0e119442780ef162e0f0c6ab90e1038e442e0c1885710b2251c4a48863114a4072870c00d1ae6119407790f9162e0f0c6ab804b1a7629ec87081cb0486352433290cea1f3012c8858d3aa1c311940258d3b14f62c5c0e583c31a920aa46ab50cf8552090400d81c0a147022c120501d909e361c077800d1ae631fc1b582410486006c00a8021004602443358701064634a46ca8351022e0a7c1d2901d15d21024505484f801a35cc0258d3b067e0d04870447f86f21abc0ff82b1037d03be23f80ee8f271f2c3c946478de6213a23fc24b1afa00346b9804b1a760ce423f8d490396060c42c8949114a428c1488d951b32012c69d833908f60e9c3e78646a147092c6be8d73009634ec19c81cb0306215c4a390a3109e433c6ca90738d42191e3ae8d9088ff00346b9804b1a7635f419c824b02ea0bfc23f81e31b221abc87186471a52361c042829320e511fe0068d73009634ec19c824b0306215c42c8947129221c445290f908fe0ac415a910e88ff012c69d817508fe06fc00e80670cce1ad41918d291b2a0efc04286f3052e08d2890cd951a5244763798297010a08c287cc00d1ae6012c69d833906a20de41d284651b0d11fe23f800d1ae6012c69d83390306215c4a38871038206f435a8379221d438e15986af03fe41ea23fc00d1ae6012c69d81c703c611fc0e050a38de21bcc6c987591b29060e0258d3b02ea060a839c4650786428a3cac055051e05d43ca81a50c9e19540c29123115d1e560ba886310ca251c4a4885710e6061432888ae830706143ca81830d02365c8648d92a0c706446cb4ae581d60c6a457c085051e08c2427c2910d46433a323c2b106f206fa235c6010dd21fb21ffc06d03810f8e0ba81cb0536068a1b5c04b1a760aa41558d491b0e072c87c40ef84c6355a006c0ef07560032071c091224100366be80ef06d235241b38d8701c60c641b6836b06a200340258d3b07c6191c6ab83ff0496097c6c9808b0df60914157846a8a7b251c42b818887ff012c8318d7d077e0ffc0258d3b1a5e00c4831817518fa31fc29e4647809634ec697803120c635f40ba8c7d18fe094c871894710ae14f60c5911d0d0a36444278d9687c7003432382710c8e35f4071804b1a7631f463f91291b160f8c6ab825318fe31f400680e30c8e44a46c583e31aae03bc1b48d4906ce361c8398d7d06a20efc0258d3b02ea438c4a388570a7a44bc88e86851b22365c10a8ae48a7b012c69d8175000608b44398547129222cc45743e3808e0f8c1f2853d2082203a897cd7d009634ec0ba8c7d18fe062c0c3911d068e))) (q (q (ReplayFast.packedGroup 6 0x55a3bac23f0ce11bb60db838c8caf040c07e80268ca7132c28b464789da14f647485279296233a28cc6050772119a261c445023e406a233c113026910063d9863b0da619c4401873b104d0ffe08b813487f31e643ce867087bb241c42a4359920a241c4a24353929e22da189c11320350c462938626861f18dc8334187806a061a143c5f50b650a0604582c120e108d635c86b70bc508be402822d8f7e20a20d4d1250efe009433840e58d7220ea014c5e30d720ffa007c665001701840e04007809634ec0078d5f219a003c6af8029046a001c6c38d7d08ce002c6a480e504ee00346b5804b1a7605d414081a907f622b44a38871045e08b20d4c1750ca219640d44281801e357c01480071b0e35f423380e52162224211ac029000e361c0078d5f1afa119c07290c6845b355c15f90f2805300346b5804b005234ea005c00f1abe012c69d81c9001a35ac0038d8706b2039413b817520c6215c4a38863111a0684005830e8353062c002831483071a3482686ea8303216c49c89210e1903960038d87001a0a046b5400f800e361c13b800d1ad6012c69d81750302365c19a86850eee003c1df83cb1aae0ab415482af1a5235246ca805506b21a8c0d4886310ca251c4a48857111e0c4c00291090315003e0068d6b0302365c3bb804b1a761a1419a827702ea060c6ab80e51a920ad4159822d1b2a34a4042823510ea24e442d8891121a0c54002800f0316196c12a869f050d03960c18d57001a35ac0c08d970eee012c69d8335000e361c13b817506b20c44449892d10d221dc1a98d290576365437986a301c90d4e0428055224e08d20c1c00d1ad606046cb8777009634ec19a80071b0e09dc0ba82ad05520abc6948d491b2a0d6402a86a3062242540d44181809634ec0c181810d0219ec143d12d1b25060e0038d8704ee00346b5804b1a7605d432a822d1a920d640c18d95055e0aec6ab8d29079601540d48865129221cc8958d7c830700346b580071b0e060c140c3c11af9060e13b804b1a7605d41168d490caa00346b580071b0e0d643798d57055a34a402a81a910ca25244478659030508b615482b521fe355a0c0c0071b0e00346b58181045a0d441ac83531a9235cc15a81fb1b2a1a7c6c882fb050108b61168d95056a41cc6a4422d8cae001c6c38277001a35ac0258d3b02ea1a8c6a482a90566355c69483cb010a08d443a89391122060e0148310830306046c9822d03063652116c0071b0e09dc0068d6b009634ec0ba82af056a0aec6ab8d491a520a1c1ac805510ea20f40d441838302364c0038d8704ee00346b5804b1a7605d4116894910e60a1c6ab82ad055234a46a4805506b206a443389391256060a143c1750796095486b422d800e361c13b8929030703dc6cc4181a1921d8c6c88d7d000e361c0068d6b009634ec0ba832d0302094c6ab82ad055234a46a4805506b2073c28c911f031106060068d6b009634ec19680071b0e0f0413b81750316215c4a3886310e208bc1fc8d571a920ab41ac90eb1a5103960d480090469001e0258d3b01ca355c886800681cb060c0258d3b05560af46af81c91a91001e0c1804b1a7605d4003893910ea08b46af81c91a920b2c1649120800f060c0e38277001a35ac0258d3b02ea216c433890d01ca060415882b7057235246948d950396073c02a86f30d4635cc6c881a9091a0d4400382811b2d001e0ba83350eee001c0c542818fc20ef20c0c0e51122216c0c1804b1a7605d46af81db039235cc6a482cb05923654694911d10f222d44929085001a35ac0258d3b02ea06046cb83350eee062c00282868303012c69d817521921e5c0c540e59122060c0068d6b009634ec0ba865303020a0469780e5050f437418a4281809634ec3428d970d02364c3438d8b008e151c8204183801a35ac0258d3b02ea0a046a482b1057a0b2c1648d5f1aae3654694824d223a21d449c885b03050a066be82811aae00346b5804b1a760cb412982811aae012c69d90630f2a215c6948947059e191c6ca4007800e196a140c00d1ad6012c69d82ab058a357c6ca86a321fa218c4a38857219a00346b5804b1a76060e8318029865a35f2006c04b1a7605d40068d730052357c0ed8183109e130c2008857128e218c1408d49050e0f746c3853d1aae0b0c8748d288a7b0f746c38287050235240c1884f0986100442b8947001a35cc0258d3b0052357c0ed86470f2a441a143c00d1ae6012c69d80291abe076c140821b050e41540c1884f15090a1e29e8d29050235240c1884f0986100442b8947124e218c0068d73009634ec0148d5f03b605d414380911b0e092481186ed1b2a0a14351888903461ccc2318351214114f61408d490306213c261840110ae251c431800d1ae6012c69d80291abe076c0ba82830f2a01546ab81a50d46365404590228503060c42784c308022174496893710ae251c43880291abe00346b9804b1a7605d41ee8d8706f20a0463e8775216e14f41248d291aae021488e82311b2a194432c86b5038a0074191877f1b321e4c6cb4c7d87ba361c0c1884f0986100442b894710e2012c69d8175057a0b2c16491211aad14f6033847f044a06f2261c0290986357a1eec00d1ae600a46af846d0306213c0258d3b03b605d429e827707ba355c4598d930d02096c1788289030922ce37d808b04d6) (ReplayFast.packedGroup 6 0x233a48dc67515310f6e13183da915f05dc457490b83a634f2483c17b2151190e0ec905e834305dc0d0431582f60c520d2c1770349068e0bb81a2846305e4118423382f208ca254c49d095112ae24e84aa895b127425645ad8b2e16b20c2c1750309062e0ba818a8aa718c42a945ab8b2e16aa2d3c5970b4d18be3178642903b18cc40e415d8c6a057240fc633103d206e319881a904718cc41145598c6215622abc6310aad154631885508aab18c42aa418982ea0622478c90711e123d64a488f491872524461485992922162484c949123d236649888d8909b24c4426486f926221ba2e2c9410b8923ee4a0893e8ef3252c3bc48f3929623ca46bc94b11ad22564a588948c27253c30948a9929e22a243dc94f10f522d645a892e91f322d448d48c9916a2322424c8fb1091229e49688a68cb7251c32d48f7928e249a3bcc9330ef1196e484865a91eb242c32d461391ee184a479c8f90c25171647985c491e323d42e248cb91e21712264c8cb0991450e35081a782ee069a8a0c3d9048619ac1208021064141a63bf9068a23b050c875c11302c920863198820a163181487550658ff242c21ffc3b307fd0a1e2cd82868c9318ec324468380661a0a827c179223940a631e904e9ad71a648324d3b8c7640a225dc49f0975130624f84c08f0b167c3c240f18b4203c2325c6370c9516ce2cd85b28a53128c29444bd893e12f225fc49f097d159631c85648c9b18dc32644d78942135a2b3c6390acd158e31c85628ad318e42b4456b8c7215aa417c63b105d209e31d8826905718ec415404b809634ea006c00d1ad50fa608b83e882d318f40b441638c7a058a0b2c63d02c920a631d8828905b18ec416501b8ff2406a89fc43b150524a63dc8928a11f0984847513d804e195c0888132a1c315f48704d878fd61fa46d787b11b0d44ee0a1811f089e05ae31e816aa01f18f48075139899a178a542c56d0af615d45948a85165544de30086e30fcd059e31e8166a22315b42c7858922222ca2259c59b0f4212ca43bc7a10f3621da89ac7a70f522ccc58391338ff208b2898c78f15f144be38b9072a25b178409a512b8c72132c2f1512986860d2c73e512789f2178a87bc445023e0e1a462d0f71189149e263903509d2149c46b5123833e3bd2890c309160d444681a8b2aa21f0e6c3d487d4a21b16142a45059a0b2122a1a9c3530915442e3fe87fb0ce144260cf8ec891a3250446851078ce20fe43d887e6a1ff1c7c87f51058e520b4287fc7170ce143f63fc8455216143e63ad875f1d9d25363ec893b1273253c319894d1039224649c8890a1eb1c8c40a50f38fee18cc20e87af103943ae3db83b30fdd43a61cd87a90fb143863628073094e13b2116c63d08a608b22d4c5970b51437631b86488b6b17dc2da483f93162222008c01111f620fa86bc7ff21ad41462cd9050a1af112c858422f8c7608ba867c1ed1a8143360988133022e0ef24bbc4cb12ed43262ef813291db241c47648db929e236a863c427214142c631d90b08b6b166c2da50b78d8a17c403984c70aee13aa858c7491055429e391880c9b5f1ed436987e68b633aec6d782971da112ce25985b0a03718ec3d988288627113431d83128b6b1e7c2da48e38c7a406a45fc7550fcd220e45f8882913b18cc450889d120e250447189530aaa183441150a1833e0d9284ac5892055421e4aa887f926221fa838c8630fa9419e17d8490a0c71484313438581fe009a1c1c3830bc20e12541c7bf098527de082888f822e17e409a44c38c76223a223c63d098508be223822e8f271e4c83848638da224f23c9c9f710c6401c3c94a81873e29fe3c787d494fb04fc1b183d3113622ae4a588aa94f7165c25385a694f300dc0524899929e226253ac74d20e5218e431863b0ff2204453a8a7f0c9619242e68757104d29de3ea9105113129d653d906310c741c454189f710c62a042f78a7b028618f4319906710c62a0453b87a902261ddc8078d5f14fa29d42018a79072a1e3c3fb87d5103a4216427893a91df253c47785c4a0e71ee43de8670a0cf419c838ca7f203b18dc80e506794f6218c54088311506418e3fc905513ef05bc4fb50558c76251422085e1105141462fc85b48c8b18dc2c985fb0c8922f645f88bc94f729ec3c9816d13ed41364aa88e1926223823c9c79314fe410631e901d8bfe192280bc7a9072a405a3bad0450ee9402e217848ea00f050c4384d998b3e189a3bac44307d60fb418c87749b2b40340134d8b8f6e1faa6c3c6dd0ce235ce38b87fd1019357e31e8433203535261a38e7a9a5f250444e4d298f6a1ec43384c7f8ffe203a63ec94f11320d8a1a9c35312992a1629089778e8e158a4a2c63b0882403a49bc803100219c2494c59f10021e12492c2971ed124362cd85b4920b166c2d848e9920e2412467c11d099e178a200c6dd0801228e3a6874f0ce122263d9863b0f321e743fc888891271ecc31d8441111f1fe4414488d86123e12444c82710ef1cec3a0867090e7181409a486390c625dc31e814320a2055c53f817314f618f430283b90226413c09c808700ba195a438c63d0872047c0b243ff8c0a0ffa434c8bf1145219e30086e30fdd218e4fb905302de29fa42dc6fb0489215647e884f929e253241dc7ff0f2f1c8c40847958c661ebc208881c8f2705cc53d4777820a)) (q (ReplayFast.packedGroup 6 0x22a444c87930af6451458b898307fe2be45838393061214c43cc879d11120c740ca84bb16663df4738841d0f5e1f841b081cf1f2d14c68a28b1715f20ffc58383090c0a2cb45938b29094e22fc40a8b330e121c7c3fb841d0a62065425d860f1d4a38ac1a283d2801b2cb48d387871ae61e4c5938b2d226a2ca42bd9145162e260c30283ff1b5e2be4583830900e6205438f867122161ec43c287e706361d8400e8017010200328d7c043097944d689a9199166220c459991ad8ff21e5a8ccc605077644b46b751358e46160431485e70f2601cc8cc8b3110621b1459987f9101a1e1c57c9163074212948128b2b216e234c4a187d702de44d45095199a28a260c30283ff21ea1e6418e91990226050c814813301e20174043809f004d46ae30283bb1b0d46a602186970981469639487471656131c4bb4d6f8c0a1b941dd87ee82431d3c5938b2f165a18a42f3812101e635bc59891a50b561b4447f85810c5d46968988b2ca2a318a42f3857b094e45426b7c0f3164e2cb431485e71ade1e1c3ce85ab0da223fc31785750af62cac5948723204a011c2604d6f8c0a260c07e8c7f1b0e2be458b83bb02520ecc3c98b0706360c240398d6ea33f02cc05c802682431d3c5938b2f165a18a42f38121165215ec253862f11fe1b442d391a7165a1d3c59381211652129c59786290bce15ec31788ff0da2169c3c388fd109e18141ff8b07228a2c5c8798b33117f1fe43d98827117e2032090c74f164e2cbc2c087230e9e2c9c5978b2d0c52179c31788fd11fe240442786d111f623448d485a7094a409459584c7234a2cc48cf813100e213ac362879300ee179c314862f11fa213c8cd809902de284c88e9029024203128d2c98307fe46945838889166643cc8a28b16a3532cbc59685e70c5218bc47e884f0f0e46948d3d131166143a636290e8a34b1c8c1ff880d160e1ffc3fc8b1721e62cca8d1d03b02ad40962c39024a33f0e3c3ed87d50d8a1ea43c983af160d038603880e0a3231fe4888c7b3104d44263d48b069b2f1a6c85c474f965e2cb44c18d9700fa01fc03c879320764444598919f024604a432b8af907420264594857f0e9e20c40b78b33142643f48c88aeb060a06f458382e52211467e8d189832076180c04c8027022203c409a83bd06ce44748cc511180fa01e403f919f025244428cfc983228a467c8d1c0a5010e46648d0c1132051467e37190b120761c8c2c780990ed21dcc0138305022203c43a2873f063a0fe43c09136a223260c37187e910ce1e643ce87b5221619c4846c7171021365e59686290bce260c6cb86e7233e03cc57c908d165244442b68589165614748d08b310f1e1d3c2d5883111ce2ccc44c88db02de284c0a18113223a40a418991910806029c58b8b071ffa405a8d0c6030776219c8c9c5e1027144464c18d970dce2cb48cf908d1652040c07986030c52179c28b8513098a132c25290b9165616a438f85710a3a239c46d85510e521da2846c58f2119240e47089029d57044c09c4d978c062cb431485e70f26464c8cf810315f2064c6cb856d1d562cc43a78831166605bc5098143022646441de81389d5703cc30186290bce260c3718eab0a2a12942d488eb11b244427fec5c10aa53aae08185dd0ba2175c26784cd226e195c81d879d07f2442c1884d9781e62ca43018b2d0c52179c4c191a116620e843c785ab11ce1b4446d893d1b2e1af436f86d50fae42e488587a50b7e1e9c2888b330996209c59587290ae225da6cbcb290c06145c28984cb0fe22cac2b88d971d5607947fe51a18dc6145c28985dd0fe244da8cfc603233b466c09951938f262cb44c1858f233a03cc57c908d0d7a1b7c36a86e322162cc43c783a10b56239c36880c9127a1f5c3d285c30f4e1ea45998b07226a209c11788290e92284c3a38b1708062bac595813f01620572846d08d232546762c786030266177c28b86e32199466e089919982de284a8cbc0870cad465605a80bb0cad464e04c8656a27b045489e474f8bce03cc8948af88e9b1d3c3a683f8a323114c0b2518f8b36189c2d980430a7e45b28c6c8e112aa20828c5c65d0cce1e8a323c4a70c5a191c2d45189a0e216aa8c3c03f22d9461602184bea3071e0c8025165a2ca25528c0c0bb205145fe04380a4a2fb25448bdc6d10b5545762c4915ca2f3047c814517783661f0435d5175a216189a8b9c5c30fa945c62ee87eea2df183440d516da01a02928b5c5230e7a158a8b4c6ef0cea1b2c38791679212244a8b2c8e10aa9458e276853d8a7a169a8b0c5c109d1457e3fb87a7106220722afc6ff0abe14a28aec4cb0ac9456e885880ea2b3131c2a9412188aa113c2248b33160e43cc58b411b8242046a81bd0370b4d455e8268550a2ab236447551298c521e3c89451538aae413440f50e1a1c240a28a8c5a9229f1b4447f862ea29b0464013514b8d2e12fa431c8630b4d45262908562a28f17f432651458292055a894c62f206e16aa870c0a70aa5431e3fb881ca1531a3425f505f83560e2a809c7f9104d34f643b882692ef14742a8494f808e12fa4a5c1ab0705252634684ba928f132c2874941807200f42d9493f824224ce03185e28237046c01348d591b62352498c5e921c124be3d790c681ef1a7c07b492d8722404a493c3492251247e2c48976830f1a1c0c348cf8c7a) (q (ReplayFast.packedGroup 6 0x493e15788a4a38b47143ec524d96ca08a45d9524b83b238c2922c2dd1c853d3e10481929e2f04fc8fa841b24893c067808f171e9e093473a4f1784a2095472c4f019e2e3c0412d8e4494a705bc52952498d2a0652923c01920e5491644d88ab079d490e38f87a1101949061818494a36b1b9c8da50c78f4e431a91fc62b0c5d48f605d80b5004d48ee2ca92398ee6156c3b55237808a01242d952358b1e1c8c3b944c3898620ac39d90728a6b14d447f52338be64372276c4a509d948c60b486230bbe15aa38ec71d102148be18e87830f0220a2916c23704e948ae0d786baa45317d428b5227807e010c2d95225807e47da8abc72f098e14748ab8822a447442c40852218ff22ccc69ec8110ff22ca469e521f8dce145a8c1c3ed23060f9a821d20d02d2059c08e9042a43b41cc41651d38082474a90dc087018929d64148a7510554866365921791f2218290ac7f71271484e8db880ea423173c2ef8514a41f19ac3d14869a1e621a48dc51db8082476a906c14b02320592905cb1709514826789824d1e95481e20d810d23ea04fc45083dd02b9481628e8554a4071c94408514d823a4532708c32d1c2148062208828a3ff02fc0b351f5821a47d28fec1450a52189a8fdc7f9104e1d5c40851f9828a055a8fbc14302ad14de31684a70a6d47d620d9016a37b16ac8de834ea3e72dec4188b7ea3e3204440a91ef8ff61e8a8f6c24d04b6096479351eb84a609547b351e9a3d210ac2108a42a3d328942118b6aa3cf479420e8429144d47962128419084e29528f1c0472171478641090850fb1215641088550c5d1ab631685aa8d571ab435585e2a3bb47742b251df8c5216aa8eec2cf0ac5476e8e98811102a1fec8ecc6990f4514d646b8534a2c31a2c8b051d782f209340c34f9b84a609647884d499f36475c6a48f8ca3af0cc419a8e989f373ae47cd8fe8a39f1c8c8e751d58f5e24e649c862ea3a71a54139819aa3a318f431d8460a39f1c9405251cd8c5246228e5c5eb0f1e18b48c451c98ffe0faa8e3c4a70b5147161ac862ea3871e9c3d48c02a0930fac82483e6a383162c32551bf84d6216a67fccb71a360cb467f4f9b865a3e6a434c86912b146f64768896a377164432551b9883a405a8dbc62502ad46d626585890a2d12d603f83af022e40e2143c4b502120a1a8d9c8430e1d46c63a4882ca34f1c8c81251a5875a46763db8866927324e447e519b8e4615228cac6010dc6143a008c01110be400a6c5c3ad1b1545863448814a2ab1fdc210881ca26b442440a5067886e419a898c32907a52d165a28831168544be3a591218b0e159a884c7630fd12cd62bf85811669415e18f8021002e02927cbcb330ff22044348863b029210d469d84c30dea174c85e90729b5f0bec218849091eb1d1c2b144c98f4e1f5202bc8f500ae1322599c7f9101d2cc634887a2965f1a4437a8670847f08fc1f64b2783ba3d7258bc8c910c12c1e37287e895f31ea41ca87d695d7053405a8162801b40740064a85815a456229bc5a722aa14da4c1c62d206a45542d348d591aa14d243bc5c512a500360068a850bf22cbc4c181050b6a24345988831166618ec3fc8877104e17843df8133026a25041de918f024240ea542c00d0bf22cbc0828a85233604d2542c00d0bf2041448687870b6612948a28b1720ae2c9c59789831f2e36bc59885ef15f20e3c1d78aeb160e24ec4a187a90612226442788d321e62ccc31d87f910ee209c41585e10bba100c0998a8506c601c48b050579f2e01fc597800d0bf204148ce4f97801a2be42fc8b2f0f2604142da85b3121a2cc486684a50f0e17bc1d080711f2e2c9c362858120ad3e5e00685f9020a16d48668941130601e47bed03b0eed3a9608a80809ce31c8c715c71f097d36be3cf91aa965b0e543ea4aeb871e0ebc88487d49427132c2b1474f822e04e2090c077022a04ca006c00d01e604843a78b27165e2cb431485e7130636bc2d588e711b638ac5098311166220c459987f915d635b64138b2b90222ca638f912e8623040c30291ab077635bc3ce85e10ba617643da813907f2442c03b865720760c42509ce2b165a18a407985e71b5e16ac368893d11ce236c57c8b270f26284c59888310d8a0e8459987d70ff22bac3d2882694271e4c596862901e6179c6d785ab1c5623ac4698af901fa2c9c4c186051656187430b87fb0ffa1ffc58b832114262ca42538073233635b427483f9098a1ed42f146138a3a184a509c7fb01fa1ffc1908b170ffa185c30e860515f2260c039816f2336284c8148d6d07f21ed404c85e300d2195a6b6c6051306361c09483b3224235b2715c581164d2cae596862901e6179c6d785ab11d6234c59389830f2e2ca4253807302de13a450984c7022640a48ca8b2a9b5f2be459689830f0e1e3c63f8b310c0a361c6d783b315ca38ac885871f102938ae6b9880d0e3e19c43d8878495d71ca43a3874916562bac26388bf815e155a006c1210e9e003459745318b9a1784099400d964e2cb431485e7228a2c5c89a8b290af6129c0069199166220c459987f92262169c47388eb1132236c46991a5104e20ac2e685e10f7e100c0998af9160e01c48b09016801b2cb459391351652129c31485e70f2600342d388eb11a614c44988b308a632cb459391351652129c31485e7001a169c47588d911ce) (ReplayFast.packedGroup 6 0x247e31d891e830f05d40c34d5f8226357a259c5f509654c1e3fb840b260b1e9c40e48858b362212838d0710b4d15462ba84c70aa1157e31380930abd4c0e0a78162a603167425086050f66178a97fc5cd07114bf68f8895ea21b127c251910ca5f7070c48552f987721ecc93a52f18f4e48528f8d2f1093e492c8f852f78412065a8f8c0190046198c8e791f09ac318944084d4b8c5224e2485cd311ac2242c71d81dd1a954bc697892f587721262978c15925e2204430b87ff0ff20ee46d8849325e70bec23052f18032008c8e745378afa14da977c01900461ffc8e78810a5db46fc24a52eba4b609d2974c7ff10214056301849f09421b9c80a52e786061262972c30109314b8e251859d25c305243ff862693c33d846ee827d1e41276e2c3919a93b315b46e3919b13b215c42bd89da93b327842ba89d8a337127c251919aa49717e492552df8ff218ec96ec4a30b3a4b6e0a18626a32b180c28849f5a32a20dc41a89f4a32b275441889d691eb128c25088f49ac334c46b08e63039a3b3a6e3c49f094246526d8c6050b3a12843db81170bc536966e38db10392369296cc1550c4d4b5e4088f8987d63a168df83ee9cef39dc7c48e85065a3e9a7c4c327064a3a5273bce771efe0ce47c452d588621252969c9cd094e2742962c25b04aa3d4c78c872781161c9a936c5e70c5d251e2c489468c2306ac221838a87a316bc26043cf87a218441e74cd18d521bf433846498bfe1922576c0ad01562bb2664c0910e0249b264eccc9258a334412c8c9ca58b093c9624cc999d632841298cc8a37f022c8df84311165344e0098cf78036029265acd13196a096412f8cf6996b328412e8cb4a1e3010c34990f0a5a330c467cc57d184d32de65b8d1b04b233e2683ccab1a0e09646774cf199e232ba967c7450e7e19c2966c45d03560e22965c6390c7a004c00a80caa5932e0c5c388311709348614b8d20a57b1cbc61c4c9581621cbc64a4cc5811646fa321c1770c85320e6628cb7039a320a685c6190c2e18ec31e83eb07de0dbc95e4cf199e209646855217a42e1b22963c2470cda009a962c24d19514b0e961847d090233e2961cceb0912346a689cd1319d6096c65452c186de4afe35781bea56b1a3c95a52bd857a117a95ac2110076065a948c2052569339e2ec863b0bb618f49484c7791ee244263ac6b5038531be63b8c6f1942078463a4c6f83ce076c6374c7799ce32940ee8c76a577142c04041b98cd206e401352b98d5e070a95bc06100ba0b4a65fd29514c532f62118be8993332646738ca1039632f264cd2b71932076c65f52b783a2072465252b58d5e01840e152b38de208c2958c63d16fe4ac4215842114994ac631d863d14c6107c608506ba0d6413a957c6b5037d4a3e03381bc96ff4a3c5bf4c7198e232f463a81cd194131c663881c903a631ba638cc7103ba32625c0c0ad17014ab6377870e96ff18ec31e92ad16fe105c51352ad8c7618f4204840b14594aae2a6901e998332a467581c919814aa601c808086c30d8495692ab19ce072c0f092a8a55b0d840e38ca1194a07440f38c9919e631ba955c1c70392076c0ee8cbf19e631da954c1c706c232f46798c74a54f01840de4cf380c2330e35781c0996333cc6588c9903be330a658c1d5039232c2679cca119e6073c65e4ce18c2e480a4fec9fd1412109455749fd8856109c4fe4a03815e02ac5014c8ba54e322c14f8ce0a54f0a541498c94a54b18ec31e83d908b94a8e20b84110816290a950c23707dd4a7e0e0801f0ce14a760dd8388a53710a420e8a4ca53318ec31e8b771452108c5c3529780a24a0a94ac41b18214a4e35a81c0a523117422d82b107114a3e31d863d082a104c2038a54a51b01440d3528b89ca1b2a93bc6390c7a021c93b52198cf61a7c90c8184a5131a7c365528780aa0a7494148cb8ef2232a942ca89152e108c4fc52838d460692940cacb159215c4563527f810e030a93ec1a524f71b2c93cc8f910d949de02e80c29a0b1ad483d436186c2341467381df194949d630287ee8b870cec19f8e9686c30d8467981e319410d860ed81e919610d7e1b085c306bd49ce04882bf048949c6016900280db01b4033856484cb1bec13280e2a4df4204387526d858e0912327c64f0caa1c3a706d26d1c1a0d14735526d865e0cb46fa526b8e5e207a934c4c70aea154a933c33f065239621bdc0ed06f60c7a2fbc5f70f3e2412932c74309a2158a931c5050d1a00f426045378bd214da930c6890d221f9a92fc5ed0aea18ba074c0e9011e009a92ec95512ae238447485510b6e18ba92dc08b0491496601e868d0a0a12fa456c7f9115a204292bc2af048922b63fc88ad1055492e08285b29a871a4c34b88149a63350c0ef81d503d634c26a1d24b03ca073c6a1524ba49634d292ad2551e4a3a441268f64a4ab495412782591c9d495673182531e15494e380836a9cbf03ac19148b19dde38ec1298ec4915b1d6424a4891839e075472e46598ff22042328c19f0f250fee7838e5f04a63d7a18ac31507f63a7c12e8e8a87f7096412d8fbe862b397c7b7825f1ebd001633d800484673ba41498db2800b0f1c1fd8005116222b483f90990316000c11940058cb219441e383fb116241fc448818b000a0c52591cb0106122c8a928c41b0832288a773ce3323a63b9a922c2292489))))) (q (q (q (ReplayFast.packedGroup 6 0x31fa478c7f926462ca440647d98ff2480a3c6c8e111d518d631a8c0d082e307231ac4090846310a296cfa9068a3a1a28fce0d1cfa3dec1998e1880af407402b4473846a070a186c6690cde1f0c99b4179828e187c08b9337127e195a02bc52d08e603f402b814918fe1ffc89292d680af11cc081810501e614b43e28057166622b43fc843f10221a44392819b0f46199c3bd88270eb21d5424c83b5025206fc485900b1541015e31a815923864dfc9a28483071e0ed49d693ab027e1fdc982895112a6255c45588fb1a5e0f740bc8fb709b244b45ee89ad1752165c2f5853d021a0d8c88787d90a3a147c478815d061a1e3435f8056a25b472c8fa8bfe9f6f470c9b687d50fb24e44323c6c51795120e24992f3093111ce0ab8625101e204434881470a561c9438b8fb70906180c05280370086491c23988270eae1442241c52b225a3edc456848d087e055c31288110e4a474c4078691076a051c8a2852d0f8a461492587a30cce1bac3238bdd1542120c5e54647814a191c805cab515262aac05592069f6f055c31288110e4a451445991d3101e1a44295912d076a051c0a2852d23e24dfc9d5900b091a3edc301930d004e00dc02184730a2a1d842884fb78a561f148c2924b0f46199c3758fb6a0173ccc751937d27193ede31286190c3e14ac8b68647802600dc97d452da75e14ac1d5912d020603cc24c82db092610dc80589f7227e045c31a830103263edc5ee8be515422ecc5b2862d0f4e04fc3fb80ab22aa191c2f5895112aa2f2c368853d109a40e42d4852d01c1191e039857d0d8a191a7dbc0f322fa0e847d58e89068e0cb47db90df1f054ebe1d592e6a25b12640988157225a00dc30c862522da09c440853ad9766472c60c5345a68a2f928becae115ba2ad42f5862d22f94eae55a8aab021a2a84570886915554e463c79391021a2ffa985d24b0bf204143bb930b093e0a1c986903aa7532a849d3c39b17514e962f59188a747004c05253a1810e4e629cfc20926e54e760888026a73709b47a75345a386319c9a28c02a733017406051b1887e46c29cbc38b07061eec1905379820a492c1da813100fe00f49994d97876a4de2024c0491b2d4e560799144a7271d5c413417b8f4e1fdc211894c82f305e40bd83d6a7231e3c6338c1910d22ffa9c7c045212d4e367e2825315fd4e2e64e900ca7131ff41235387837a06fc0358234a70b1ffc96b5383812a09229c0c2591d6d42ee18b90baa6ff4dfc211841b18054dfe60e842917d54df67e28e29068a3a8a9bdc32f1f0542a627e90a8a0131a6c80442f785ee123a9bcc2fd09314dde267807b0a294dd60568552a6e71a641368194a6e31a5c02190b8905b1efc416536f8b92189a9b6c5eb0be231329b5c72f015e481291fc571247d0326064815ca6d308ec1f653678d3206629b2d365084610ac5bd5365983a107c5ce5363a01a473a9b0cf2d1e22096472b535f89a615aa9aec30109294d6e7a78e98a36f46dc40848638d8a18b42538862817b02f40134d3b886a34ea9acc62302ad4d5e38f9184a6ab17bc315878f206d4d4e1148f2ca56316249585351899a1aea9a7c42112714d3617d84949adb1d1c3fc8d6ca62b162498a534b8afe24e2073c143201e059c04380e6a69306dc35d4b2d8f522cb29a3c061010140de2bd84a7206e18ba898c6ad14fe0cec898517d88461e9c3fb878f22fa207253bc39514ed4d161ca91caa0170eac0a487ff228a10bc805810307da4d0e045826301494d063c3933f8bf24c2299ec78f0b554cee21f88ac87ab08a41ea52a38846485253dc78f14f54a864a08132a27b44f409c4bed881e10245f64a4ba546292c52a502f80260054060410982921ffc950410182020424013502d8292110c8174a8388a22a0a786ce6523ce3c326e2c149205936ae6f18dab04a6371299cc2470cbe066a99bc4a10b3a178a8fec0210b4247f2431c5eb10c54cd615a82b1105d4cce92585f922964c2289ec5cf22794cc615582a907154cbe32f86650dd54bfe08880f0a25b171c2ea8134a19317348964f5d822a01ba7aad249032a1a644064483894e1b147fc447d822e4bfc09c44738b964322237c46f08f2120c7b6446f9eba11f47d5446988d211e423784831ebd11a62348f5508fa3e72234c47308d23d4a525c40914954cb628b85110d1a42e2995c5f926154ca60b98bdca64f0174992c03701014c8e3fc8749104d4c863018133026a01fc1de531f82da05cc5374a7f8bd629fa98ec16d02e628f298dc6032496041427f8132a633180c925810509e604ca98bd3070fee0fc4184895111560f4a29ec5970c5a23ca273c53d09cd1f4e3e985b90fb54c563a58a12a62724ec4279306a6232084826920490c7218c3ed4a778f5229dc8fa530f875e04e282fc4510f7e045c1d7905ea61b045403c8132a617492c98487a1230941c62f8862d094e1e3c8385309820a2432224c44911c5483e32f920ea5631d2c815529b823e113c807529985da0fcc24551c78c5a471a073c11d01ce009a525c4050816292a90cc1df24313c5e1848f16a25317bc89446478bd2191a8f5c411253547a69589298823304640b145c38686170a8f3c24d23d51de68f4881723cd16662cc8778a60f20cc98353018c764c02936c62924d90f4634b83d0a56309dc95852578e02495a7a7c03b1e9d) (ReplayFast.packedGroup 6 0x1fe497c876310214fce1dc849905f60c0424993ef25d24fca9fbd1f70226040c9f653d5886e10bc9ea53bf826204e408185d50bb604549df4e8582923a1296ec63d25b93b5e1c9819f06123b5a52ac16f14a94fd61fa830902fe39b29f9d3d508c14fc61dc8493093218141db82fb27de4ba49ea8461022640a49938138a7df0ee424c913510161c8c3b193d70ba617648c390c8a7b7236c42793da93ef0eac4fb41458c4a05149c653ed828645fc0b153eb833e0a92598c7b50f6219c41fc8b30a7d31d1c8c845678ac6159c26980c08fd718143f553e780aa0a0c0d253e59cb63a040ea8e32a7c7050c0b353e18f5e0d929efc70304854f7617a92cf0ed54286089903891e71ebc41a89388b7b1ea41cd90a08a9f16f42a788f2905f1efc41753db8aae15542df916e845f08bc3df82490e06209a9ecc4e3095109a613490969c370c6c18e801d0cce07121dbc3b725cd37d670c8e1b068e37d29ebc3b924e94f561dc8605022e0fa41ff87b72162362c86f821719e60e229e9c7b31add09163828244a7a320c4579538382de282a9b6c4411159477e25a8792a093052404c80a320912fb62c786e30e461da2525cbed14950c5e2f391de82a3054418b530d8bde4db28e3c5e9238d47a6301930c96ff2dfc8f44119829604628ccc70527050c461889198800b0cb400251578ade455a8e6c5eb2399458e2f491628a4f15bc29351b18f6646c28b8c5cb22e1445e3ff8149222d4f3e08285b48c23110c308838b036a02029e6c6890d5219c236cc6d90fdd42ee18c90baa783179c9e053cb8e524e529e4c01f00461284060856496631b743f448f18f0e23c249fc1490ff218ec971893f16614cf62f7933ca763110c9d88774a78f177c1c553c38dbe4f0a9e2c04102b12fa620f8be8a7871b5433850bd8b3a42f29e0c78723bd4efe81d8626a77b15e46114fe39fc63cac1288f6aa777198c33787a2a7730ebc30853b78e46163c2a453b58b3e1e8a18bc31725fd2cb63c78b2ca67b18a499e53b385da0bbc3c951178b36445c92551218dce143a290c5212241418e31c9062897312e42d953158a424c52897c521225d02f62a285410ac502de05b80bca76306dc16b53ad9186244a9d5c5c10aad4e562908583142545ae8b0876aa04b161c29092650c72132c8b593950e4212c481253958ce241146cc4fb784520a8a598cc7f25c61f6440887d30e3e199c2cf877f1f6e411a3e9c8111662203a1acc78f24da0d643e953919b223a9c0e68efc9ebb06d47ae538d8baa04546ca537f89a2178a8c9c5cd23251bb622186eca4871fe492184c2a6fb1a4c85c529594ee4a545fa5345805a1a040c443d1808e0f42209c40f08252f4e5e9915117c1452e45a886c921b16cc8a5890ca657015c569494d8f4e253298dc045032545ee3c7917aa10b421453f4bed882e2fb298cc1d3252d4c266a190b8a5f701149b350a78ff2429a966c06703854286086842521411f4e1d087d2a56305fc73e518980ba009a874c5f121d145ce2a191aea2634b341c350718cc6009a209c41316d514a680685289efb019c0604cbd82921dda3e9c6c50fa52a16257924a94f722d443045bb8b7645ca53bc4291979015e80e805690c71474896405782da015a3edc5eb0c5a169a3eac3af154112ce3a3874917290f4e03f91b482f71f0489c415984ce431202bc05702f60f4c25987ff13a6056486b87d910c620446b68b83018e003459482e11b9e1d6441344b380ae0f4c0a484b30fb513b6125916c89671f540bd84b50c5a17ac02b8c430f4e05ec3018bbf09660f4c56083a109d9218e05380ab015a2e0c9588c368fab015c621817b0c062efc25983d302922fc43ea87db8eee30ea3eac3950f4e17ac31684eda72a46221e9c05702f6180c4e983d31efa30ea1e9c05702f6180c5df84b3181a17ac1e98a7717e10f4e02b8bbf07a605ec25a8057177e2b043ec800d02fe0bac3df87f910523d5422883051cd10f4e02b817b0c0612cc6068c430c6a0f4a259c7870f1e4c2461d43d38fee4c144a988fb12a21b4445587a7027e05ec02b83d3187617ac89843d38fee4c144a98d2f23ea2fc408b895707ba23ec3d3813f0c06274c0829309096640f43cd8ac107421f542dd815d014e02ac056931926362e0c61b92cf0ad105ee02b8c270be2274c2958bbf02f64cac61d862d094e1e3c2d388e711b62a146b68c3682f7015c613857d0be214ac62187a702f605243ff932b187618b4253878f07a641c42d384ed186e0e3c1ca88e711d62b0431c8bf1109e236408b85330c1a146c98286270856174c3088b8282f7015c6218c270be214ac60686350fee05ec98286c512a2254c56086d11a5e47d45f892fb187618b453d44ed8afa17c41d080730d8a218c3ed8c3b1286492c46984eca5f717e4082933312824bca25dc69309754bce08b83af026d4b5e3aa880ca48f4c8c22b8828a2fb2b041d08bbea07b045c03f83af20793df60828287261a3df21e9c62d0ae614742538a8511ba235c299417b8f4e04fc21187f702f64c144a88953115623ec3e8833d06560f4a81ac573206944b62b98552950b15f428e8a8481f3128407c510f812e046a82ec7bf104d402e1268e989f6f417409d4e0d8f520e643ea4c7d92760c1c63e4d3d882e104c5ce4b2b8f7a20ba4d6c7f916564c8a49fc7ff1a7a)) (q (ReplayFast.packedGroup 6 0x1ffc8b641f183e22dc43d4810d286a0bf43c3848d080626844a18b990bd61f5c49d889906c60c1c4bf8bb6928717e4082914524961ddc098813523a200f40a241f1a86a0bf43c3843b173a1e9c0f887d70bd627dc5cc41f1a86a0c0457783031526045c24682db128621bc6fa8b8d207201c40f84df5928621bc1808aef06062a4ca1a82db00e607c60f8817f16c905360a68162924f249c3e787cb1fb9249e7f487cd1fbd0bf62468b651c3250ec73582fd0a5b37d4493852c85fb0bf4a1b4e6ba3a6205270cc48d1c322054137938f1e9e04c270ccb65091a45d4a0e8331067a0dee1a38e6a85fb2d9424687e91ef62bbc17e8a931c320dec9ea87eb16e2464c1c9807110fa44d4a18c33122e944d67c08d67068e21f4735437b891a44d4a1d837b10e538665b2848d1c323dec577826f102950765b2848d065650f27bdc48d0fd22d94125941d213e3866a1c943d1c3250ec195cf7b06560d047364f7b9cfa0cd47bd4e19891a50c470c543d891a2d94a1c8e2522ea50ee89a9432a873170c4938fa8a83b0fd463f8b7aa26b0c045779135283a2dec1fa8b64a83b1dfc63f51358efe44d4a0e9437973650d65b283a106062a4aa0ecb9b091a100c16d941d1f521f24a1a8fa2a26b12343bf9134a86b1d8c40a543381d640142178320a863123409883ff21922dc493a8393042e2a4aa17c02726d3054c9b45163894e458aa16c2850e694c0e0899302a2cb1cbc0579165103550ae46d884f12ee16fc40d5429875a1edc1c35427807e039aa12c42f09253e260a487ff25d231fc3cc90051f11508e21e934ca84310dc9a6541f96521d64809541d9f563db42468fc4a1c3131c28e90e0a8370814040440188022004888446b877611aaa0cc88918fd505e15b82cf0ee150569ed88fca8273e3474c832707723eaaa08c11500f240e296dcfe51d32095479651038ff218ec809882b0ba61efc96d84569283250448640a18d121fa204dc09b0142009a0b2c11f02c922be88188aea81f0afc357907a89831a34260540d8a5e137c25440e58b9e0dd40724f8b8d023e2a893c50d224d039607281c300d6178aa05cbe7178620dc5f24f8b84be2a64840818a9d2f309c2bb8c369c2b006c00a8080866f0cdc7c5940b068e0cb470a4337a81a503c74b83371cd9503e19783491cf150366f98df7066237f2a05cf8b1c1e0cd47124f8b86960d141998f8a9c43502c01880351c41502e6fb80331d194ffe1bb9290a7fb017488e80c2a7df04a40ab53ab8d0a0d2c0188188a75319ec0c4538583960622436c86d10f200260d28009046120be08f882f23ff18940b54ad98bf61932566c60301f2009c03c8510956f10f48ff4a078cae47da4bfc1492709227602e921a8297052c56181732751052e4bf901d15be05bc5039007223a050c8fb81131abe2ab4201843d0882058c07e8103010e2adc54a8ae3014e2a8c01387f70f5e0c240a580bb15b215e43978823113a25541b188e12755235e02e92a88297044c1c7894515c61ebc3fb911d087a2a54089894515c625fc8208adf2052029c8fb80fd0206021c013805d017640e456c8acd0af21cbc26393fd104500e621c811f21d60eac0a58039272e173483d83870cce0c82299c8d70a653a9609a8ea502614ea680e8adea3eb045c08285f90286119c88e816306ce113c09992a100ba4fba837c25520dd157e3fc855f104d3b560e681dd1da928ce98e8a3302de2efa6ffd1f5275237fc1978e7aa7530d141968e16a3eb3a6471383331f1947166c284e31f9d43e62668514a1b7008c00c80a4a0e31a5c8c24ee78a4615aa768d20715693b362f791c49d7b436c0cc868f0a292ede5bd91f516c92eb62f585ef17b903a63d387a9175900e609c813500ba00e40744aa5a0e2066243ec03b21d90a9e88e93ff200e357c21e8441054e12341818301280a21f45db88811d7a20c45d68b69033e2a9275ecba916ca32ee0cf8aa0976f2edc41893a8976f2eb41cd8aa491033b8c75e825704a63b9a43ecaff06cb20c458142a7888210f420193ff014e401c6af8bb70e520a9c5f28bad16d21ea47688cbb054a220443e8641108a34bc766855b21f22f6c3e785570b820d9265dc19f19762a92768c499087a11045b483b505ca2a92153c7a710622ecc5d48b650fee208c4aa887f1da20a9c113822915fe1c94a04c499102a500e13a83b521853b460cf8aa119770ed424c4bb7888210f420193ff200e357c089863d09320e3c1da8bb710622ecc5d48b651542067c1728ed119761cbc5eb940920b61c94a018ebaa81320543b5876f22c2162437586670d56501e2fc87a2976f029c5f28bad154a2edc5b485ef0f52067ca038725102a1dac3c386bd0fae24ec43d889906be0b9476583c70541501e5b48bb7160608a416e8ebb280b0244120540384522bfa9ffd00727fe50061da92e6a7ff019c0de82c92239352e5b18b5d0fee352a950c5f9020e4a82299c4a70a654ff68268556a7f704fc086841b02b94fe686b893e978b15fc2c08bc4a51719d4350928aa7e319e432184a9118621929f7c087004e4e640a592fea7074e0c5775175a2ea39e47c583391f0145d68ba8e97064e3ea28bac325065a3a1a850c3b909320c0417d91350f3a4fe49f793f127e6204443390a10c7a050c089902927ee187431087b500f2486c4ed9174a7f3) (q (ReplayFast.packedGroup 6 0x239c42781731776401c6af8ba717621ebc3fb90f3104620c43948bed17b12b360708b632239269e07e810301322b322f6c0e1223a269c2f68bdb16c711043ea49b1877604e22f6c0e1134e47dc2c0810517aa18a42f6911d080605cc5dd89aba00e357c5d38bb10f5e1fdc49c883121422f624d3d1f701fa040c0899029014e447420189a716c620d44cb89ab136226948cf8b5e9363447421e90a116cd26ae5b189ab0aea131c8fb80f3022640a4053872f1362155c3f988dd0da20c5c3c3880e96c7269c4d9c87b22de4074089902921420a9c5f349b19356269c2ba84c723ee03cc0899029014e44742018835132e1cbc2ab88dd11c21b444aa831710461e1c3d287af13622f048038baa936342843f583b3174526ae4d3887b23ee04140899029014e44742018be1106a265c5de90a117bd269e43d857523ee041407e8103022640a4053911d0806269c92f926d0c12181c5f089ab24d2467c4708b6312aa49aa4d3c87b23ee041407e810301e6044c814911d02e6029c47e88db24d218342ba88ff0da2213c2f68403134e26c421e89a5233d269e93589a727822f824d8c6070c1a2d7c5b4900712721ebc5ad49a7a4d643d45e9487ba3ee040c089902908031f648d6917e854b23f447f887b0da20a9418b87290f0e10024d1cb670e5e2f9a200c6050f6610043f34997906217bc2ba894d24d2236c47088fd12aa18bc3049304929b17bc3d3860d0c0e24e2498c787214d1f560b98bba81c340740899029226a02d407089af140d03864d98113205202d489a80e1106a20c48fb87d52142269432b47d59362195a070c0e11366205c0899029017e44743ea893110e60ee44a649318faa18144cb9135022640a405a81051366447420186571356179c3148173134a24c449c856d0b02371c4d34997822640a405a91350c7a1e9499b86568fab191c0b987d4929b451422c47d581c226cc40b8113205202d489a80bf223a1f5422c89a50cae45123eac113205202d489a87d51362281a3eac7d5136644742018931260a255c4748113205202d489a926d1356281a498cd5f1366044c81480b5226a1fdc4a647d5822640a405a9135017e037c3ea8997140d1f562c089a301c224c45d286030fa9268e6af8113205202d489a894d9346281a498c5810ada26cc0899029014e447420190f312aa21fc3ea85cb0c062f1405191491f6e2bea3eac9b301c2205c0899029016a44d431e830d140d191e08291f681c350ec4d98113205202d489a901d01c220d442689af0cae0ffa070c0e1088e26cc0899029016a44d480e911d0806050c49889af1766195c3fb83ff08ce04cc5f1838f06ce1f548fa92ff175a009c4a6807d0c8d24c60b9943a81c350ec4d98113205202d489a901d0c0a2134070865702e626ba426c83510662f8a070c60528764074070817317c50386301943b203a03840b98bca81c350ec22389b3203a03843fb8173176503864d9911d08064c144aa887f0bf2172ca1d8447223a044c81480b5017e4074053840302e62d945d98bdd05ce50f4070943f17a1038680e8955109a254c46881132052029c49887d501c204c2a1fcbb316ca028c2c38aff048208a479e543d8ada15f45e880a322922bfc7dbc7291f6d50ee223911d087226cc0899029016a44d480e8403134a2efc5d786570fee0ffc5e08831260a255c474943b0bf2180c5de8bb90b0249b2a1dc9b3223a10e480e8bbf022640a405a9135134a195c1ff8bc1106217bc2238baf0fee100c0a1846702660e3c1d78367129a2a6c97f86c5004e01f45dc49b38b9a407488e89b3135e11040b989a48b9b044c814855f816a44d4503431da2660c4c88e8441022640a405a91350cae050c31e87f9063a171c2e690630abd45be0b98bc28f1b14743c6912c8aa3497c39788fd11b6213c8b785508dd31ba46e151598aee4562a1cc72f10451d363a69190a1a7052486992e8a32f044c8cb9028a86f044443953d988421cbc3fb88229b87180428b49ff93fe107c2108a0893ff27fc2158ab89b5b2a4c0b7911d13f1349633c93d899e7071c0e581e303c236b46e18cf31a49002635186f305220022a1acf251dde0a3c6f04e39a86a38e40ec9390a86b05f40f293909e6b069493c86c89aaf3cd42718d56a3c3105439788330f4e4782595c1bf255e2caaa0ec72525d14fae2578548a71f3f9c79682911de94e361cf87a710661e3c9d251e780fe40e28c7c2e527d5460603382bf03790c760998037004e1684078831d264220043dc85e307fa209a89ac11523013f7641888ad14413e26082918e9ef718b49d24e6b822e0e2c09c8135148701849544a258226058a499c0930189102620489331486101c5124933880a10345134413822a24ca204c409082514a629486269c33070c093823489af13dc03184d696db2ddc514841b16d937d608b811308ad3296088938c99471e9c53f4aefa03a2bba5dbcbb723da479c7824bb79cba3a4c1288e4892ff3e248a24145828a42845cd43639f563a640e58ef485fb1d7420041f181e647da0a2c145145610cc5bd943505fa1234181830115262bbc5b2817f07ea47dc8258e7c828b50d417e848d03e20c0c1808a930d8a2e3457789a1028a2d940bf8362828b180c098813502ae01f42ed814486c7504457789a12096040c32b8ca3194a39f404c83f516f6) (ReplayFast.packedGroup 6 0x130e9e88af088d70bec96a444d8806109c24a82fb15dd042e0858b108897050c9f6840f807e055a115c3ab045510365108831143908ae115800d106e40740af9133069b05b450e422b8756003480e815f16aa1fe41168bd481eb407407a410f8f5e043420783f10fee0c2453e40f581ea071c087800d04560d343fc88290f7e2c448328aef081a26449218b290986406c3dc882b27f22d545a78aff0f1e19cc588922f164222941848f151f263e5481091d90d2e24847378f8f20fe061a1a6c22b01ea406c087800d106e44745ea422b821e00341dd815e821f03d4920410b962620c458a40f5876a40741d7800d02e60eec006815f0896100c5ed844d16422f745a78b5515fe1e3c2f58113162226440069029063a050c07a8b3b1692029c4c6898f04ee071c1c7801100ee486a07ac1130dce4c84079846b125a129444b88ed0b590046318878f0bd6165c18483f10f521fe431d84c70aee146c80987290aae237446f8895115623ec2e2892d069a0f3c57c810b021e03d411586c10021146e2e985310c4e03cc28d892d0aa6211444b4bdd8ff218ec2fc81431f112f6e13b93f908ad2f668029144907f1e7c41f4bd793222222225c3bb08962bbc578863f106e20c40068af326da4e0a225d01d17ae0ed4006815f106e114422a844b15fe26445888a1d16420be43a4932307e2481c5948f17014e1dac113820305a52f5e5eb83b500192f5e5aa815f08aa2f560b88a1e82bf057c5ac883716ad057e419883516a9023e0af808f0ace031a5e9c54321512f3e3469184979b23e43674bc9856a4a4a5e3c02b00e92f162f1837708e5214e3508852977b1a7c365891121960a4432148538d9649e44294bbb91ee1cd25dac5f912092eae0ec8baa976300dc043932705762e9c5d6d39501492eae35084e30cfe49ec3214ba7856e4ff25d2c1cf0d42015493e4ba389fe220a5b4c9191093212403a4b5f8d423cd258bc03b25ed26ce01e8e2a936319dc3e486c693571e0c1904945a03a05cc62e48e5822e4ee21eac3f307a9220e99984bc8bdb0acc7be45a9962e061a200c41325510f268a685e2854b18144d840e1a23a044c8148403014e407407091f7020603f407489af17ae467c5b282a5177e401c6af894517522ecc5f287af0fee1cbc411895511c221fc8c78aa1076a479c5e58311898e15dc2ab42a5822640a48fb810308020a9423191f7203a03a44d78113205203f4081919f223a2f94426831116c611641f483b30f6e01744338080854b03a480e91f7135e044c81480fd0206467c08280e117ae0a945e583c90ada15cc5e8887b17ca02643018b6517ae031407c805d2822145c1c786bd0dc62f8c5d691e08793044c80e80e9054a2f2c814911d080603848fb80f3020a2f744d780fd0206467c1e485b70b7e26ac5b28bd7014e1cbc9ed882111ce255447092050aaa2f44303851b0b5212949db43c981d240748fb89af022640a407e8103233e2d9417380e117ae029c88e84030bda26cc2ab88e511c222f44418955054603a480e89af022640a48fb80fd0206467c5d982a517962d9417380e1223a100c90d9411071e21ec2458be50792207a4d9d01d01d2044c81480e117ae26bc8fb80fd0206467c5b2872f135721ec5f242a581d240748fb89af022640a407e8103233e2d940708bd7014e447420184c70aee17b415249a38e5e454a2f6c313088e2f945d4872f0f5e46342ab42a5a03a03840748bd723ee26bc2bb84c708c6044c81480fd0206467c5b280a7223a100c5d982a511c2255443d8be50e5e1fdc40f42a596ca155c2a987290e5e146c8818be481d317b407482a502e62ee2152c9a321fa03a415287d582e62d7a152c2a525be268a152c0e923ee041480e82a526522ef2235c60313650a9631485e723ee268c07489ab0faa03cc2bc926d11fe1b442d484a502e60a941728a9b00fe4f4c5b442a5934644cc0748113223a100c81480a713561f542bc926d02e62e8c2f391f701e618a447f86d10b52129487e80e1054a22745b442a591fe1b4418b87870f660a942358a9a854b067c1524b69822640e41c789a3226603a45d18603135647dc5e083bd0f523b3435e89b3a6ee465a4d1c0e9134645ba074c9ab13461f542f691f7020a03f408180f301c2044c814911d200e251421e8be1179a179c31486030af218bc47f86d10b520c5c252878713662f9c0748087243603e402e94110a2a0e3c35e8ecc93670ee437187e8935726cc4d1c7d50bda47dc08280fd0206044c81480a7223a205c0b98579134626945de8bb9233e2d7c39789ab10622f0437190b116cf11645b1d2e9159b021c8e749aba82a49b24d1c7d50af217b48fb8105223a100c8038d5f087a268c5b189ab17922e942f3862923a9268e88e843d1abe401c40b87d523ee041408180f30806044c814883121422f7c4d18bb517561fdc3d78823010e473c4a888150da24f024d5d11d087a357c80387d50af247dc08280e10806044c81489ab159a0ee4a08921a96c718343fb8b5d17421ebc4d34acd97be2ed45d585e70c521fdc8ea49ab8af2205c2f780e9129a352c4d3c5790e5e4594410860924b91f5607087d5134e03845668bdb23ee04145ea86290bce447420189aa934f03845668bdb23ee26a40828bd50c52179c2f68bc701e64474201856d0afe2f3c4d384a50b52)))) (q (q (ReplayFast.packedGroup 6 0xf5c28d87f9045a00445aa919103620c7696b87e88023146c9b6800d00d60f5c3fc822d16220e644c88bdd169e2bfc244811316420c2487e8aef0f8a10144c6898f0c76050c18e9029169214c405381b119f63d243138093018a0c14a08805d038e004459d45318ff218ec6b990a7101a47f4a0f831b1e91146e28d8b5515fe28741eb8b21132201ac2988b11083604349039017113622542ab87292026432407980ab15de4cec00688f11259155e28d8b5515fe0f5c2988b11072a2c841848a1d240e01ac0558aef26461d243dc90c920f23dfa298d13f0a4f0d34006451b97ae2cca262c02f1a491036a0f849887af264486b9419127d067677281df1d9103d67658dc9051e3c12058c4a70a4d01ae03580b123221ecc30283b307721fe431d80f50fce06749718888833b1ecc99187f92036115c96e888881eb1f8496b40b18162414c03540b180d602c400680f5106a26541d9810b02e2288207ac0b101ea00340358793071e26445ab8633279e0ecc3028aff169e2c442cb84110f5e042c50e810f021a2c8441d92e918fe2d0438f87170f0e1f843ee87990c5a0fe41158b3b0bd2129c2d388e7113223bc49793e1098a2bbc0ce92cf0d7508ae266914503df04a43f88514821747dc073c1132052447407e810316c6467c22c40b1877201ae07a8793045640740f7855701622d54588898f131a1b0c35f87c90f8e01ac0738b5708d62c843fb841d021610f450e810d027e2bfc18491b9240e226c69788ab0b32254c1eb88230de6243c827410b8aae4d3403540e78aae4cec035c0b1203a03d43c98b5504562c442ab8aef033e01ac50e85bd084a22841ee884501ea1e4c80e822b01622c445aa8aef00d628742de889f10fe22841ee8425021a067c2ab80e7092a0b6c05593fb02ba0a84590813d044e460c8a240e78162407407a8793045601ac4c8855708c229f463f406b8aae4db407a879301622bbc172901d04562c440cf81ef16aa1b1459d87c91322155c35e91f7007e039c2468a7d246a3b4c225806b037902c6085816f143e02c42ab840d089a08ac07a879323ee00fc0738a7d102a1c8c9fb440d8aae0bec206843d092910362e2810b8162155c418810b02de357c510410b906202c40f780f50f261b1459f901d0aae1af40858af305f648d49fb840c821715d407a8793016220c40f786c5167e155c35e810b091a48d49fb410b8aea03d43c9822b203a02c4085819f10622c9420c827703de1f2490685311df6449428d457581624074206c16f081902c62ab80b126da4bf2058c8970aae4db4115901d26764e0c7cb81ef0aea03d43c986c510de2c2458c85bd11420f749fd80b11ada2cda437c557045603d40f7886f0f25225e2ab936d03de15d407a87930d8a08ac50a886f915a4884246933b0ce61fe431d86591eaa1f4c698859f00fa4d8a2bac557045603d45898793267619cc578819f235a2d0c9108f970ff22ccc32c8d6d0fa62c8c5948b4b0efe47ec2b88eda8aaf08ac07a83bc83df08ac07a83bd203a225c0f78991089b2654418899283df407444b822b021607bc07a87930aae2d5c577844d033e15d4437848d11da29f463f8815101e2c848e884610e3e1c8c077861d0ff6442c5768e5f0ee24abc7778edd078e3b12437cef9254e4a3c6c480cd1bd115d63c985750ec21d9c40a8a7d092915d695f8aef16aa470c5ab87930aea29f424a8ef70ec6036c4088d470c4a4fba2bad161102a203c6b987230fe618843fd910b16824f0c9328b3b22ae2d222abd01d112e08ac08581ef01ea1e4c57a8c7f102a203c6b9871f0e4603bc30e86170fe6188431287fb22162d140ab8e5f0aae100c24684610986067c43792bf0ec24f0c932857510621ebc5a59157167915d65928b3f169a15d47768edb078e3b0a437c86f15db1d5c22585cf0bbe17849c386ba90df1dc4957886e8aaf203c3128157007e205438f910b0c421c8c3c9849501ce02943b287632706155c00d808724ca067c0de8aed1b6d2bd680e88970456042c0f780f50f2629f424a8af5228a055c8fb8625270620448f287650ec619047f54af5a03a225c07a8793045607bc53e84950216447409680fd2706155c892819f084a2bd495f876325d2146a57acd1f1a3a4e1c77c4a7d891a23b48558103025a041409480fd024a29f407c876b1216202c0df86670fa503e695f916118e21e8c333859f0ff61dec37585e3201a03e253ed2af121645843548755244523b68a291f708c1225e80e822b01ea1fe48d6889713022c445859221166619646b6830b0fa62bd45948b0d0efe404c8fd85710eaa3f44753832d1f31225e0f7822b203a4db49c180f50ce64bf43c9819f26da23b444b8a1c91db3e5c4768b55164202ac9038afe91db1e4c0cf88978cb22ca480991fb0eaa21be3208efc908b02ac9fd8b21100a34ec21a8b2b0e8e031c6da4829825a1b0609285e28ce706fc95787bd202507be17d8495087a0bec80e81ef16aa17160b78a1e83df03d4115843d0862100c80e933b02161e4c1c787a9081a04340b78b5716422bfc3fb813f202e0c24903889b113e34bc05388ab10de254c1eb8823044e1ca4169819d01a603340f74557943e3f7450e416782d2059c2f08625240114c60df928f037a19a400990428a37067c28d8831084e2c8c76c451b964a2c0c18484191db1) (ReplayFast.packedGroup 6 0xadc053849f249627bc4f987f712b6181499b87a5004a19bc1918631093614742b98889103a208c396872b069e1e443c5865b20ee244443a814111ba226c43e41418c5a22ac29e8533079e05044ee89b104621b8c1768f4c869f127c92589ef0c5a14740899029014e26bc2db855311ba22540f8834e8b6f127c92589ef0b6e07c48de488992a6255469788e110fb3ff480c45fd8816101442285fc90df05cc8298970908b044c980483f823e008c00f929b101b031481445fd93e626f408f85fc8faf127c25185488f8f052485e45fd8f6e17f20a7c7ff029d1ee62c8919a85e70bcc80e89e88d87052422d42f385e6273c36187c713d91b0e17989cf0f721f5c4f587a70d86127c92589e705e6273c88e92dd08061fcc4d4881d073e42123ebc49f2496279c31485e705e6273c4ec87d713da05bc4b6863d223a4b746d884030fe623cc4dc47d785e6273c3e3d2df0f7305c44b646c385e6273c41a883713da27ac31d87b325be1fe46d892e3248d053e31e814f21790bce17987ff25ba1b0a39cc63725c50bce4d482f3063a279a179c0250cde0c844e1873913d600643348663003e168c3c793bb0f7226e41ca83091f020ed44bd81c303323b7c73c819f039205fc4cd8f5105e626223dcd0070d8517f631b85fd266d1d3e108887c8e73008c00f905313d205bc4b681130e6f4474814843d01891b0e8f8896c8d7f0eac24846338c3a185c2f146078dde1a04386908124e1176637d92728b8302b45cb45bd973a101c60e45ad8e6e195439c4559856641ea273c8b510f1130e1308b16892f08349b344399aba10ce0698d2681f3407407c442b810e4e8c90d40f9886610f422090a101f22dec5be91f30c8e10f42198b7d16f210f4219843916d647dc079822716b903e685080f901c2044c81480a70c8e10cc21c843d0882100c31e91f701e62b9401f80fd010e476c8e7881510224eec30e87fd0ff61e8c32e868b0f86009c02e806700d202ec2f187530c0604b43b4876b044215b4180849708562dcc54a93f515e1125e5ba8a9727ea2bca215c831225210ac4cb8b8a81f3044c8148647214210e421e814523ee1264096803f01fa0ed4094808723b62a4c94791cf121603e440a4483a39e1daa226ce7b06723e0a224c6e50ed510ae5b78b93044e2d821eecd3703a638d21e3c19f1dc23b1c1e38ef487631ebc3d48b58816318b4058430783963d62153c6270a7645b2150c7b70dca0ec43f742278f1e1ea41ca91cc83630eac3a7415f88224c5a0aec07f054904f60898448821f447c9384011a03a0042085c16d0019039e229882c812748dc2b040398bd2129c2b784c709cd00460088039214201ae0b9800c802300e4320803901ce20c40088093168a1c8c0af800d089a01ac3cb8815093218943fd878705f61ddc0ab809909862d443d180f30cae1a5c18b9411234e239c59e8b4b11b6131c39788be81cf004401c8093168a1c8c0af800d036211340358b590f2e205424c86250ff60c0c3bb815701321e4c5a987a301e6195c34b933d2822469c4758b3f169a234c85b40938a5600e4049883102de4fdc50f409380720044295816f27ee288201cc09300722c440088b57132201ac0738b5502161ffc6af8daf143a2bbc215810d0156124c24c82db06061e4c2de819f1142227c1ee887f02ba0a8409e8227128631fc1f7877f0fa5042e0498011007201ac2418b2101ce2d540498039162201ac089840d15de47dc814849915ca0a9c1818793251e3b5a073d0a10127003401c8b110022057c5ab80e715fe0e4403589911ade2cc43fe85d90ba6024c869911d1642043c50e40e780d60044006815f16ae18142ba8039162210444c88793072e024c0858d8715fe34046818a1d0f3a0fe4087910b21a62c82049c6050aea361c1fc871725d2116c0738466807300444c8806b007200340af86050f6e42c43f585750dba0fe4885908c807300e4577806b20cd00e60358039284a00444c8806b001a057c30287b70fd615d41fc871725d100e613b8117002201ac01c800d02be18143db90b10fd615d437283e907fe002c86f83888073125c1838b2104ee00e450e813f015600445ab8421022e01ac4fb90a1169e12645aa85eb06061e4c57f90ab07421e3c28f80f3012625444aa89570da223841ee85ab0b5a05743038b490b821cbc2ac40938f4e17ac21087f704ee208c9ec8729169216b4368893d0fae1b1459d8589212a40e45098093273116b635685ad168212948d3449784ee045c0358039143a02ac4fb90a1169e12645aa83030f262bfc3c783a1092e40e40988b3b01fa01cc6b390891ae9125e24b8037274202946ec8dd10042422224bc7970e46189440a815721be4e846e84039822e26440358439092e05a418180388b8b045c1c4842f21bd169e08b813920ce002a2ccc115027115d63da86d30fdd155e21b800a8a631ed43d88773165e1dc2206c2fb087a125a1b2c427083a2ba20d8c36516010046008800d03622ccc85085a327761fe4035840c8a3742040c3401182e600420d8c01100d61fe40d883d716a2262c41b800d081b103440843d7a4420c7624f924a83631fe40359191107e0c72008c01116aa46443fc851b045a2c449b6800d07ae2c844c8863b00d62bfc1c88309028606c467d86ff17ae46443fc87e9101a24a49e641b180d6)) (q (ReplayFast.packedGroup 6 0x276c01c464985ce0b8400641798c3205e2306c25f2589001612980048bff17ac59645fba79200e22f9c7c10dd917c620b8a76895b00d425645b9a09a0c422abc6af040a155c94845b18f6a1abc93a4591836e0e2a2a9c47521f51546343920b030d153e0308bc88a7b116407c84608a6b010c8788547245238aa274c2cd1a09118e3409002810b09f404292b2860f3a2474087c91d0d06760ce830727ca07440eb8e62833b118c0ce81db03c63b3a231ce331c6207a471d43078392073c183440d8d0249c2191c2c70cf90c3617890bf03450bce3fc882a829f17746e141418772181475540cba83a264201cc0390ffe032c3e2849f0cde492c3e940398072050480e89c4828300e40a789bf02e205020a7d1f1028305040a7814105e600e44e286490cd2032c3e281130c7a17fc99b866f107e1f0a179c0390282053c06582f3022644748148403014e0c344e0899725be2722186c1410c06032c3e2883f061905a639784151041050606581410072259417989710af210344b885ef10624ba441d870912d614743158535247d050601c873912c9032e2a7832300722714065816913e5032e19180cb13a613a429e40cb902e0c8c2748971007227140a082f30cda008c334801f082e118c06592e288c70094337831f0292118c40b87ff25c60fac1f7845f05564b0a065c5511342032c3a98c948aa31edc2218db111ca0ecc681897d073a26ba2a7d053028113a601c81410646414c0a789c4890715c431585b90b7e18bc481897688ab0eb4a12440d82d225d2191c323007205bc9778964864705040a780390646224c22a43238072272431e866f004a36c419189b508aa18f46d883b909061032263c6010a2911560b989be879b05bc4b24169900a18ec3e34141828225cc0b691f113a9050601c89c70046007c981813d018900e601c91f1079a05040b4897287ab1e9c2f787f710624d3a1e6c03923e205a401c814105e6127c925896f0bd640744b885790c520f541e6897487ab1fdc3d388311272100c210849505f625821e6c49f24960f1633786630f462cca167cf231e120964726419b90621e9c4a689a682d30b3c01cc16902e6066c01c81690c8a05b441f8970833700e40b481410336180c3228551061b008c00f863d02264474814830d08aa031201cd01d02d200e40b989dc833705cc0b4403982d205cc01c40ad9e5a3db41288fe480730f3401c89e5028227c42f882f3098e05a42bb80ad033622dc45d88a911b6213c47d88d10aa60c4498390b70c1e18344f9897d078a417c4dd89311c190f1639483bf0cda008c334801f04922684062840705ce05b41ea897113220f1417f81c51b760a442d8419b828227c4011801f09d22684062840703360e644dd811702da40a44b844e98aa227c4274840b253626ec1cc819ba532066a056c0a7015a46844b8419b8146264201cc14113e20bcc2638169093e14ac2b785950a9e00e40cd84e30b2202bc06789a105f23dca2c8c2f30a3a05044f8849f0046007c8968deb11c2030c0628955260e13a687e89f283370bcc0a089f10ade1474263819b26ea16444b8419b8be2127c46f88d1033613a22c8c1130ade438201cc49f249627bc31680390f1e26ba0cdc4a70335153e4f880190cd2198c00f86eb12fa020436280731b210f360b481410a9e0f3441b883325be27ca2a7c14102d2153c41b855182da25c22a7c9f102de25ca1e6c5f313e105a60a082f3093e00643348663003e27540b489790a9e0f342a889cb01021bac2bb86c500e636446c6859113a617ce96f89f48b23164491992d28aa3153c96f83cd028227d432289d2879b153c0a089d505e615444e985790be6275c1e688fd109e431c201911c8be7153c011801f022643f4406455182d225e40a089d5093e19a4331864521ba272c37587b90be61b149698ff88a9f259c80e8532879b127c936872c878b114c417416982822754179872b02d217ec4e585f10aee0f14051872521ba273440a85f30f0e27449698982878b006401187b9014905a64ea89d70f4e274c2f789f50af2275c3fb83bf0c6219bc0128551139a1474315923f12724a8c47e88ff080610744b388db285626dc08f8169014e154c2a783cd078a0c847c6455193ae028c80a83bf0cda008c1238579093e272c2a886290e5b492c4e845518fee24e492f85510806107447e8999136e213c17c81ab220a206a2fdc49f094217ea395c72b203a274a2fdc5fb0b264482395d2df0935155605785548bfb047c0b445c588a608b408f91fe8b6f0b3406245a78bce40da241c2f30cda008c334801f01f210f4057872f0ea603140e284828a7b47c44b844839ba6375c1aa8db8859f044c167437ba2ea120c1bd832a890745d419e832a889b0c242269412828342840a042cf8046007c39b41418c0a414c0a080190046007c29989670c7a044c99b9029223a031415b82cf0906181400c801f0fbe1b943718081027114ce0b789d2893705bc4b3440d8046007c089840d018a05a21a7c3b90c0a1edc1ff85a70b8a362a0cdd24b13dd05060a0816d10dd05060b982f30bfa18f46d8905313760efc012866f0646211408984630032198c88e902908b226bc16182b7061205044f28723014626440cd8f008283414c08990290c7a36c423183bf108a447422c89bb135e0c241c883f104ee) (q (ReplayFast.packedGroup 6 0x1684190815b1995062e10790ec82b700ac663815b01b231ca0adc02b198e333c07d8c9b23a6337412e80410e9e20fc66d8c8902b6062c666847703d2069c0fb8cb90d420a0c1aa830c834f00ac6638cdb03d203ec64d93670fd9062e07d8c9b0c3a125c409415b81f6326c192815b041a3332015c0fb193609b4015415b81f6326c1978331192e4bec671402b81f6326c0c5830b02b631cc07d8c9b0316412c64b802b038e07cc103820b1972333466d80510d420e9466b84e300ea211c86581a706a20d5485a8cca874b03ec4288c9a8317056c07d8c9b19c6062c1d281c703e6081c1058cb9199a336c33b87cd2012336c3508c7300a2335c01784e316d21b321d2c0fb2636326a0c5c15b0baa171c099415b81f6326c7a780fb04da326a07dc15b199a119407d8129192d03ee3c58c8901f6034c66340fb82b6333423282130f16322401880fb19b619ec1d28301031632e40e786a100aa195442c88651226450c36483510f8a0ef20c5c3a505ea056c666846504264a9c1b78cd3006203ec66d867b074a092c0ad8ccd06a20da466583330316215c86c89070782333a415c6a127cd1e2e41f84648b4b00f49be447b8cf6073c42240fb88ca0e94125815b199a166c9318cd7006a1a1c3c58c9708f6338c2d2834b0316217c42080fa8f1711940ad81291999186e30f815688cb31cc4158cd908ca0344644446598e611943c58cc721c632e40e6802d0caa2184421885f118e20ac66c83a50496187430d859f0b3a166c3b1875d19ba337c38386810e724ab49e18cd70a562522415c78b198e1d9c232cc7319b6119466d8c73005a079432a886111f219ec42e8cd910de20aa42ecc73005a079432a886111f219ec3c58cc7074a056c66680d1191209c466e928b10b921be3c5875f198d217665c81fb0ab21a74365478b98e61e2c06e8cd88f1731cc42e846519b61d6c639885d08ca033c3c58c8890bb31cc0678c8910ba336c3ad878b99b631cc66f878b19c921760ee802d0caa033c644886111f219ec9448cdf0b6e32e4422c6a10d9520ae9448cde8f1700b40ee865510b2221c42b90cb074a092c0ad8ccd0d0a154c65c8cd305921cb2342c285263119561d2824b02b6333480186850cf6338c23d8cda88cb166c43743a789c61e2a1d2c3a50f0e187440743a58caa056c6668ce30b361a442cf87a307720e9432a83a702b63334671847b0b361a442cf87a30f8a339400890f10ba2171c232803704261d948e7850f1c29119666b8cdb0cf617442e38c730a2a0794271846503122f344304465999e187c30e83f707ea11941f68c048cab20ac422447b8b3e166c34587e10f450e961d28cc688cb056c66685a1065a0d1c6658ce306ce44921d2cccf04b221120adc3a51972056c2328cc708f6322406c883f18e511ee06780d718e6336423cc03700c2081495d446582b6331c0ed8ccf04b20e3c0be846504ea1e4c23c822488cb056c663846518e611e641f80d319110e9e2cd8035074d119666d815b198e333c12c838f02fa166c038822510ba138c1d3d0f119ad05ae32a870c82b7056c66f861d0eb220420adc3a519720e3c2ea85c719ca056c40c8cd3074e05ac2ab813882d73394667847b08f205aa0adcccf19ca11ec394861d0ba6209c1c785c702b6336c3f784650f9e31120adc729074a32e430d85d103fe438c2b5815a88cb1ca430e85d3104e33941c785c719b61fbc0f187cf06062b8a0adc72902b60e9465c838f0c3a174c2e38ce5104e119400586af19b61fbc0f187cf15c5119666787290c3a174c41384790ba2171c639802d03c23e2c56d8cdd0eca1d8c66c864d0a2e15dc2bc8aca874f056c66783a5197211ec1d384650d5e07fc0058c7303c22a2c3978abe88cb0e3c2e985c719b61fbc3e792bd17090e9e667847b0e5211e41d28cb90c3617442b590e302d7336c33d81e30f9e1a7c3648917114e0e9a0adc2fb199e0e9465c82b119a6119430f861d0baa0acc0b58c89056a337c2e9933502b6298c40c8ce490df136427184e519ae45cc66c485d88f20e9465c9219019e337c2748c888fdb336c1c785d30b8e338c3f687cd154503a60b880e9141921160088ce4874b0e9423cc339199d0e961d283551996167c1a88844874b333c437885d114e072c23c83a490df072c2cd886f0b361a1c3408cd721e23372437d385030a00d466b90f1105720ac66748458b420c7a41fc0370b3a16840439188905f20ac6598257193520ae12f825319b920762e3936e901b1a8c943914b0e6920164a28c348b87007c01180c086e30dc41b986328abb18e42e8855d0c4d0cf67d98fd7067a4002296c45720ba11721bdc52d100a170c6fb83411c490cae1bd832b22e90deea18837a900b14b42e18339067a37f21f0c18708c63f2a1efc3e107bd153e0fe854e8fcb1eec3f244f389ba154226bc4cd09e6135c2a447c3900a26843e1817313311f0e3e18805a38200e23e3c4e31b251f0e4d0816f12c21ee607c911c8b6f021c2ad80670b6d1e9633a869f1236459c36540e58bc203923c8c40916d91e2e01793f08aa300d42a841678882059a39cc67f28191cde340906e8b4f18ac2d344ad8d0e12b2042c25101091cb610192c08e570b1487745fb894617ea24bc03b092d1bb6136909e848b09cc9244095812a091233ec8f5007119be88680388cdb) (ReplayFast.packedGroup 6 0x379a57cc39f07462a824b6c72512da1c948134af5834a452c3994af3972208a460a4af184522fac0cf8ab495db4abc0df928f0f7a058c312882695d31f347b243cf879e24ea571c39920b2383226bc4cb09ad2b6e351942c925b197449645a98f6e16a256ac675255903962ea80e4955f07649454845805a211239cc02f0e71041e2fc81069557010c5e9473b8e821cec3a380390ce12a9e8c8873b0e824fa401c83f88457180c1154aa380622da254fc1d9177907be09681ee953b176c65248a98ffe3a120bcc12b02f116f645485bc951319ec5d24a87852e4aaa047c623011d29f60388e3894ef1a7c8b44a758a9a0a74406415181fe0542188c72f0621148e41a8c1e847b1cf411e852294cf18e43e0937e944f507c3b2867c93ff128425189a69007200c53a49fd84522d524e3cfa71e320a5c6ea496d846e270225cc45b14963f12083c1070971218e46d88628bef1cbc4e345b58bee127c2da879f1ae625b422449ed8ebe3f5a4f5d25b107127a62b2803893cf1b4c3b849e3983a2e741148b568c63129c7e746138c62184a11dc23d047619c401387c1253927762428f9c87a7180c1e949db882a105c5154413822618f457589b90826009a4ecc2ef05ce2a4a4e8c6e3128d273e7e88e8f039e3bb24e4c6e3137b18044a348a9882a102c5bd444f80520e22209c9bd082505962278164879f226445483ce88db3f142368faa924b37244928f04938f02bc8c749c3933609d24e0d0c304e9170e25185c2879f0d7c13c83ce937b187c0b149bb99762ea24dccaeb0176009a383cc651066319a188c0af0621148e29187069343268481349b7899a1d4a003c57d000d26d6310880e93634cbc12349af8b0e469c6a188f48b734f6439780af0b710bf61dc92f905fa12621a1cfab1c4e1b341a190891fd126a61d987b70fd5268e00a82489267442c3cb434fa1621b941dc86050aea0d3a46ec9a3126620c461e434f869e23724d3c56b0071268e41a8932934335ac13a42f7876a0bda499cc3f106e31a20cdc9331346299c88e840323421ee408989a118b2407462a89e323ee112c04b86570176017462981410af2066c62b433d867a3f5c7d9833906763ab497d8e2c9343268453389a3a03a05bc62a49a1a6da24ce617901d02e631522d4c11707664cc20a7c58f029d157603485d10c4e157449944ad8b5212b24cdc04121d926666c28e9903ca3f7a4cbc3f91029264e08f81629313052c4c4898c909b502c4268bbf10622f024c7c98f106e20d45cf498f973a20cc5cd498d95862b044188ac4931320dc4198ae0930730446068831181d243e48781c9039a25824bdc94d1ed6093479549779be20d2473349418bf225024a4c9490f4525060948940929341c4925494595422a742bd8a9e859f0b3c4a48253128925264a48e8e8d9b25dc19286cc92ef3e3419d8e1692db1c7c39185f71a52011c89b8e2a92d701042b0d0970ac220524b0cd5d04a6353a4adc95b066648224adce0b049a380a4a6c25304b20d14700494b9e520a2c6df41e792963a2473481e71a81252e4a58d7703b635924a5c1e1164d2526167824f1cc12516791824d1ec5250e9b0894320163db24a1cf9b049e39a249fc4a10946158c01c493d976e24f449f824f04ba394249fce6504ae390a49ecbb723da097c78649398dae488a498c08b125f22cc9c48810925b199c36987a29253169428748a5920e229248bc90720451aa63b786a90ee5243e4878ebf049a3b2a487c25904a63aea483c74b00724b3a482c7252459234e46993651456108453949038dae442a47ac62124ca442a479c2831d7d23c62eb850e91db18142ba83f916621faa46fc03b212d23763028d8b022e0ffc86f942891a74d9452840938bf2024a468c117129606ac9cb838b01d64322049c8510126241245fc8bf16ba10745ad48bf8842109c5d048ab8afe2b52453c8a7115638241998f4891570cfc1938e06914f396c9338df091471b4c1fc48a18076064a44fc3b50449226e0b78a92912f27ec0b7901d15410d067ce8e8b112e0d0419f8fc321be387a44bcf9d1d160c9c7c2489593fe4a12449c889150e2a2420e8a96911322242108419155d2226553842715710f064fe83c1150d21f605789a290df2a845558ed11409053e43386e3029d21760b78a268f23044c0994713918a1c4a204c4090f22217420c8425149921765f48a448aef15dc56b42e3873a0b8c24548478ba61bfc694455b858e01742ad809181220312422c67b03ca400a118c6f3052208c2420cc21188e20d4624483f8cae04c20b0c06502c120e613a8bb70021200e40088031146487220dd251083628ba415c6a1115d107e1bd90790655106e20d841f16b511962328d448fdb06cc1c545c3894200e42e187470ad51e2e02a86a105063cd2366c3291c4d11962328eee8cef20e477a46559c920c9c789464f851e0a5c77944779aba07647b2446583ca38d21e0ca97085227e20adc28502b50e9665381df1a190cc60ea882a861b08740ce879286170dbc164928e834f1ad416581c4834707dc005415b8d46068a09cc8c71246246432786ca81f74eb4365402b999e187c30e859f0b42056c1f683ef063e0d441bc8367197200ac6638ccd08ee074407d8c9b23a6337412e81390e9e20fc66d8c890d420a0c18641398baa171c09c415b8b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230c02780530e624d149d584ab0f561fd419985e711950b9604592570ada0b947e78bcf0ed10b961728fe50ada14bc39c8ac711921da44259343080e00fc71343579d321a046c283571fae113c206844110c2010c421934320423cb2227c767133111067e78fd70d0236140c3886111f20dda203c1ff1dea01445e343778ece1d7c7ef8fe709c64a221abce991b0a345c68d856d080e3f3c0218357038e26640e681e1179e14042788ef51f564cb435780e5110a0ddc9c3847305ea33da1abc0430d0236142068861108615fc9a183570e1d101e74c86811b0a137c29787390aa2231c4cc8923255a1d747f343db84fa09e46f38ef503ee13a21ccc24b10a109be34a826f162d0dce26e84a886c700ec02e9239042202021abc6f11e590b9627284df1fbe2f3c7e742db86ae450a150c0871bcd09ee045813a845b3bd4377880c82cf13642ca409182ce024202dc6a700b606920c7c3311de9059e68b8d1b0ffe4514a0e918681234074048411d81a63db2048c2e50122468405980bf017200e450340e78496029205dd1a1056e4472048c0bb05ca039c0488f6d023a27641d7846e823b059c0739007188608b45c1409185ca02ec0c7827b0b7a3f1416d811d01ce050c3bb8d1b1a2e0a8404891af1f9e2d441ed8363075e3eac1cf80e086c71ddc8d78fcf16a20dcc7eb80db06c50dce3af938f06de2be47d54091823e345c68d84b50c0605ec070855907323eac1b9912b119e1b1c0488fd70ebe4e3a1ccc39f073a2b7a13dc2db023a039c8038c43045b30c46068421200e274c68b8d1b054231043d38b010abe30da0c7c2e50176059e8bc80e6823b039c8038d171a362dec5ce8b8308160a843188b9b12b222f4245839f16c9039e1cc80e71eda125407c86771e5a047482d83230ed63f9c23f87bc823b379c08e902881cf0e64180830301ce50149478f2d1dea278c0b38af10ca22c420b3cb7b028a2dc420e8fc481cf345c68d8de720524f8c2e780f9270e3bd4147852c81770b9405d90071506114c2e280e7045a3f143a3832310023cb439d816704f63f5c3af87571eda02b44ec82e715de063c13a427b84f6101c60a8573182d09ee5c885730965059e5c18c31186e09ec2b989ed1ed902ee17290fd05ca050c0b3844f01763db44ec84410eee46bc7e782e7148d11067b6807f034f03646c2411d823a0a2c1418fe7034e3bd205dd1a1017611042ca8fd70d8f036c44e8d848883136405d8167089e468440b81431a2e447408987770c06100c22086c70f120bfc8f3940503f64e3a3c4d28f271e22840489111077a5042363c825119e486a220c2db1722267c4ce8b7117322e542b98fd70ebe1d943b38fe71fca3f7c33a86ef0d3e1ccc495891520ee1b1c3c485eb15c502ee8d08747016a02ec2208143223a044c3bb91af1f9e291c1ed938f15da07140fe81fb0cd220fa523cb91171a129c5cc444188821f0c2af444f9706113c7b6867701b2034c7968d851bce4454191805d0cca3f9c0e287bd850a3bd2227cc0d23421ef417f9405089d1ef65f88b83251e448c56044418e8e02ec48f86212332209c9c787bd0389059e0a181670882055c24a803f010e0c0405249fda38a3f7a450c703222918c65ce8b7b260e2e6a1ccc4591f8a16f41cc8b25170514b61ed8f2c87333074601841917390b961728398897312e40558b808973296c0578a28889f14b4796440198ba015c6354399a03a0e6422784011a2e346c150440189722d1452f42a18c0a1edc85883ff07d20a843718400889f0e643d993230732345c68d844f166d14b65c182290019113e3d993d30c0a26a408b83b307fe437c22743998732293c808439987322cac52f8a7314e2294425c840b260e256445e852d1eda11bc52f82ef075e2812296c2db05f2122c1d18a0487330e6452789f1135a27f21ccca6914e2297c296839914ca15f47eb86311eda0bb43ec8a1c8c630be43b38a050d8a3f7a1ccca7114be2a0c52383991f5618c47b682ef01b2281403f8d848c630be41de452d94d2294452f8a2b080e3f1459f87470a5a1884312891f0eee46bc3188a6486c74c9c6c242e595e60b941b182fb25e90d8e82988d31f8a0d3c23042e5a03a2bcc17282fb092a3db406980d91bce36141618087006e2c2c05242e585ca234c7e28461075627dc24c830106060d8c995814a86c73eac1b191af1f9e2d4402b8b2c86c7045c68b8d1b0c0650440bd9039038222841b142e591a63f142308a7114563f1417293af14090b961728f6d091a3eac1d08a3c95e72bcc8d885c305f918c63188a6e95e7407499d8b2f13fb1f644fe90a300ae2bcc7964b2fa6761f645978658967f28ac53580c7167d2d4662d8c65094e313a5a2c45b252a3f1259fc0af1bcd19de13c827d04fe19da59bc40908ae3f12527c057149d27f685189fd1e592bce5798b4093fb306c4fe8b9a965f28ac5288a1d01de4d4a596c3a117a1293e0b68c30882f201420b8a4f0816296220bc4170846301a595c45d11a63f12593c24b204e204c9c4893c8263074c72040459142064c022813086c30d8401445918f8216422e0c0ab0b812c96210842717d52c8e3dd831921ed2c2e392830128112c063978573015e4c4255bc43d156e02fc918488d88b22e1c5e18bf51822106444647ed8f821fb24edcd3d13b629ca33bcfe70cee) (ReplayFast.packedGroup 6 0x118c2a884ad10ae21842f490cb10864ab47f3805b01223cb202dc56d00e2345468c808b0ab6379c141805527ce016c0d086a509d62334477835d06b63f143958f8c80a704e48e98052881b069413c8f2c874f151402741399fca014c6c28f6d0272092c05683a71fae1034929828104ee3bd483a8fdf0c8649e4557440d9fce214420643a79b0a013c29585431f9e10347f39253050209dc77a83a720ea3f7a206cfcf0cfe3614027852b20ea3f7c0f58363a38a1314138d3ad251104e609c811d0ee641d402941399fca014c6c28f6d009e14ac2a18fcf0cfe047483a8fdf03d6471409c84c483133db4236849100190246378867f24dd014e6c2804f01223db42a2805281233db46c28053009e14ac7b68fe51d321a0412d8d85005a077423188611086217c46385431f9e13140488fde823b028c02740918eb61c3c3778fe6809f0244027818904e2047401b80a5010e0d8c7eb80d51bcd0d8e3b28189a3a604740c48fd71eda00dc1b180a5010e0dde06b8de686c7047404b8210854319ec350847b1222244c8658859034a00048014211806e473a0c7d1d710ae432c84c8009209e3bd46f38205264d062674c8f6d006e18fc0c790c50311063e31f826b03133cb40c787611fbe19ec0ef818909b213fc9448fcf122621648eb418984fe1d847ef81df0b2a26cc2a58fcf203e29ec8eb411da3a63a641088fdf0cf626640c48fd71b0a04741388d171a36436c150851300861a4c29a916d099a442a150c4e526ae1d647e78fe70d3e1b2c48988c30afe1312108c763023906263b2811da3a604747b680531b0904766c28f6d1d32077401687611fbe19ec08e84d9042221140c4824b1286431486d808b198a427400b803f0292389c6ff833f27563eac7f491250d221dfc1b4836d0eea241c9a842118cf6077443088f92512063e3ab8fe6823b3a6433d8d851eda07743ab8fe726ae3f3c8e292891222244c8658859030e033c12589431bce17643428ef4809f0244027811d27363f9474c818f04220a847ef81cf1dea153c3b442a19d3208447eb81c7006e4d0c79682550d021bc492c8fcf006a14bc15084d90e2612a2150d2591f9e14bc01b93431e5a1bc4993875d1bce1c3c8358fe68423071c01b8d171a361d9c7ef81e3039e0d8a0c7cfe5006e4d0c79682550d02063c7eb844f1fbe084426c87690a9e3bd423d891312124082108cfdf1fae3f9401b93431e5a1bc459a82ff0ed24c9c2a7840d1bcd063e01b93431e5a095434086f10ece3f7c0c784d909fe3f3c3af81871fce218447c9288831f1d9c7ef803726863cb43af8fe70d3e063c99380811bce01844578ef4831f00dc9a18f2d03fa0bfc77a80a5115e0a8208ec04f1fca024431f8f6d023a063c10880df1fad00ce25480331c4d08460e380371a2e346c0ac8f2d04223f7c0ea81e906c73bd47d58061045b049c04084f70a122f12108c6f10a1605ac2ca932700c21d6c2a58de71dea3f9c04284e715b5063e31f818f006e056479687731fae3db47f2925904223f3c297876f07b615e4547874b15a1063e7b6803702b202b40c784d90a160ddc0698de6831f00dc0ac8f2d1eda3f942ca854b06c6379c11680851fbe1dac43a87430e9620f40d1818e845b084495a816b0eb6099c0308fe7271e08b208ecf6d009e345c68d8e99023a071c0ed81df03923eac7ef8ef500c24a449ff8375224e4c920b5c037257504767f28f6d1d32096c0278091023a13640b58fd708de3f3c92c877288df14bc2a8416b89b2096c34084ff0a163f3c7ef818710c2210c47c816b0d9504767f28f6d1d32096c08e8fd70ee6113e34092591f9e061c29781758e2a218208ec63f0b2a3f9401b8f6d1d32152c0ba923b023a379a0bac25b24b21d6c7e78fe7030e1bbc42b88f715b63bd4030941a809f013c227817488a7071c0c9444f9b0a3f943768fdf04da01049a180a51e5a021c6f390ad1dea0a3c5d5844190a23f3a206c82b1de905d602780411b0a02447b68175038e07ac8768fde82eb05d4203c24b033202b21abc24b20e90666974893082eb18fc0ba87731eda36140cc84d906ae0dde7f28fdf0cea3db40208087014a099c79686f105ca3bd42db876a85cb09e435086cb11f221b20cccf6d06ee36120bacf6d1b0a3f940298f6d0c7e36140ba850709ea13645558fcf005e01043ad8fe703323bd40fc8ebc83330144342884910d505d634780410b2a1d6c2a58fe70dde038c77a81f90331038e342914b15b5013e6c28fe501223a64340804f1eda077412d840d10c223e407184d9019e379c0ba8fdf251211ec7f38ef50b6e1dca0bac05304b607740ba40e39b0a0244027863f01c60b947b683778b2a48e41abc0cf1bcd0b9674c8f6d03ba3f9412d80e302eb1d6c3038fe681c73db4029c0dd1fad013e74c8d851fca345c68d835704960954796808b009e0734071404f9fca3a641ab82551e5a022c12592571fce1a046c2804f09b2014c7eb9343007e010c71387671fbe48449448913154621640268051268a379c77a8dff0bda0ab48a0900e80a70954796824b0ada014c0688de681c73bd4154813a80a7022c92b80e3055a1c14509842a809f3f9404592571fce1bbc340802d02ea18fc68a8d1905ca3f5c9a18595007e010c3b3854b1c4e3f3c7ef849d06ee138c34f891112262a8c32d88f710b2)) (q (ReplayFast.packedGroup 6 0x16633a852b24de211201dc2af0e0201c201ac0090eba000a004c003009e3f9c004803504de361402c8fdf00763bd40ec869f1b0a14ac2a38fcf238a19e4056c0fb098900ee0018009006a07cc12240358012013c74c80591fbe00ec77a85450a8e00d47eb8fcf118e137448c847a806b19ec29585450a8e3f5c7e7803506e500ee7f380591fbe1a7c74c867b0012000c027852b00763cb42a285471fae3f3c01a84dd0952230446388f712322a1c3658de7015a266201dc03b001101660048763000500ee00182a9198900260018fe50012092c01d80531e5a09549ad40538496066201dc00904963f9c7f28003009e14ac6c2803b00b23cb402086ed1fbe19d4087845300a5043e3768fdf2106150c0f98fd71dea020e2728a9e80b336147f286ef0006013c295908f1dea020c7ef867503b2014c68b8d1b00b1020e84f800280773614004824b1fce3f943778003009e14ac68b8d1b1d321a0412a8f2d00763bd40e680831fbe014c02cc54300b23f5c53a8de681073f9400482551e5a092c00180831bce03443b38fd68107000c68d8d1700b30ab413d403b9fca002474c82551e5a022c125803a80a736141b18fce8077000c1548d171a3604ea004cfe71fca1bbc001804f0a56014c7ef869f15aa2474490909911ee422c00480591b0a00ec77a810f1e5a4e3c82782310e6a379c041854b00ba2e9c90d410f8412130c13086990d363fa47e786832636389a01dc03b0412345c68d908f00c23cb48278de70ab20acc04092a7022e0246301823480b300247f3804f0a562b54490908b122a247486580031a2e346c2628fcf01223bd40ec8aaf0c864a1c7eb8277271e0a6c6f3853904c201647e24091800607cc136908280133f9c027852b15aa248483f891d2132432c0018e99108a36140488f2d209e379c0568ef5039e0022056c2b303fa017490d9395264d0246027852b15aa248483f8e99108a361448e90cb01223bd40e78463250e061c0188de71f9e022c713805d093e195a048ce99108a361400181fd0552003c038c26306d5014e02986ed0005014e7f28fe70006013c0298d85042e3a6434086ef0a5601c479680911bce41b482740918d024c9c26c85051f9e4ab401a88c5095101c674c86810dde14ac68b8d1b04c6022c09d8277055a0aa46f38ef50d461d9c7eb92ad0a9a2eec48e40539d321a047f38003009e014c79680711dea4e3c02881cd0d46043c0d240718a56438c6f3904f10f2210c39b40538d02000c68b8d1b04c6014c77a81cd24e21e4c42b821521963eac94b928707c609dc6f38fc5012a01661ef940480a7022c0018263009e07fc154879304824afc0f08fab06de0da48244003809e14ac7b68053000601647eb8071023a00ec34a80ad1fbe02441258197038e07dc77a81390a8e3f3a09cc6a10cf2137436589111226432c46183310952379c0008cc90819024602c8fd7015a3f7c08e80710006014c0278f6d0a56151c1228fcf038e07dc106867909ba3bd404886a11e5a1b2c1ed89111226432c46181a5000212a208ec07100b23f5c001804f1d3202b47ef811d0496250c1408cc90a8e331477a8de71f9e09dc26e8a88823b3a647b680ad1fbe077c02c8fd70006013c295811c815b000c3aa807180b23f5c0018053009e24fc038824b11be3f9c7b6852b1a2e346c74c89430a8e3f3c01a8687015a3f7c0ef84dd04e212a2056c54111660f7c6628037010a0b5c02e81530ffe446a042c689198a01849488033015901c602c8fd71eda3f9c0018053009e02140388fdf02723cb43798547048a3f3c0e381f709ba19e41728ef4827302140018053007609a2042c0591fae000c7b6804f0a563a640428fdf03be04762a384f31f9d021674c80591fae3db40428376815b00dc4598153276102167b68fe70006014c027852b010a3bd40e48547015a3f3c796855109b2063a056c26b198a1e4c16182190311021602c893f0006014c0278d171a3608149488037010e4c9c08d84f90a1a178c38c87bb278501661d3800280670814a074003810a1dcc042800300a6013c7f28fdf0cea3db401d852b1a2e346c2a18fcf0066016412580ad01160a0466492530e023bd46f3824703aa0cc43c5814910ca0a9c4618807023a125c106931b1fd21a0c713411d9f56249c02dc699120d016633a8f6d0a56016477a81d50d42016c7968267012208343c9409184ce494c162818880b300ec03081f70b1e0202019cfcf1fca3f7c7b68d151a323f9c0198ef5080e0a140ea81770d3e1bbc24e867514ee2b5427084db123a248442190cb11ee196c48a888b02b6069439987ad0fea1b24178841100b221dc982403380763f947b6806103ee020426c80330496064a019c67514ee2b540f489211f56422c0948032810b000c038c74f00a5016e3788279236621b2001c00300b61dca001cfe51eda016c7eb804f1d32096c340852b00e23bd40e480851fce035c6f380911e5a1bc413c870f123a248484c907f2566000c2314091823a3322042c1c904b61a049568285123a2484865907f2506000423140719fca3db474c825b0d02014c027852b0d5e0814005807109d20b046f38f2d0de241b404240718ede016e7f28f6d1d32096c3408053009e14ac2a18fcf006a016c7ef81df02ea118a02dce99006a3f947b6825b0d021af423c8ef50392) (ReplayFast.packedGroup 6 0x4f143fd86590502488c66886a90d6a1d0c35886b30b2a098c032818684e3263c96441a183422632131c42b04e209849644065838e136432c82810082204430b861d0496025c8ed85f5110a09bc032826104c6263c25c428193ea1f0c17389d28487092c121427f9d163ef41508ee884fb3e1c74783331c4509e67e88eed1f8e19e45af427185da0042106c60121f208342ba426f8c7a0f22134d14d2051099e560816f1401056e0ad883884c309846df82791b65098e6f08dbf1bc636cc378867505c9098613e88f28483349c13e8d5082b70b1424a40d782b635f406b8d268463092c2b0411b84ce24c2071c11b0711000607180010ed608be372899a81c7038c000876b13360566107849881c71dac3b7800101c6161c0ac80a32135056601c868f0dae24ca071c00101c6000c80e876b0d1e1dbc7b38f690dde08bc408909b15561fec3fe824b04ce3d840ac85951e0a19fc375854b20421a74357891d1d9623dc1488734845f1dac34786d70cb208b6911821993ea27cc4e9883313e108563518af481c700040718203814625aa0fcc5d30c3a209a0f5c451105907a60938498834311d44ee40e381c61daa0a9c3f91a521fbc2e586ba81c7038c3a7800081c7054c000800301c606840ee8d7f03aa35120eec1eb03a63bba0d0c0030002054c0d080e280cb019406140e38082038c876876a81c71dac34780e313fe24e2071c0e30ed5076e91991da83a3138c3d241a58b961f9a071c0e30082062a071c76b010e126407141598b1200e49e140e380820564052824b01c6069487640e3890a35c47d38fa51dc63c6437782850d4621b407188430e1a1c4433f85731f3e42a47d041a580820294347876f0dae1b943ec9223007227d42c589d2834301040e390ec82a700040a98186831f0364219418780824d9c40a416b913627e20a9c1f90ed504e66b880cf1ba9013e4a5827f04fa3792007cd7f019e3782000c003107200040e3800f1cba061c09c804f1d9622440e58f651ea61dbc6748ceb0146054a027c1870272000c00081c7009e20e209cc76f030e003c72e8001038e04e4765889103963d947a9816b00ba063a09cc00f030e33a46758e5d0002071c09c81811eca078c7a94187801e3574001800f1072397400081cd1d9607947b281c7281e05de0668dc882a7022c09d8127025e14ec0b5850b00c601742f182d70fbe0f7c4d8404f80c200dc0458081272a00e4019c6572345003e0a980030022028c00081c7009e00cc0078e35112207447488e7d034201740b5876e801f000c0278033194e32a400081c7107204e474881e91cfa0604747800f01ae369a007c08b057e46040bb800f088e0922019c0030002071c41c81df03b6072401981871dde3b8c0d0c76f031f05ac2858063203a04a42ca93590ad5061e09c876a8303018401b822c827311e43b740338392076c0ef81c701164c9c0198eef0a161dba019c033230205dc7d1836f2239043e0878d3703d63a42087c1df03ba35fa027c10f0272013c69b4139821e00040ee8432821f000402c8003038e20e404582bf02ee460403381c1023e1994124844511c501661ee81dd03923512000c00302721dbc0008f671ed21bbc72e80590d0214ac2a1870f0a363d8202cc10f0002357401b8f671cba1a045d18f61030e2184421805882a704e4001400180021dba07dc621102100c6100849880131f3c7d34001800604e4001818f000200240698de48013043c0008d8300ba000c41c808b02a63a543b58aab02d63f3410c81871f4e2164242888705e209dc01892e904910006001810f1072000400890c5006e34dc12d8d808003043c0008e931a6e1bbc0048da70ed60a2c23c850b1c6a20342a5901d0b29002608780011a6e017474986ef0006092c41c876b0012142c0b58e3504321a8c142901d1cfa1654242854b05e21cd445a888a8003092c001810f107200043b58aab01f606840c08de31f964a1c88f818683032aac3408181030e034c6ee41a19dd636cc0c3828b10b2221c24482f081f72aac23c8d7b1a4e061c1458859110e154c1788d79090a0af43968d70800300040878d8100ba092c00188390ed60024555816b1de23f2c10c8285030e3e9442c848508590006340824b0006043c41c876b155600240d08277058603ec0c0818708c63ee40008553217e4a0a0c0c6ef030103ee77580fb1dd106865558839011606846bd8eeb2732017414287c3140d068634086ef049606040c340098ed6092c04586af057e05dc033940f08fe080c06286e50dc200220c7c0a3002104e61258138831312844d3418589b212fa0bbc2bf1ef905d62978f6082b703740678dde82a73f8412d8e94821f000c41c8199049603640874139833220e2087c10f1cb904768b09222821f3d9c3038f6881f7061c144855281971f8440a40599ece2a647b4404f819e369a004c22f0b160024018c7031021002692d84451646124433889f50195000e00480030eb200c201ac1270bc500c60048003009e3f9401a8fdf00623a6413680591e9e361202cc0311d3209b429580591dea1d7c7eb8aaf1226230c262844080b307cc2748de701a227b2018c03b1e5a1bc4295825500b236142a78ef5039e153c77a86a100763cb412a86f10cea1c3c48e8921219641fc48a8463030a1b2400080312286389c1ca81291f55))) (q (q (ReplayFast.packedGroup 6 0xf8c44a829b02ae04a4249415b82360c0468982fb0606123429e83dd02ae00fc86f847d010213641b9816b03ae0dda0a2c3010022204497482fb27be344c86d83030cb235848b08767198623d40ad829506c6068c117814507c615fc46941a383463f4a0c0c8110ffa19649748d61001e000c0c082ff05f200449ef90db03a21da414281fb07ba0bc44cb81b308b2386c1f18471111a22fc40c8e7685e30bfc00881fb05f20bc4137835a85e309c41ee82f107c611641bc884d1cee0a5c32a42f1853e0a4c7944285a1b6204497493df0ffa19646b0829504e2265c14287b50d7613442154295848209be043835c83a345844814181801e000c203876903020bd412588110ff61ff4310861d0cb24ba440a8727013a025c20687c50f3a1e7c9b88445085a4a7c334869d0f6a1ae4144928f0bda09bc3f181ed0822074422094271c420f844308843089e0bc47ed8f25052a3ef2227cd811b06246c6bf444186f211020e8ce931d2a3a4469b81d11d191106220844f05e23f6c3038fd8889f35a41938487153511067d182f11ae107b62208e911a6e07b473e4441888207840f18d7e888b2054974865910221fec0c082f50ed21ff4393809d012e103414282a70536104414690b108b110465458a97106a2a4a142c8150f3a27fc142440d8c3a2624138840d085a1044947806720f617b490d811f0cba501c53344419f4607946b8441184e210441e484339fb63c9414b8de0885b185c30e92a70016018404081170a1205ea208c21904d21172206c29b054e0902203c00f10221fec3fe88151ac245843b3893f1146055c3f883dfa4961e8a0c0c8110ff61ff440a90db030245849e188a312910f7673e860d1f49060618290db10221ff431086170c3a20543b483dd05660f7c3cf899726e21ae4144818111d90f7e18282b3234219644c4801125d224c41ad83df109a40441d092b087bf204430b861d03020f7a1f1cf1f1d1609547df43df8cb2262451980cd02fe34da1eecd1321b64ba4498801110221ff432c881507ba26243ce8285850a265a1eec11b060a09dc14d8bb1006e020416c835b09b213dc28491a106e6116c1bb837107b7075c0e78e7c87930f240f28d831a4e0a7c6bc43c99d2a369c14f8e8a85370a6c23243ad875a46948b8856b0b290e9e0de81bf003642ba08dc11b1de10dde74882551e490dce7ec8e9315123bc214dc29b039e076469b436b9fc23f647498f271b023bc433d8a9e86c7401c0de93e3048203e21aec40f01490d6e6f183239b4e09546df42f18cf6079490b884485cb35446c182971a4d0b061488d4485373a446bf81cd1ddd0a36160829b1de60a3479442c19e3e3f041488ee8854f4c9c2c4889c85433bbc71a81e31dc50a6e14d82951d7d0a2e33d84e300a22a8c36542898ad6131c2ca42859a521aec266828189a216520a2c6410289098e7768d4501a236ca120c2411de63afc14b8db28483090432782911bc90906794829d1b7d08be5c785791721076e74682551e41068e79182551d1d061e2bf85731895056e68986212436021c06085630bbe112a08dce3504aa3afa032d04b02ad003e80e800180ca003c000805b8e7e056a007c0030002003c03281db1ece3d9433a805b0f8a010440a879f0ac2061c12580a3038e046c02489211ec2245436786c909c61a743508d5d03463b2a116c05516bd076e0008065000608bc02dc83900b61c040adc7450e9600e44cb415991222d7a09cc1cd1ab90196001813900020564032818702b5019609c800f000600040ac82770e8a1d2c3a4822d25d245840c3806506463d943b98e5d058237244988ecb1512028c0b3415982720004001818700b74ba402d41398002000c0ac813882eb03446e441598e9600e43a2881525d2488c8b086990ee620e41608931043e028c1314139801e000400181750cb233a46758d6125d21bfc02d815902721d4c34e86b5048104e6974805b102a1a640ac87731eca33ac6748d610dfe1d0c2c492390b0e488c09c903f0f8603d47b081f703ea35747a984e303b509fe1998e0a82eb19640078f670006000440a92e900b6204434c81750432488c34e86b50e8609067658f650ee64ba402d8815038e090405190a484833d9c33a88110ff62054974805b0d32165426c86cb1226242408d824b114a3c14429842b1b91046e9748f672042046c78241758ff61d6c6688f63093e19b44fa817513c901960328814841b4d9c4d189c082732044974910b00460922032c839138242aa02dc8390e0227aa007c0010006205400780a30332429441c400f80ca205497488110ff61e7413f8187214a365c40a806525d220443fd879d04fe4f140c386e50ee61e7c024805b0dfa19640078743041a414c2ca400f8dca1dcc4cb87530f8648e42c4826113c207dc0fa800f027209042718485139509fe41c808b122d06765c288311705019640887fb25d22054032805b1072067449882c526b906860d081c903aa3a420d0ce3503be3bba0cec0650e9609dc40887fb0cb24ba46b0883912620b141608907049645843b98281203a165426c819d03424fbc02c41a1931a11d413f419d833a0682140c773043e4074131c07f0b29019640886fd25d227ac0c388110dfa4ba44f5806526f2476a0edc7cf13bd019640886fd25d227ac0ed881510221bf497489eb0d32) (ReplayFast.packedGroup 6 0x19ca0a7c14f087105d60ba8f6282ef3d2c13f8e5c829f063c0bb41398506430419840f584c203d208eca95152620c454b411ba026262207bc47703aa074c6bf407580b204e472e406d986a30c44188c3280bf16543b4404da3220ae480d403b8c02370c32989b6805f00dc9a3400f9e323e9412a8e7c80133bb479182911fa90006026800f005e163c3eb800100120bec01d82850ed10136007800100120c0c051809f0326003c05181990002003c04f809900120bec017858f007601343b4858f0fae1e5c31093b709ae140c10186b10c66017c9ce404d8006003c0518011023600ec11986a104de00bc2c7876903461f5c26c800100120bec04c851305e20a6c29f84b1095e1b2c48890cb0c864a340c08351009a247c3a080c7126e4152026c00f0146000c0088001001200bc17d83030f2e20ec40a87fb11260f8c246814f0f4500ee007802f0daa163c3eb811c805f00040048303001e027c0518193001e00040048303005e0bec051829f0076428c1d3842f20920da4249403b814602640018011013e0c0c9a382fb05e200ec3af84e9034603441ad403b846609bc17d83030a561da42c385430526076c1ad84c509c6231c491804d03ca00ea026ca8d015e2b2201dce931c921bc4385402f800201b4000800f00120bec18180030146004404c8199102a35849b9802f0ed2150c01d932702ae04a40ad8074807714ac14d804d05e100be40a87970c4235843b3802e8013003c00080090ebe1f5c01d86b5056a080a01dc00f0146027c2b0800f01ee0004004875f0f2e18842a484b127d61fec3fe88150fae00ec3ae800301460044483830523de08b41098b3110cd08b630087c5038e068c374822d236a01a490d42858d6a080e3cb86590ffa26bc3a94035806a0a1207bc001001201b63af800f0f2e20546b08621005f15241e881568013003c004858f0ed21b5436f87d724450026001800f0146004404c852b00020a7c3b48543005e071c17c806d03e607ec0fe82f1033208cc0ed826f09c6131446389190d961b3c34f800880db003c101806c815b35441608d8280db000401782f9038e003c14f87690b0e01b444e821300eb000c0518011033201d41ad8055023501d600180a300221e5c41d81990ffa0f74119811b04821f3c1378b5e80db000401782f9038e003c14f87690a86000c0518011013214ac1788199009b08cc08d81db04de1a8427180ac805f003c14f87690a86000c0518011013e14ac000830504ee01b415882a905664d1c0c983e306b608cc0ed8161005e013427184c51182232447b884b00ea079474a8e930dde03da036c00f053e027c0368081264e018c190415b8542056c7d181cb1d210c868d0800f01460004182800300221e5c41d86590332205416c939f08b608cc858898902b604bc1b8406d801e028c000830504ee0a7c3b48543000600440cc881526e601b40ed42f198f631e409d8160853f003c04f80010ece03ec2a484c1102a35842d7815685333a5412a8f28852b0f247ed8de1053e3ef2149c067243501b6119811b00da0dac2718d8080db2eac0368d3683b7076c7e5428f806a3f24142c4e51af50246940803589ba137c6bf400f8006003c01a8090845b046c119826f06b60604116426f8cea19ec749423386ee3f620c0c11b06b60a3c0688d5080cb3f4474781e51af900d66b08815006a09b4032403590221fec37e86210cb24ba440a8d61006a0c04008924f0ebe068c17d8303214200440b5835b1a26060401b808122ba1ddc3a9865d0f45060606881619a6e3604036c2551aa100d640887fb0dfa188432c92e90ebe00ec01a82ff05f2004486d8d1300da153c35a81fb0ea607144cb83dd109a058404380a5002e00fc1908163828a39b41948df682c3068c1ad85650bbe17740b180a5002e00fc190816082c7008419091a1226105860a280d11a6d0516193833f1c1d01b601a82ff05f200ec40886fd1ac209bc00890db0cb24ba440a806d04e21e74093cd291add01b608d835b05320f8c8d0845c806b204437e86210cb21d7c0a282f500da051404b82f51022185c30e865925d220546b0875d0ebe00d4093879f26e2058c14d851308220ff40b0815721be06043f187dd0d8106061c188891f760d044a2416188b205840ab87b721be178c3f1838882c74c9c4de889c824f08644c4829b274201745034035828a0bd401d865925d235843ae812702c600d42088181111217f444a41819bb63ba41478f1e806b00ec3ae829b006a50d40c081cf04663afa01ac8150f3a204437e86170c3a35843e18847132e1acc47687e30069058e32c92e91ac211644c9845c824f2624138829b286a056c0c08127039e3afc6d982931dd2058c22e41819c9238d41478da682b70f6c150406d8d6a1d4c03681c0828b00ec3af8011034620443fd86fd0cb24ba418290db05720aec3a2890707c6265c6a18989109a05fc7498e8d0a5e468420b4091801e000c40a809126e60c0c3768769102a09b49b981f305f20a12048c8110ff6188430b8815001e000c0c0830306020bec0088d13028a1da40b5815b037a07041d6865d0d6e1ae42b585950122124c1ba88850f45024630b861d06fe02420adc30105f6204497493df02d61ff432c88151ac2056a0b5cd13010e2bdc91280a482b70c0414a8d1305f60c0c1ad836302b6)) (q (ReplayFast.packedGroup 6 0x2340448c9d01064b8407a86270ff6241c07b821d075214f424a40f782a6047202cc14b006a000439180090eaa1d6410f80f700221d5c689805902d6331407a82cf152615fc547405980021d643a59423007749fc0a7403580021c9402c80010422002410980010022016466491d30eb21d5407b87570dea4954167821f13121c8c01d9357006a090655d8acf106a2b2a109c059042608b60008211810e0842109c14b000200243ac875501ee1d2c01c87450dea087c4c4871f03a5016600091d3000200243ab807100b107760a186c28313093479040718942128c4f44059800200243aa875900b208740388cc501ea0eec1384071800200243aa875900b201c4392872303b901c600480010eaa1d6402c8071043d035e38f86f503a501c600087230e4a00443ac8083193a1d1438f910b006e45b202cc00900021d543ac807500b233143a5803900021c7c37a89890e8a074a02cc00100121d543ac80750e3e262437a80f508221d2c3a2803903a50026000800900b209bc39282f30046128c0c482c310b5016600091d300b101b60368805106620d462d405980021c8c038805901ae0004004872503bb069410f4153804634a49eb40d78002035c00480010e4a069402c807100ea00244c493cf0ee2000439290db0df61c7c69488b321e2054c63f83f90fc61aec87c828080e3000400486fb00e2000400486fb04260004004805903ba4f3c3e282650eca1c9466281a521e209dc155829b03aa076c1318d7d00a209e20eec6fb03ba01c617c807083bb1bec0ee821385f601c20eec7251312069414d40598002474c02c40d781ae002202cc05900021c943918009034b022c53c405980b2002400086fb0ec224fc34481a081af22cc2358cc480b300043b1805925da002202cc001001208643b0876300b2262436b81d10002086487f880f109a1dfc3928723116633148628149007e0fac0bb82c301ad066637286e3010103de07b8ecb01ee07746a2414ba3a6000207cc0411599002600091d30011023e613856f186d0026000872300020024392901321b62ca2004c0010012023c07c87230e4a066400890db002a3274041916d03a20ed410e40f98296023c00480010e461c9407c801121b600540438c9d010645b407a880b235609c20a5c0010012023c1698087029606668e78037076a086a0a5c08f05a6021c07cc08f001200043918725239e436c008803f006e087c36b86e50ec2074487f82cf101e1dfc426817712b6037469b40ad834a1aea047c08f01f200043b2876300120be417f8087127e1c8c38b871f239e34a421592cb205e23d40a1880f0aba1aec1fc408f81f2021c00480010eca0be418180ad051a023c20791ce81f300043b2876300120be41818241015a24fc00083bb02a502b651382708107329c674824d005501563928000801301540418009015a428400080f90e4a004207cc0f926da03e400085c304dd03e608e82e1045902b602a808300120b4416980a704ee03e421f843708624bd405640a18d220282056c14b10de05bc4188a088013020c02a80ad0011056e513811c815b0c0417d8001006e056c0568241264e22740438bac815b00043b2893f05f61d8c056400980aa020c0008765001224fc17d876302b602b60a9848d1b59002600480db0159054e3f486910e2e054a0adc30105f61c8c513816b04820472019c0990065020e02a80010e461c5c392871f0106330402c807521b6344c01b903b0102473c36a93c3011a442c6cc40838e4a1c8c3b1876505f6056c0cc89cf091a0a341798641173a035440c816b1bb5015602a82130106000439187170e4a1c7c86d826123221044324822c84c32624839811a8107000402a80750ec224fc34482130e2e020c07a826104df2ca48094261927e0684138422d9d963c141488f68842b05b4502421380aa0b4c109808700021c8c38b87250e3e473c86d8011008600fc01b89ad1312068492a821527663b2c72e8f691ec2357470586a305150856560815702de050c50041a18da6228c8ad407583423b2c4488f6480b301d402c8eca8427000402a82d301071c8c3928011010e29e403a890f1c69015600080550105080e2bf8abc83a70fe48ad405580aa0adc13b80010ec61d9417a81d30e4641944c487c503aa076c7e88eed1d1e19ec5af8bb100a235f20edc72303b62b4c9e7857d0ae62b2c56b84cb1b8618042d2894683b720d445541d595822af4562857f1f7620647ea41d385ea00043b18bb10535015602a800101071c941824055848227fc00087630eca0bd402a8c8f1b6632346df8de51b4e377c6f086a30cf6073c0e981d50106349c01b81db102e262439187170e3e34a48b6860503db202c3f341db944e2b820eac835106e15e42d68c770d91074e0ea8ac080ab00043b287630482074c0ed80551de63f6c74a8fd5151216042be872315a5015612081ed1dda3a3c7918fd100aa1bcc33d8b5f106608520f6c54d03da2b5c897909515a615f456541ed8a9a20d441b85810b5a24ac48a883d0d9e4a1c77741db84822b040ea8eed1d1e3c8c7e880550cf62d7c4188fd50de608520eac57f0af22af42908abe83a700043b1876501aa273a0cccef31fb6073c74a404f809e2492087c10f1cba35740f28f6482eb035c0ba8d5c832707b41b78294831f0eac95341818f7e) (q (ReplayFast.packedGroup 6 0x109c2fb4153817e00e48cf414b901208fa09cc0011ed9049e3a58ab6823b183c8ac411b8af230b207cc6b50ee103de302846681eb16042bf8c2081bb08a416e92451e06072c75d40b18bd202c2054c1cf1a9900be525802e81231e9c2dc4083814a45b404385d5205101d62a1924a80cb045c1d7813480c31d44915405985de0e5c245404f877621ca01ac3e908b100c68a6900e805f00bc65f8bf4805f17c48f58a44802718b49c6400b822e4c3a004c4d90dd5000e00180018002004c004800b056600ba009c013045a002a009c0090026002c01a907b0d6e019c661803109d200040a58245198a043c08d8725279e1dc400890f100ea486c2c48240806b0024005801309d200d40f58001048a0b2415f8031009e262408787250ec20044167884d02fe397474a8e8b05d220643208c42809f002401a81b700021c8c39287170e3e436c0e940358002004c122800900160b2415f803109d2019c96692b90cba19a435b810f1006046c9e7872521e2004403a8153048100c6004800b0026126418584948027004c004800b000200be0338af7010e48948e7402d851e03da009c00b0002084400481af0356002c16482cd057e004c016802f03ea002c043800105e61c7c3928717239e0864008803f2216203c42681a902ee256c1f38e6d05da392474583cb130500be0058009059a0b24009802d035e0afc000802f044a1a243b08087127e200c39291cf21fe0744008803f101e213405482cf0efe0374453402f800203e4005402d801206bc0058001010e473c38f87170032074a009c00900160b2424a400b801200b40308013000200c40fe800b254e330c35c87230e4a1d9418281fd005e27dc301892880630024016801300020164018800b0d6a052c01a818f093100c602c80130002013c4ff826f006200d601a8270809f000438f802d001207dc35a875700e2442c3928723034a00dc0414031805a00c4004402d8026002400080590e461c94016804f0ec61d641828765198a091468981c1037a401c35c85690a6a144c032819301ea280c0488dde80cb1d8c3b2851302b601941478181045d013e01680010e2e1c94391871f00b2004c004804f048a436c6898cc30382043c35a8260809f00b400087250e4601640098009198a09146898cc3038206f408786b5227e013c08e402d80b2004c0048001038e33140a781ff0eb207cc0fd8765144e0c0c13882e5086605644e3867b005a1f3c093869d0d7206cc36485351226144c07a885909c64ea4614839117f1049e00087230e4a436c38f90ff2216167c407884d0efe0c9c0a28cfd010b00fc13240598026002400087230e4a01646898cc3216206f202cc0010e2e1c94391871f21b6049a01accc5009d004e0048013056a00d40fe89ff00c20004042876505ea1c7c391802f006e180c81d80590a1e1ddc2d240598ba2175c35c910b22d900d6000801305f209143b2803500120ad40428a270e4601644c4806d00ca15f42b9857f027242546318c371066318209ccc4f18a220cc61340598002004c39187170e3e002451382f9048a1d9401a82b513fe0ac404293cf03a643c435c85130ad20164032828f030e210202cc51300021c8c0ea824103b601647ff403585f6004e042800102ea09140048013031207740878037034204e48e7871f0e4a0574132802301161ffc3fd910b2342241c0db803483bb05744c4418982ea02140048001029e01841228037268e07a40c486030ee2151427b821305aa10dc0e186b70c66020e39291cf002202340448c9d0106189a0d0c3a519d1062616586bf18e905d600481af002600040a781f704021c7c391872502ba00440ba8491043243fc885859f006e069464e826482eb1c94008871f05960af44ff8c9d0106442c01b826482bb1d244ff826e8273343c67581df1951035e0508d2910cd004e004808501ae053c09c815d13fe000439187170026428410990b102520b540ee81568273057431d81f903d61ecc09c9274802716c4009415d80c242c463a407581524954271807481af0214004800101ae0804050917102ea27fc3b885451ade17846948ee702ba16520bac2010fd21d5c03885311add035e0008009010a06bc06b877113fe1c7c39187170b6a062488385cb0c0212ec14440d7801206bc000875700e2035a042c00900021abc34482050ec61d543b089ff03421bac0ba8245010a4a4428684f905aa0dfc1c0872521fe00442cf8c9d0bc50686000875513fe0682102c009000207fc102876102e902a60548d5c83431a2438b81a083130fe44da4181971a15c45c441599d2a369c14b8e4882970604809413980c2181470c40f59f9a377414b8f20811f023c2bd8571184502a66a8824d1a6d01d674681891ec101566158831185100d622d82d480270fe43f44009806a00243a3874900aa000490d80870026473a02ac00900021d543ac814b00ea00d43a48cc50e8e1d5c07a805515262a442bc8f631bbe3f4474782cf1dda02a433d8139106e056202ac00100121d6401a8749198a052c3aa821f006e015400880830e3e1d5c33e87410c7624dc132c72322d9098e2b9857f186d084e13581a481db03b418d41538c0243e207bcfd100b335f42718fc6806b0004392800100b2237c02c8037001200043aa875900ea004401a86f50e3e1c8c8e781a5010e) (ReplayFast.packedGroup 6 0x1e9c4a988fb14fe0e843c984b502b62cec0488aee81ff03245908011021a481c43480ab16ae4cec57740f195fe2c8400883b901e2040c13c81eb0ac2113458840f187722bfc00883ff10e60444076822e819303c46af8a1d01fe2c440a88403086210d45778b5701562bfc3d78d5f143a043465e806b002209c48a28b5501e61e3c1ca85ff274a24ec30580c882a3357c50e8cbd00d62bfc0868149002209c47cb87ff16aa0ec45ab83eb072a17fc2148c7c81ff03c421783ab092503c6006834d2342451408180871076029204dc39f15fd0246048815d1691024e8c7879280d701ac80e8b4e80d701ac049816f1abe286a049cb1f00d605bc50d911d0806044c00890070f724db45878b5315fa43cc184895312aa34bc47080931672026c3c9819f0421026e1da91e68127262c0b78a1b26da2d4c3dc91a10622157c5a34029a5b600a475b82571cad00a6129825f1e89005608b85f90b360054014817b13ee024c1d78ce10daa199c2668305036e1f0432e89070d75024e4fb809b02a2166c2fc8117005205ec30b8015052603c422180ff01260c140d9807f0db6088207fc0290b3617e408b8ce102f503c63e08669022e1fb41c58591037650bc182409b93ee00a4266859b0bf2045c0bd80150f8219a4333866527862a1499f809b20f207bc6738386813700a426686670cd219949e1859b0bf2045c0bd8015207a026c3e087250eb24d24182409b8c2e2042032cd9d039a3bfa014c293005239c49254029802a019404d80f1060a199c32e8907022e19a414985f910220a043b485f9020a00a2078c2930535026e03287c10cce0a4c08b85f9075603c404d81b1050e3a92078c3ab00ca17e43e08e6a813750cc75240658f82199c08b83af03661fb41c480652866223a032c3af0f82045c0d983890cce17e404d88e520f2019204dc3af022e1fb42fc8293020a243404d86170f2d026e33492210bf2119c88b845c80eb01d471782971b3d01d614e82911b4100a603a890c802b1f0433386650526045c2fc859b002a024c014809b07160e24078817b0d56178c18684d501fe0f6484840ff8cd217e42cd893d02ea2ed42d9880b01fe3652078c7c1022e166c2fc809b07120e2c64c80f10f261b5c18640f1996a32741ec88b281371f0411a81b703660d843c98cb5198a3272014c01501261f0408b85f90b360eac1d7809b046a06dc357836f06d2185c30c83eb16fe32ac0148d071a3e077c3c9409b875e0ecc1d58015012617e404d80f104760a846388cb1025214142d942a1802a024c1d7809b01e20a4c3c98c9d053f022c8e7423b8c7618dc049823b0f26262465b423b98e21c8c4a040f18c3232d4008879327de320a04dc09b0b3617e408b86ab0f82178c359876a81370a4c2cd85f9022e05ec3e085e309aa4cfc334880b02ea40341c285b2802b1f04334865d022e17e42cd8725002a41445da881301fe185c319817b09aa026c4a740158e4a0a4c14f8015075e03c411d92770f3e07e42fc859b022e299c159896d21be433211dc0f106d20d9c1d789c1011617e42cd811714ce199415082d704760832150c08b0bf2166c08b8a670cce197448389170477054415840f1875e270404586190bf2166c08b8a670f8208ec1c680f105420ac2159c63d018d0ac633480270c7a031c30c85d727de01ba150c08b0cd2009c2eb82c31eba01e42eb8669004e3d740518940847707e433281b71a16083200ac29f0c7618f439281f90f8219a4333865d0526045c00a8387071206dc0d9845d1382054411d4015853e185c39286690cca197414982a1036e06cc1bc820d002a42ea150c7250f82045c1c582a10dae270c1ec90df111d0a863e0811707160a7c0fc87250bae199c32e82930d76241c95289c1044601fc14d429f8526166c2fc811702f60a6e0519332852b29f49c8911300950a4e08b92a0851b095c6d0415b886e056a145d0a324a90a26851893c850f290c1c4428592c6009a0a2c51f028a0cec1928df28507162c2fd88f483f307e497242818c3a185c355910a845f0d0c366822e84ff442c38e427988aa0d3a138c45512fd09960a483ec84c302748874249884e2c020fac1f50eed09060b78a2e847f08fc1d08393149108fe517839b147d08161028be30726300211ec32b15ca0dea117d37b1c3901de03b859881e303fc078422d81e644a2106c20d25d506ae30081aa844b1ed430086d8805333bc676802884273acc7da81e11b390566843815884230e4c1af420587424e9a100d41115ee40c20ffc40114e507e60fc8097283a0c043929203284620543fe8249280507f63158629033507e6a0e83b9076a0eac3ec83010e4a480c9ae8d61102a27043fd84610eee0b148b587a283ef35940698d2c83eb041414391e9207507ae57291f9063507a60008fde83b700047c641c982de28fa098c1c903b63b5409841dd8ec2242a0e4c1db1a8207246a641db9aca3b5473441bd837e06f433390e4802b008c00d801526d1075674583331f09074e18f832a83a333142a441cb8e5e21520e0c3bb11d906be1d9919c83571ed489c41a99262250a0d0c7430e7a265a0c9c9271f55063e58e8b1b272a2c620c4c62d22c505760ae8796828b0ce40a241878cea4a220c0c809047905de17a890481cb176c07241758a8e4d5a0aec66d135d056e1d788d082b3))))) (q (q (q (ReplayFast.packedGroup 6 0x25944ba89710c5202d2052c0390122004c00f802525de008c00c81f9258e03c403887d70b0615b4337800d00b224f418191f112e625bc4b8895d12d20d644b14071802603c4035807101224bbc0fc800d035200e4251801301e201ac250854523ba0bdc1224013814a028c01c91c1018202943e181f90216050c0ab80f3017a01640b980e113e227bc4f9801313c9042e96e87f325de02f4048805913ae27544df89d3139a1e9c21085ef03fa4d2a083c4152609029600c80230cda029205ec0590789024601c91c1017a041c96f80bd01fe0242083c059043103c600c802303f2029205fc25f1cd102f624f803903f2469c86d4071807212842a280bd057601c204dc0f112cd016602c809b0072161c3a5893e813701640608019004602940fc80bf013503fe0b680f182e625c205fc059018202fc0118019014a07e401c86391b62414c9779191005e116c04880c91f8a0fc41e689c48193120400040c1803200940a991a0817f01643a58038813726940b6896280b319b402c406b8072161c2fd40598032008c05281f900b24c049778df5203501660118019014a07e401c86391b62026c03580590bf5026e01c80230032029480e81f90c7236c4334801f038a0eec37282ff043a474ca0e923908b2468423480918936274a035c0390c0a127c0118019014a274480e81f90cd2007c31c8db1038a00945528059003e006404080390946128401180c10ad61d7c3ad890b12f225f40b8895c80b300e431c84a30b3a44749708458809f003405f401187220c241f8878f0bfe0f3c571400d801a0324048804f0022401c04d8b150c8e01ac02c8b5903e2089a02cc04f001a024404d864700d6179c31481132342265406480110a3203cc07e8103137201645a683170af2453a04dd36d001b013c0b7809b01920244027863f0022288450f8173001a03c4507839501fe2844184933b214607ac9c18f83076a1e4c33983c681ff013c0b9800d01223e5c51040f1809e05cc0068091227e288204dc091009e026c4af8a2102e60bf400640e98ff22a9c40740c9819200340488b03009e05bc9b68a0c819303a402740b58bde4bc2048c0b5001a0244035804f002217e492581050c8e27dc65e849f02de283c50890f312a6255c47d88e90192285c0838a8501e20ed403b91a281e3285400887931d4a43a41dc8a1e8193013c008862b0afe18bc2f793cf143d024604880bf801a02d60b9804e81671e9c5404093888616443ba40918136024c8038091142a469450f80b311fe1b44803804f0756045c301813501e64cf450640b3a00e013c008926d0afe15e450b8a1907564c541004093809e05bc06480bf120223ec05a8093002209c40598a1e8193357c04940bf8122024c008804f24da013c0b7857f0af2357c0a48a19142a257c8128a16816b024c0278d5f0169024e048804f002202fc3d780c9163205bc50880f1163a1624093836501fe15fc58d818f20621ca4053882112aa21fc04940ff809e179c314801110aa1ca49ca816b205503c63d7804f0bce18a4008857901e2109c0e540f1809e05bc3dc8a10819302fc3d7804f0bce18a4008841d242a15e400890f312a623ec4a886d1009e18a42f3816f0192286407091f70bfe03cc0818b4b00b216aa064c04f0c52179c3d78011083a48542bf816f21e6254c47d809101e203240088a15130a44d40898afb15d617fc32b8519167903c60088987142e44d408980e115d617fc32b85191685032602786290bce1ebc008841d242a03540b790f312aa21fc9ca8729262a0f4c0498793231e282a049c7b907a6024a05fc04f00222604582816f141e02fc93685790b9a2c3205fc7f701222c242d1801111fa213c05f8ae722aa108493587a7103e2c3458987290b12180437189d1272a1da42d28652817f013c0b79423141d02d60b78a0e8123024404dc16f009d024640b809101364fcc50f409b8122013c31480110bce1604317809b141e240447d80b38bfe283204dc091009e18a42c083ab284a013c508834f143e0f54a108a0a8123013c31480110bce160431788fd109e236c0a188711abe44748d087b9087a0c440488981161a2c1489a80b507aa195c28c8b12812300448798b1d02ba05aa02cc3b90f0e09c413c85610479013e80e8aff01220164027809b21fa2bbc3249133162200340648b2100220fc41c88309091622dc45d889911f60d7c0cf879301664f4c5aa40b38022405c2ff85bb268201aa04dc091001a0324590840516220164899804e80b30244293404f812200341a6814316ae0324590801101362c448798959117a0244006840b1322468408990eb014e116405980b9017e195c5a48aff07e201640788793009e2d52078caff16ae0324590801101362c44879895511c2024400687c52642057c08e8b3a813703245908091001a2d5c205801101fe28740a1816501e22bbc983809b0c92256445e848b07e22bfa07fc091021503c6048800d01922c845aa8aff07e21edc1ff83e902f203f4081860508161fdc4c8801102ca104c5778b4924d625544ac88e1117a0c4417191df167502460648b21132200440488a1d0c8e401c9b691a102262bfc0358b1116ae43cc4a988fb0bfe2d548fb81410896040c02e80328123004406480f116aa015c5a08aff164203fc58889f7227e01ac5ab8423218e) (ReplayFast.packedGroup 6 0x37207fc03706f903be24c82de81bb008c40840b1840a2a82055c2df200e407416f80ab28420932055c2df06c202c40fc8277015627dc1d592e7284a476c176816f1542493406e80c702ba05ac16f40dd9b7a33cc6d040b181ba28f482980dd147a191406e8a3d146a48cc1b689fb00e628fc36280dd147a46ec51b857d01de0b7c51d818901621e1c51c880f102a419c38f828281df0eac16f40dd85be0eac16f81f901ba0bec12680ef085e28c4114843b1482100c1b689fb05d627dc9ea8a3b147e18a48af80b512aa03542c0857f0af221fc51a8a3714724f2c15140ef89260b7a06ec2df03f20db44fd82eb0d7e27ec0fc842f086e28c407f90b3049a08a40778f03248a03740f081e312c2155c145436da8020b7a1b5c9c90dc616243008653007a4f3c0ae930885bf0d0c16f901d177d03e61b583530da61d1407c80ac86d71e643ce8351120e279a1b2c05303f10d76332835c86c70ee4109436187660d7a1a9c80f06a6205216fc63f05bd0d0e80e834286bf181410985750cbe0d763358350837702f440a88110f3a1e643fe821d03750b7e0708a3285270b7c1f9822905250d0e070931c849b4074126431984fe474c1a1424d849a2d9216dc157007e0b32126c24d0fa90ad605e82b3089109360b787b9144502b63da80ac83af093c12640b5906202d2059c833016505ae0b581f88303075c16d41079066041a04bc40b012d056e15a81808297110c0ad83eb02960c640a2435b8efe05121acc8eb11b2129c316903486a71fec0f7435183de05c4408434f8d5644621a6cb77015e30221a1c02b0686093c12b8cf4868733a41288d10839f073c6a3406f80de009a07cc6af01f1003e00783431c8e097c78e434384a6095c74143418682327c659825d194d0d061a0825904be33d21a0cd1104b633a219fc82f0056344412a8ca6866f0dec1b68336800f01cc00343358dae45da199c08700ce009a198c8dd1875063e22b818f08b506468928191286d0ca630287e6846b04940968234864f3fbc74d83351f210c860a9822e863f15fc67c431da63e29740b78c3a86370ab415593e2862b0e441cf8a4886231d8c858430d823a066a185c5790e5e1552123c701048d09be185826f1ede093c798426f84ba09ba185cfbf1e3e09447af430984ea07e2182c6bb02890c060008d1681c7422407142e383f2044c1714289888e052409e828923ed092e0c89100810b092c04242ff849624ba13dc24b21cd0986125827a8047092c011410b8496042a041c24b0105013e130804e841b0834027428b84960a2a022c24b008907e60fc804e85fb092c8bf42f78496344a0d2c24b034905ae125816a8303060402742f59342013a0bbc177009d0bce125893085e3092c85242ed8496428a174c24b08550b961258bb085c7092c22542dda83a013a16bc24b271106ee0dd804e812b092c04a40ef849603ba166c24b21890426084804e858b092c99c42c3a05a013a160cce1009d0afe125904a857b092c82b42bb8496450215cc24b20f909ce139804e831b0634027426d84da013a135c26b009d027604e804e847308e402741958496065215bc24b06090ad638d804e85670bfc02742b185ea013a123c24b048d04ee125813a846f08dc027426984d2013a09ac1cb02690a860008faa849b09441268fbf23a63a2a14dc72f1fd90a4e12590a31e090a260c88cc5220100ce04f8032802317ac008428781720592142c149228a1ffc1f691c9198a064481342818ae62c042df887c829b0534013427f805609fc127824d194d09fe6748253193d09e6593808b00e109d6125896a84e30c5445983fa84df095c7834019803209bc12b8fe315d23d4a137cf0f1e061f34785400da5d20ed40fc800d215624c449e40ff83f242ac07f409380023f92009c013012507d600981f484c3004c1304269802609fa05bc013016d0926009923c8383004c0e041a18026068206bc01301ad08f600991068477004c1374033802600ca071c01301c508be0098268844f004c4cb421d8026228a10cc01311e9084e00988ec8423004c694420180261f920f7c01321fd077e009913c83bb004c8a641cb80262a720ddc01327b906de00993be8367004c9e141b1802626b20d4c0131ad9065e00994268203004c080418f80261d320bdc013234505e60098b2882e3004c88541658026195a0b1c01307f1057e009903a82b7004c82241518026411a0a2c0130ce1009e009802680333dd400c8f5a8283050475782531e7d050612f82571c9d049e109812703c607946bb4127a19e3a2208eca6f00ae3192086c9771cb9042e0e3924903b903fe0fc8289001903c61c983a117e500c604c809f002600c2060cc8b19aa348464840bd8e4a013a052c7d9009d028e051804e813704143d1409790660fc41cf8353260d02460a2816280e309d449e804e80d7095c73a4059812e013a01ccdc5009d00963d7824880471ffc9ef401f80023f12009c31d002500663e68f768027004c038863f00d6024402c80390032275402b89cd0b0a192a00cc16d002701ac9778013017a024402c8019004a008c00f897312ce25bc4b28975260e17ac4a988fb01660a12038c06b0026026c0358533002603fa035d2ef0026006433181f901e201ac038866f0fae15b4052819705ee100c8f88013017a024402c897312de)) (q (ReplayFast.packedGroup 6 0x4ba463f8c310ec6058c115831e848715fc2bc8219185a0dac07a4219907605746044213853201d2078d1cf001d01f615882f901e242cc03e8053001d071697482fe80fb01f438b821280fb07143b2807d01e20ac432582410541071603e80f105620be485982b1001e0aac832821906360714525424187ee001210ccf9d1f5e097c73f407d81e20ac417d901d017606c412081c5005e116c6808d031f3a090c7d787630eca1c7c7d88fad00da0c7c13186030996145c03e821909d9090e12f82571cfe4f1478d4241836202ec07882b105f60be4391883b005e116c7ce8faf04be42cc73f40f185f60be40788004847f0be417d81ea81e30d7c078839d073e0e4455640f181e22b0c1ca8aa8846703d49684217988605bc531420f9d6639040ec8d40840b3a5c2c093bc8407080c56041eb8176099a0f1c2e505b10786621816f223a298a048c0910a3d075e3a784970fdd017602e802683934c4c05941a382861edc6b781a31449071641d8c7f0292451416e82db0495070e1b28070837b1c8c01541b787ea00120d7d2e9107600aa0d1c3e907fe06bc46b419f822644d4575816523ed064e46e8707066103ae075839901d6166c0518048824b016401340eb8c3617442ea85c701d601fc8f3820f0a2903ae02085d10b8e42cc75e805900f20592060c30701823ae43e78eb081831f343e58eb2811b0354075808186560012015c19323a607e404081250b8e187c86e82db02ae000c015803f04a60bf463680cd190902060fc82f701020234246863d0c6e185c30c863900060b6c93f82650eb20bec00280c107ea21745bd4125a03a02040d181f9010a1ffc3fd907910160234246876302aa43540c991d306060bec3b2836303f20d4c00188ad032e0bdc00283f51a920eac092812d03860d3c0cf8327052a22520d1c08d060607e417b8081011a055c0af804324261d640a38623228a123445691f7002e064c8e982fb0ec61d94289864b0ace000c002908907ea37fc1d583b90386067c14a83c11b5a2ae414d8ab2833f190460a857d1825064e04081f9006e0bdc0af93ee811b02048e98193007e07e416683ab04fe039c64e900d011a0bf417b849505c60ed4092812d08e64b843fc880b08c20b4c3a283528327064c8a288b28327484c8e981f9002e451480e81f900060014844894d03220cbc72c824f1c8906466f8824f1bdd02060408c7f101e1fec0c8841f0009064697382448103020424c40ff8f824f1c35d408183f2202c040819102ae187c07f84ec832307e401f8081092646fc40586910eca13b4325859b0b3e06443d14081901607e42e485d70c2a18640ab803f0fe21d8c973876505ee143c04081b68323171c2e9830100561fbc12782530ec61b941228c9e81ab0dec002404581aa02ac3bc8044806300c406341898a22085c287407782ca181403b41419b3635fc12b8d5881df0b5c313406f8baa17442d0806e81ab08a41f140ab9b560c8c12f80aa8163068c058825704be3932058cf3b04a63aa2057cd3304ae34fa055c28d1b5501d67a18fe104a63ad2022c5c114da02bc5164021828208ca00ccda3019a34d2006c193124e3e8c3e48fa8800b40740228005001a038416f81f9004201c41ab90b305e20ed41db848f08620934170801903922f8a010c00505be07e4006804523a6327413f91450ffe021200bc021002e039a022c005001a01141f380750f06099203ac005001a01141f380ab17b1011616f830303f2123402282df06060bec0558075037a001416f88a925d101d603a82df091a001400680ab23260524058860527ae1fac2ba86dd03220542058c00d05be12340fc80e10606225c06a888101560624058407585be0bec0558303254e12341268003001a03840fc889701aa03bc03a888081df00143b192e880eb01d4458875903c638f412b8e2e81ab0b7c17d824d0606038405589bb033e090203ac8b103c638fc9d08074800b000c16f80ab03ae003407080ef038a118417d81e103d607e439182f712860c6464e8343093242841da88970386035416780050c821d545e882d30afa021c06182fd1796132c02180372329070e0e18667046a055c312815f0fa6042e021924a81ab1d5c08582d3006e0bf2002d25505d60b3c3b8941701aa0b2c6d28dbb000a368a0e2c1d701de078400680e101560b7c0fc863b087e08ec51387230ff21d543a0831905ee4d8c92a81c5006e227c698889683af474c0f040ef83c2474c07781d7003d03be07080ab01de4d3416f41d7801a0b7c0fc81d707f60c0c16f800d03f2075c1fd82fb0409075e0eb82591c9508160f0800d01560b7c0fc824d05c209c43b28759040a094c7998f2f047e3b0432089ba847f4a9c9478d5301a23702102ce4b1d420a5c1488da9251e38da0f0c00d01c202ac16f81f903c20814077826f060642cc00f82298452095c1298e9e8453392c12f8f30840b078400682df03f20bec03890b3076a123a0f0c00d05be0784184807083c30b7c07080ab001a07e4181848d2166003c44b90a1040a06260b7823e81df093420d8a31084a2e82006c2df03f203bc006934d05d903be16f80ef05f600340c440ef801a125416f400d85be0784077848d001907860f091bf05bd078616f81f90df607849a6824283c30b7c235818981560a12077c2df03f203bc17d816b998a) (q (ReplayFast.packedGroup 6 0x14a204fc1bb000e014a030d05304f20014050809f00c10286002812f0002096412780a10692027c72a40a1825e000412c8191013f31fc459405b8376001c02d86d3013e0d4a02dc1bb000e016c04fc08500a7014c038405b800e06ec13c809f06510116022805b0eae001c07c405b80b6011637280070ed601148b88b0701421b9438b879901fd02c638b80d6808b001c372876b013e01143f185cb24560d4a04fc7b10f6a07ba022c0070dca1dac93087e70ee2027c82987970e2e1e641a880ff008a13342ca409f800e1b940f6876a811b003c046857f02350266000824105b901ae2f581c88063003c808402b825e00aa007c00f035e02c2007c309016e4074007402b806201ac0158e9880d702649c04031827202647bc400fa5d2003a015c25b011d003e184800f017e22cc0e1400f83f209d4015800f236d00ae01588b30061003e0de81f9000e0bb400280f1013e205400090df00d6003c32c848d223a234c11440f183f20bcc07881f9061200340158029102200043fd810d223a47dc2469433001e01ac002410d83f20c24006802b0052000432c90a1000a0fd452a883114a503c60588309017f01c405bc00d005502c617981f8813f0bb4014409984ba02fa006c7970ffe02640028031235a028c39180292376001c00083f707ea08646068c1116ee15e439780b10ebe003204cc72300e10186086897b129a02da022c4d100c100c680e8723014601c40148001102a027c04c87970c4a1ffc8d6815721be001c002815d00d603c4246911d00620eac022406b864a0ce40358e448297052c0ea8e1e82ab00541de414b829637e41978e6e82970d14708412f928622cc63f80852289024e103806f04d902462a1804305f9023e80e8092810b1a4415f8085011e024464e812f057e32743488085011e05143be803f26c5024601f829e811f167c13f86fb0289021615f86910122021413f807d01f23312042c091000a1c8c40581bd057e052c11d87710daa1b4c496830f010a18e46788cb700da00041fb808e810b202c042414b8e4619943a28743198a32740aa852881231c8c405803f057e1a443ab87610122042c045938a812319942e985a104fe024404581b9198904be37b86f925b101d603a827c82533ab47eb82531e79045e01f82fd2341042e01f80e680bb17e491381ca806f00dc043805c81ff241c108922b028903be02c81010039038e3b2830e81ab0ae407740c19902097463c40b78696382a048c5d10b3e0c12046c263186101f62cd93b480eb01d470983451ce501d6197832d1bf500563d0879b002a0512037c007056d01360b1804c80c730340b78a4c805f02dc9af8026803b055c913815e8027010417e400785f20ac48598006801b01d4109825704be394a003c01d0e460014009807d150600741888117001a1d943b18063203a0ac417d82f905ee005c017909321e2144c0038127067a058410183f7051d001e000898900da0fdc003818e805f00bc00083f507ee260c22190d0805f00bc037808d1bfe33fc0b28105276a4032046d08906ce4342017cc7f1a9226ac40740138e3e0072006c01d05f60be4071800d005e198434880a10119003600e871f012200140aa82f905620b9489d801d0622045c07187650ec6407417d80132022035400680c107ea0fdc0bf8ab081ab0414878812b006e1e8c8e7806f0b3e385447880848123007408b80e3006e0ac406a869101221c8c17b801702be004c844409181220012071c2f905620b9400e875900c6407417d812900fa0c44541800501c637fc00080c907ea45144c140e386ce0da416c401d80fa0ac480e8063005203fc064803705f6045c541810b21620ecc4d487b703321b8c308801b003a06d4071410b80024ba408540ffa03a018c158802900020bec03e8a8301fe4ba41208001021706dc4c140ff87d201f2037c77d039e05c2031c1d3055e0ac403e81170ec6018c15482ad00de0b34085808b00fa22cc2d4871f02920ac40a58667039a1f4a037c8b30292022c390809f029601bc3e085f30d760f942eb911a80c70aa415582af05620be40d281d30ec622cc3908547029200bc0a5924b0b5203fc08b8129025e00cc0ab800500c6187c30c81490bc609ec907833683a7014c15841cf802a1e8a0e6c7ff05ad0586565857f158d02be0b080af04be094c6ad408d877a02320d2c1a503c5023604681d3000901f601782fb05f201f432e866103de197c11383bc832b00047f281e91f9e3bd45d58d84805f00bc17d82f9077a01f20c7c055184d058e0b18ef9039a36220b1c1e5039d01360268e9c805f0be41588195000a414c01783f7047e05fc8298214817705b40b98a04805f0bec17c9053000a0ac4017817f03d500be17d82f920a607ac15882f9032a0bec829823f0176058c3b2802e809b38dc0ec8d38805f013440a92e9005e063c179822882c70ac417c819502c601f4829823f0c0a0d74121823d0e8a08d2121c763043a205211ac35d042232b46578605000a1f9c11e87690f321c8c15e8e73065e37ec0948235052908fe0008e9882c70be41588195000a058c11f420385f60be456085790b02080c55f9315157508fe2b682b1228e000474c817f047e15b48a3821585f205cc05d8214847f15b48a3823e82c7001417d807d05620fd41fb835d048615b48a38c0d1076) (ReplayFast.packedGroup 6 0x15ac0e682a720f60132060d11d033e0c84201819128720672055c16501fa00fc41881e303c208bc0fc8037066601a423e812d06e100c605280bd102a028c036878700aa03c4075815701e603043d08193062e00c447388db03f2067c94d80ab035d030605e88151022028c3fd930b0f4502be05e88151022028c3fd87fd03661a2c5e783de81571474185819c814344cc0de40938c0600ca048c71700e1014e6ab82570f8e3fd2028cd9b09be3fda01dc4e509ba363c12b8d54805b047c09e40218076008402986ed005a01bc0f981c7012602ac02885931ae23e7c10a8fa28043024401d8021055205aa048c03b00a602440168021014200ec029802d0116001c06081950c6e164c09d81470065024610b803a8043030401080530076023c05782551e5a000404881870405024600080910187164c01940918ece0532010c0c1004200ec69b87671d1e00a406880010122369a010c0531d1a030469b802d0042138c0198593047d0306029803b0eca1d8c01640ab838e07cc10380aa80a700ec03d839900a502ae02882a080a7010c17e82cd00a602bc06680aa80a700ec02987650ec614d2029d0f102ea00ec26784cb09de001c071921b0002379c7eb80d11b0900ee029803b02ea191400091d3025d00ee01d80de8123021c8dd91c120820bdc061403b80a615143b0803b030200cc2c980c480a702440298ce901b20302048c03b19d5014e029808f01aa069c0a780d906ae014c00980df01220604019858d0271035602980df278a14ec06a41a79aba09446a841879e42137c791414798f234242718d0c81ab4b84045814701a900ee0c391bb2382410417b803a830f00040d340cf8b1e00ca062c0010272361401580cf0026379a050d01d04ee061c17b87650ebe00040508ef51fce00a4019829d011616240628de6830f163c8dd80a1006506066ae81eb1ec9053679284e31e41014680e8051000205346c24051a03a000410b838f000e1d943af81e91b0a3bd40478fe700a21a8433a8219056608841138187153e244479690cb251a06041aa8fc50576076a113c4d9014201ec81f4219811e00046c2806f04da181c11f4217a03a00046c280010ece053606d8fd6823304642918c1a823320cc41b8c1c8037006c043811881bf037c0a6415f82be055c0b2808b00b201bc03841eb89c63d8205dc0bb03d505367b180db1ab9037e06f80d91af9051e0a3804102920b12016c513005a00ca08cc119029903d607a8284842b138c0194213a41e14a20aad11d02aa4682102c4cb0065048608285f902420072101cad9006507e688e91a110f605568fb8087050e04f2007c00f02a9024e007809283db003c11941eb801e099a0f1c00f042d018e007806283c3003c0f04193801e064a0ecc00f06990756007831c83a7003c8be406d801e01b20cec00f0339073e0078982839b003c4c441cb801e10220e4c00f1009070e0078634837b003c1de406f801e01ba0ddc00f14b106e60078c32836b003c61841af801e30e20d2c00f181106660078a5a8323003c61b418f801e30fa0bfc00f181505c60078c3a82d3003c61e4163801e303a0b0c00f175d05760078c0682b3003c6064151801e117209ec00f08b1046e0078b768227003c530410d801e297a083c00f14b903fe0078a2881f3003c53140f5801e117a078c00f188903ae0078c4081af003c6214089801e3042013c54700f60e6403880270112150c0a482470edd01ee1cc8027000e186430f807a804f0e64013854701ae01c404581cc81af009c30e8617000e01ee130800c804f003c2a3853f0a86010c40e80d70ba216842cd80eb06820cfc045881500de009c8d4807b243d03ae2cd80eb1269035e2a3853f2376418c313800f073232d400380050c7a031c06b83f70972324c12f8c8681af000468d40a1800227f202ac0bd1ac100d603f80338066407401a403382e6003c80e803501ae003c0198647184900ce007901d006a02840788055185630a407c80f5040a44d401940f9801e4474201901d006a18a43d385ef242a18bc6028901088e23ec5dc85ff17dd03c600780f1235a3082078d0fd234214ac0cf82e901490286007901d006a028406bc16f14ad028600780e9028644740ab803f2342068c0228b66813300dc8d04035801e309c06b800f184e026462780351826191c88e91f7062631349869033179603cc62880b3271a24ec304884f020d026600780351826309c0748c5102da026453280f1171a03e45fb87af2342044c8a280fd007e00dc12482a501422b2c0ac816881f3003c6138035182605b42238a6481e3003c6138035182605b409e8a64806b003c613803518a20efc0d880a5171a19645138292817f289c32c4035801e309c06b800f102e02fc62783bf234244748fb80fd007e00dc0a98034817f003c61380bf01af05b453240bf801e309c3238c4d261a072407040b7813a0492050c0a1203a312a050c00f02e6308a04fc27b00e101861ad815080b70da46a44045808a06ec85981bb20a6001c0158061008a06ec02d800520a600041fb83f505d6003c04f4061801e06ec002905300020fdc1fa804500b601840bf809fa28a2ac2030c0070376016c030809f0d22414c00080051942327c6f8833b065e396c72c87e10fc61f743bf9069120e41842f187710a8a1c5c0f7880b09a2)))) (q (q (ReplayFast.packedGroup 6 0x20c02f807b00e243c403e8003003e0b2410f80ef005e02e405d401f810e000416880670202007c7b88e291fe23fcc02d8ea28007000c01580470163001c3ab8070808f011c2018001000e00ac041807d00e20b54168805921e2019c0808f111cae3d1c7028f4100b70d1490c404788060f0c868803e8063451401f402f8106017c03d802f00c604ca013c027006100be0178047038e0004041807d00f600ac07e8105019e00143f891e30cba02c400381bf00b6049a058c10f066600641a38030805f0004041807d00f600ac0174083810602a434b933e8153010c05440838086028c0414023804607da057c0a3217100ae024802a815b40740008d7681570c4c01f4077846e00fa031c115022202da01fc03f203a01da01fc173007e01240ae403f82e6058431f80630c8e05fc31485e723424474000857f24da23fc36891f7007e03cc07e933d0b5600dc0a981630f0e0fa4599813c8153028c0c240a5820a17e40908777244e06f4312813480ef021403b403380fe0814019407782b202ac0aa81a3183630743d38077156a05641d18001001a0294528864701c247dc05180a9183102ae0b68a5080ef02945288bb301560eec07b808900ed02ae3238c19183a05640008c1b0f4e0e7c02491f70153305407991ca814b05b40ac409f8fee0a02007c79f001d0276000830c80ef0eec03b40118832004204dc5eb016501460218050812b003416e4091801a05da046c00d0211022e00682c28113003402c4085801a0292041c4d9097900ce287803280ff1624019407d89fa00ca03dc4ff006501e6280803280eb13c4019406f8dce00ca036c6e30065019636a803280c312dc019405f89f600ca02ac5f50065014e00682f48097000408e4013802607fa024c00d014500f601e8041802e29c201ec00d278a09cc136803d014a29ca01ec7c5021a00043d3803d14a2025c98382ef12a6281409088fb14fe29ba01ec149220232f417a402f841e01940f280a8805b15cc9b5402b809207d481f4029807a00344418079005203f40924029807a220c03c817a804f0d1c002401b817a0036006801b102220543fe87ff05e2027a00dd01d23a60034000802a801b0034045801b004e15140e24027801a006c003807b012a074200dc00d01160714006808b005e22ca006d01d00de00a400d8041001a082c104802d0066474c013839900a60082020c00100820bf40008029003601bc0948ded02fa0824066804a808300a400d8041025100a63b2802880a3150c85c4029805200ee80e8000805320540038028804f3ce47fd82571fa1006e00d8027006601bc2b6872300f6001c2a480950076003200dc027006615f42c0901d03da001c0b6801b14d100ee1058209004200ec0a0805109be095c79b402780be15b4037802d001a009c02a806100ea143c2e4806c80eb017c2b6802d001a01bc01380550bae01b6003826080c31b9c03740558b8e17440c44027804e017a016c39900a9006e0a1863d02ae00fc0cb80e70106006c3fc87ff0059017e03783d300de1914046807f0482008202ac06f0412082c289404f84720242026cad3238e2b7200cc01901b2034c6914031806203640668dcc806334ac0698d62804703640668dce802f008c3cf879d0f320014074804500620134160804f00aa032c3b9876b0342028c974881104d24dc42ca861d002d0156027804d0062008c02287990f3a028c974835d04d208343548225056a06842ca404f86be0134011803104da013c3ce835d0422204430e879904d2027415982c102be1354414404f806246da026c03100460114000802985e2037401440318e2e02f400091d3025e070403740238002205405e91d306a604bc369806f0eb244240fd80ac800300c40098001017a20543ce879904d220443da80230c0a18ca018c013000a03a40228001058202f440a92e90f3a1e6413493cf01464dc4408861d0da6005c26886b300bd008e0098001017a20543ce879904d21ed4408861d058201542e785df0aea20a40ab40178f6a027402c8601035643e402781dd01da048c0eb813d0396052a000c01700264f3c40788110002008c14481d48047000400b880f0026204438b821d0f3207bc38487870f2e03240188023036900c600080171022203c3cb8013019200c40b79145022e06ea018c717043a1e640f787090f0e008e29b8033045602c2000c01710221c2440787870f2e001400083f500264f3c064804501d205640bf811b01120574314857f0a6e00cc1b581a50a3a2354185401780021ffc00980450046189400283f50192055c01f80630462003408b401380264ba463f869100fa0b7441d80310e2e1a440a487ff228a0b6c00b8529010a01841f785d700de1d6419a91248063004c9748c7f0d2201f416e81490ffe20ec31c86270a4a00be08591448027000401781b70062196438b87f9101e1a441eb91ad005e02fc0d881a902f2021400280c92316046c04681d927260d6c17080750026372a018c02f000200c40db81ce806300bc00083f3023100be06480af017a205402a815710221fec04d80a5017a20543d0819300aa055c07987871022028c036862d006217ac2d588e7109e165c34c865d21be00fc02c81cf0fe603ec07e81650156035c3d380c1021a070c09f88230c261ca40c8876b0ed200bc26982b302a2) (ReplayFast.packedGroup 5 0x4c0b68a7114560b9c04b803e800f00040b6901d000e021453940078092000480e8a71073e29a401d88170f4e003400383f1003200e44ed8a2b160229ac0158015013a3dec0798030800f012480e803b001a29c43d3881700020e7c5348003003200e44ed8a2b05ce2c042458a6b117600ac47d801501360272001c049000240745388a6900d64c2c0254001a03a000c00b8000800705bc0248003203a00ec0dd80ff000e18ac2bf88fd11fe240446d86d111f6021400b80f9022600b41ea87a70bde066401c80090f0e13243e8838f0d7a0074083924b020a17e402e8029026d007601d87db0b4e00ca001c00d0005001e02481bb0afe00ec936930b020d000e024816f0006492c083803b037615fc93688fd109e001c0078113120223ec2f3801b010a03e43fb87a7103600149aa8ca30f1e44a419d83a10fa21e94047400fa03a005a003c16f0006492c003807700360114013801c800701240dd857f0c5600ec028800303321ca43a4851d0906497407c881b10421fcc3fb8403001d01463a58002809f06340c58005073e3d5a019c4a5012600ca000c001021900861fb80208003012400081b500ae03aa023c5810aed010e1df81f8807f03d401f403998fe00fa017c095007d00ae0ad803e804f014c01f4023812200fa00fc447007d0076046803e8033022c01f400f807200fa004c7ff007d000e00380030012006c3b64009803a071c00180190056013c00480010086007c05192592172061403c80750046009c0a2802f001e03940f3400f8b36071c0c1863318de06f41b4800f0f0900be10087810ef606f40404027800200ac09840238086000c00c80a3030a019200fc0a30086000c00c818500d90026001914723760024001801900ca010c0c24009803a071c0018019001201e4326401d8006006400e8059003e010c0548055045e02e4077401d803a007e0018019008602ba00ec0030032007405180a924b201543b6826b256e03ba00ec01d003e407405d401f80060064015821f015201ba00ec0430006006405190b9020a000c00c80a3217202a402a801f035a007200fc0030032028c85c801f061e02ea00fd11d00b20b24021822e80331a4c346876c8007020c061802f0006006432380ba8033000c041807b00be006403190928033041497983bb0149000e00f8003005e020c03d802b00fe01440638697004e008c00c40278046009c0a74023856602ea00fc02b0106017c03d80510d2e018402c8661223a00043c881df000a35241b390048007020c001807d00f6007c003826b0ed5007e00082af058e008a001c02b0162001c0018001010601ec01140038056)) (q (ReplayFast.packedGroup 4 0x3cc08180fd025a04ac00680050492054c1cf8021015a01cc00582b315ba2b4c56b83590099002e02480ad00e640740b383330016088c10d80d901b6013a005c049203a059c4ec80471ead0026000800f23ee0034004800a801b01248d0810301fa054c124911d0806407401d8c5b18c22e6c0068c012266007c04f8c6a801b012480e8c5b007600940428c6a80170124755838f2342040c07e81530492001c323901d0076003400580110336317c5cc8bff004a021463340118092468408180fd02a6092400280f3014e407401d878f00262fec5c887a90bfe00449d2893b01561824427879518b9004e3c785eb203a00ec8e586ad0b7e1ea4473886317f90036024838f2342040c07e8153000a03cc003911d0806191c80e803b037a02844ec801f07e2025c2458c5d18ce22e431685eb22f5002607e8098800f40740758009001a024c7558467006a074c003400d8092191c80e8171036a46848fb80f3020603f48e3824906b20642004c38f23ee001e0248647203a05c42f581b50c5a4684053803b01e6040c07e800504921e3c8e581910b5616fc3c6400180020012001c0490391000600081730002000c3c3933f02da4074537878f0081000e0248001203a003c003816d062a021400980090006012480e803d00450026024901d010a) (q (ReplayFast.packedGroup 2 0x67c10940098092001c000864700760014049800f001205a40dc81f122a100160008005008600ba002c00123ee468407e80371d5602240b28069223a006c1b88810800700240038001203a00ec3238005010a000c0c7857f002e47dc11680f0801305cc003c049000240748d08647001e001c004809323ee) (ReplayFast.packedGroup 1 0x9200040a180070c8e07f401d80050bca024c2c0862f11fa213c001911d0806002498287f3016a171c007863d0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33537 : (runProg 6 (evenMask 217) (s33537,get4 s33537 0) p33537).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h76 h78 h81 h90 h94 h120 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3143 109),(R Z7842 u128 128),(R u1 Z3 1)⟩,⟨Z1023,Z5198,Z1023,Z1023⟩,⟨(R (R Z1545 u14 14) u62 62),Z5699,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u107 Z2276 107),Z7215,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R Z190 u72 72),Z3542,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1153,Z5324,Z1153,Z1153⟩,⟨(R u16 Z1641 16),Z6014,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2529 49),Z7448,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3760,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u120 Z1242 120),(R Z5440 u90 90),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1877,Z6538,Z1877,Z1877⟩,⟨(R u113 Z2720 113),Z7567,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z898,Z4324,Z898,Z898⟩,⟨Z1404,Z5544,Z1404,Z1404⟩,⟨(R u8 Z2067 8),(R Z6852 u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u113 Z2934 113),Z7695,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1039,Z5221,Z1039,Z1039⟩,⟨Z1587,Z5753,Z1587,Z1587⟩,⟨(R u109 Z2325 109),(R Z7258 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u70 Z292 70),Z3578,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1169,(R Z5347 u90 90),Z1169,Z1169⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6304,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2579 49),Z7465,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3813,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1305 u81 81) u90 90),Z5459,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u109 Z1918 109),Z6620,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2772 120),(R Z7598 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z957,Z4404,Z957,Z957⟩,⟨Z1428,(R Z5587 u90 90),Z1428,Z1428⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7069,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2989 126),(R Z7735 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3326,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1089 u81 81),(R Z5246 u90 90),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1608,Z5780,Z1608,Z1608⟩,⟨(R u16 Z2455 16),(R Z7410 u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z347 u72 72),Z3632,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1187,Z5377,Z1187,Z1187⟩,⟨Z1781,(R Z6368 u94 94),Z1781,Z1781⟩,⟨Z2642,Z7493,Z2642,Z2642⟩⟩,⟨⟨(R u45 Z638 45),Z3861,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1322,Z5483,Z1322,Z1322⟩,⟨(R u70 Z1979 70),(R Z6792 u128 128),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2818 120),(R Z7626 u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z985 u81 81),Z4520,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1467,(R Z5614 u90 90),Z1467,Z1467⟩,⟨(R u43 Z2223 43),Z7099,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),(R Z7773 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1122,Z5274,Z1122,Z1122⟩,⟨Z1624,Z5844,Z1624,Z1624⟩,⟨(R u113 Z2508 113),Z7428,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3684,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R u8 Z1204 8),Z5411,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1851,Z6440,Z1851,Z1851⟩,⟨(R u120 Z2667 120),(R Z7521 u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z767,Z4200,Z767,Z767⟩,⟨Z1382,(R Z5514 u90 90),Z1382,Z1382⟩,⟨Z2041,Z6824,Z2041,Z2041⟩,⟨(R u120 Z2878 120),(R Z7653 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z1003,Z4624,Z1003,Z1003⟩,⟨Z1507,(R Z5642 u90 90),Z1507,Z1507⟩,⟨(R u107 Z2240 107),(R Z7140 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3093,(R Z7791 u94 94),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3151 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1027,Z5207,Z1027,Z1027⟩,⟨Z1575,Z5710,Z1575,Z1575⟩,⟨(R u45 Z2300 45),Z7228,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3547,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1157,Z5329,Z1157,Z1157⟩,⟨(R u16 Z1645 16),Z6118,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2549 113),(R Z7452 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3765,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1255,Z5445,Z1255,Z1255⟩,⟨Z1881,(R Z6574 u94 94),Z1881,Z1881⟩,⟨Z2734,Z7572,Z2734,Z2734⟩⟩,⟨⟨Z907,Z4344,Z907,Z907⟩,⟨Z1410,Z5552,Z1410,Z1410⟩,⟨(R u120 Z2081 120),Z6858,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2949,(R Z7702 u94 94),Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z35,(R Z3260 u128 128),Z35,Z35⟩,⟨Z1044,Z5225,Z1044,Z1044⟩,⟨Z1591,Z5758,Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R Z7271 u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z307 8),Z3589,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1175,Z5353,Z1175,Z1175⟩,⟨Z1754,(R Z6316 u94 94),Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z7475,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z605 76),Z3820,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1310,Z5465,Z1310,Z1310⟩,⟨Z1939,Z6742,Z1939,Z1939⟩,⟨Z2787,(R Z7602 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z962,(R Z4444 u90 90),Z962,Z962⟩,⟨Z1444,(R Z5593 u90 90),Z1444,Z1444⟩,⟨Z2177,Z7074,Z2177,Z2177⟩,⟨(R u43 Z3009 43),(R Z7739 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3357,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1094 u81 81),Z5255,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1612,Z5795,Z1612,Z1612⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R Z7414 u94 94),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩⟩,⟨⟨(R Z351 u72 72),Z3641,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1191,Z5383,Z1191,Z1191⟩,⟨Z1807,Z6404,Z1807,Z1807⟩,⟨(R Z2650 u56 56),Z7502,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3868,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1326,Z5489,Z1326,Z1326⟩,⟨(R Z1990 u110 110),Z6800,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u120 Z2822 120),Z7633,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z990,Z4552,Z990,Z990⟩,⟨Z1475,(R Z5619 u90 90),Z1475,Z1475⟩,⟨(R u107 Z2227 107),(R Z7109 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3063,(R Z7777 u94 94),Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,Z5287,Z1128,Z1128⟩,⟨(R u16 Z1628 16),Z5861,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2513 113),(R Z7433 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3708,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1212,Z5420,Z1212,Z1212⟩,⟨Z1859,(R Z6458 u94 94),Z1859,Z1859⟩,⟨Z2674,(R Z7531 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R Z775 u80 80),Z4220,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1388,(R Z5520 u90 90),Z1388,Z1388⟩,⟨Z2047,(R Z6830 u94 94),Z2047,Z2047⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7657 u94 94),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z1007,Z4656,Z1007,Z1007⟩,⟨(R Z1514 u94 94),Z5653,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2244 43),Z7147,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3100 u128 128),(R (R Z7796 u94 94) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1031,Z5211,Z1031,Z1031⟩,⟨Z1579,Z5716,Z1579,Z1579⟩,⟨(R u45 Z2311 45),Z7240,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3557,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,Z5333,Z1161,Z1161⟩,⟨(R (R Z1673 u94 94) u128 128),Z6140,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2553 113),(R Z7456 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3793,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1276,Z5449,Z1276,Z1276⟩,⟨Z1885,(R Z6586 u94 94),Z1885,Z1885⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7577 u128 128),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z925,Z4352,Z925,Z925⟩,⟨Z1414,Z5561,Z1414,Z1414⟩,⟨(R u120 Z2089 120),Z6869,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2966,Z7706,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3270,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R Z5236 u90 90),Z1065,Z1065⟩,⟨Z1600,Z5763,Z1600,Z1600⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7399,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z320,Z3601,Z320,Z320⟩,⟨Z1179,Z5363,Z1179,Z1179⟩,⟨Z1769,Z6332,Z1769,Z1769⟩,⟨(R u113 Z2612 113),Z7481,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z3830,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1314,Z5470,Z1314,Z1314⟩,⟨Z1964,Z6779,Z1964,Z1964⟩,⟨(R Z2808 u56 56),Z7608,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z970,(R Z4460 u90 90),Z970,Z970⟩,⟨Z1448,(R Z5601 u90 90),Z1448,Z1448⟩,⟨(R Z2202 u110 110),Z7084,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3028 107),(R Z7747 u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3418,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1099,Z5263,Z1099,Z1099⟩,⟨Z1616,Z5810,Z1616,Z1616⟩,⟨(R u49 Z2491 49),Z7419,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3654,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1196,Z5390,Z1196,Z1196⟩,⟨(R u107 Z1827 107),(R Z6416 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2654 u56 56),Z7509,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u109 Z663 109),Z3882,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1360,Z5496,Z1360,Z1360⟩,⟨Z2017,(R Z6809 u94 94),Z2017,Z2017⟩,⟨Z2832,Z7641,Z2832,Z2832⟩⟩,⟨⟨Z994,Z4568,Z994,Z994⟩,⟨Z1488,(R Z5627 u90 90),Z1488,Z1488⟩,⟨(R u107 Z2232 107),Z7118,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3073,(R Z7782 u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨(R u70 Z1137 70),Z5304,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1632,Z5976,Z1632,Z1632⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7437,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z455,Z3718,Z455,Z455⟩,⟨(R Z1223 u56 56),Z5428,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1866,Z6472,Z1866,Z1866⟩,⟨(R u49 Z2688 49),(R Z7535 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z787 16),Z4236,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1392,Z5527,Z1392,Z1392⟩,⟨Z2051,(R Z6839 u94 94),Z2051,Z2051⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z7666 u128 128),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z1015,Z4700,Z1015,Z1015⟩,⟨Z1520,Z5667,Z1520,Z1520⟩,⟨(R u43 Z2250 43),Z7190,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3104 u128 128),(R Z7811 u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3220,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,Z5215,Z1035,Z1035⟩,⟨Z1583,Z5738,Z1583,Z1583⟩,⟨(R u109 Z2321 109),(R Z7248 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3572,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1165,(R Z5341 u90 90),Z1165,Z1165⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z6296,(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2557 113),(R (R Z7460 u94 94) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3799,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1293,Z5455,Z1293,Z1293⟩,⟨Z1889,(R (R Z6599 u94 94) u128 128),Z1889,Z1889⟩,⟨(R u120 Z2763 120),(R Z7588 u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z4384,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1420,Z5572,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6873 u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2973 126),Z7718,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R Z5240 u90 90),Z1072,Z1072⟩,⟨Z1604,Z5771,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7405,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z343,Z3615,Z343,Z343⟩,⟨Z1183,Z5372,Z1183,Z1183⟩,⟨Z1775,Z6350,Z1775,Z1775⟩,⟨(R u113 Z2617 113),(R Z7488 u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z3854,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1318,Z5475,Z1318,Z1318⟩,⟨Z1970,Z6785,Z1970,Z1970⟩,⟨(R Z2812 u56 56),Z7618,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z981,Z4488,Z981,Z981⟩,⟨(R u76 Z1458 76),(R Z5608 u90 90),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u43 Z2213 43),Z7092,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R Z7769 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3489,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1106,Z5269,Z1106,Z1106⟩,⟨Z1620,Z5827,Z1620,Z1620⟩,⟨(R u49 Z2499 49),Z7423,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3675,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1200,Z5400,Z1200,Z1200⟩,⟨Z1837,Z6426,Z1837,Z1837⟩,⟨Z2662,Z7514,Z2662,Z2662⟩⟩,⟨⟨Z724,Z3886,Z724,Z724⟩,⟨Z1371,Z5507,Z1371,Z1371⟩,⟨Z2022,Z6813,Z2022,Z2022⟩,⟨(R u120 Z2870 120),Z7647,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z999,Z4592,Z999,Z999⟩,⟨Z1503,(R Z5635 u90 90),Z1503,Z1503⟩,⟨(R u107 Z2236 107),Z7135,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3077,(R Z7787 u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3525,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1149,Z5316,Z1149,Z1149⟩,⟨(R u16 Z1637 16),(R Z5994 u94 94),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2525 49),Z7442,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z484 u14 14),Z3735,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u120 Z1234 120),(R Z5433 u90 90),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1873,(R Z6492 u128 128),Z1873,Z1873⟩,⟨(R u113 Z2713 113),Z7541,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4276,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1397,Z5536,Z1397,Z1397⟩,⟨(R u8 Z2058 8),(R Z6848 u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2916,(R Z7684 u128 128),Z2916,Z2916⟩⟩,⟨⟨Z1019,Z5194,Z1019,Z1019⟩,⟨(R Z1540 u14 14),Z5677,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7194,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7826 u128 128),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3145 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1024,Z5201,Z1024,Z1024⟩,⟨Z1572,Z5701,Z1572,Z1572⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7218 u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩⟩,⟨⟨Z194,Z3543,Z194,Z194⟩,⟨Z1154,Z5326,Z1154,Z1154⟩,⟨(R u16 Z1642 16),(R Z6028 u128 128),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2530 49),Z7449,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z3761,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u120 Z1245 120),(R Z5442 u90 90),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1878,Z6540,Z1878,Z1878⟩,⟨(R u113 Z2725 113),Z7568,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z904,Z4332,Z904,Z904⟩,⟨Z1407,Z5546,Z1407,Z1407⟩,⟨Z2076,(R Z6853 u94 94),Z2076,Z2076⟩,⟨(R u113 Z2937 113),(R Z7696 u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3237,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1040,(R Z5222 u90 90),Z1040,Z1040⟩,⟨Z1588,Z5754,Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R Z7259 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3579,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1172,(R Z5349 u90 90),Z1172,Z1172⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6310,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7467 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z593 76),Z3816,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1306 u81 81),Z5461,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u109 Z1930 109),Z6733,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z7599 u94 94),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨Z958,(R Z4428 u90 90),Z958,Z958⟩,⟨Z1431,(R Z5588 u90 90),Z1431,Z1431⟩,⟨Z2155,Z7070,Z2155,Z2155⟩,⟨(R Z2996 u90 90),(R Z7736 u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1090 u81 81),Z5247,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1609,Z5782,Z1609,Z1609⟩,⟨Z2456,Z7411,Z2456,Z2456⟩⟩,⟨⟨(R Z348 u72 72),Z3633,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1188,Z5379,Z1188,Z1188⟩,⟨Z1782,Z6384,Z1782,Z1782⟩,⟨Z2643,Z7495,Z2643,Z2643⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3862,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1323,Z5485,Z1323,Z1323⟩,⟨(R u70 Z1982 70),Z6794,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2819 120),Z7627,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z986 u81 81),Z4528,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1468,(R Z5616 u90 90),Z1468,Z1468⟩,⟨(R u43 Z2224 43),Z7102,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3047,(R Z7774 u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u70 Z1124 70),Z5276,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1625,Z5846,Z1625,Z1625⟩,⟨(R u113 Z2509 113),Z7429,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z406,Z3686,Z406,Z406⟩,⟨Z1206,Z5416,Z1206,Z1206⟩,⟨Z1853,Z6442,Z1853,Z1853⟩,⟨(R u120 Z2671 120),(R Z7522 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4204 u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1383,(R Z5515 u90 90),Z1383,Z1383⟩,⟨Z2043,Z6827,Z2043,Z2043⟩,⟨(R u120 Z2879 120),(R Z7654 u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z1004,Z4628,Z1004,Z1004⟩,⟨Z1509,(R Z5644 u90 90),Z1509,Z1509⟩,⟨(R u107 Z2241 107),(R Z7141 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3094,(R Z7792 u94 94),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3189 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1028,Z5208,Z1028,Z1028⟩,⟨Z1576,Z5711,Z1576,Z1576⟩,⟨(R u45 Z2301 45),(R Z7229 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3551,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1158,Z5330,Z1158,Z1158⟩,⟨Z1647,Z6120,Z1647,Z1647⟩,⟨(R u113 Z2550 113),(R Z7453 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3767,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1261,Z5446,Z1261,Z1261⟩,⟨Z1882,(R Z6580 u94 94),Z1882,Z1882⟩,⟨(R (R Z2755 u56 56) u62 62),Z7573,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z908,Z4348,Z908,Z908⟩,⟨Z1411,Z5553,Z1411,Z1411⟩,⟨(R u120 Z2083 120),Z6863,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2956,(R Z7703 u94 94),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3261 u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,Z5230,Z1056,Z1056⟩,⟨Z1592,Z5760,Z1592,Z1592⟩,⟨(R u45 Z2331 45),Z7276,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3591,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1176,Z5358,Z1176,Z1176⟩,⟨Z1755,Z6320,Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z7477,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z606 76),Z3821,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1311,Z5466,Z1311,Z1311⟩,⟨Z1943,Z6746,Z1943,Z1943⟩,⟨Z2801,(R Z7603 u94 94),Z2801,Z2801⟩⟩,⟨⟨Z967,(R Z4448 u90 90),Z967,Z967⟩,⟨(R u76 Z1445 76),(R Z5595 u90 90),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2178,Z7078,Z2178,Z2178⟩,⟨(R u43 Z3011 43),(R (R Z7740 u94 94) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z88,Z88⟩,⟨Z1095,Z5257,Z1095,Z1095⟩,⟨Z1613,Z5797,Z1613,Z1613⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),Z7415,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z352,Z3644,Z352,Z352⟩,⟨Z1192,Z5385,Z1192,Z1192⟩,⟨(R u107 Z1815 107),Z6406,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2651 u56 56),(R Z7503 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u109 Z657 109),Z3875,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1327,Z5491,Z1327,Z1327⟩,⟨Z1996,Z6801,Z1996,Z1996⟩,⟨(R u120 Z2823 120),(R Z7634 u94 94),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z991,Z4556,Z991,Z991⟩,⟨Z1477,(R Z5620 u90 90),Z1477,Z1477⟩,⟨(R u107 Z2228 107),Z7112,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3065,(R Z7778 u94 94),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1131 70),Z5293,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1629,Z5867,Z1629,Z1629⟩,⟨(R u113 Z2515 113),Z7434,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3712,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1213 8),Z5421,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1862,(R Z6460 u94 94),Z1862,Z1862⟩,⟨Z2678,(R Z7532 u94 94),Z2678,Z2678⟩⟩,⟨⟨Z776,Z4224,Z776,Z776⟩,⟨Z1389,Z5521,Z1389,Z1389⟩,⟨Z2048,Z6833,Z2048,Z2048⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z7658 u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z1008,Z4664,Z1008,Z1008⟩,⟨(R Z1515 u94 94),Z5658,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2245 43),Z7152,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3101 u128 128),Z7803,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,Z5212,Z1032,Z1032⟩,⟨Z1580,Z5720,Z1580,Z1580⟩,⟨(R u45 Z2312 45),Z7242,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3559,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1162,Z5335,Z1162,Z1162⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),Z6156,(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2554 113),(R Z7457 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z3794,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1278,Z5451,Z1278,Z1278⟩,⟨Z1886,(R Z6588 u94 94),Z1886,Z1886⟩,⟨(R Z2759 u62 62),(R Z7579 u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z4360,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1415,Z5566,Z1415,Z1415⟩,⟨(R u120 Z2092 120),Z6870,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2968 u62 62),Z7708,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3271,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R Z5237 u90 90),Z1067,Z1067⟩,⟨Z1601,Z5765,Z1601,Z1601⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7401,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z340,Z3608,Z340,Z340⟩,⟨Z1180,Z5366,Z1180,Z1180⟩,⟨Z1771,Z6334,Z1771,Z1771⟩,⟨(R u113 Z2613 113),(R Z7482 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z3835,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1315,Z5472,Z1315,Z1315⟩,⟨(R Z1965 u6 6),Z6780,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2809 u56 56),(R Z7611 u128 128),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z971,(R Z4468 u90 90),Z971,Z971⟩,⟨(R u76 Z1449 76),(R Z5603 u90 90),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2203 u110 110),(R Z7086 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3031 107),(R Z7758 u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1100,Z5265,Z1100,Z1100⟩,⟨Z1617,Z5817,Z1617,Z1617⟩,⟨(R u49 Z2492 49),Z7420,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3656,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1197,Z5392,Z1197,Z1197⟩,⟨(R u107 Z1828 107),Z6418,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2659 120),Z7510,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u109 Z664 109),Z3883,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1361,Z5498,Z1361,Z1361⟩,⟨Z2018,Z6810,Z2018,Z2018⟩,⟨Z2839,(R Z7643 u94 94),Z2839,Z2839⟩⟩,⟨⟨Z995,Z4572,Z995,Z995⟩,⟨Z1489,(R Z5631 u90 90),Z1489,Z1489⟩,⟨(R u107 Z2233 107),Z7125,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3074,(R Z7783 u94 94),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3519,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u70 Z1140 70),Z5306,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u16 Z1633 16),Z5978,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2522,Z7438,Z2522,Z2522⟩⟩,⟨⟨Z459,Z3719,Z459,Z459⟩,⟨Z1229,Z5430,Z1229,Z1229⟩,⟨Z1867,Z6476,Z1867,Z1867⟩,⟨(R u49 Z2694 49),(R Z7536 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4244,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1393,Z5529,Z1393,Z1393⟩,⟨(R u8 Z2053 8),Z6842,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R u120 Z2892 120) u128 128),Z7667,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z1016,Z4708,Z1016,Z1016⟩,⟨Z1521,Z5669,Z1521,Z1521⟩,⟨(R u107 Z2269 107),Z7191,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3105,(R Z7816 u128 128),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3232,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1036,Z5216,Z1036,Z1036⟩,⟨Z1584,Z5744,Z1584,Z1584⟩,⟨(R u109 Z2322 109),Z7255,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u70 Z283 70),Z3574,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1166,(R Z5342 u90 90),Z1166,Z1166⟩,⟨Z1678,Z6298,Z1678,Z1678⟩,⟨(R u113 Z2558 113),Z7462,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3800,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5456,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1890,(R (R Z6600 u94 94) u128 128),Z1890,Z1890⟩,⟨(R u120 Z2764 120),Z7589,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z4396,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1422,Z5578,Z1422,Z1422⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6874,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2978 126),(R Z7732 u128 128),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5241 u90 90),Z1076,Z1076⟩,⟨Z1605,Z5774,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7406,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z344,Z3616,Z344,Z344⟩,⟨Z1184,Z5373,Z1184,Z1184⟩,⟨Z1778,Z6354,Z1778,Z1778⟩,⟨Z2626,Z7489,Z2626,Z2626⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z3858,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1319,Z5476,Z1319,Z1319⟩,⟨(R u70 Z1973 70),Z6787,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2815 120),Z7619,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z982,Z4496,Z982,Z982⟩,⟨(R u76 Z1459 76),(R Z5610 u90 90),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u43 Z2214 43),Z7095,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),(R Z7770 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨Z1621,Z5829,Z1621,Z1621⟩,⟨(R u49 Z2505 49),Z7424,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3680,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1201,Z5402,Z1201,Z1201⟩,⟨Z1840,Z6430,Z1840,Z1840⟩,⟨Z2664,Z7516,Z2664,Z2664⟩⟩,⟨⟨(R u16 Z732 16),Z3954,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1374,(R Z5509 u90 90),Z1374,Z1374⟩,⟨Z2032,Z6814,Z2032,Z2032⟩,⟨(R u120 Z2872 120),Z7648,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z1000,Z4596,Z1000,Z1000⟩,⟨Z1504,(R Z5637 u90 90),Z1504,Z1504⟩,⟨(R u107 Z2237 107),(R Z7137 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3078,(R Z7788 u94 94),Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z177,Z3536,Z177,Z177⟩,⟨Z1150,Z5317,Z1150,Z1150⟩,⟨Z1638,(R Z5996 u94 94),Z1638,Z1638⟩,⟨(R u49 Z2526 49),(R Z7443 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3756,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u120 Z1236 120),(R Z5434 u90 90),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1874,Z6494,Z1874,Z1874⟩,⟨(R u113 Z2714 113),Z7544,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4288,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1398,Z5537,Z1398,Z1398⟩,⟨Z2060,(R Z6849 u94 94),Z2060,Z2060⟩,⟨(R u113 Z2921 113),(R Z7688 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1020,(R Z5195 u90 90),Z1020,Z1020⟩,⟨(R Z1541 u62 62),Z5682,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u107 Z2273 107),Z7196,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7833,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3147 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,Z5203,Z1025,Z1025⟩,⟨Z1573,Z5708,Z1573,Z1573⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7226 u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3545,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1155,(R Z5327 u90 90),Z1155,Z1155⟩,⟨Z1643,Z6110,Z1643,Z1643⟩,⟨(R u49 Z2531 49),Z7450,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z3762,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R Z1248 u72 72),Z5443,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1879,Z6552,Z1879,Z1879⟩,⟨(R u113 Z2726 113),(R Z7569 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z905,Z4336,Z905,Z905⟩,⟨Z1408,Z5548,Z1408,Z1408⟩,⟨Z2077,(R (R Z6855 u94 94) u128 128),Z2077,Z2077⟩,⟨Z2942,(R Z7697 u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3255,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,Z5223,Z1041,Z1041⟩,⟨Z1589,Z5755,Z1589,Z1589⟩,⟨(R u109 Z2327 109),(R Z7263 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3582,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1173,(R Z5351 u90 90),Z1173,Z1173⟩,⟨Z1731,Z6312,Z1731,Z1731⟩,⟨(R u49 Z2590 49),Z7472,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z594 76),Z3817,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1308,Z5463,Z1308,Z1308⟩,⟨(R u109 Z1931 109),Z6735,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7600 u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z959,(R Z4432 u90 90),Z959,Z959⟩,⟨(R Z1434 u12 12),(R Z5589 u90 90),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2175,Z7071,Z2175,Z2175⟩,⟨Z2999,(R Z7737 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u81 81),Z5248,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1610,Z5787,Z1610,Z1610⟩,⟨(R (R Z2482 u110 110) u128 128),Z7412,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R Z349 u72 72),Z3635,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1189,Z5381,Z1189,Z1189⟩,⟨Z1784,(R Z6400 u128 128),Z1784,Z1784⟩,⟨Z2648,Z7496,Z2648,Z2648⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3863,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1324,Z5487,Z1324,Z1324⟩,⟨(R u70 Z1985 70),(R Z6797 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2820 120),(R Z7629 u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z988 u81 81),Z4536,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1469,(R Z5617 u90 90),Z1469,Z1469⟩,⟨(R u43 Z2225 43),Z7103,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3052,(R (R Z7775 u94 94) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1125,Z5280,Z1125,Z1125⟩,⟨Z1626,Z5854,Z1626,Z1626⟩,⟨(R u113 Z2511 113),Z7430,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3688,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u8 Z1207 8),(R Z5418 u90 90),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1856,(R Z6446 u128 128),Z1856,Z1856⟩,⟨(R u120 Z2672 120),Z7526,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4212,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1385,(R Z5516 u90 90),Z1385,Z1385⟩,⟨Z2044,(R Z6828 u128 128),Z2044,Z2044⟩,⟨(R u120 Z2882 120),(R Z7655 u94 94),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z1005,Z4632,Z1005,Z1005⟩,⟨Z1510,(R Z5646 u90 90),Z1510,Z1510⟩,⟨Z2242,(R Z7142 u94 94),Z2242,Z2242⟩,⟨Z3098,(R (R Z7793 u94 94) u128 128),Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1029,(R Z5209 u90 90),Z1029,Z1029⟩,⟨Z1577,Z5712,Z1577,Z1577⟩,⟨(R u45 Z2309 45),Z7238,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3553,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1159,Z5331,Z1159,Z1159⟩,⟨Z1656,(R Z6134 u94 94),Z1656,Z1656⟩,⟨(R u113 Z2551 113),(R Z7454 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3769,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1267,Z5447,Z1267,Z1267⟩,⟨Z1883,(R Z6582 u94 94),Z1883,Z1883⟩,⟨(R (R Z2756 u56 56) u62 62),Z7574,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z921,Z4349,Z921,Z921⟩,⟨Z1412,Z5554,Z1412,Z1412⟩,⟨Z2086,Z6864,Z2086,Z2086⟩,⟨Z2960,(R (R Z7704 u94 94) u128 128),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3262 u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,Z5234,Z1063,Z1063⟩,⟨Z1593,Z5761,Z1593,Z1593⟩,⟨(R u45 Z2334 45),(R Z7282 u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3598,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1177,Z5360,Z1177,Z1177⟩,⟨Z1756,Z6326,Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R Z7478 u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z607 76),Z3823,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1312,Z5467,Z1312,Z1312⟩,⟨Z1944,(R Z6747 u128 128),Z1944,Z1944⟩,⟨Z2804,(R (R Z7604 u94 94) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z968,(R Z4451 u90 90),Z968,Z968⟩,⟨Z1446,(R Z5597 u90 90),Z1446,Z1446⟩,⟨Z2179,Z7082,Z2179,Z2179⟩,⟨(R u43 Z3015 43),Z7742,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z5258,Z1096,Z1096⟩,⟨Z1614,Z5802,Z1614,Z1614⟩,⟨(R (R Z2486 u80 80) u128 128),Z7417,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3652,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1193,Z5387,Z1193,Z1193⟩,⟨(R u107 Z1818 107),Z6410,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2652,Z7506,Z2652,Z2652⟩⟩,⟨⟨(R u109 Z659 109),Z3880,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1329,Z5493,Z1329,Z1329⟩,⟨Z2006,(R Z6805 u128 128),Z2006,Z2006⟩,⟨Z2828,Z7638,Z2828,Z2828⟩⟩,⟨⟨Z992,Z4560,Z992,Z992⟩,⟨Z1478,(R Z5624 u90 90),Z1478,Z1478⟩,⟨(R u107 Z2229 107),Z7116,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3067,(R Z7779 u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1133 70),Z5297,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1630,Z5970,Z1630,Z1630⟩,⟨(R u113 Z2516 113),(R Z7435 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3713,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u8 Z1215 8),Z5424,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1863,Z6462,Z1863,Z1863⟩,⟨Z2681,(R Z7533 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4228,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1390,Z5522,Z1390,Z1390⟩,⟨Z2049,Z6837,Z2049,Z2049⟩,⟨(R u120 Z2889 120),(R (R Z7659 u94 94) u128 128),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z1009,Z4672,Z1009,Z1009⟩,⟨(R Z1516 u94 94),Z5662,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2247 43),(R Z7162 u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3102,Z7805,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1033,Z5213,Z1033,Z1033⟩,⟨Z1581,Z5727,Z1581,Z1581⟩,⟨(R u109 Z2319 109),Z7246,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3564,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1163,Z5337,Z1163,Z1163⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z6160,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2555 113),(R Z7458 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3795,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1279,Z5453,Z1279,Z1279⟩,⟨Z1887,(R (R Z6597 u94 94) u128 128),Z1887,Z1887⟩,⟨(R (R Z2760 u56 56) u62 62),Z7580,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z4368,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1417,Z5567,Z1417,Z1417⟩,⟨(R Z2097 u72 72),Z6871,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2971 u62 62),Z7710,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3274,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1068,(R Z5238 u90 90),Z1068,Z1068⟩,⟨Z1602,Z5767,Z1602,Z1602⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7402 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z341,Z3613,Z341,Z341⟩,⟨Z1181,Z5368,Z1181,Z1181⟩,⟨Z1772,Z6336,Z1772,Z1772⟩,⟨(R u113 Z2614 113),Z7483,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z3843,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1316,Z5473,Z1316,Z1316⟩,⟨(R Z1967 u6 6),Z6781,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2810 u56 56),Z7612,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z979,Z4472,Z979,Z979⟩,⟨(R u76 Z1456 76),(R Z5605 u90 90),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2204 u110 110),Z7087,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3033 107),(R Z7762 u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,Z5267,Z1102,Z1102⟩,⟨Z1618,Z5823,Z1618,Z1618⟩,⟨(R u49 Z2495 49),Z7421,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3671,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1198,Z5396,Z1198,Z1198⟩,⟨(R u107 Z1830 107),Z6420,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 Z2660 120),(R Z7511 u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3884,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1362,Z5500,Z1362,Z1362⟩,⟨Z2020,Z6811,Z2020,Z2020⟩,⟨(R u120 Z2867 120),Z7644,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z996,Z4580,Z996,Z996⟩,⟨Z1490,(R Z5632 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2234 107),(R Z7128 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3075,(R Z7784 u94 94),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3521,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1143 u94 94),(R Z5314 u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1634,Z5984,Z1634,Z1634⟩,⟨(R u49 Z2523 49),Z7440,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z479,Z3722,Z479,Z479⟩,⟨(R u120 Z1231 120),(R Z5431 u90 90),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1869,Z6478,Z1869,Z1869⟩,⟨(R u113 Z2708 113),(R (R Z7538 u94 94) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4252,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1394,Z5531,Z1394,Z1394⟩,⟨Z2054,Z6846,Z2054,Z2054⟩,⟨Z2893,Z7678,Z2893,Z2893⟩⟩,⟨⟨Z1017,Z4728,Z1017,Z1017⟩,⟨Z1524,Z5671,Z1524,Z1524⟩,⟨(R u107 Z2270 107),Z7192,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3117 45),Z7819,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,Z5217,Z1037,Z1037⟩,⟨Z1585,Z5746,Z1585,Z1585⟩,⟨(R u109 Z2323 109),(R Z7256 u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3575,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1167,(R Z5343 u90 90),Z1167,Z1167⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6300,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2575,Z7463,Z2575,Z2575⟩⟩,⟨⟨(R u107 Z556 107),Z3810,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1302 u81 81) u90 90),Z5457,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u45 Z1892 45),Z6610,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2769 126),Z7593,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z936,Z4401,Z936,Z936⟩,⟨Z1424,Z5580,Z1424,Z1424⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6877 u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2983 126),(R Z7733 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z5242 u90 90),Z1077,Z1077⟩,⟨Z1606,Z5776,Z1606,Z1606⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7407,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z345,Z3619,Z345,Z345⟩,⟨Z1185,Z5374,Z1185,Z1185⟩,⟨Z1779,Z6356,Z1779,Z1779⟩,⟨Z2628,Z7491,Z2628,Z2628⟩⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,⟨Z1320,Z5478,Z1320,Z1320⟩,⟨Z1975,Z6788,Z1975,Z1975⟩,⟨(R u120 Z2816 120),(R Z7622 u128 128),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z983 u81 81),Z4512,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1461 u90 90),(R Z5611 u90 90),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2216 43),Z7097,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),(R Z7771 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1110,Z5271,Z1110,Z1110⟩,⟨Z1622,Z5831,Z1622,Z1622⟩,⟨(R u113 Z2506 113),(R Z7425 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3682,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1202,Z5403,Z1202,Z1202⟩,⟨Z1849,Z6434,Z1849,Z1849⟩,⟨(R u120 Z2665 120),Z7517,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z750,Z4192,Z750,Z750⟩,⟨Z1377,(R Z5510 u90 90),Z1377,Z1377⟩,⟨Z2035,(R Z6820 u94 94),Z2035,Z2035⟩,⟨(R u120 Z2873 120),(R Z7651 u128 128),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z1001,Z4604,Z1001,Z1001⟩,⟨Z1505,(R Z5638 u90 90),Z1505,Z1505⟩,⟨(R u107 Z2238 107),(R Z7138 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3082,(R Z7789 u94 94),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3539,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1151,Z5321,Z1151,Z1151⟩,⟨(R u16 Z1639 16),Z6006,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2527 49),(R Z7444 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z3758,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1238,(R Z5437 u90 90),Z1238,Z1238⟩,⟨Z1875,(R Z6500 u94 94),Z1875,Z1875⟩,⟨(R u113 Z2718 113),Z7552,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z883,Z4296,Z883,Z883⟩,⟨Z1400,Z5539,Z1400,Z1400⟩,⟨(R u8 Z2062 8),(R Z6850 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u113 Z2924 113),Z7690,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1021,Z5196,Z1021,Z1021⟩,⟨(R (R Z1543 u14 14) u62 62),Z5688,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u107 Z2274 107),Z7200,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7835,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3150 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1026,Z5205,Z1026,Z1026⟩,⟨Z1574,Z5709,Z1574,Z1574⟩,⟨(R u45 Z2299 45),Z7227,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3546,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1156,Z5328,Z1156,Z1156⟩,⟨(R u16 Z1644 16),Z6112,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2532 49),Z7451,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z500 76),Z3763,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1254,Z5444,Z1254,Z1254⟩,⟨Z1880,(R Z6572 u94 94),Z1880,Z1880⟩,⟨Z2731,Z7570,Z2731,Z2731⟩⟩,⟨⟨Z906,Z4340,Z906,Z906⟩,⟨Z1409,Z5550,Z1409,Z1409⟩,⟨(R u120 Z2078 120),Z6857,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2946,(R Z7699 u94 94),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z3258 u128 128),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1042,Z5224,Z1042,Z1042⟩,⟨Z1590,Z5756,Z1590,Z1590⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7264 u94 94) u128 128),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z300,Z3585,Z300,Z300⟩,⟨Z1174,Z5352,Z1174,Z1174⟩,⟨Z1742,(R Z6314 u94 94),Z1742,Z1742⟩,⟨(R u49 Z2591 49),Z7474,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z599 76),Z3818,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1309,Z5464,Z1309,Z1309⟩,⟨(R u109 Z1936 109),(R Z6739 u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u126 Z2778 126),(R Z7601 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z960,(R Z4436 u90 90),Z960,Z960⟩,⟨(R Z1439 u12 12),(R Z5591 u90 90),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2176,(R Z7073 u94 94),Z2176,Z2176⟩,⟨(R u43 Z3005 43),(R Z7738 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1093 u81 81),Z5253,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1611,Z5791,Z1611,Z1611⟩,⟨(R (R Z2483 u80 80) u110 110),Z7413,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R Z350 u72 72),Z3639,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1190,Z5382,Z1190,Z1190⟩,⟨(R u43 Z1789 43),Z6402,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2649 u56 56),(R Z7500 u128 128),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3866,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1325,Z5488,Z1325,Z1325⟩,⟨(R u70 Z1988 70),Z6798,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2821 120),(R Z7631 u128 128),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z989,Z4544,Z989,Z989⟩,⟨Z1471,(R Z5618 u90 90),Z1471,Z1471⟩,⟨(R u107 Z2226 107),Z7107,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3057,(R Z7776 u94 94),Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1127 70),Z5286,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1627,Z5856,Z1627,Z1627⟩,⟨(R u113 Z2512 113),Z7432,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3707,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1209 8),Z5419,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1858,Z6456,Z1858,Z1858⟩,⟨(R u120 Z2673 120),Z7527,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4216,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1387,(R Z5518 u90 90),Z1387,Z1387⟩,⟨Z2046,Z6829,Z2046,Z2046⟩,⟨(R u120 Z2885 120),(R Z7656 u94 94),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z1006,Z4652,Z1006,Z1006⟩,⟨(R Z1513 u94 94),(R Z5651 u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z7144 u94 94) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3099 u128 128),(R (R Z7795 u94 94) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1030,Z5210,Z1030,Z1030⟩,⟨Z1578,Z5714,Z1578,Z1578⟩,⟨(R u45 Z2310 45),(R Z7239 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3555,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1160,Z5332,Z1160,Z1160⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z6136 u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2552 113),(R Z7455 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3774,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1275,Z5448,Z1275,Z1275⟩,⟨Z1884,(R Z6584 u94 94),Z1884,Z1884⟩,⟨(R Z2757 u56 56),Z7576,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z922,Z4351,Z922,Z922⟩,⟨Z1413,Z5559,Z1413,Z1413⟩,⟨(R u120 Z2087 120),Z6865,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2962,Z7705,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3263,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,(R Z5235 u90 90),Z1064,Z1064⟩,⟨Z1599,Z5762,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7398,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3599,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1178,Z5362,Z1178,Z1178⟩,⟨Z1768,Z6328,Z1768,Z1768⟩,⟨(R u113 Z2605 113),Z7479,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z611 76),Z3825,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1313,Z5468,Z1313,Z1313⟩,⟨Z1955,Z6758,Z1955,Z1955⟩,⟨Z2807,Z7606,Z2807,Z2807⟩⟩,⟨⟨Z969,(R Z4452 u90 90),Z969,Z969⟩,⟨(R u76 Z1447 76),(R Z5598 u90 90),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2201,Z7083,Z2201,Z2201⟩,⟨(R u43 Z3018 43),Z7744,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3417,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1097,Z5260,Z1097,Z1097⟩,⟨Z1615,Z5808,Z1615,Z1615⟩,⟨(R u49 Z2490 49),Z7418,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3653,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1194,Z5389,Z1194,Z1194⟩,⟨(R u107 Z1819 107),(R Z6414 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2653 u56 56),Z7507,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u109 Z660 109),Z3881,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1330,Z5494,Z1330,Z1330⟩,⟨Z2008,Z6806,Z2008,Z2008⟩,⟨Z2831,Z7639,Z2831,Z2831⟩⟩,⟨⟨Z993,Z4564,Z993,Z993⟩,⟨Z1487,(R Z5625 u90 90),Z1487,Z1487⟩,⟨(R u107 Z2230 107),(R Z7117 u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3070,(R (R Z7781 u94 94) u128 128),Z3070,Z3070⟩⟩⟩,⟨⟨⟨Z139,Z3512,Z139,Z139⟩,⟨Z1134,Z5298,Z1134,Z1134⟩,⟨(R u16 Z1631 16),Z5972,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2518 113),Z7436,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3716,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u8 Z1218 8),Z5426,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1864,Z6464,Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R Z7534 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4232,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1391,Z5525,Z1391,Z1391⟩,⟨Z2050,(R Z6838 u128 128),Z2050,Z2050⟩,⟨(R (R u120 Z2890 120) u128 128),Z7663,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z1014,Z4676,Z1014,Z1014⟩,⟨(R Z1517 u94 94),Z5663,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2248 43),Z7189,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3103 u128 128),Z7806,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1034,Z5214,Z1034,Z1034⟩,⟨Z1582,Z5733,Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R Z7247 u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3569,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1164,Z5339,Z1164,Z1164⟩,⟨(R (R Z1676 u80 80) u128 128),Z6182,(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨(R u113 Z2556 113),(R Z7459 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3797,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1292,Z5454,Z1292,Z1292⟩,⟨Z1888,(R (R Z6598 u94 94) u128 128),Z1888,Z1888⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7584,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R Z932 u81 81),(R Z4372 u90 90),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1418,Z5571,Z1418,Z1418⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6872,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2972 u62 62),Z7713,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3283,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1070,(R Z5239 u90 90),Z1070,Z1070⟩,⟨Z1603,Z5769,Z1603,Z1603⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7403,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z342,Z3614,Z342,Z342⟩,⟨Z1182,Z5370,Z1182,Z1182⟩,⟨Z1773,(R Z6348 u128 128),Z1773,Z1773⟩,⟨(R u113 Z2616 113),(R Z7485 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z615 76),Z3847,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1317,Z5474,Z1317,Z1317⟩,⟨(R Z1969 u6 6),(R Z6784 u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2811 u56 56),Z7613,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z980,Z4476,Z980,Z980⟩,⟨Z1457,(R Z5607 u90 90),Z1457,Z1457⟩,⟨(R u43 Z2212 43),Z7090,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3035 107),(R Z7768 u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1104,Z5268,Z1104,Z1104⟩,⟨Z1619,Z5825,Z1619,Z1619⟩,⟨(R u49 Z2496 49),(R Z7422 u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3672,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1199,Z5398,Z1199,Z1199⟩,⟨Z1833,Z6422,Z1833,Z1833⟩,⟨(R u120 Z2661 120),Z7512,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z3885,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1365,Z5502,Z1365,Z1365⟩,⟨Z2021,Z6812,Z2021,Z2021⟩,⟨(R u120 Z2869 120),Z7646,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z998,Z4588,Z998,Z998⟩,⟨Z1492,(R Z5633 u90 90),Z1492,Z1492⟩,⟨(R u107 Z2235 107),Z7134,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3076,(R (R Z7786 u94 94) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3522,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1148,Z5315,Z1148,Z1148⟩,⟨Z1636,Z5992,Z1636,Z1636⟩,⟨(R u49 Z2524 49),Z7441,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3733,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1232,(R Z5432 u90 90),Z1232,Z1232⟩,⟨Z1870,Z6480,Z1870,Z1870⟩,⟨(R u113 Z2712 113),Z7540,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4256,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1395,Z5532,Z1395,Z1395⟩,⟨(R u8 Z2056 8),(R Z6847 u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u49 Z2902 49),Z7683,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1018,Z5193,Z1018,Z1018⟩,⟨Z1530,Z5675,Z1530,Z1530⟩,⟨(R u107 Z2271 107),(R Z7193 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3121 45),Z7823,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3235,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,Z5219,Z1038,Z1038⟩,⟨Z1586,Z5751,Z1586,Z1586⟩,⟨(R u109 Z2324 109),(R Z7257 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3577,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1168,(R Z5344 u90 90),Z1168,Z1168⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6302,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),Z7464,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3811,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1304 u81 81) u90 90),Z5458,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u45 Z1898 45),Z6612,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7597 u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z941,Z4403,Z941,Z941⟩,⟨Z1426,Z5585,Z1426,Z1426⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7068,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2984 126),(R Z7734 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3325,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1083,(R Z5244 u90 90),Z1083,Z1083⟩,⟨Z1607,Z5778,Z1607,Z1607⟩,⟨Z2435,Z7408,Z2435,Z2435⟩⟩,⟨⟨Z346,Z3620,Z346,Z346⟩,⟨Z1186,Z5375,Z1186,Z1186⟩,⟨Z1780,Z6364,Z1780,Z1780⟩,⟨Z2637,(R Z7492 u94 94),Z2637,Z2637⟩⟩,⟨⟨(R u45 Z634 45),Z3860,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1321,Z5480,Z1321,Z1321⟩,⟨(R u70 Z1976 70),Z6789,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2817 120),Z7623,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z984 u81 81),Z4516,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1466,(R Z5612 u90 90),Z1466,Z1466⟩,⟨(R u43 Z2222 43),(R Z7098 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),(R Z7772 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1113,Z5272,Z1113,Z1113⟩,⟨Z1623,Z5838,Z1623,Z1623⟩,⟨(R u113 Z2507 113),Z7426,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3683,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1203,Z5409,Z1203,Z1203⟩,⟨Z1850,Z6438,Z1850,Z1850⟩,⟨(R u120 Z2666 120),Z7520,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z764,Z4196,Z764,Z764⟩,⟨Z1381,(R Z5511 u90 90),Z1381,Z1381⟩,⟨Z2038,Z6823,Z2038,Z2038⟩,⟨(R u120 Z2876 120),(R Z7652 u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z1002,Z4612,Z1002,Z1002⟩,⟨Z1506,(R Z5640 u90 90),Z1506,Z1506⟩,⟨(R u107 Z2239 107),(R Z7139 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3087,(R (R Z7790 u94 94) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3540,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1152,Z5322,Z1152,Z1152⟩,⟨Z1640,Z6008,Z1640,Z1640⟩,⟨(R u49 Z2528 49),Z7445,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3759,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u120 Z1240 120),(R Z5438 u90 90),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1876,(R Z6532 u128 128),Z1876,Z1876⟩,⟨(R u113 Z2719 113),(R Z7560 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z894,Z4304,Z894,Z894⟩,⟨Z1403,Z5541,Z1403,Z1403⟩,⟨(R u8 Z2064 8),(R Z6851 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u113 Z2928 113),Z7694,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1022,Z5197,Z1022,Z1022⟩,⟨(R (R Z1544 u14 14) u62 62),Z5693,(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7201 u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7836 u128 128),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33537 ok33537)
