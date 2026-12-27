import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s26891 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 125355869642884) (lf 9298023804341949300790) (lf 125355869642884) (lf 125355869642884)) (node (lf 106115288670369) (lf 8560027917512914272268) (lf 106115288670369) (lf 106115288670369)) (lf 15369543845)) (node (node (lf 10403029131) (lf 9297969744653746339864) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 936823495659749384) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 1098968479770247204) (lf 130305886871749) (lf 130305886871749)) (lf 16846332147)) (node (node (lf 88520417976457) (lf 8265096195010743402526) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322573477) (lf 1071979317867429924) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 8560145024297365651492) (lf 121510330671253) (lf 121510330671253)) (lf 16980484317)) (node (node (lf 88520954929301) (lf 116561655005256) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840811) (lf 792721504474628104) (lf 3959840811) (lf 3959840811)) (lf 1663131) (lf 3359031))) (node (node (node (lf 4630683653) (lf 116557896908816) (lf 4630683653) (lf 4630683653)) (node (lf 3288653833) (lf 7822338323837052616762) (lf 3288653833) (lf 3288653833)) (node (lf 125908377182341) (lf 8707655913298387664908) (lf 125908377182341) (lf 125908377182341)) (lf 128108541542600)) (node (node (lf 112711552835723) (lf 112160387203096) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062946280693858444) (lf 1004407179904008204) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028331806735) (lf 1098971778305130538) (lf 61028331806735) (lf 61028331806735)) (lf 139104664461525)) (node (node (lf 10403094675) (lf 6862999537914772619308) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1004407181917274154) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777815) (lf 9002803834970951778346) (lf 1777815) (lf 1777815)) (lf 17047716032)) (node (node (lf 7969822190145161576584) (lf 1835104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 483381) (lf 6567788562548890320904) (lf 483381) (lf 483381)) (lf 16980353237) (lf 3227973))) (node (node (node (lf 10134560903) (lf 112159850332176) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 7822338331533634011208) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 747685509006147604) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787)) (node (node (lf 113809185431691) (lf 102265185058846) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816619602099) (lf 1004392886789505044) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412365) (lf 1044939577892864062) (lf 53331750412365) (lf 53331750412365)) (lf 17114783975)) (node (node (lf 117108257235077) (lf 8265060173910305767468) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 1062972119417978928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 8707800059272789360708) (lf 6510288969) (lf 6510288969)) (lf 3375385)) (node (node (lf 10551960982613777399830) (lf 7600896326860307644468) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 8560117987306438590472) (lf 35738356211743) (lf 35738356211743)) (lf 15101206689) (lf 3408225))) (node (node (node (lf 110511187370119) (lf 6862963498122637312024) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131661) (lf 139653010145376) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 9002812830075578630164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1135037413930598604)) (node (node (lf 44533509398543) (lf 9297969747952281223198) (lf 44533509398543) (lf 44533509398543)) (node (lf 3557187621) (lf 116011631378500) (lf 3557187621) (lf 3557187621)) (node (lf 123709085556881) (lf 8560036937906308562980) (lf 123709085556881) (lf 123709085556881)) (lf 8523833403)) (node (node (lf 10671562903) (lf 109963377180726) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 1071984269629177960) (lf 3825639449) (lf 3825639449)) (lf 1007699) (lf 3178789)) (node (node (lf 123708011454623) (lf 116560312827956) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551833759) (lf 8707529812508821061644) (lf 140200551833759) (lf 140200551833759)) (lf 7047258181) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 83572547584016) (lf 1138821) (lf 1138821)) (node (lf 1324114369164140550) (lf 9298086854736732602422) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 869299194036617376) (lf 6789149493632830849036) (lf 869299194036617376) (lf 869299194036617376)) (lf 16577798375)) (node (node (lf 11476787339) (lf 100065759117336) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 1071979315988381704) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960662733) (lf 855775199403425830) (lf 130306960662733) (lf 130306960662733)) (lf 9224480056519836713138)) (node (node (lf 114910844559501) (lf 9298167906335885885470) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702591025301) (lf 1004399485067329574) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 9003056033251550101540) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093884496544902398014)) (node (node (lf 101715094462601) (lf 139651399532616) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911276699) (lf 1044923083607834632) (lf 105015911276699) (lf 105015911276699)) (lf 6510321741) (lf 3178813))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (node (lf 7046750217) (lf 8265096210403906191418) (lf 7046750217) (lf 7046750217)) (node (lf 1026937276964839556) (lf 8707718963693170966540) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1925227)) (node (node (lf 112711552835717) (lf 123155503644696) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369129474381414416) (lf 1062972117002059788) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100949364644900102929432590) (lf 1044931881311469616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135041812513980628)) (node (node (lf 7748434236364146507923) (lf 9297969755648862617644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1044957720505810986) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 8707908131370195288106) (lf 1827015) (lf 1827015)) (lf 3187075)) (node (node (lf 483355) (lf 2080894) (lf 483355) (lf 483355)) (node (lf 532533) (lf 8560036922513145774088) (lf 532533) (lf 532533)) (lf 778319) (lf 3359055))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380184383498) (lf 123158724870216) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 110514274869385) (lf 828750302298963988) (lf 110514274869385) (lf 110514274869385)) (lf 1941613)) (node (node (lf 113810124955787) (lf 116558836432926) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213615283) (lf 1004399483859370004) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412305) (lf 1098986071956291652) (lf 53331750412305) (lf 53331750412305)) (lf 7852597305)) (node (node (lf 954846693886673028) (lf 102266661453876) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 1004407182856798264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5973286937) (lf 3490073)) (node (node (lf 88521357615247) (lf 9297996781644673400884) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705591) (lf 7674728314962298044424) (lf 69823216705591) (lf 69823216705591)) (lf 942187) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 102264782405656) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964965) (lf 122606285029384) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 9002839851673342902292) (lf 13893214411) (lf 13893214411)) (lf 1135037413527748780)) (node (node (lf 10035389073414974177288) (lf 100066161770526) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3825639461) (lf 134154579869812) (lf 3825639461) (lf 3825639461)) (node (lf 1008921229322190992) (lf 8560054952304818077732) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16980598971)) (node (node (lf 12282159251) (lf 139650191573046) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 6124949611188743929864) (lf 106115288719541) (lf 106115288719541)) (lf 1827037) (lf 3326245)) (node (node (lf 123708011454609) (lf 138550545711156) (lf 123708011454609) (lf 123708011454609)) (node (lf 1144019321196298398) (lf 792721504743063564) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 7315693605) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 6862900443329807499280) (lf 1204363) (lf 1204363)) (node (lf 15436406918) (lf 123157516910646) (lf 15436406918) (lf 15436406918)) (node (lf 11953940565910847266820) (lf 7010528436916257636364) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16040911015)) (node (node (lf 7453250302387237781643) (lf 102264782405656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 950349690724188172) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1098969579281874982) (lf 130305886822541) (lf 130305886822541)) (lf 8389566517)) (node (node (lf 114910844690577) (lf 9372080983420424912926) (lf 114910844690577) (lf 114910844690577)) (node (lf 1098979476296319124) (lf 1071979318001647654) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 729111) (lf 7010591501604692099110) (lf 729111) (lf 729111)) (lf 17114816703)) (node (node (lf 119309428007061) (lf 138552156323916) (lf 119309428007061) (lf 119309428007061)) (node (lf 855786745484361882) (lf 6272631650169745866760) (lf 855786745484361882) (lf 855786745484361882)) (lf 8389369941) (lf 3375425))) (node (node (node (lf 13221601413) (lf 9297969740255699828752) (lf 13221601413) (lf 13221601413)) (node (lf 3825508361) (lf 138550948364346) (lf 3825508361) (lf 3825508361)) (node (lf 15503794375) (lf 9003074034455920082956) (lf 15503794375) (lf 15503794375)) (lf 7315742763)) (node (node (lf 918828891648401546) (lf 9372080980121890029592) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12886352016) (lf 950352989393338382) (lf 12886352016) (lf 12886352016)) (node (lf 131405532717199) (lf 855781796473192498) (lf 131405532717199) (lf 131405532717199)) (lf 9298262528114529304756)) (node (node (lf 46732801155093) (lf 7822257251347178405932) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 1071979318270083114) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 8707746005082144538672) (lf 1630359) (lf 1630359)) (lf 3350935)) (node (node (lf 12550660251) (lf 7600878312461798129716) (lf 12550660251) (lf 12550660251)) (node (lf 1024065) (lf 6789194527430081380360) (lf 1024065) (lf 1024065)) (lf 1827023) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 6641539518842936737816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102266125508746) (lf 8265096220299510841420) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912455598217) (lf 1098966279941685268) (lf 114912455598217) (lf 114912455598217)) (lf 110016824868412175078228012)) (node (node (lf 927828394321764490) (lf 139648580960286) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133603213598867) (lf 122606553661476) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750363153) (lf 1062977066146562152) (lf 53331750363153) (lf 53331750363153)) (lf 1693418338862694456)) (node (node (lf 954862087250813060) (lf 113261777895476) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558553) (lf 1071979319209607224) (lf 35737953558553) (lf 35737953558553)) (lf 14564368537) (lf 3440925)) (node (node (lf 8191210140627843104910) (lf 7527172400960118521908) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405471) (lf 8781587002582412951560) (lf 106115691405471) (lf 106115691405471)) (lf 1990885) (lf 3178861))) (node (node (node (lf 900803497552822404) (lf 1245208) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288703013) (lf 1004396184519131144) (lf 3288703013) (lf 3288703013)) (node (lf 1053955576194228362) (lf 792723705108496420) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 140203773452495)) (node (node (lf 79724190736521) (lf 9371783745845017919518) (lf 79724190736521) (lf 79724190736521)) (node (lf 3557072917) (lf 950356289404665892) (lf 3557072917) (lf 3557072917)) (node (lf 1745107) (lf 8560081973902582349860) (lf 1745107) (lf 1745107)) (lf 16846250171)) (node (node (lf 6715326495144419672198) (lf 116560715481146) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897460) (lf 8559919828922833928200) (lf 105565532897460) (lf 105565532897460)) (lf 1810587) (lf 3162411)) (node (node (lf 1008911880453030032) (lf 7527109351664846848054) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4362543153) (lf 936836692819181580) (lf 4362543153) (lf 4362543153)) (lf 16443580645) (lf 3539321)))) (node (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (node (lf 3825524773) (lf 8265006138411358617658) (lf 3825524773) (lf 3825524773)) (node (lf 125908377215173) (lf 9002776796880513089548) (lf 125908377215173) (lf 125908377215173)) (lf 1908841)) (node (node (lf 5167521805) (lf 9371810764144247308312) (lf 5167521805) (lf 5167521805)) (node (lf 792728653582860428) (lf 950356287794053132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 855777398426681386) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 112434676543674628493180980)) (node (node (lf 7674638256168252850312) (lf 105564659515436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638441930803) (lf 950357389318963242) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 6789194546121779052586) (lf 1777875) (lf 1777875)) (lf 17114833089)) (node (node (lf 6789122479188201341064) (lf 123159530176596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126002723126591642) (lf 7674584199774221926408) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15101305045) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 9371783738148436525072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046897713) (lf 8265096213702441074752) (lf 7046897713) (lf 7046897713)) (node (lf 15503777927) (lf 828750301896310798) (lf 15503777927) (lf 15503777927)) (lf 15906726091)) (node (node (lf 17043571204107) (lf 94568603549726) (lf 17043571204107) (lf 17043571204107)) (node (lf 11289668611578937106450) (lf 1004407180038225934) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8781650092566125297806) (lf 936849888300892216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 974903)) (node (node (lf 99516071190675) (lf 7822320301741961707564) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 950363986791481392) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 9002839868166017318962) (lf 6510288981) (lf 6510288981)) (lf 3457297)) (node (node (lf 172045) (lf 9371765743541136310324) (lf 172045) (lf 172045)) (node (lf 11658900736126495391788) (lf 6789203534629336137736) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 12986944728738600517712) (lf 3359067))) (node (node (node (lf 4899086345) (lf 9297870665461944008728) (lf 4899086345) (lf 4899086345)) (node (lf 128655344099466) (lf 138552290541646) (lf 128655344099466) (lf 128655344099466)) (node (lf 128107132035209) (lf 6494019607249497178132) (lf 128107132035209) (lf 128107132035209)) (lf 139104127590605)) (node (node (lf 9346855575561) (lf 7600869293167915466782) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376486105234) (lf 122607358967856) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 114912858284177) (lf 6272640672762163413028) (lf 114912858284177) (lf 114912858284177)) (lf 2056315)) (node (node (lf 2080563219) (lf 138550545711156) (lf 2080563219) (lf 2080563219)) (node (lf 3825655833) (lf 1071979319612260414) (lf 3825655833) (lf 3825655833)) (lf 1008925627771322520) (lf 3440927)) (node (node (lf 106113677910169) (lf 112162266251316) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117023) (lf 720657313635139596) (lf 140200686117023) (lf 140200686117023)) (lf 133056612319460) (lf 3342703))) (node (node (node (lf 1006739467) (lf 7084360455804573614104) (lf 1006739467) (lf 1006739467)) (node (lf 7315267629) (lf 1004403881100640264) (lf 7315267629) (lf 7315267629)) (node (lf 59928820162573) (lf 882795697656070180) (lf 59928820162573) (lf 59928820162573)) (lf 139654017630414)) (node (node (lf 88520417992841) (lf 7822338308443889827870) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716973740197) (lf 1044951123033391140) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 9002812838871671652388) (lf 64327135043605) (lf 64327135043605)) (lf 16980599029)) (node (node (lf 10330573028832560988180) (lf 139650460008506) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565532881048) (lf 720657313366704136) (lf 105565532881048) (lf 105565532881048)) (lf 1728715) (lf 3178801)) (node (node (lf 99517413499013) (lf 9297996782744185028662) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 6125057699778824273932) (lf 12953575609) (lf 12953575609)) (lf 15906676933) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 83572547584016) (lf 90119) (lf 90119)) (node (lf 125356406513796) (lf 9298059833138968330294) (lf 125356406513796) (lf 125356406513796)) (node (lf 12953526449) (lf 8707601870102859120652) (lf 12953526449) (lf 12953526449)) (lf 7449944167)) (node (node (lf 11476770955) (lf 9371756720948718764056) (lf 11476770955) (lf 11476770955)) (node (lf 7315234829) (lf 1004417075240370184) (lf 7315234829) (lf 7315234829)) (node (lf 130305886871693) (lf 792724804620124198) (lf 130305886871693) (lf 130305886871693)) (lf 16443662515)) (node (node (lf 97316510998665) (lf 116558836432926) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322573461) (lf 1099000915631702052) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 8560226089090658467876) (lf 134704470204565) (lf 134704470204565)) (lf 139104664527069)) (node (node (lf 84122774184073) (lf 123158724870216) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576115755) (lf 828750301493657608) (lf 34638576115755) (lf 34638576115755)) (lf 2056347) (lf 3424567))) (node (node (node (lf 4630814725) (lf 123154966773776) (lf 4630814725) (lf 4630814725)) (node (lf 7046832167) (lf 8265060181606887161914) (lf 7046832167) (lf 7046832167)) (node (lf 954875284611965060) (lf 9002803818478277361676) (lf 954875284611965060) (lf 954875284611965060)) (lf 128108541542600)) (node (node (lf 95117487743109) (lf 113259898847256) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 1044951121422778380) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 828759099197292592) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104664461493)) (node (node (lf 12013707411) (lf 7084360466799689891884) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 950367284923760682) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728711) (lf 8560118005998136262698) (lf 1728711) (lf 1728711)) (lf 139654889996480)) (node (node (lf 7969822190145161560200) (lf 138553498501216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389091381) (lf 6789149491433807593480) (lf 8389091381) (lf 8389091381)) (lf 16980353229) (lf 3260741))) (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (node (lf 1342104577746755594) (lf 112163608428616) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 57729796874249) (lf 765699907515662356) (lf 57729796874249) (lf 57729796874249)) (lf 16846250155)) (node (node (lf 87420906365063) (lf 105563719991326) (lf 87420906365063) (lf 87420906365063)) (node (lf 100617462112403) (lf 1004393986301149204) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523155985) (lf 1062953976402378814) (lf 44535523155985) (lf 44535523155985)) (lf 17114783927)) (node (node (lf 117110136316053) (lf 8265069181109560524844) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 1071979318672736304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794713) (lf 9003074071839315427408) (lf 794713) (lf 794713)) (lf 3408153)) (node (node (lf 10551960982613777399822) (lf 7822257255745224917044) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956087) (lf 8707691939896383438856) (lf 69823350956087) (lf 69823350956087)) (lf 8302034753247350751392) (lf 3440993))) (node (node (node (lf 84122371432581) (lf 9371720692151699734552) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416811) (lf 139654889193596) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 7231952420594004721684) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1135037413930598572)) (node (node (lf 26939175837705) (lf 9371756724247253647390) (lf 26939175837705) (lf 26939175837705)) (node (lf 3557187605) (lf 127558315409512) (lf 3557187605) (lf 3557187605)) (node (lf 123709085524113) (lf 8707610890496253411364) (lf 123709085524113) (lf 123709085524113)) (lf 17114833147)) (node (node (lf 10268893319) (lf 123157516910646) (lf 10268893319) (lf 10268893319)) (node (lf 532537) (lf 1071986468652433516) (lf 532537) (lf 532537)) (lf 679963) (lf 3227941)) (node (node (lf 106113677861009) (lf 9298113875234985246772) (lf 106113677861009) (lf 106113677861009)) (node (lf 1144019871287689398) (lf 738678309214519308) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7047258149) (lf 3309941)))) (node (node (node (node (lf 1204357) (lf 9297843639466133225488) (lf 1204357) (lf 1204357)) (node (lf 127005875298439) (lf 8265096208204882935862) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 8560036924712169029644) (lf 1613893) (lf 1613893)) (lf 15638257863)) (node (node (lf 13624270987) (lf 9297978751853001097240) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 1004380791624548364) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 936839992696242214) (lf 130306155323533) (lf 130306155323533)) (lf 2007157)) (node (node (lf 97317584773257) (lf 9371954882630858309662) (lf 97317584773257) (lf 97317584773257)) (node (lf 134702322458773) (lf 1004403883113906214) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 8560054953404329705510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093884496544365527102)) (node (node (lf 88520954912905) (lf 113263388508236) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610995) (lf 1062937482117349384) (lf 138001528610995) (lf 138001528610995)) (lf 8389402717) (lf 3244349))) (node (node (node (lf 13221568645) (lf 6862999522521609830416) (lf 13221568645) (lf 13221568645)) (node (lf 3825606693) (lf 9298113878533520130106) (lf 3825606693) (lf 3825606693)) (node (lf 1630279) (lf 8707745985290935238668) (lf 1630279) (lf 1630279)) (lf 7449976939)) (node (node (lf 774698310208405636) (lf 9298167903037351002136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751766673) (lf 122606285078542) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858300559) (lf 1062946279820984368) (lf 114912858300559) (lf 114912858300559)) (lf 1135041812513980596)) (node (node (lf 1220629) (lf 9371756731943835041836) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1062965521945559082) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023647) (lf 9003074050948594499626) (lf 2023647) (lf 2023647)) (lf 3252619)) (node (node (lf 3959676955) (lf 139654889193596) (lf 3959676955) (lf 3959676955)) (node (lf 8389140533) (lf 6789167505832317108232) (lf 8389140533) (lf 8389140533)) (lf 1040479) (lf 3457359))) (node (node (node (lf 13355835527) (lf 139647641436176) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966965346314) (lf 138551887888456) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 128107132035271) (lf 855771900063236116) (lf 128107132035271) (lf 128107132035271)) (lf 68726792233005)) (node (node (lf 113810124955783) (lf 123155906297886) (lf 113810124955783) (lf 113810124955783)) (node (lf 133602810945683) (lf 1004403881905946644) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750395977) (lf 1044949473497514064) (lf 53331750395977) (lf 53331750395977)) (lf 7852466233)) (node (node (lf 954862087250813074) (lf 105565196386356) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1515577) (lf 1004417078461595704) (lf 1515577) (lf 1515577)) (lf 729113) (lf 3522841)) (node (node (lf 87421577519247) (lf 9371783757939645825076) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705567) (lf 9002893888271801679880) (lf 69823216705567) (lf 69823216705567)) (lf 1594336947366314084) (lf 3539297))) (node (node (node (lf 684626317392527492) (lf 105563317338136) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3020251149) (lf 1004392885984198664) (lf 3020251149) (lf 3020251149)) (node (lf 15772262603) (lf 8707800032884510294036) (lf 15772262603) (lf 15772262603)) (lf 1957999)) (node (node (lf 10035389090457605750796) (lf 9297978755151535980574) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825639445) (lf 1004393987374891044) (lf 3825639445) (lf 3825639445)) (node (lf 1008921229322158224) (lf 8707628904894762926116) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114816755)) (node (node (lf 10671546503) (lf 105565599039546) (lf 10671546503) (lf 10671546503)) (node (lf 101717107974297) (lf 6493884492663606050824) (lf 101717107974297) (lf 101717107974297)) (lf 1810643) (lf 3162407)) (node (node (lf 1008894837821472912) (lf 139650057355316) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1581121) (lf 828750301762093068) (lf 1581121) (lf 1581121)) (lf 7852564517) (lf 3424633)))) (node (node (node (node (lf 80273610948740) (lf 86871082516496) (lf 80273610948740) (lf 80273610948740)) (node (lf 126456052375686) (lf 9371954895824997842998) (lf 126456052375686) (lf 126456052375686)) (node (lf 11953940565911115702276) (lf 7231889365801174908940) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16577781927)) (node (node (lf 1155085) (lf 9297996766251510611992) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 1004392886252634124) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 792727003643379754) (lf 130306960629901) (lf 130306960629901)) (lf 7852564565)) (node (node (lf 6493974569610265067656) (lf 98967589650476) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1098977826827436180) (lf 1099000915765919782) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974919) (lf 8560118003799113007142) (lf 974919) (lf 974919)) (lf 17114718399)) (node (node (lf 101715631349897) (lf 139651667968076) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998078634) (lf 6493992579054663139336) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 761941) (lf 3408193))) (node (node (node (lf 11074183301) (lf 6863008529720864587792) (lf 11074183301) (lf 11074183301)) (node (lf 7046897701) (lf 139650460008506) (lf 7046897701) (lf 7046897701)) (node (lf 13490512007) (lf 720657313769357326) (lf 13490512007) (lf 13490512007)) (lf 7449960491)) (node (node (lf 918828891447050372) (lf 94568603549726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564995944592) (lf 1004396184921784334) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405532684431) (lf 1044932980823097394) (lf 131405532684431) (lf 131405532684431)) (lf 1135041811574325428)) (node (node (lf 5704425477) (lf 102266124582956) (lf 5704425477) (lf 5704425477)) (node (lf 135802102669479) (lf 1098994318964588586) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 8560226095687728234544) (lf 2023575) (lf 2023575)) (lf 3547567)) (node (node (lf 12550627475) (lf 8264961099116549947444) (lf 12550627475) (lf 12550627475)) (node (lf 434221) (lf 7674638242969750470664) (lf 434221) (lf 434221)) (lf 2089183) (lf 3539285))) (node (node (node (lf 1122313) (lf 6715326495137909162008) (lf 1122313) (lf 1122313)) (node (lf 128655344107691) (lf 123158993305676) (lf 128655344107691) (lf 128655344107691)) (node (lf 128107668906181) (lf 6567779561946705330196) (lf 128107668906181) (lf 128107668906181)) (lf 13429788191944442740780)) (node (node (lf 927828394321764486) (lf 6715425577628246376478) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 837769598330101906) (lf 122606687879206) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 123709085573325) (lf 1071984265401319528) (lf 123709085573325) (lf 123709085573325)) (lf 13872483031964266987576)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 1004410481794383934) (lf 4362543159) (lf 4362543159)) (lf 15101272265) (lf 3522845)) (node (node (lf 8191210140627843072142) (lf 7600959377255090946100) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117051) (lf 9002947931467330224136) (lf 140200686117051) (lf 140200686117051)) (lf 1925351) (lf 3244397))) (node (node (node (lf 900803498022609030) (lf 138548666662936) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055082509) (lf 950356287525617672) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 801730904363253796) (lf 1679437) (lf 1679437)) (lf 139654017663206)) (node (node (lf 88520417992845) (lf 7379562407478526738462) (lf 88520417992845) (lf 88520417992845)) (node (lf 7852171301) (lf 1004399484933111844) (lf 7852171301) (lf 7852171301)) (node (lf 1990867) (lf 8707655926492527198244) (lf 1990867) (lf 1990867)) (lf 9372081034555501134010)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (node (lf 864792845495992472) (lf 8707493781512778776584) (lf 864792845495992472) (lf 864792845495992472)) (lf 1827019) (lf 3244331)) (node (node (lf 1351717) (lf 7822257256844736544822) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 1044923083876270092) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638241477) (lf 3187075)))) (node (node (node (node (lf 2483134469) (lf 102264245534736) (lf 2483134469) (lf 2483134469)) (node (lf 2617548809) (lf 9298023806540972556346) (lf 2617548809) (lf 2617548809)) (node (lf 117111478853765) (lf 6789194529629104635916) (lf 117111478853765) (lf 117111478853765)) (lf 860233)) (node (node (lf 5167751181) (lf 7822320290746845429784) (lf 5167751181) (lf 5167751181)) (node (lf 1062946280693907620) (lf 1004399483322499084) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 882798996190953514) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576213)) (node (node (lf 7674638256168252833928) (lf 1409068) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339772796967) (lf 950360687853895722) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 7231916403891613597738) (lf 1827033) (lf 1827033)) (lf 17114603713)) (node (node (lf 7969714099905612644488) (lf 1736788) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227823600260169882) (lf 8560027915313891016712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15101305037) (lf 3522881))) (node (node (node (lf 1105927) (lf 9298023783451228373008) (lf 1105927) (lf 1105927)) (node (lf 7046832137) (lf 9298113881832055013440) (lf 7046832137) (lf 7046832137)) (node (lf 1035941177416278150) (lf 1044923084010487822) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15906726059)) (node (node (lf 43432789811215) (lf 9371720695450234617886) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289920815357227335731) (lf 1044957718626762766) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 8781650092016033906830) (lf 1044936279357980728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523800631)) (node (node (lf 117108257235091) (lf 8265042159511796252716) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 1004407182319927344) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 8560145035292481929272) (lf 5973385289) (lf 5973385289)) (lf 3522833)) (node (node (lf 761869) (lf 7084387492795500675124) (lf 761869) (lf 761869)) (node (lf 1564735) (lf 7674647250169005228040) (lf 1564735) (lf 1564735)) (lf 1585320401457348696) (lf 3391835))) (node (node (node (lf 4899151881) (lf 9371657641756916432920) (lf 4899151881) (lf 4899151881)) (node (lf 1417261) (lf 9298167936022699835476) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 6789194534027151147028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104127590573)) (node (node (lf 26939175854093) (lf 7822230222052832739358) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089973376620322962) (lf 101165807853624) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123709085573265) (lf 6494001601647080685604) (lf 123709085573265) (lf 123709085573265)) (lf 8523849851)) (node (node (lf 2080563207) (lf 139650057355316) (lf 2080563207) (lf 2080563207)) (node (lf 4362543157) (lf 1099000917376532542) (lf 4362543157) (lf 4362543157)) (lf 1007709) (lf 3473695)) (node (node (lf 123705863954585) (lf 9298077846437966217268) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309471) (lf 6272559594774731063308) (lf 105015911309471) (lf 105015911309471)) (lf 1876069) (lf 3482023))) (node (node (node (lf 2885787659) (lf 7379508360984463310872) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 1004407179635572744) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 936838893184614436) (lf 59928551661581) (lf 59928551661581)) (lf 1990771)) (node (node (lf 97316511015049) (lf 8265060166213724373022) (lf 97316511015049) (lf 97316511015049)) (node (lf 101716973740181) (lf 1044957720103157796) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 8560118002699601379364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980599021)) (node (node (lf 84628054252196339615170568) (lf 1572928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 7674512142180183867400) (lf 1531963) (lf 1531963)) (lf 2056403) (lf 3162419)) (node (node (lf 125906229502117) (lf 9371783759039157452854) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691323553) (lf 6272631652368769122316) (lf 106115691323553) (lf 106115691323553)) (lf 15906676901) (lf 3408255))))) (node (node (node (node (node (lf 1161938600137375748) (lf 6862873421732043227152) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1026919682631049348) (lf 8265060179407863906358) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953526433) (lf 9002749775282748817420) (lf 12953526433) (lf 12953526433)) (lf 7449927719)) (node (node (lf 13624254603) (lf 6863008534118911098904) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 1044957718224109576) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 801732003874881574) (lf 130306155323589) (lf 130306155323589)) (lf 16577880243)) (node (node (lf 97317584773261) (lf 9298113863140357341214) (lf 97317584773261) (lf 97317584773261)) (node (lf 101716973625493) (lf 950352991003951142) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 8707908128071660404772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1139548161054703836)) (node (node (lf 101715094462613) (lf 1638472) (lf 101715094462613) (lf 101715094462613)) (node (lf 67624193450035) (lf 855771899257929736) (lf 67624193450035) (lf 67624193450035)) (lf 9224371956932425629850) (lf 3506487))) (node (node (node (lf 9463472261) (lf 1179664) (lf 9463472261) (lf 9463472261)) (node (lf 3825524745) (lf 9298077849736501100602) (lf 3825524745) (lf 3825524745)) (node (lf 1026932878649892996) (lf 8560117989505461846028) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638249672)) (node (node (lf 112709673787525) (lf 8265096191712208519192) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288702993) (lf 1044957718492545036) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 855780696961564720) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104664330421)) (node (node (lf 12013723795) (lf 8264952087519248678956) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 950373881993625642) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 8707691958588081111082) (lf 2023635) (lf 2023635)) (lf 17047486656)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (node (lf 483373) (lf 7010510420318724866056) (lf 483373) (lf 483373)) (lf 1135030266232471756) (lf 3293509))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966965354539) (lf 9298077857433082495048) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 99135754527527676485877768) (lf 792721505279934484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15772246187)) (node (node (lf 113809185431687) (lf 112160789856286) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602945179827) (lf 950352989795991572) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750412361) (lf 1098982773421408318) (lf 53331750412361) (lf 53331750412361)) (lf 16577781943)) (node (node (lf 117110136283269) (lf 139649520484396) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 1004403883919212594) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510288921) (lf 3424537)) (node (node (lf 10551960982613777367054) (lf 8264979113515059462196) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 7674701293364533772296) (lf 69823350956063) (lf 69823350956063)) (lf 942181) (lf 3473761))) (node (node (node (lf 110510650499205) (lf 98966247473176) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251173) (lf 1004379691844468744) (lf 3020251173) (lf 3020251173)) (node (lf 8560262142083443753096) (lf 8560117993903508357140) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1067481769849749676)) (node (node (lf 44533509398537) (lf 6863008537417445982238) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852171315) (lf 129757338665068) (lf 7852171315) (lf 7852171315)) (node (lf 1008921229322191048) (lf 6494019616045590200356) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980599027)) (node (node (lf 12282175639) (lf 1490998) (lf 12282175639) (lf 12282175639)) (node (lf 4362543129) (lf 720652915320127496) (lf 4362543129) (lf 4362543129)) (lf 1007643) (lf 3260709)) (node (node (lf 123705863905425) (lf 123157382692916) (lf 123705863905425) (lf 123705863905425)) (node (lf 1144019871287689374) (lf 747685508469276684) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 7852630117) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 86871082516496) (lf 1138823) (lf 1138823)) (node (lf 12215181446) (lf 9298113876334496874550) (lf 12215181446) (lf 12215181446)) (node (lf 46734412161093) (lf 6494019602851450667020) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831)) (node (node (lf 11476885643) (lf 9371765728147973521432) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 116009215295500) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 1044926383753330726) (lf 130306960629957) (lf 130306960629957)) (lf 7852679253)) (node (node (lf 114909770817673) (lf 138549069316126) (lf 114909770817673) (lf 114909770817673)) (node (lf 828761849185206420) (lf 1004407181648838694) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002017000365523092) (lf 6789194543922755797030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884494345342271550)) (node (node (lf 101715631349909) (lf 123158993305676) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816351084699) (lf 1098966279136378888) (lf 102816351084699) (lf 102816351084699)) (lf 794717) (lf 3277117))) (node (node (node (lf 10000375941) (lf 8264952072126085890064) (lf 10000375941) (lf 10000375941)) (node (lf 3288637449) (lf 123157785346106) (lf 3288637449) (lf 3288637449)) (node (lf 5302198343) (lf 8560226075896518934540) (lf 5302198343) (lf 5302198343)) (lf 8255283307)) (node (node (lf 918813498284261508) (lf 138548666662936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12886352044) (lf 1004392886386851854) (lf 12886352044) (lf 12886352044)) (node (lf 131405666967695) (lf 1098975076840013872) (lf 131405666967695) (lf 131405666967695)) (lf 1135041812513849524)) (node (node (lf 3556974613) (lf 6863008545114027376684) (lf 3556974613) (lf 3556974613)) (node (lf 135802102669491) (lf 1062972119015325738) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826967) (lf 8560118009296671146032) (lf 1826967) (lf 1826967)) (lf 3293443)) (node (node (lf 10671579283) (lf 6863008549512073887796) (lf 10671579283) (lf 10671579283)) (node (lf 532525) (lf 7674611221371986198536) (lf 532525) (lf 532525)) (lf 778271) (lf 3375445))) (node (node (node (lf 11208417415) (lf 6346391613663047041048) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 139651399532616) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147913) (lf 1044923084413141012) (lf 128106595147913) (lf 128106595147913)) (lf 13429788191944845590572)) (node (node (lf 711647915559436422) (lf 1294366) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102816619585683) (lf 1004407180440879124) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535388905489) (lf 1062963872007028816) (lf 44535388905489) (lf 44535388905489)) (lf 1693418338862825560)) (node (node (lf 7822230218758660702340) (lf 109963242962996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 1044957721445335096) (lf 31339772813337) (lf 31339772813337)) (lf 15101272277) (lf 3375389)) (node (node (lf 8191075032088930599054) (lf 7527136372163099492404) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672799) (lf 8560226073697495678984) (lf 69823216672799) (lf 69823216672799)) (lf 1892581) (lf 3162467))) (node (node (node (lf 7379382255801213173892) (lf 109961363914776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315234859) (lf 1004393985495842824) (lf 7315234859) (lf 7315234859)) (node (lf 13758980235) (lf 747687708834709540) (lf 13758980235) (lf 13758980235)) (lf 1648378493627318350)) (node (node (lf 10035389090457605750792) (lf 9371765731446508404766) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7852204085) (lf 950352990869733412) (lf 7852204085) (lf 7852204085)) (node (lf 1008921229187940496) (lf 6789194542823244169252) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114816699)) (node (node (lf 12282224791) (lf 109963645616186) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719513) (lf 6789032397843495747592) (lf 106115288719513) (lf 106115288719513)) (lf 1810635) (lf 3227943)) (node (node (lf 1008911880453079192) (lf 9372080995515052818484) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592313) (lf 855771899526365196) (lf 4362592313) (lf 4362592313)) (lf 6778560549) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 9297870661063897497616) (lf 1089541) (lf 1089541)) (node (lf 126456052375686) (lf 139650191573046) (lf 126456052375686) (lf 126456052375686)) (node (lf 117111747322053) (lf 8560054939110678544396) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959)) (node (node (lf 1140957189) (lf 9371783742546483036184) (lf 1140957189) (lf 1140957189)) (node (lf 130304007577741) (lf 950352989259120652) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 801734202898137130) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852433461)) (node (node (lf 7674566190327676371080) (lf 100067101294636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1098979476296204436) (lf 950356289807319082) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 974871) (lf 8560226090190170095654) (lf 974871) (lf 974871)) (lf 9408965512754617893054)) (node (node (lf 119309428072601) (lf 1687630) (lf 119309428072601) (lf 119309428072601)) (node (lf 1126004372998078618) (lf 6789140484234552836104) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 761933) (lf 3440961))) (node (node (node (lf 13221666949) (lf 8264979093723850162192) (lf 13221666949) (lf 13221666949)) (node (lf 7046733833) (lf 109964048269376) (lf 7046733833) (lf 7046733833)) (node (lf 15503843527) (lf 747685508603494414) (lf 15503843527) (lf 15503843527)) (lf 16040960235)) (node (node (lf 918828891648401540) (lf 6641602572536254922782) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 1004399483456716814) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 1098976176351641650) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023543)) (node (node (lf 5704687637) (lf 7527172396562072010796) (lf 5704687637) (lf 5704687637)) (node (lf 105015642841255) (lf 1004400585250062384) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002143725928598) (lf 8707908134668730171440) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3293455)) (node (node (lf 12550627467) (lf 100067638165556) (lf 12550627467) (lf 12550627467)) (node (lf 1024053) (lf 8560081958509419560968) (lf 1024053) (lf 1024053)) (lf 1826975) (lf 3359063))) (node (node (node (lf 1677860873) (lf 6862900447727854010392) (lf 1677860873) (lf 1677860873)) (node (lf 128654404575370) (lf 138552156323916) (lf 128654404575370) (lf 128654404575370)) (node (lf 128106595131529) (lf 6789140490831622602772) (lf 128106595131529) (lf 128106595131529)) (lf 139104127639757)) (node (node (lf 927828394254614662) (lf 6862999530218191224862) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1089973376620331187) (lf 116009886548010) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 114912858316945) (lf 1099005863165591656) (lf 114912858316945) (lf 114912858316945)) (lf 1693418338057388088)) (node (node (lf 2080579607) (lf 123157382692916) (lf 2080579607) (lf 2080579607)) (node (lf 3825655833) (lf 1044957721847988286) (lf 3825655833) (lf 3825655833)) (lf 15101272217) (lf 3359007)) (node (node (lf 8191210140077751713934) (lf 109963242962996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 8707908112678497615880) (lf 106115691372703) (lf 106115691372703)) (lf 1990887) (lf 3342701))) (node (node (node (lf 900803498022609028) (lf 139648178307096) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926672416805) (lf 1004399483054063624) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 828752502127525924) (lf 59928820162629) (lf 59928820162629)) (lf 131407344877774)) (node (node (lf 97316511015053) (lf 7822284265248361283614) (lf 97316511015053) (lf 97316511015053)) (node (lf 7852171285) (lf 1004403882979688484) (lf 7852171285) (lf 7852171285)) (node (lf 1728659) (lf 9002803831672416895012) (lf 1728659) (lf 1728659)) (lf 2072701)) (node (node (lf 10330428896601853558792) (lf 1523770) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717040857240) (lf 720654014831771656) (lf 101717040857240) (lf 101717040857240)) (lf 2056415) (lf 3260715)) (node (node (lf 3557138469) (lf 8264979114614571089974) (lf 3557138469) (lf 3557138469)) (node (lf 106115691389105) (lf 1062937482385784844) (lf 106115691389105) (lf 106115691389105)) (lf 15638241445) (lf 3416479)))) (node (node (node (node (lf 4630618117) (lf 109960827043856) (lf 4630618117) (lf 4630618117)) (node (lf 7046750245) (lf 9371810782835944980538) (lf 7046750245) (lf 7046750245)) (node (lf 117111747289221) (lf 7231916387398939181068) (lf 117111747289221) (lf 117111747289221)) (lf 128108541542600)) (node (node (lf 95117487743115) (lf 8265042148516679974936) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062946280693907596) (lf 1004403881369075724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 1044928582776586282) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664576181)) (node (node (lf 1204243) (lf 138550008840236) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 1004403883382341674) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777863) (lf 8560081977201117233194) (lf 1777863) (lf 1777863)) (lf 16980385985)) (node (node (lf 7969822190145161576596) (lf 138552693194836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 532539) (lf 8707601867903835865096) (lf 532539) (lf 532539)) (lf 16980386013) (lf 3547567))) (node (node (node (lf 2617368583) (lf 7822320286348798918672) (lf 2617368583) (lf 2617368583)) (node (lf 7046897673) (lf 9371900858127027437632) (lf 7046897673) (lf 7046897673)) (node (lf 1646665) (lf 8560027918612425900046) (lf 1646665) (lf 1646665)) (lf 16846282987)) (node (node (lf 9961593089371192508422) (lf 98966650126366) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11289920813158069854226) (lf 1071979316391034894) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1712209) (lf 1062950677867495480) (lf 1712209) (lf 1712209)) (lf 17114783987)) (node (node (lf 117110136283283) (lf 109962706092076) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 1044957720908464176) (lf 135802505322663) (lf 135802505322663)) (node (lf 729173) (lf 8560226100085774745656) (lf 729173) (lf 729173)) (lf 3277077)) (node (node (lf 1279072873453092876) (lf 7379535397975390371892) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 35738356244511) (lf 7010591485112017682440) (lf 35738356244511) (lf 35738356244511)) (lf 1585320401457348688) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 94568200896536) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131685) (lf 9371954912317672259668) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 8707655917696434176020) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 130307497500845)) (node (node (lf 44531361898509) (lf 8264952079822667284510) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 122607895838776) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 6789149506826970382372) (lf 123709085556937) (lf 123709085556937)) (lf 8389615675)) (node (node (lf 3691241495) (lf 102266795671606) (lf 3691241495) (lf 3691241495)) (node (lf 3825639449) (lf 1044957723055947856) (lf 3825639449) (lf 3825639449)) (lf 761883) (lf 3490079)) (node (node (lf 106113677910161) (lf 9298086853637220974644) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200551866551) (lf 6493920523659648335884) (lf 140200551866551) (lf 140200551866551)) (lf 7315726437) (lf 3178869))) (node (node (node (lf 2885804043) (lf 8264952076524132401176) (lf 2885804043) (lf 2885804043)) (node (lf 3020201997) (lf 936823494854443016) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323595) (lf 1044925284241702948) (lf 130306155323595) (lf 130306155323595)) (lf 7852679219)) (node (node (lf 114908697059465) (lf 112160789856286) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025331) (lf 1062965521542905892) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 8707691955289546227748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549869)) (node (node (lf 10330573028832560988168) (lf 138551351017536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228341811) (lf 738678308946083848) (lf 4228341811) (lf 4228341811)) (lf 1728667) (lf 3227955)) (node (node (lf 98967590576260) (lf 7379562420672666271798) (lf 98967590576260) (lf 98967590576260)) (node (lf 12953575601) (lf 6493992581253686394892) (lf 12953575601) (lf 12953575601)) (lf 16443547845) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 7822104113566684741648) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9298077847537477845046) (lf 1368103) (lf 1368103)) (node (lf 12953460897) (lf 6494001588452941152268) (lf 12953460897) (lf 12953460897)) (lf 16040927463)) (node (node (lf 10403045515) (lf 7084369463003828371480) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 1062972116733624328) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 828753601639153702) (lf 114912724033677) (lf 114912724033677)) (lf 16846315699)) (node (node (lf 114909770817677) (lf 123155906297886) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702591025317) (lf 950356289538883622) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 8781695104366632828964) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2089087)) (node (node (lf 101715631349911) (lf 138551887888456) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911276715) (lf 936836692550746120) (lf 105015911276715) (lf 105015911276715)) (lf 6510321749) (lf 3522871))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (node (lf 7046897703) (lf 113262180548666) (lf 7046897703) (lf 7046897703)) (node (lf 1026937276696404100) (lf 8707691942095406694412) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638233288)) (node (node (lf 112711552868493) (lf 9298113859841822457880) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477585) (lf 1062965519932293132) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929465358) (lf 936845490254381104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 134705544077493)) (node (node (lf 12013756563) (lf 98967589650476) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 1044951123436044330) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728663) (lf 8707718980185845383210) (lf 1728663) (lf 1728663)) (lf 16913268928)) (node (node (lf 253979) (lf 2064508) (lf 253979) (lf 253979)) (node (lf 1024059) (lf 7674593206973476683784) (lf 1024059) (lf 1024059)) (lf 794719) (lf 3457353))) (node (node (node (lf 10134610055) (lf 9298167898639304491024) (lf 10134610055) (lf 10134610055)) (node (lf 1342130966025822218) (lf 113263120072776) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 128106595147973) (lf 801728704534691860) (lf 128106595147973) (lf 128106595147973)) (lf 9224444023324234301610)) (node (node (lf 113810124972175) (lf 113260301500446) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816485367955) (lf 950356288330924052) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523123217) (lf 1062957274937262148) (lf 44535523123217) (lf 44535523123217)) (lf 1144050111280365750)) (node (node (lf 810731505810817156) (lf 100067638165556) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 1044957721042681906) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 729161) (lf 3473689)) (node (node (lf 86441664369572064459407374) (lf 102266661453876) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576148511) (lf 8560145008904202862600) (lf 34638576148511) (lf 34638576148511)) (lf 876647) (lf 3490145))) (node (node (node (lf 110511187370117) (lf 100065759117336) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741897609229) (lf 1004380791356112904) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 8707691946493453205524) (lf 5302231115) (lf 5302231115)) (lf 1135037413930401964)) (node (node (lf 10035244958226898321416) (lf 8264961087021922041886) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64324987412501) (lf 130856850292846) (lf 64324987412501) (lf 64324987412501)) (node (lf 941365585509941392) (lf 6789167521225479897124) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980599019)) (node (node (lf 10671546515) (lf 138550679928886) (lf 10671546515) (lf 10671546515)) (node (lf 466969) (lf 6051162634893771505672) (lf 466969) (lf 466969)) (lf 104576584825608356753915930) (lf 3309861)) (node (node (lf 123708011454617) (lf 9298167918430513791028) (lf 123708011454617) (lf 123708011454617)) (node (lf 1144019871287656606) (lf 765699906978791436) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7315693637) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 6641539514444890226704) (lf 1204359) (lf 1204359)) (node (lf 15436529831) (lf 9371900852629469298742) (lf 15436529831) (lf 15436529831)) (node (lf 11953940561512800755716) (lf 6789167508031340363788) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040911047)) (node (node (lf 13624500363) (lf 8264979098121896673304) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 122606285062156) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 1062940782262845478) (lf 121509793800333) (lf 121509793800333)) (lf 8389566549)) (node (node (lf 114910844559497) (lf 139648580960286) (lf 114910844559497) (lf 114910844559497)) (node (lf 1098979476296319140) (lf 1044957720237375526) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 974937) (lf 8560081975002093977638) (lf 974937) (lf 974937)) (lf 17114816759)) (node (node (lf 101715094446217) (lf 1671244) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001260109995) (lf 6125057697579801018376) (lf 138001260109995) (lf 138001260109995)) (lf 6241820749) (lf 3350935))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (node (lf 7046832165) (lf 9298167921729048674362) (lf 7046832165) (lf 7046832165)) (node (lf 13893181639) (lf 8707908114877520871436) (lf 13893181639) (lf 13893181639)) (lf 7315742795)) (node (node (lf 7527046280383705464964) (lf 139648178307096) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879678096) (lf 1004393985898496014) (lf 11879678096) (lf 11879678096)) (node (lf 113813078204559) (lf 828760198708920370) (lf 113813078204559) (lf 113813078204559)) (lf 1103514964915290292)) (node (node (lf 5704458261) (lf 100067101294636) (lf 5704458261) (lf 5704458261)) (node (lf 105015777091751) (lf 1071972721200316458) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023623) (lf 8707691961886615994416) (lf 2023623) (lf 2023623)) (lf 3318163)) (node (node (lf 10671579275) (lf 7527091336166825705524) (lf 10671579275) (lf 10671579275)) (node (lf 8389140525) (lf 8560054936911655288840) (lf 8389140525) (lf 8389140525)) (lf 1843423) (lf 3391829))) (node (node (node (lf 13356032135) (lf 86871619387416) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 113263388508236) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 1062937482922655764) (lf 128107132035269) (lf 128107132035269)) (lf 13429720636300764741676)) (node (node (lf 927820697673220230) (lf 138549069316126) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133603213631667) (lf 1044957719029415956) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395921) (lf 1098992669026058320) (lf 53331750395921) (lf 53331750395921)) (lf 1693418338862825528)) (node (node (lf 954862087049461892) (lf 112162266251316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655861) (lf 1062972119954849848) (lf 3825655861) (lf 3825655861)) (lf 14564368585) (lf 3391773)) (node (node (lf 8191210140627843104918) (lf 105565196386356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405495) (lf 8707800026287440527368) (lf 106115691405495) (lf 106115691405495)) (lf 1925349) (lf 3309923))) (node (node (node (lf 900799099506311300) (lf 123155503644696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403964941) (lf 950352988990685192) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 765702107344224292) (lf 13893197963) (lf 13893197963)) (lf 140203773485263)) (node (node (lf 10035389090457605734408) (lf 102265185058846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864357) (lf 1004396186398179364) (lf 64325255864357) (lf 64325255864357)) (node (lf 696403) (lf 7010555471708161441828) (lf 696403) (lf 696403)) (lf 16846315707)) (node (node (lf 12282159239) (lf 113262180548666) (lf 12282159239) (lf 12282159239)) (node (lf 106115288703129) (lf 7674476113383164837896) (lf 106115288703129) (lf 106115288703129)) (lf 2056413) (lf 3457321)) (node (node (lf 1008911880453079184) (lf 7084387493895012302902) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362592305) (lf 882793497290637324) (lf 4362592305) (lf 4362592305)) (lf 15906709733) (lf 3506553)))) (node (node (node (node (lf 1409359877) (lf 98965710602256) (lf 1409359877) (lf 1409359877)) (node (lf 3288653861) (lf 9372080996614564446262) (lf 3288653861) (lf 3288653861)) (node (lf 112713432342661) (lf 8707628891700623392780) (lf 112713432342661) (lf 112713432342661)) (lf 9076870068535266164902)) (node (node (lf 3020038157) (lf 9298023787849274884120) (lf 3020038157) (lf 3020038157)) (node (lf 130303739076749) (lf 1004396184787566604) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 828755800662409258) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329169461)) (node (node (lf 7674638256168252850316) (lf 102266124582956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1499191) (lf 1004399485335765034) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 8707908129171172032550) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114833121)) (node (node (lf 119309428007049) (lf 138552290541646) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372998013082) (lf 7010501413119470108680) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1024093) (lf 3473729))) (node (node (node (lf 13221798021) (lf 102264245534736) (lf 13221798021) (lf 13221798021)) (node (lf 3825606665) (lf 113262583201856) (lf 3825606665) (lf 3825606665)) (node (lf 13893165191) (lf 792721504877281294) (lf 13893165191) (lf 13893165191)) (lf 16846266603)) (node (node (lf 1171471) (lf 6862963501421172195358) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 1004403881503293454) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 855785095008075832) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1040503)) (node (node (lf 83418980840614172431630340) (lf 7600959372857044434988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 1004403883784994864) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 9003074054247129382960) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 837756402512576650) (lf 9297978767246163886132) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1024045) (lf 8707655911099364409352) (lf 1024045) (lf 1024045)) (lf 1843297) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 86871619387416) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578930204810) (lf 123159127523406) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128107668971721) (lf 9002749779680795328532) (lf 128107668971721) (lf 128107668971721)) (lf 139104127639725)) (node (node (lf 1187857) (lf 7527082316872943042590) (lf 1187857) (lf 1187857)) (node (lf 1089971177462849682) (lf 116010289201200) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123709085573321) (lf 1099008062188847212) (lf 123709085573321) (lf 123709085573321)) (lf 1693417238545760312)) (node (node (lf 3691192343) (lf 1474612) (lf 3691192343) (lf 3691192343)) (node (lf 466999) (lf 1062972120357503038) (lf 466999) (lf 466999)) (lf 14564270233) (lf 3408159)) (node (node (lf 88521357598865) (lf 9371846808334429126708) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200686117047) (lf 720654015100207116) (lf 140200686117047) (lf 140200686117047)) (lf 1990891) (lf 3285391))) (node (node (node (lf 1138699) (lf 6862999526919656341528) (lf 1138699) (lf 1138699)) (node (lf 3288702989) (lf 1004400582565707784) (lf 3288702989) (lf 3288702989)) (node (lf 44535388872717) (lf 855774099891798052) (lf 44535388872717) (lf 44535388872717)) (lf 139654017663182)) (node (node (lf 114908697059469) (lf 109961766567966) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 1004407181514620964) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 6789203550022498926628) (lf 1744981) (lf 1744981)) (lf 8389566573)) (node (node (lf 10330573011789929414664) (lf 138550948364346) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532897432) (lf 7674485120582419595272) (lf 105565532897432) (lf 105565532897432)) (lf 1826971) (lf 3309867)) (node (node (lf 10773348927599370608644) (lf 102266795671606) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115691389089) (lf 1098966279404814348) (lf 106115691389089) (lf 106115691389089)) (lf 16443613413) (lf 3359103)))) (node (node (node (node (lf 2483200005) (lf 112159850332176) (lf 2483200005) (lf 2483200005)) (node (lf 3825606695) (lf 109963645616186) (lf 3825606695) (lf 3825606695)) (node (lf 125907840311429) (lf 8560081960708442816524) (lf 125907840311429) (lf 125907840311429)) (lf 15638249700)) (node (node (lf 112709673787531) (lf 109961363914776) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 950363984375562252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1062942981286101034) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 134706483601589)) (node (node (lf 3422724115) (lf 139649520484396) (lf 3422724115) (lf 3422724115)) (node (lf 34638307680295) (lf 950363986388828202) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023641) (lf 8707655929791062081578) (lf 2023641) (lf 2023641)) (lf 17047716064)) (node (node (lf 7969822186296669536392) (lf 139652204838996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389140539) (lf 6494001586253917896712) (lf 8389140539) (lf 8389140539)) (lf 14832804045) (lf 3178821))) (node (node (node (lf 9597689991) (lf 109960827043856) (lf 9597689991) (lf 9597689991)) (node (lf 10920940896786848202760) (lf 139650862661696) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729796874309) (lf 738678309751390228) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819)) (node (node (lf 87420906365067) (lf 100066161770526) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920815357093109778) (lf 116009215361044) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 44535523156041) (lf 1098979474886524984) (lf 44535523156041) (lf 44535523156041)) (lf 16577880247)) (node (node (lf 99516071190661) (lf 7600977387255553949740) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 1062965522348212272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 8707908139066776682552) (lf 5973385241) (lf 5973385241)) (lf 3293461)) (node (node (lf 10551960965571011592206) (lf 7527109350565335220276) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956091) (lf 7674674271766769500168) (lf 69823350956091) (lf 69823350956091)) (lf 1585320401457315920) (lf 3375457))) (node (node (node (lf 110510650499207) (lf 6641602569237720039448) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288703019) (lf 138552693194836) (lf 3288703019) (lf 3288703019)) (node (lf 8560226109437932765320) (lf 6789203541226405904404) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104127393965)) (node (node (lf 26939175854089) (lf 98966650126366) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639475) (lf 122608298491966) (lf 3825639475) (lf 3825639475)) (node (lf 114912724066449) (lf 7674593222366639472676) (lf 114912724066449) (lf 114912724066449)) (lf 8523833451)) (node (node (lf 10268893331) (lf 105565330604086) (lf 10268893331) (lf 10268893331)) (node (lf 466997) (lf 1062977070374420584) (lf 466997) (lf 466997)) (lf 680011) (lf 3522847)) (node (node (lf 123705863954577) (lf 8265096207105371308084) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866527) (lf 6789068428839538032652) (lf 140200551866527) (lf 140200551866527)) (lf 7852597349) (lf 3228021))) (node (node (node (lf 9597722763) (lf 98966247473176) (lf 9597722763) (lf 9597722763)) (node (lf 7315234853) (lf 950373879711924232) (lf 7315234853) (lf 7315234853)) (node (lf 114912724082829) (lf 1062939682751217700) (lf 114912724082829) (lf 114912724082829)) (lf 16577896691)) (node (node (lf 97317584773263) (lf 9298077834343338311710) (lf 97317584773263) (lf 97317584773263)) (node (lf 99517816152213) (lf 1062972118612672548) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 9002839860469435924516) (lf 134704738771093) (lf 134704738771093)) (lf 16980549853)) (node (node (lf 10330573028832560971784) (lf 139650862661696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228341803) (lf 765699906710355976) (lf 4228341803) (lf 4228341803)) (lf 2056395) (lf 3326259)) (node (node (lf 125356406571173) (lf 7822284278442500816950) (lf 125356406571173) (lf 125356406571173)) (node (lf 12953575585) (lf 6789140486433576091660) (lf 12953575585) (lf 12953575585)) (lf 16443547813) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p26891 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2c3e98d6117590af66f182a917a62f3c37b85e51c0a2dec3278bbf0c52047c3ee87290ef60afc15e837b06fa0c5c5e283f90fc617d45e687cd17a21c4c1f147e38c5238145bd811f0fba1ca43bd82bf07022eb4100828b1b611cbe39787e28fbb0aa45e98de3179e1bdc2f28e0516f618a43e887dd0d3213dc27c8bc90c0210a42398dfe9bc738145bd864f177e0aa45e986290bf60804101828d05f22eb45dd83810cfa047c15f8de30efa1f943b947cd8c56180c32685cb0fa21fcc3e64db9877236e43bd4e058c9e2efc1828df7040617d45e6845f1c09381e6f883789c0b193c5df83050c52380e30d89d49c03013c29a4dff85522f4c5e786f70bca194a6fec7a10e561f4c3294dfb88261a643d18dcf8fae1f826decdcf077136e63f987888c9f1cfc5d9864f0472087c5e68dd9174d36d623980ac8c9f1cfc5d985f504722f32154c2a90c9e0a341458b6f1b722dbc5e786291bee2f2424c847b129d1f5602482108ef3083c3068bcc8c9f17fc32742a98bfe0aa4327c1ff04020c2c6da42a9975a17fc314873f17661f545e78631053a36f40178de304061dc43b9830b060e0c04394872b16f62efc5dd87790fa21df408f83f10552371c15f80d7062e0c6c2e28239174e193c5e684730c1a02b400682129b7b2eb42ff873f07020a745dd802f0602080a3eac29716de1f546dcc30b1b711f562ff8203052e36f2398c7310fa918a616e873f176618a412d81ff03fa17ec0178bcf04f62dba314c2dd0c5217ec101803316f60bd41718bd317761a0c37e86aa9bef00dc30082028d2f179400e847b08261a5c32846298c522f4c16e873f17660bb417282f5177e2eec5bd8033040617442fa8d47179a0ca41118ba68c532f3c16e873f176617fc101800b002a00bc01b803316de2f245bd8df70c5218ac5e882eb05c62efc5dd868305ae17641948607174e088c5e64df98c0e187a6fbcbcf0bce11ec2ff864f0fa61cac3d0841309ee0b8c6cb8bba8edb1cac3b64df58bf609e45e74df3805e09dc5b74df1831a2e1a6f7c6611bdb18dc31c85849bc7096c39f8de3176537ae2ec80130416176400986c502de0d1a6f4c011049a0b626f3c5ff0d06081400582d69bcb1a0c3554de39bc609145b78631052e2f3a6f1c07b04c2090a6f0cddf0402370e2e685cf1b85377e0038009042237762e982549b83094c12885cf1b81376e003820c9bb3183430f4dd7979e2eb46e9c63b04a9371e08f82b89b830024100473f9b821cfc5e985ff1b8e374a6e7cdcf0f11375601782009b930ff41564db3806e18042124daf806e1804213473f9b8236bc5df8db31b911cbe397873e9ba736d41004db39b82371c5bd85f51b6608026e8c5d30c3d373e3f987709b9b18ec3324dcb8bf608026e3c0331b8236bc5df8dc706162f4c10085f51b931b245e64dc7806637040fe4dc5820a2e1a6e1c211093f003412a4499893e15b424c4dc185222dbc6e08dc3179218041018293179e0a445b78285175a01ec12d8db905ba18c418282ff06162efc5dd8bd307021bdc33e82490ee21dcc394872b0f121df41dc83530575370e1488b6f050a2eb403d8293179e18c412d85e708f6370c6e28bbb070209243b887290fa219440dc86f716f60c2c5e94dc585fe36e26e1c29116de00741498bcf08f6179c1428bad1b8201ec318825b040617442ff8bd30dee19443e887d30e521cac3b887a10492104c1bd838109f22eec6d18b7a9b8300cc6dc4dbf8d060b626d7cdb71b5d36f60198dbb96de36e60dc8b7a9b6f00cc6dacb7b1b6700bc6d8c1b916dd36be6d68bc903fa080416e830505f20c1c2e785db0bf62dec5dd8bd3179e047c27c867d0dee1a643ee87290ef60afc1bd838104a62eb26d6c0370c0208026d5c7e50ec536a62f48da7803e07da6d2c645011e095a6d1c12305b136860448d9f8c8209526cec7710fe61f42334c5990a9a170a333c6670b9e19a26cdc7f90ea9034e28b87590fda1eda068c0d1001a034a6cbc68306021aba420cb9905e22dea261c4c31b2e210425f8842898720fc52184c3148d36661ab8367110d365e26684c7149d2f2e0118413081e2f2c21f84f916f52f2e5e9843f1795365604785849b271a0c2f886a89b23022431d82589b1f1adc36a8d8d87e61fac3f6879491ef186c47b47a78fb61e9a313c5af0aa6138c2e146258c4e17343124d8b8b5e13c42a685349b13088c10b8b9a9b0f020c14380aa9b0b114c22385349b07190433a4a9f953e2a8429a4d818c8609526bfc5b307ce2bda6bec3991af71bc437785d89ab7356c0ea8465835e004a22fc4650a3a117a31fc5030bfa10a231ec63f0c7a16126bcc557033d35de2ab81a09aeb1f046b9c7f50f5d1ec60de87b10fda1d426b8c58d037a16e46b7c74f0fea1f02387c5b30a6a1c3c2c24d6d885e16bc26b84b69ad716642ce89049ad31ba43824d67973e2ec41138bb48cf3190412c46778cf2174c33b4d6582fa358e3aa87f90e810e4e38481a38eba1f243ff4199834614840cc43918726160c1c84d618c6219326afc2011abb002412a4d5b82ce06b40ea4d598be218726abc6550cb217626aac5ad034e353a32bc6570cb617626a9c1b1039d0ade15b83209aa3152c1ac86d09a9f0f046a54d4d8b4e14e42c385ba9a9705740e04d49810202142c24d4782460b5a6a2c02d0159) (q (ReplayFast.packedGroup 6 0x114c6c38bd305522e643f180150046007c5e48b7b05f6351c2e886870e961bdc49487050b46168421447e388a61d2c03b8bcf05522e642298d8717a617ac17b837b05de07dc3b187e50f161bdc1dc83eb170e041415942458c6209140fb407785522e642298d8717a617ac17b837b05de01dc3f181b5071a06c45d6874b04ca36a40fb87610fe61dc4121807b00fa2dbc5bb829501ea02ac00380cc9b530aa45cc80150046006c5e48b6f09220a540594d8785fa2f2e34182d680ef114c17b837b05de0aa45cc86370d0e0e3c37482d7175a0b7417d82fd04ca2dec5e9801f0bd607dc3b087670fe61ef43b887a517960a545b7807704852f2e1548b9917a617ac33186670bf217bc2398bc917962f323f1ca7f15061f8c239848d091e2f245b789c305522e6401185ed08a61d2c49181f709ee1d9c2098d858f7a1e924e1c2a904fa2e6203bc07700f62eb41448dd2924706e45bd8b8705f606340a547e385ee0dec177892304b60a2414a8bad16de01ec3f182428e970aa45cc82dd05e61d2c16b47e385522e6400d87730fca1d8c2ed8bcd13860b7417e87e29387114c22382d6924729fc54189230c76095404785850e02199a491c2f705de0e5c1fa82ac8fc72f4c2f581f6848b1d843f987710489176e1548b990bc6176a3bccdc50169176e0fb87e31be9114e00885db08a51ca624780b28bb7096c1548b9904ca09fc6eb448f8906124c2c2445382462dec005801105de114c5e781b9170e2dbc08282950155114e09182a910822dec005801105de2e642f48da90ec61f943e9848f17a61bdc0dc8b8708a62dba247c123055221045bd82f705a20b1c08e800b00220bbc247817306e9123e1548b991b521d943eb873d0ec61f943e985e9003e04dc27b81b90d5a2e1c5b786f508a704146c380ad175a11cc3bc42f785de100c17782a91732114c39482d50d062f4c169812316f60bdc2ed85eb003e07dc3b287d70e7a049c08e8373037205cc5b7848f026d1ca61948ba7065a0cac22982ef14fe2a0c4918bd30d0636fc091872913862f34201872a93870aa410e8b988e570de435586af0b421caa491c327178a0cb419585db08a60bbc6db8dfb179a0aa45cc82f3138626ec491837f175a0a1c5b781b91c0e2dea4e1c2a917320bcc3458a7f15060e745c3862506f236142ab818d1792142c5bd84f9138537ee1548b99065237d610e8ba69b6f100c1774db58246358601681468e5715446b085068e530aa45cc85f1043a2f322edc2a91732176c177445385de0aa45cc84530bb709f4132827f16de2eb45e780830c76176a229c2a917320bf45e985eb05f62dec00f82dd05de07dc3b087f30ed61dc4229872b0e520b6c18b832706522f145d38003175a0a1c2e3c08304a1000e1bf82450486171c00182088e530aa45cc85eb05ba007c0fb87630fca1f4c008800b170e04146c380ab015a2eb414a8db6891f002c00882a9173217ac00f81f70ec61f943e98a7f150613dc27c8bc9091e2eb439485f9179e2e1c37b8631020a36d4328448f850e176c6d285cf0c8610a424785848e5313e45e484f700160aa45cc85eb08521ca46dbc473179e1bdc3bcc6310ca11cae17d8dba8d2f18242ec45db850e095a229c2ef05ba0bec5bd82fd17a60b141548b990bd6007c0fb87650fae1f84223840306ee0b2c343867b0bae174453f8a8308a61a6427b84f9179236c401884270852155c24784631a921716219801288a71bd437b8bcf0cc606e414a8b6e888f17542e8861e882313e420842ef97660aa45cc8217174e0ca411787788577048c0a742418c561932092c07b178a04941bf8242824b1d841548b9900362f1453f8a830ee61cac3be82ef174e09040fb85c50bb617ac2f185ed04322f4c5e68bc9177e189430f844708a61754304837f0a6a04945dd831f0575049617e832b024a0b5a120c2ef174e090415480930d2e0a7a0c8c5f306e20de4195832d032235866c285350c16188a34bc69717a617dc16e82a9173229fc5418219043a2efc5e688410c3e189417085d50c1618245dd8d470d5e0cac3e8c54f0a691a5e15482f317310bbe3b0824105522e6400d80931ac22f343068db71776378c6fa82ef17921a5c5e7879f8bde187a34bc2a91732006c3e8879f0c6211ec34b840f17a610f46ac42ef85520bbc14f4df3806a140c0a742ef8c1a0aa45cc8df317a60bbc5df8329041d37ce2f982dd1be537d616e82a91732176c2f485eb179e2f4c6f9c6830cae1aaa6f1c60d0552378c5cc4db79ac22f34306876105522e6400d8db71bc707dc2ed861e9b6f0aa41708b989ac31d841548b990036178c0fb82330fc62efa109c04f042518fe01a863e8fc70b741548b9910820b841798bbb17a60ca43418d468fbb18d433147cd836a06cc00947a19ba62f3a3bdc1b307291d2e3418bd28e7f17ec3314733979e020c6e9472989ee13e45e4864f892210a2314c54f0a11123624684810b090aa639f8bb30552096c3148df3040118a6154873f1bea2eca154cdb705510f8e0be82bd8e661d2a154c2a917a6378c5e786f70bca38145bd864f177e0af42e4867d17760be46fb8203179217d427c8021179a19343e9872b0f42186c20842bd85522f4c6f18bcf0dee17947028b7b0c9e2efc31482bd17760be46fb81fd179213e40108dfb0d3211ec3ef8b6f0e56) (ReplayFast.packedGroup 6 0x66215bc6b9069e0ada706c5430b1a16ea705c5a70d721b841e4870914fa16ea704c5b507be354a703c1430a11381627985849bff35240094dfb8bea07fa6f4c5b51bd137d62da83d51bea00fc0e94df58b6a0f545b78763035a004a0d1c6db0346352a2a0c54109a216e26f8c52b0a6637a61e88d529bc716343f1424589e209126ebc7e302aa1f2c0e0875f8f3a1d7a6e2c59b09c2170a3c1c7ed0f0536ee2c685450fc605e46dbc7c316ef1fb43a241a3834621023efc7e50fbd1d565bb87549b6300b40a3801101651bae27986eb0d1136a62d986ed07be1c525e9c4f10b3e14225e8c4f10a112f3e20a8504979317bc3314bc589e214125dfc7c90f8d2ece09182d2975b1d3c3a14ba79ac605e203ac4330a6901ce039800700e92e66160839096f70b041ca47898b561e225bbc7f90f7d2dbe2da83d5150305b40e747898b761efc3fc87550fee1e223d7c1af017e07323d0c53f09de1e823c3c79d0f0d1e663e387c90f311e963d287ae94ff057c0b1801294fb1efc4e7c7f90fed270e1608342925303640de49238b561aec1e18708908316ac35d83cd0e111fce1ed816d1aa51f8e2a285ba8fc310bc23147d389de14e427e8d751a991e963fa87fa8f4313f40bc878d8f5e1fd43a1478983821454384475d8f921d723a7c7f50e9d1de63e387c90fdd1dc63aa87f90f211dae0b286c306851d363aa87f90e991d960b08d528cd316bc3344763835e073a3b0c59f082a141a3a5c3650a9605f23a4c46f1ad91cce30a86130a691cae32086728427185410940778a6a185403b46cb8ba6193602182108c5f00b4059462d8fde176e3e487488b93020c055449f8be2187a154c611041d06ee024820c832318ec041828f04ad007e306861c800300045df82a91732007c1158bb2816b02342c2401f803e00045df82a9173208641198ba703222f3200fc1bb05522e641328bad0376270c5b7801f05522e64041827f0f4102c60588009016906ee0dd8bc5003e00045df83ed12310bbe3088641093e0852121c63b04a506ee2038b8683230cd4092c60d041d007e1548b99003e2eb41448bcf0bd204945e8825b00022efc174828716de006c0fb87630fca1f4c0c88bd30dee09020c8c001177e007c5d6828716de0bbc1f681b9178a2dec1c38452824b00045df801f175a0aa45cc825b05d20a245e7828716de190409281bb17a606441c38bc507da090a17bc5fd0d5506ee1548b9900022efc17485e9003607dc3b187e50fa61bdc3264125803e2eb40008bbf05522e6412d82e905122f3c2f4828716de006c0fb87650fae1f843b187e50f161f4c5408a7d15061724316862f024a2f141f682ef17a61bdc1dc8699035206ec0dc86cb0ace1ee43fc87ad09f611ec32942ef803e2eb41438b6f00022efc1548b9905d2090e0dc8b8716f6101c18189ce83231a0c00f8bad04b237a41818190824b19041c3871304b219cc33b8089011e183c25b401f8002007c2ed8ba6803f00045df82a917320ba412d8233179a18342f182f716ee2f1403e83ed06fe090c3b987710fca1fcc3b18789024a0bbc1dc8b6f0046007c37a829517922dec5e785f30dee2f4c34183030d551c0e31983aa8bc718343ea45db977e0aa410c8b9889ff1f5c3c6445382460c0c6df43ab80fa091a195c3fd05610bde19a820e85df096c0008bbf05522e640fb85e304322f346f18ba6848b16642844191850e36ea03bc04f0421000e044825480030bbc201800106522e9c1938bc505ee0b3c196832b05820c5c17782a9173206440018bad00ee096c4e1827f0e662dba03bc003175a0aa44208b7b12260a1c6d8400385522e645bd801f108229fc541826500061fcc3b081f70bb617ac5e6807717a506460008329174e0c9c5e2831705de114c0c8825b05120a545d68b6f00061fcc092419188a60bdc1548b9914fe2a0c1d58bc909fe2eb41328a8314fe0bbc17b845307562f2427f8bad00020ca45d38327178a0c5c00187f30ec206441548b9900362dbc248824489ff17e41c6838f0c761234332419185ee00041608a7f1506176c0c88bcc8757114c0008329174e0c9c5e282f7059e0b0418b82a91732102c2f6802307562eb413284ff0ec21fcc001c76b0ee2000a27fc2a9173207dc2ed82f3179a2f4c2f784fe8757000422982f705820bbc53f8a83071a0e3c1d589c316de123c12243ab8c760aa45cc8a7f150609544898919011e0bcc1d5858517a61c0c48e445385522e640008317179e09fc39587610fe61dc41948ba7064e2f143b58003175a0bdc1c782c1059a114c5b787670f7a1e9449182a91732006c5e785e909ee19ec5e485030a022f4c38282f30dee2562395c2a91732000417b82cd05821cac00d845316dd1cae1548b9904fe17a400082f7059e0b0453f8a8303ee176c1798bcd17a617c40c884ff8d5e187c31284ff0c16117233dc47b0825114e0168df1028d0916016877880ef17c4395400185522e6403b8bcf04fe0aa45cc800116de006c03b8bcf08a6361c5e985eb0e961bdc0fb87650fae1f840dc892316f613dc17d8d470cf61a62000c077179e0aa45cc84531b0e2f4c2f582f706f60bbc3f18287175a1d2c1228077179e0bbc3f18287175a18c42298d8717a61bdc3a582a917320bdc1bd8001003e09245bd877105f61fcc3c483b907d60dc23f1c077179e))) (q (ReplayFast.packedGroup 6 0x1182774c3c703563a42773c42f09d13b9622e840b09f53b8e3a781bc9dc3014c0734edf82ae0d647084edd87c2073a76dc3610da138fe71f84fc9db30f2c73c4ed78062109276ac6871a8d3a5e74b84fc9da715fc24e4ed18d860f8438a4ecf801e051a03ac04700e93b3673a85849cab1a2c72a4ecb86c205e4764c5150da13b1e015802509313b1601680aa9d87392c34a8e3e9d831afc16286889d7f15942d540af9a9202ba75ecd9b139e21064208d4a8de306c41608e3b072a0e4437880029d7706c40ea4eb98022051a359c5d50d5105a60b486b29d6f1b8475ac6b70b5539de3458e76896318f425884709cd30d647344eb3885e12da758c6e30e493abe23684969d5b055c755c35902f93aa621684a4884700ac2114ea78a420752752c5f70cc51fd60b787f49d4705540d381be9d4316342dd81a70f7e366c0df474d8e9a06fa74fcd730f8216ea74dc5870d2a3a6a74ec1670025386e35b86db0b551ace16181288bfb17f421246ad8d66174435647a18a7e1a3c2c884fd0f4235cc28a8e1a9d3716e46ba84fc8b9714346d98314800b00142e54e998be6109274bc78d02ed3a563478d509d2700dc30082048947119c2514e0d85820cfa6facbc517a205142124dbb806a10926ccc47d0b093626013802b0a0d35fe0b78d71808a14d26adc68b0256142a3fcc0330a151fd60b4801286470d5419147e38aa21f8a282c4f10a091fb60b68df48fd7169c6dd47db8b6a356a3ecc5a71ae11f5e1558d5e8fa7161c3e947cf8a86382a3dec5b51afd15062d385408bbb169c70642418bba090233dc5e70cf51eee1b18d988e1308846c441c38b5a070a2dfc5a70b7d12962d484a489fb13bc27e45bd8b4e16f22d5c5ab0e11071e2d681c6837f16b40df41c58b5a0712385c5ab0e1512a62d484a8894716a425144a78b52129a39cc7db0e711dbe3ed876e8a2f1fb428b47b98fda1faa3dbc7f50f6d159e3fc85668f1f1e3c3ec47358f7a1cd239ec7d70e79172e3e785ca8acf1ee42b347b78f76159a28bc7b70a2d390e37081ab1c853a460ae81c18b5a07022dcc5a70b713a3e1c382530bae094400882d8979f153c2cf8bce8e1b16ac3864d518d7235426a7c5ad1a9d391e2d08e469b8b16bc6e249418aae25023b1c5b50ec5365e2ff8d969bcf0c046f34bbb8c22360a344c4f30d1104a627a81288b8716bc2e1450d89e21432283c4f10a0d142e278850a896f16c425b44b98b6212e225ac5b1096912ee2d884ba8e2b16cc38a400180022eea0e9c5b503a507362da81cc9aa716d46a941cf8b6a073a0e8c5b503a113762a984dc9c770f6c71d46eb8d7a1baa6f0c2851bc13a360af819a83ab16d40ea4e8b886214d2744c42f09b2118a1f1c3e30f953a1e70c86d09cc700940354a8187c22a02723c4f10d42391a724c1311cc51f8e0ce81a10276387a3d7c5b50f5d13762d7859b09ba170a3e4c5a706aa39223e3c1a703451d162d387e30f8e1f0c3e487ed0fde1d1471b4de38b4e378a369c54b0d1e38943f486d29d0b02fc06180129c4b152c2cb8e249c6f152c1b3805b0c3638da741c1611c1116ee2d385ba9d0314c42314e7f86ae1ae4368462d8a960d9c02d861b02fa18b436a4e7d83b61fca3b2c5af03b61d9273dc36b028638b273cc5ad02aa070273bc12b17a139d637386e50bb139ce2b885830e091e766db81748ea71e743a94e379c6e05f24a0c16103ae01a40cd47f7897e25023f2c7f90b561fdc384477d8fca1df2738c6e10b560f2435d87089cdf16343c4c6e103520f2c3c485110a1e0e4a736c107092939ae1ab8e698d721b52703c5511c0d399e052801289f713bc27d45058a0a2f3c20c86649ccb04b42c98e638d2a1e82730c12f0f4103be02c80ee8ee316b43b84e378a2a1b5249ec61b127916562ca8e369ca700cc0a4472d861e394c1884005800a1ef4396476b87ba1daa72fc58d034e375e2d68dd69c0f1a947034e5d836a367a72dc5ef0bb139660aa81788a1313c42d085089caf01540be4d4b8b5a0f346a54e5589de04ac27e4e53806608021b8c199033605941b84e518aae01a408d811900fe02cc018802d08ba393e298819a8e771e7439d47a98ff21ea2726c6e916f505fe01280aa82eb05fc28881749c9713bc29e81350d2a164c27e4bcf89e22f3a3b0c4f10ec139260ab8dba8ed70b043b547998b4e1e62723c4190a09107e20f80388c5313c42d086a50c51384629f8e109c0f13c42d08e069acf343c11e8d668f331e64706432382ae0c8c114817c8ed70dac3b54e4589e2381a721c3cb072716ac1c94e318a9638c2720c54b0b2e13bc097868f09fa38fe3f486d09c4b13bc0978e249c7b051409e80129c7716d40b681b103a938e62d087049c6f02640de4e3588d21612719c13b002538c60bc862d0da10d061578408867f0cfc29983409c5f164c09781550f410e4e1c981c09c5b0594715c551033938a62b785710729389e2778e258d1e13f23f9c5b50fe51dc60e0877107e52a062b885691501388e1ee89c29c4301a46bb47e99ae61fa270fc06300ba004a70ec6950da11e063fc87809c371fa43684e19939e1f9a3dac7f90f6a145a70bc6bd0d8217623ccc79907e521062b288408a1315442844e1585c231d23cdc79d0f351eae3ed87aa9c2704bc34787a09c2304bc0bc41a38b5a0f340d14e0f86de) (q (ReplayFast.packedGroup 6 0x16bc38f4ff38b6616d47f983e69ff70ffc56c4ff9878e25e27fbc5b30b5e1c927fac36b03413fce7f383e49fe316d47b0496f8b6216d4460896f0176206a7f7c369068d3fb62d985af0e453fae0d3858d03793fa60cf81ec9fcf15dc2ba82c107313f963828722952f3f9458b8291152d3f96142828b15353f8e2d885b30ced340630887d4978f2f1c5a68b37045e2bd25e3cbc7167a08cc5794bc7845608e457d4b97972e08cc1188bc6972f340411e8b96925f0d5c4974fe1861e140c1864fdf8c760a240014c5f9fbe317c1788cf69fbf0b8c1708c54949f15540f28dc4948f15540f3819c896b12d452184c5149d12d626084cb148d03f625a84bb01fa13b20c1c041030632ca766c5a31d99115622a85f30056109a7eec121010e004a7edc0491dc53f662a880630282066a7ebc25304b2020c1504fd5805617cc22a84249fa718ec2fd828d0cc93ec6145802f01652e7e5cf8cfb19c208945cd4b9f973e08641188ba8973f2f0410d8d12971f2e7c117822304762e3a5cfcfb1046a08745cf4fb19f622e4a7e8ccf504fa308a7e7cfcf04be09c46744fcf99e2099468e4fcd9f9a307c1388c009f9b09f413b8cf09f97209404c898e9967009c0384c8598e6321410e8cb29f930c5409182da9f8f3f1c135827d19d53f1e60b82651805349e0048011029130a6003800f029107260e48087019930466088d2704d630a2608c26d050630427e2c1b70b093f0e0c5806a99df08741118cee9f831cec3e54fbf83b2073a7dec5ff03fd3eee5f3826517c53ee601781fc9def3bdc0df4fb79a923b127a5cf4b0da93ed632082529f6708d411d8fb18452336a7d7c011029d3eb66a48f8d01553eae5e2814e9f5317ec0ff4fa7805a053a304c6090d8d3e962a185ba9f4716242dc4fa187b23a12074c05701d13e7e04180ac8b7f151426880570b7e36dc7564f9d806614327cdc033006e141a796c5cf0ce93b8e10a86c10c221c52400c15d0d72150c1e688011cef3cb42dd455f8f722ddc73b44a58eb61eac3ac85ad017610b428b855f09491d5e77187569f33152c0bc4e778a96354473b81789f2f1a0c7cac5f70d553e465e28f9117a13e4e5e88bc502463e4601a81469f1f15bc2b88396899b1ccc10a40e98132133407447618a9e1d827c6c02d0062141a742c1671d093b561cb8ed507213a16742846582ce074c0e8816b08c93d6e0178f5a9f1715142dd4f898362074246cc5210a6211823bccd510ef2378a21bc437018a12da46bc8d7098223627b6c5d70d5d3cf679e82e31ed93cf662382f118e51e1e0ae8e710f0e3cf20b3c1ad02ce073a74fc5871d3d06ae1e3815d056e06ac3c2875d038d3e1e1e881d09f0b059c6f44f8382aa3cea7c0c65f09393dfe25684e89efb055c3f54f7b804a02b2253c4c108ce129a761c53d1d853dbe15b8f6f1dd13de637483949eef06cc16b4f758d0e0b5a74ec16b1d391b4e35c86d29cc3164c0ab8e609c831adc72042b782ba0ada7b9c5d70cc93dc623885849edf1d743c24f6d85c230fa15bc3c7056d3dae35c8f3e9b230a646c882a0942f1ae435b8a1693bf1a4434789de9ed33da4138826504fa30327b4cf6917fa09ac6724f6984be09dc5fd4f67984609ac6904f6580663d8e2ff82049ec33d8445f83cb12b93d861e483cd118122962a188a4974f05545d38e789ebf00d421448a58a7a152c4524f5d88ae112c29a4f458c16182429a4f439e8a0b947a14f5b8bf60a5c1024f598b6a16cc1f44f5782ae05e27a2cf4519693d5629e8f538d2a163c71f4f51881a13ea7a7c69510613a1e36d8e870b55283e35b86b9141d3d363688f4b8ef216e2446c6b70d722232509c6b70d72284a7a4c54b0f722ddc36a851502f13d1e1ca8d8107213d161708c809e870bcc6394f41851e374a400c55d0ab60e4a3c3c78710013cfe29e868f0b2238fa79ec3c9056d229e34a8691114d386670c8e70986f1a3c4db4bd78d7239025bacbd716ea038c61b4f2b9e56116a79dc12d0fd50d36096834c9e730f3c1608e28922b0f3448a48618f1221826bacd751c953cde1b3815180aa05d20a5c1510016052a3ecc4cf01321f6274bc12f0fd524a634786d08f5b05540d3853f025e164c74b84fd0f5a1ecc6cd8753125206fa6b1cd631a953cd609683610fd53cce01780aa8de30f543784e5d85821bb479186c30722397438a473f8c761cfa798c5f504010d361a681789caf0d9c72b4f2f81060952796cebd0f7d3cae01584289db71a4476d4f298bfe1aa274ace950ef23532793c645011e09524e1c5210a3e0f3c4e148418f0a1e0c3ae87fd108139360d88e4c9ca70b047268311061e04847294f258d6e1b42791c2c11e431bb41ca4f1f817606fa76cc1ab1db13c76100800704213c6e338866f0bb13c662fc8424819306bc06481cc9a97069c6a54f17887614d278ac7e90d993c4e2ea86aa9e2311b424e475f8ebe1fc26b7cd6f0b751a0634086aa9e1f058c0374f0d80fe02aa785c34f0da13c2637687149e0f05940d04f05885e12d22b3c4670acd3c0e299819c9e03160424d4eff818a004a74fce9f09f93bf621385f909353bee3648cbc9df3186c7354ef78eaa16e277ac2cf0d113bce28e8531033d3bc630084289ddf332c645821d18f5364e1868d9306293bb629981a08f8b1eac3e244a38cd613042514eeb8816) (ReplayFast.packedGroup 6 0xfac2f581fb03f2096c16e85e908f208dc58e863300fa091c3ba84ff07720dfc1c08b49066a2d122f4c3690aee15cc02186cb00d6040404883ff201511e6538863300fa091c3ba84ff07720dfc1c08a7b066a29da15ccb51057208dc23c43e5803604741b4831715ba08e411b901a862f006c08e8369205e3fba120c11d06d217ac295852d0a3609047f7834505fe0ffc0ce4241823a006c1b4852d0a3609040d08053204e406a15ccb6104722d42120c11d06d217ac295852d0bd204740f1801b05460da481585eb1ffa096c296851b033e010c108860d0c220ae414b828b1fce25bc18b823916a22d3c58e865104810c5e594837f07fe2d5215cc2b904722a940dc8ace85732b2c0dc8a9c823b17ac0fd801b0b6616d43b4811d05720dac3b683f107ca3fcc56e824f05162a7418b81b915950c5e1b585750616062c760901d14d90ae600d811d0b5e16d438183f103da2b7208ec11d06d61c0a08ec769062e17ac0fd81f900363ff412d82dd0b6616d43b683e51fe640241bd824d049e0ee43c5877d023a082c2ec86890d3a25f208ec2110c1a004c08e82b9168a08e45a3476d8a5614b45bd834311860b145a48239046e2d5453d86cb20391c0e3b485eb0aee15d417c832f072a408c38147698ed214ac2968347068a40247f947698bd615d429585b30b5e14b42b482f9060e0d247f28ff28bd7006c1518bc70bd60da47fb45eb80360a8c3b48bc71ffa096c2d985b50f7a085c3b683e7161a0fbc2f5476d80361da43de821705462f1c7fe825b07d61db42f5c2dd0aee15d45868ff106f60e541dc82fd05f61e2c5898ac31b5617ac6d347bd80360a8c5e387bd080a405a3dec5b30b6a0f9c4bf87bc8edb0a8c80c8bc68ed31da4107820d0c1a010c3b68afb0ee708ec535476d845e08b480a476985462f1c1b4832f16f6230c57b822f045a2d548078a7a8037006c7fb470391862b7a328cd9d0e050eae2d985b51356233c0b4c3cd12cd006e0b4801a84130c1c579416982d2101456c41698b6216d4155840101a22344555401ba05a0fac7fe825b05ba14ac296820900362ad45e38b371fc62d0c1d58b3d047a29d40218169041917a617f83ff06850eae00d8fe316862f1c8168ab504120fac7fe825b05ba14ac296860d041e05a60b48a9703722b2417f834300363fea0b4c7030eea13fc1dc837f07022cec19a8b34803708248168ffd05ba16c42bb85730b660aac33b801b0bd20eac5a88b0103f20a44328809116c208f45448043041a01ac009813902d1194630681fb0c3d0eae816820905ba3ff400d82ab04b60eac148865115662a2c319876c8ca30aac46845e9855607cc1d5c8d10755006e2d885b30cee0aac12d828505120a1c00d8b51160208cc1188b6108f3403c544401b8036101c568401b8b6216bc3b98b4f153a18ac2f4801b03ee1da4398865108e611e42748b4a8ee716c42d7823304621dcc02182110c1a2a945af801b0c5617a40fb87690e621944239847909d22d723b9c5b10b5e2994543801b0c5617a40fb87690e621944239847909d22a0a1d5cab7155a08cc1188abb201e299a104d02d04120aac1d5828511a22adc3b98aae87570b742d885b30cee0aac7fe825b0756234455b8ab30c661db4557821915160a44556476d87d601ec123877509fe0ee41bf8aab07f62ae21d5c3eb04b62af4598876d05262d8c31883ab0eea13fc1dc8ae706fe0fec5ac477384322ab23b6cb1116a20864580420984123f8c5a14209a05a2ad4584803d166e2f1c1f58ffd04b60b7430282090e062c5c54b828d0eda06e4564476d96122cdc2ba852b0a5a15a417f830b166a0d14382831b12cd08263b987750eda13fc10483b9062e0c741bd8f59167540b62d885b5016e03441558b3720562c24112902ca05f0ffc569821f15b93ff637a8ffc9fdf14ac2968fee9ff30e547f88ff88d1315d429585b30b6a3b0434482c907d140ae2d885b520562ad406880490faa08343068369167a2cdc11e902d94ea03e456c502ba05240ac55d860d041e08441b48043156e08dc533502b847208ec55b8a6706d2404a814c5b10b6a034402487d5041a18341b48a6d01f22b8c813c23915b929b6536902715093fe653d823b16a929b611d82371699230e1df88c2932b26545848a7504362bca4cac995042e0884535499594da08b4575497f87de230e2d985b512fe40145bd88c291a316c42da8825119a02ec4ca48c391a2230c1e188be91a30f141e6895e877f16cc2da83bf12f20f1446043bf8b6616d41de83bf11a13fc62d985b51fe223447fc8968a04f08e411d8a78a04b2cec5a4821f046e08e480a8b0ca04716bc2da81ec96f715dc2ba8b7aa043408411e823115f54086542823314d5407e013806ea03b18342ec501b94d2403c5714bc7978e407c80e8b37043208c480d501f978e2bcc57a821f046e2bac8078a6aa03b085c115822d1616403c53c501b978e2c248078a74a0330fdc80bcad915a2085c117822d15a64056107820d0c1a010c542501380860832808c39907d1403e021860d04214036806900f15d608bc587500f8446085c57d500d95e62cf410e8b08a01714ac296834305860b146f550098b6616d41c383e49fcb0a347f250078aea15a43828feca00b16cc2da896b11860f2c4bf50038086400630882109fff0fac3924ffd8b66)))) (q (q (ReplayFast.packedGroup 6 0x1f82587c3c50fca14446c7477382aa1adc3b98b0b9b36273c5854b0d9a8631ac27c8d408b1f163c724477386ca152c3f387410da20bd43b947e58d6e0f141f987710f2215943f24b0b878a3ad42b28e788387366c4e781c30aca3ad2584ccf304ca347a580cd250d9234aa57fc09d0146004a57dc55102763a3257ac79f0bde1c0a579c2c715cd2bbe28c852703352bae61184f917b92b9e0af812895cb1464293819c95bf147c7814add82c6014256cc51d1c9d2b4e219805095a3118c22e85f308512b3e29e8e1c8daf13bc2c787b68d9f05947fa450f8d9e143c36b4acd862a0c3434182da9597058c030819a9593136475946bd8d861af416b4ac38aa6135c2e14abd8a9604c47a94abb8b1e3d4255cc58d1ced0d360ab834c956f152c72b4ab58a863a6a3dec63b0f792ace2f88df8955f009c7e14aad87ba3c8a555c54b1cd12aa62a58eac9543181c3cf4a9f82c23efa54ec0831f612a6e01481fc952f022412849c386d2270a549c16d1db919ee1ed8e4c803b007433d46858d0a175c2ea86750d0e1c52538c16114e119462a68650951f0c2c7b24a8b8a9e391a544c2c90dd52a1e2cb8e12950b0db40b28a4694e307646f447d189e21f42258c585011612c2535c6c31c4511260228449087529960d881cc947b12ec2724a398a9a16645e24a1d9a7a34cc10f8d1491e714b40d04709971e23cc3848ce1045a2ea250cc55708c127fe46c8d76838314540e049fd83e609fc7e348c38d86230a4cfc06911eb155c22e48f3971e2ed4678821b1a1d230e0b28534916705b41a347bd851219923b9c3651f3111be060846f096d19462cc85068c9f0f1c72f45eb9bc629f473844798ab615946eb43bf8a96386473443ab8756097c1388aee87572bcc1328b1684130b141df820907561014568847915b10efe10485eb06d20b1420283be8bd70b145e345e98bd209c413f8b408bd32bcc13c8afe87cf00c42fc864e84130b1400d85e91232082442183e715e6099413f8b1714ea2d021f3c2c5003617a448c820910860f9c12f827915de29d457f43e7803617a413889188413006c2f583e7040217ec00d85e912320b141048fec87cf146c00d8dad0ad217ac182850705f217a448c82c50b5e16d401780290a5607b41b586510b5e16d40f6836b0696006c2f489190aee15d42d987bd0ee60e941f38a1c8f7b16bc2da81ed06d6006c2f489190aee15d42d983a507ce28623b9c53d0d6e14a42da851b1a9a1f0c3dc86d50c3211843b988010c3627f23b9c61b11e519462d985af0b6a28f451c88f5100227fa2f5c01b0bd22464162899f040200bc01980290ee614ae56c8277151d0b1632885770aea17ac1dd839711863fc41b48fef0a5614b41a182c5116629945428b1d15de08c4535823314e22ca436587bc950b15dc2ba83bb072e0dfc4ba4a658ca215dc2ba85eb07760e5c00d88c31fe20da47f7852b0a5a0d0c45985b30b5e15a448f830114ca08042fd87050e3d29960178029150a2a1c532823d04d62a72532c26b14c92a1e1358aa4950b29c4594823d163929ee003896f80120352328c6510bd617a400d85770aea14a4295852d0a3625ec1fe8397164209ac4b78a9e923f18342fa8f1c8ca3006c48d45eb803629ec48f863b04aa00240418dcb0bd62bdc550827d123517ae328891f14f622cc00d863b04aa00246e58083080e17aa48fc651080e29ec00d8adf15ca22cc53c8283151e2456041802f11a3234412a48b3803616cc2da88b3123e24541e58b7b122d2a0e17f83948d131a24549827f155129ee00d8dc894f32b9413f8ad094ef09541cc4a7581063d02535c26504fe2cb2323c6470bb129a656c827115a108262ba85690e0a0c1c1044a6784aa0e5a23cc22d14d10efe1df8ad8862f11e418b4209841209e41388afe933f17ec2ff9006933326644cf8afb04322c3a4cfc22704662baa4cccb0b169a087457a496f92de2d5c0c88b2104ca2bdc4bfc02f1b9525be136827f16422bdc0418257005e23462e78200841315d42b48b410e0a09fc10448c98bea37522f5c5eb151d0afe33e82be87cf0f9c1ca484390862a6c1388a92908709f413b8af28f7b183472d47758bea1db23b9c5af0a5a16d428d8fe88edb00a4100468984fa1a223b4d02115ea29e411a8b4c8e07174c332468985062bfa328c01b055917ae13e8ad08bd30fac7fb44ff8942210a23cc479150a08b457d4479845e1dca1f2c60d0f3d0efe5688217045e2b4c1238ae287570eac1df8af3046229d21dfc237045629aa1d5cb3715ea08b453c438188b201ba18bcaf314ea08d459e42b985722cdc579821916110ae615c8aeb04562c2a15cc21f042e2bd2123c60d0483010c10a411d877e401200dc11d057216d42d983e7003617ac1238241205d0ae67fe801b0bd6047412382a30aee15d42b490251fe20eac1ca839706020a343824247848215dc2ba85b30b5e16d42b4851b05f20c1c1828bd1048e0e547f88b0d16b62b34110822314f62d5422a8b5309f223244b8899f1cde2662123c5b30b6a091a120c5b30b6a083c106860d008629b417c8241048f0fe41f342418aee15d47fc411d8bd63ff42ba852b0b6616bc29685b50ad204741b483e504820a341ff8b7b06860c0438289ab1346233c73789768483006c08e8369062e3ff412083e51fc60ae4151902b2052) (q (ReplayFast.packedGroup 6 0x1b3c1d489c4838b25b41ce81bf09460714190895c838b40e40df84a30a86155c03487731c0e253c3aa84df0bba1efc3e087cb1b3635cc3cd886d0b0e07141a58e21033214c40958ee4838b1d5426f83c10f3205740e247998f320a8c71c83ad12591d563aa89f0929f06fc2a185890b761efc6cd84a31aaa27da1e0c3c112b921b66aa89f28ee726b43aacd550eaa1772251c3a900d2155c3678948837f40e40df859d0c4e21b40df90390b3a189c4a7871709461dcc4a6494fa0720d942a581bf0b3a189c38b894f034e2e9c095812f08f226024a7c3c513110ef61de87171f61128e1d489d688f31a9412241bf934206fc438432186b6150c1e08ff905ca0c820dfc1bf06ca11e44b88e470946055479d895a894740e42ee836502aa128c79d8e9712a5128e2a1836502aa1f0c5bb817d00a6396409587b90f7e1ea437485a10a9e1d845e8868b0da2143c35a85130c323a2479d8e5f07761c544a784a312a1391e0df90390bba0d942a187c316ee3964095862906ca055474b899a92e30e744b8836502aa3cec4a44971873a17741b281550a8640e43e18b771cb204ac3148e9712e138e626f9006913b1a9471c487b8b42391a0dfc98310da06fc43d81551e7625320dfc89d10da05541b28e97207225b41b28155034e177472f87eb0f7e1f0c1e0812b1b362ddc0df817d016e014c4c086a50b4214346b49047090a124408a50479b6641144b0496d873a25b244ec5430a962272822c2c10625410e21b87cca08317cc30f503f8bf217dc5e2503d8d222d1a81dc02d029140e6813897aa06f16dc3935035876e2462819c5d30cc5289e50f84c5144d40c681887ee8d9b1ff43dc86cc8f4b386c3d28e12a0632efc8054d6582aa35940df4dd789be105424b469f8d3e3b022c5c58b1bad40be1b48e26962f162c58b502d807e004a494c53d12513be62a38ef8a0571a3c73f502981322faa579c1b315e53bf677e84968ee30f040ae8770a04f0ec44d3502589c219a2468c02f01060a2c4684997932e02ec4135023876225da810c05d15fe045a80dc3a710d1406623484d5093507160e283f3016e0a8c08c501787d61c8280ac04901992c2e7c680ac8abb106c6c48f8d1f3600e223cc543078a1adc0aa8b0b08f21efc2ae8392a017150c7fa4e138b22384a804c4150a9e171402f845c9487186c5215007814e046a802c36510c93ff626985c29ff7138c3344d4f8aaa170a3c2c7cd0b090c8635c815d06421e145df875d1a9d3fe67cc87e70fde366c5df8d4f9a9e15762ae85ba9feb162c2dd4f4d8b16150c7a64ec98a223b2217bc50705ee2f42775c42b1dd53fce1798c7c9fe304bc4324fef878a256a7f6c2a707e536361e28d8c9fd33efc2c24a2f8d1e28ba6c6c6b70fca14446c64fc99f92277c4f34e8b8d8a3a2a057c25b015d3f9e6c4819e9fcb1b0c1ee8f08959f1e04567442f885e13645684fe38b8a11827e4c2dd13be1a5452d4acf8fce2b3a7e1c2ed0d993cae6d98f2b084936366c686d09f7f1bb45988397165b191423842458a9a091252fca5f165a27a226bc553085e135c22e4f2b8bf20a6a3f0c4d7085e154c79587e08f2b1e541f94ebf86ca152c35b83c51d7d3ec61e289789f331ae41a986d08c3b17bc30e46d788ce1b5a7b6c3bd1ed93dce36087149edb0f044fa4f65805e2d7a789c5cd1e253d661788cfe94bf2cb434a8a5e9b3b17346ce4f5396521c1271fc53d1c7d3d4601f80cc900f0d1c19f86bf05b1016602c88069de300dc7784f4186c20d644db4dd18b9e3742791c3051e3b00cc101484190820f341904ebf8da21f9c6cd89cf1d7e39e2785c4590c493c0e01982049dff3f241874ee980fe0332773c5cf0ba21bca76ec6c50d7e195a765cf450f3d3ade33f86ab0b9a1b1a759c20d041e01343994ead8c123d7274dc54d048a17f43284e99842201341a14e8d88a236242124e698dd20fe41ca4e5b811e096272bc4330fa1393e2e88f729c9b18ec12b4e49859a37aa723c6a50b95390e1fe8cb69c6310241e9871e9c4f10241eb871e9c47113c74c4e1d82460bec16b4e1982460e52709c53d1c4d372e2f78d9d0f3d217e1b3885e9b9317ec1014db78c7619826d3c5f11e26187a6cec5d30cc1365628f85210685350e0aa8e309a83173c2eb86aa9a7b00fc0354d338b9e175c3544d2b8bfe0a446ea4bc39a7e33f411a8bc296bb308c5ae4d25852a199a65cc683167931ae2fb85f90a19308e2e885d70cc12f763488b4e840b17ec10240c5818a0462060c0c11dfd2d8e126839696c337dc22f4b5f8bfe080a1e5c9a5079625ca5aec5f70d512d6e1ac86b90f721e0c6a883210d162d6615a831096af1d6455bcb77156d2af635b8abc888705f42218cb896a716c421787d096032c046944b5187963ada5a7c5430b761f0c3dc8b771d952d3606381d096971184773845e96930f9c22f446f885e11ba5a3c6b91e152d161118c9096870094204834702062d06021806e967b17fc3554b35897212ec21784ec966316cc3768d95072d163e1b0858e965b1a3c34889e08b972f442a785ca9653173c7b64b218d2a13f258ec7050a0b153c2824a1594663ba450a488991120d641b089b4911321fc1a78888962f39646db8f8a962736240cd487b86b60d9443d4abd82aa390a2c7cabd0a2a163a588c007001203323f0c55309ae) (ReplayFast.packedGroup 6 0x314710855703360dbc48485cf01aa053c225812105563e140e6842f1b2203dc5a4444b921217340f18e2106da0dbc0348557033603140a7800f042a004406a82ab0256150c2258add13ad112e3848df708be12f44818ab511bd10be090801105563e140e68d9104b203dc5b0829a81ab078c710836f06da01a42ab819b121217442e782ab1c720314217812b069616dc30c85ef0be2053c007801109ea04842388da70e1e112c08c811b016e024c76580d50e320fe40b385110b1a231c80a88c7156a283a288c51111ae243c48188fd0d6e3d52288c9d70a221d3206ac11908e216dc2d285850de63e8406a4ecb94e20352387c5570336048427a836d0a6a182438c84f50b6e16943874da78b661c7c2ba85690e0924260f18e2106de01a42ab819b018a0aac71c8f5f0406242421884610c1a0dbc0a784f5132a3d1256ec093094524260f18e2106de01a42ab819b018a053c1b6800f042a080c03482ab11b3187c38446e780d2187c46c431780d2187c4ff40c583c601a457d8da70146027457f85c5018a0aac04e855700d2078c56581430146058c710904d0b4238e45458fc10c7e1b9c1b684f11212113c76583171d651b9e14d87051ad21b9c12c490982c601a427885571f860462463c5431e950316062806903c62bec6d38aff1596050c09580931ff623142a189d68e9b069c3a68fea918b412c4d140c580d2078c1558afb1b4e2bfc06285571596050c051809d0b8a058c710836d1ff613c471c8add1212232c46384c11189031626c80c49213406446e83b51211406647e890d0a863e8c3e187b911d240f446f4add8b6a030c7598adc9b4f078c0348afb055638e42ab8113203240e41b78da71c9202242e2904d054218ec33084191b3a1e7c230504d9bee080c2fa8460a0970ed44aa4da780d2155c20d8fd90282142c6d388d89def069c2a1858d1ded40e680c806903c60aac08d84e3022606640a190389e9b1a447a6504993ca06ac51650478a863a8281cce311b21406603481e30556044c2ab8a8b0b421b3c7038afb09e2080c15082990112004c0b18fc380923b2e4ca8ecb0e113f06034855708ba118407b861f0c1a2b72707c1e300d2383a3aec1df0c4d03ae3ae8fc101d5328e6518fc2a02b1adc35c89b8870732dc64b8383195d3f760d0819d007e009c7ee4fdb80523ec62fa8202962715440a08b129f5b0c2c78e4d919b2200cc6e48203053a173c044825880db00fc0368009019d3b8e7d88fac9c8b3b8c7ed816b03a934e62a88e448abb153c2ae46438c86095a67fccff19f20ba469c4cff85be0b8467f50078c7618dc1cb5005860e2d7a7fccced19f6088c66e4fc398e231d411c8c7c9f6309c413f827d18413eb67d6827905062ff27d6ccf304ee300a651cca3045e08ac65d4ca3995208cc6514c79990230fc27c8c789edb1ccc78b4f298d760c9278ac64304a51ffe0b081d91aed1d762c484cf0b79159e2d485890acd16ae09081468ac71b0c38a456182a605540ae8881136e145e1b68e2081a7034c2d587fd0ffe145c3ae8563038d034e2b2856101a6071a77ac28d0409315663482f318a93bb631d80029dd704bc5d34ee59b5a142a755c1551e693a662c687ce9af735ec1884e898c9a068273cc33f0baa1afc74c416f82de0d0a6bac1b31ae9399635f8ef4957714ec55d4acb8aae2b2a72dc6451cb5157e1ac855e898f13c47d644a5898e129251bc5b3146d3816308872a8e1b0574702470b811240520e0cd9b139e1c2c386856503811ac62ff86b09c930a746e482989c8f0b3c7244a3589ea13cc16b476f8ede28d271ac0551d55381635d8392962f151458b45878a86161a237c4d908dd37fe2ab88d9033d35ee794830c9af3127424c846909d535d61668ae69adf01846bc4b218cbe1c122c3c58716411cf639e87a29a2b16c471a441d883a141a55bcab70f852bce0398acf8c4a1c2251bc4690ce217646bd8e048fd31a5472587e90a1d27de166812893e72f34681821b1a29275e2c68d6f1fd513f678a84fc9313149c0b18dfe930710d429a49819aea35323dac53115a200d422e44ef89de13ec77587b492e30e844b5496d8a3e3bb20dfc1bf12f525867e186d4929f04bc27e492d82aa0d8473248799a9202ca436cbd10a1a153c6d947a7883a14323b7c4c5146d1d1e2fc84288c5b0d9c1af88788bfb00cc0a745478b6e1c92289c5070bfa2f42103c3a912b506fe0df861b040e151c4b28d550ebe39aa103c363037e186c21e82070c4a32ec1b58320888b0e744ba43bd8b46029c32f9018847f00cc0fe420790e20d940aa81bf087a40e443686250b3a151c30d805b0c5a32ec0be86b50a260de41bb87410e8e366c3b787a7088a12f42e18521034e39e41dd83bd05820d241f78207047d21b64d0858d037e1d1443847999aae1c121adc35b20091dce1a486110bb106fe81c81bf0b3a189c4c2477182722bca0dfc1bf1341128e089811b09b203520e2c08b022506fe0df81c5094617743df8d9b0eab35544b246cf8aae05042ae44a38aae01a436783218752255a0e2c9830e4a07142ee87bf1b3635544b041c5837e07143b583a9129907160df896d038a0e7419042b78d722b3c15b43218aae01a481c8321034e27d47b6815d0d720d4c6aa877107521d644e287b90f06381c1928a290a7a0f0611186d48643))) (q (q (ReplayFast.packedGroup 6 0x3272010c8c9193a00842084dcf84b617fc100802f1c1d32567a78c6f16ff096c6d640199e9e31bc324825b003232744648e0e80333bec5bf8f4f18de096c00c803303fa0c1411e8c9680333bec5bf8f4f18de096c6d68c9b088200647aa86491886104470747a38b3e00da208cdad1936179c0178d2b03fa328416e84f908221e8c6e786f70d321b2433e8c9705f2325277dcefb1eab09e46494efb9e9e31bc12d80290c92383c0818efa9e9f19247604f4b808206240354f0f801a02aa77dc70f01550afe08f82be9c1f383c5f3826d17e93bde637826d18fd3b2e27c8cc69d8309fc1328c9e9d5f00ac78c4e8d84d609f46374e8784b6199a741c26b193939a666b8efb19a1383e141826b193d37966eb8de504ee097c5f34de59bae324c1358be89baf096c0584da783ca06fa3d0c12f0f41157e0ab855e806f00dc7ce4d919526160c7684d7183e207bc0b08eba9ad73a7429a46bb86da1b0c1a344a582ba1aec1e684a499f314f434786b71d0d1b963728ec099ef04bc27d4cdf8d1e3a7a635c2ab17bb077420445978b2e04b45ee4c61836216124a7c593129d31560a2855c96c700340564b618b2604bc0de4b498b421612532c16103ae2992152c1e70aaa0dbc0a18787033103be15280ee8f2b2ddc3ca43a3969216042b884df0ec2375c1d181210b56027c8048e3c969316042b884df082e029424b4add8bfe0e441808de4959717fc7d6444d8a6a11340d04ab583621bb41ef839693e72ad466f822913e52ad60f9823513e5297610782a91ee510562cf84150929296e51a8d470d0e1612528ca350b091e763ce85ba94530b041e78e0d07220c3c512cde1081105de6d2863b016a095a06cc0d902ed288e0958244920b020405648db920a236a510c043203d129625281c691b7236c470408b8116033a482c6910d2a2412508cbe901b22e0246dc68f11b5230e2d988c2941f058c6b8426f84de3392506c5cd2065282e6998ea49043282c410498982be2622505c68f1e9d28160d189a293e30f441ea82da93c30e1c12149b598aa0bd47ac496f85e633da485c2e519fd24260918d47079e0b62481c01312031f345b148ff83ae3a0a47ec5a30cbe35a20c3c195030e14d247dc1e11f0d23e60b081db14c923a60b2834291cf166c7fe48d7804e053a44dc51f1fb921060a7819e80c3058c0308d7682f3055c1ac8178907b2efc2ee47ff9b12144a3c3c5991b123a6a3bbc0a10152004a2b3c4c11f46159c3df474d8e9a31d413f826504fa32f464b8a7517d51d363bb8c4903722fac017874c8eef00cc3a6c2010b9e17ec65e826d0506325c7978bea8e8f31ac2868bd10922153c76b464789e615e42bd86468e7b1cf462482ed18a11cf617582f5197d016602c805b00aa20f202cc05911351cd612d86648c631484198872e849318c4124472f8426085402685348e1f0034004806e8dcf1b9c6228c3f042e3102373c6e703722f8a373c1b917d2085c5f245ad8b5a0bc417982e118c116b62d682e305ea33e22d6cc5305ca315a2b0c00d001201aa288cfc7050609b45fd44ef88ae1892251c0bd0e6a1dda215c3511ead104e2ab85c50026018422e43a380d2155c2cf84150ec2137c367845d0276171404f8eae862f06747878198857706647468668839b1aec4204137823e13e433e81370e5e1a620d5c1370e7a104a07bc3031a8d035641282a712f5034e00480f6818b0354069831706de03140f182ab07f206ac1c8824d049e0adc0e680a30f9a39a41ca86ed0e3d0ade003800f029e2b2a06ac31706da0dbc06281e300d20aac71c855701aa0adc565819b02be0b5c2e885d50bae1b9c6fb8429053200240e642b780d2078c15580c5062e0dbc06a811b09b2044c0698a7106da38e42ab81231a8e17442ea861f1ebe1184219896f029d06ae03484e30c4e046c71480d581460aec27740d3862e035406281e300d20aac71c84a3014613bc09581ab06da0dbc1a581e307f23a144f280690aae078c38e84e30e36046456880b7085626d480a89e10a7a3cfc4e488e10ac227b42d683c701a506ae0f18317094613bc09582ab00d238e406280d501460db41a583f907463a1415b871d09c6046405b81ab074227c20d5c1ab144a3dac51041ab83561ae447c8f3f11fd0ade50288fb14460adc52844ef80d2155c565819b02be2bfa1d1c1e306da0d2c1fc8e8509de144438c83a31eaa1ae450845118a22284c7aa8a0b14521e1c52e43a394b60e8c51444ef80d2078c38e84e30c4e1c6c08c80b709de0ed46b58a2b03562832277cf550d6e1ae450b83a713f5128e18b836f09de01a40f182ab0236138c089836d01aa128a288c8e711f6240448586bb1ea9128e05b84a3120d13be15581e300d2044c6c8894089474124508444b9b960a82217c121036d0c5e15581e300d235dc0af816315fe044c0b287ff0332031471c84a30012021c044814f08120a6414e82ff03f61d1c18b8d9d0e321bec80840d58a86078c03482ab018a155c06a816302be2bfc2c6811b097a044c05b816502c2054c2d385b90f7e1f043e18d730f7210bc77b8e4b11d2237c73586b91c1e186409584ee885f411c48140d583c601a41558557033603540518033054201a42ab81e30336035400380330556028c00482990c7607360f18069094629c412c40f78112392206ac06903c6) (ReplayFast.packedGroup 6 0x148c28c80e10c3211845378b23088215e4278856b00b22b540828111152a2c9424b84771481042e0708a6f00462bb4112823d160a247c59340e181c2042c56282730529042e070803f01f62abc56a40e1829a2c6c0118aed02162b2c59980e10eea07ce3648b2681c3008c576810b15962ccc0a68b1b005215f42bd857909e213d42b58291052602443828b2b00260bb437b804301c22c145958a951636008c57685790a4a149c2b58b23093a11ec4ed82ff068a2c6418d8a068217008c5768ac50216053458d802315da1db43ba85ff18ad05360118aed005215f42bd84f10ad64014599807f158a05343b68a9b1b5a17ec17c8b2316561c141cc84f90dee3d5c515414d80462bb403f8ac502170a4414a40e19de236bc228849a80ff00a427884f5060a063c0a6402395aa0e046018b1b0046042c20082b08047008c593822f1629008e03f8023158901fe1c0802701b9008e261838118062c6c0118b2508b20b8403940238986091c0f985790a4612f40118b1505320a6c03f8ab1096e038455084ff165d01fe1c080250986300c58d82e11a79008e25e824704b60e0427884551646008c2f682f103ee1d9c6c284c304c601fc14ac1b9152901fe2bc856b004a0a5403f84950159098e25e8b230af2148c2b584b703722a5414a8b2b092a11d4207843d04c5130e2618ad503e6091c1c0810b0531130e26183819a26359c58a8c0316360e046b38b150562359c4da8b149acf08b45374d1394de148c28c823504362c9c58286250c1a410422e42479a260ab41234d13848e300c58d838188022b52170c19315a9091e58a8247045e2c9a123c247042e2c12123c27118062c6c2be857b045a29bc123832f06522c7c1cb8b1907de0b841be891906d2248206dc0d701b6037c0708a9514de2c9401280430701315e59386c91665300e10c8b0504662c9c306864d046229ba4dac11115a925be61482108987040456a40dd81ba2b5213ac45514dd09ce01284f500fe40b2131c4e709862c9206ec4f109ea062c0a4403d81ba00f2130c261050609b46064261984209ac68f425d84ba09cc13d826119d509761318c0304ba305a131c26304ea2fea485cdb315962f12339c5cd0b9e19ca257c5b10a4612bc2c246bf921625ba05ec5c109d901e64da82eb05d20bb462b403d807a01e405e46978d7e1a5a60ec12302912bae5758c1c9a1f06c479046318a6618c2686c1dd1f41034e03f80d299ef14e474f41798a9605e235dc1650d751e1e29f8cf68e7f15343c342e7851a1cfa15fc2e7057d253e29f894e965b00a4802497f852e25fa51bc08f165919be3ea85d3000515263378a36888715242214b5b82ae2d6a58ec5a1163933762b68fbe89fb14f427e4cdb8a963b6a0e6c15d03992cc60da8b308c5b151472c435b86b618b2075c4cf01d52ec60b08fd91d0917863778e64803b178423d8dfd00392ea6019830503f9105e20d84170b4910762cf841c97472ec45d18d67047208dc5d44ba397622e8c686823b1a252ec666d8bb10442088c5e04bb199b62ec41148d2c99b7087c113822517691cde39b8e231ff2087c1138cf08e6f336c39b822b0466343a66dccdd19b608e46704e23842e087471150158b6a161429381ce88cb00240448464952f07fc0fe85cf0012095a0e8ca9703a1019e2ab8067033507460e881af04a113ae24d84eb082e1272808c16d100d402670485331b513ff61e880c71f1104ce0a7801302c61f8a04ac593012a04cc0de4fc7978a0c2c2834fc385fe0c042864b4f825a2d3a74fc12f1d3d35c66b88f889ab735446ad81789f830b041b48d7a9f5b00646554fa3847208cc5c943ed87da3a5a215c12f085523ee0d888fa9f3b0f6454f4f878d1e335267fc1d702c238820efc1df204927f63288a8f147114464fe851092df33fc4b78f7385da33fa77bc5510a0d337e2a18cde9a77154469d4ec19d823bda7b6c57b0aea14d27b1c5a1178918ae3618724817b18ac05e4f559bda2f22740cd770aae3a02243c48701592aee55d83d107aa0f644d0896512ea3a644d44abb9eaa3bea29dc3a112ad05ee29d817b15753d7e1828d4505313d6606d8b649c57050c7154a7d8dc23ad453e8fa49eaf0e9448e4f5587a23d3e1d389749e8f0e9c4bc4efb8e3a269a775c86907422192744c9791cbb0e844ad4e518742255271acf4704aa175c16b485d9bc62172711c2191a591b9634e86e49c2b0de468083469c231afc16783429a77050c2854b97972e34ea700c36d1e0d373e1608e0d0686325e3628e8894530f4c72e47b59ff613742aa84e31ca201a420181a10f6a0662252c369145102ee05d84a4992b3e6c7b147ad8d161eb25d6c3650c9124ee7008f6c81ef1a0c07b4935991a08cc63647f79c2a32ba3c7c5d50d8a0b641a1478d975a384239bcd13045e3432336c32f055119260d3853f1dd518162a2834c8bcf15142c3c1571c69128e0dd820d000e1192250c1310b0d05ee3c6817a849707843f940379f7a00dc0fe41ab835613143fb41ab9276130449a4137890e388a03ec07d0942128c12540bd8c0a128405e866d0f1e1cda08fc4f90bce047c09b864b035510462a88bc4804308a4643401984da3d3c324825b18de006421e8c951936104464b8e0f005e09e4649802103fa0c1462144118c923d3c6378dcf1942096c70788c90d92)) (q (ReplayFast.packedGroup 6 0x1cc4173873107a61c4c6618c9912fe09ac5f6473187a631dc398826519311cc61e98c770e26330c53a827d17d91c4e1e9871304fe31da389c3d30032096c141891517d90c6e10b822318ee0c6c660466d8c1a193433646bb87ae1aea10ec21d126a321a10ec21d1976086463e421d843a089c63a470386ce192234ac9c302ca373a336c1651aee18920b7c16f067d194e7068fe5058205be308816e8c8f1b0c0b683471b2234040e94635828606622fec03f01a2033c0d78a9f0ac117c6399864c8bc719cc6fc86770ce61f8228bc5e50a2e178c39e800b1795145e2f2890901ee174478e82f288a7179428b82f308a60bc228bc5170bcb17c416f85e505d20bb46398acb196917c665787f705c60b946248acb197d179665782eb188d178e39e8b5f05e115ee1c88f75072d0bc62bd8c7505e231222bdc2e905d630fa179c57b05e60bb463a457b997e0ba4640456b8b462c8228cc581036637cc24e416f841e0844361816e8a2f145c39e8dbf00160fc228bc0331b4613fe2e8820289e7059c0b681d320221e3c3ea44c386de01ca24dc1b91865125e0f18063033111ee0b18d6e88ef197c2d18d7888eb11d4118823719e111d6696822d19f511ce2cf8f10810f15f42178d49010e044a077c09701dd11861d4894888b307a4812439b8dda0e6a133c25d19e6347c1338c2088ab2ddc5ad812b02f111060a58c1d061d10f612a8f2704a606d42c244299a9218ba207c25316620952200c65909390fde51c8dbb04890fd61ef8d0e87e30c045af43ef8112033a1d7c4050cd10e7e003842887031734381437d8b46126a195c59f1a290c9e3e687f513ed0c6e2fa861e85ef263c26584cf10390b861ec81dd16990b663538bd0852b14dc17b88a484eb0d9c43f427380f2368c35f4263800e3b3a123c0091d71037606e83a70dda25241da80dc83e7150c3489031168d04c61b081310d2a31a20a6c5f30be22f1206ec0dd0dc61bb41d08976823f002c037410b83c6059428b40dd8dc6256206dc2a7102d01fe371872680b337dc5e2402386d6067a00fc6350bee1bf43314017802e2c540118aed0afa15ec27884f50a4e15ac28c801f00fe00bc085830b05fe0c14599839916360fc402c829716561c1437b814d01b603741ff81a10291037603f802315da042c01780dc80b3008c576801f02160c2c02c410b80fe007c00b8b1500462bb42be857b09e22b1408f810b07e20ebc1cf8b1b05f20c1c1cc8b330dee2cac14b83e7126213e4591410b823e1bd4085802315da01fc00f8017162a13cc278897f165609e437b8919166607ec354411f821601fc00f8017162a008c576857b0ad6091c595827904c62c6c1f8891903f6036c382811f03e62acc306864681b7005c58a84f50472087c11b8b27160a29bc021827315fe2ac406d883a84c7005c58a8247165609e4562802315da007c2be857b0ad60be41838b1907322ccc3828295073a098c0118aed003e091c2b5857b060e1c140858ac509e228ec09782e1112d098e08582471656005c58a8279003e008c57682f9163215ec2be8399060e15ac382891d04ea2c7c0fd8a6f04c62c9c1108b050c1a19b432342958bca008c57684f1057e28ac3bf84f90e62194c59184731de109d61f7837d1435098e537801704762c52123c07f004625fc576410b80462bb403f897f158a008c576801f048e0c04599810b1636098c13a8b2309f215ec278856b0e0a267213ac017162a13c411c823704ea2c9a131cb3300fe008c57686f712fe2caa123cac50216007c27984f1048e1bd46bd424795aa008c5768ac50216007c18885ff16322c6c1f5807f005e0b74100825b07fe2c7c18c837d1b72371a0a6cb19163614942938b1f06860c641be89f8821701fc00f802315da15f42bd84f10ad60be4183836f16320e64599897f16561c1437b8ad507ee2c7c1be8a2b025e224a03fc02315da2a540a6824700fe042a123c14d002e2c5458d8247043e403c582414d94de005c58a814d046e2c6a0a6ca9500462bb40a6801f89ea13cc2bd857d003e0e6416b8397064e0cd408fcb05002e2c5410f8b1a81c313c427a85270a32210200fc4f309ea0b6458c801f152a0384537802315da00bc00b8b151f6208ec59340e180462bb47ad8fdb01c2047c123cb1b002e2c540f9c239164d047e595802315da15ec278856b165a01fc6fb8b330e0a2b1459186f709f2278a00fc02315da042c27884f50bf9005e0118aed0afa15ec27984f5003e005c17c82d905ae0c9c1cb4017803e008c576801705222a5408f814d860a042a08fc02315da005c58c80e10af615f41cc801f05262cac1488a950af215ac6fb8b23093a11ec4df839d06fa27341fa8b1e81c3008c57682e305ca2b145658b32803f008c576801705262c6c0708a6f05222a542bc85250a4e089411e8b05164e178c30685f50c8e007c0928211000e080c08f834305fe042a08fc32b0e262b2433b410b83722b1200bc02315da005c5478ac51a560a5200bcb33002e01660118aed00662ccc5d48201163617d40f9401780462bb45628017164e232414a4017958a008c576810b163636b459184f901c229bc00b84f10a46149c28c86190882118449c805902e6066c200814d152a00bc4bf81fd16560b7417c811f1631053627889390af215ac049809b1482125c08882b280b3) (ReplayFast.packedGroup 6 0x2c9e1608b99067e3654171824f0e661762592c7c710cd2c8e45583b510f92c8601982a0963f0ea445e4461873a11824d6cab913592c6e0b1805d03412a2603080128f2b395418645a9878610ac1a887948a7f16a43fd442b8a7e10aa34ec69d15112c660b683e10d8622cc17d834891671b0c1f088b280ff1b0c1f0807e962b181c7968df880ff01fc38a4b09990632a41148b80960b009438780ac95db003c0af8f1695ab0a6c7b2829c84cf13dc1334a958baa2a52567c3b112cd2b1639987d49563043c24c4a27944e28b2262c4c5113d2a562eb8674896316942584267826a099a1f6c15507da397a065c39d2045032606480cb002529be061805094870f7c6b84a41847639aa51dcf9f053528ae09f84968f6b03143da4a1b800e2d8a4f1c029053105461ae815089d32cd4274458796ee161a2bfc57f0b020e52329c3d306d2194a49dc1dd05561fb2485cc97067d1a561b783cf0d291fb61ea836908111cbe55d84088d030e941d3891c8c63075c3f944db875a246a22cc2eb05ea3c92224c5b70e3d0fde04f8e66867707747fe40ef8f961cec07742499ac62aa2043c1e91ff615342cc8459010e286c485408783d23fec312866908b21c740438403021e0424155866704920cec12ec25d04fe0a0c600433b8c4a0cec13f8c75047a2df219dcbc3047a08cc5ce42a58c96290a12ecc2f04fa3412124c625127a08ae5c48cbb046231f20e2c6250439021e0f48ffb0b32278c22c871d0a9a13c42d780871b123e3408981c50306199c1158ee3124e0da475941838542060c14c422b8c4a199c337825d127a11d45da8bc104562e6a0e2c5990a9a021c6c481e91ff62b3a0c1d03f1b6d021e0f48ffb08b23a6c0438625054a1c6c38e81c50676060c0388043008a362c1248eb6867707a47fd81c50c4a153427885af1d661c220e2c1e91ff6116474d8087054a166433484db0e3a13c42d781c506763504340433b83d23fec22c8e9b010e189433484db0a9a13c42d7830908120cec39b433d8b8e3b8a124c3090e6d07160f48ffb08b23a6c04382a50d4e07147678070838b07a433484db0e3616642e685cf010e1a9c2e88ffb08b23a6c31282a50e3a153427885af04921bcc1e78630810f16640f4871b0cd2136c22c871d0a9a3fec27885af048a2f141fb80350b9e0cf4224872f094a3b9c3f680870b0a11c46a481c48fdb0f54742472f8a9a0cf40f4871b08b23fec1fb85cd0ba2189427885af0d8e1cbc3844449867a15342cc845903d23fec1fb85cd178a091401a8625054a051c00782110e110cf60f4866909b61c6c2cc84591ff60fdc2e685cf0a9a17445e28245006a0a9438e85af030601c42248d8b001a003c36384710fda3e4427884a51dce3f1219dc33b067a24ea50dcdb31f8d1a063408248854b07a47fd8459054a278c4ab49f795763a12279c7f309e5278e1da8efa8cff0aac48d463188121c24318893b066619fa4e6ca370b09242e7cd890b16be21b2291c141026512be2aa81db02c2066a045c04b0a461614257808a937f16d416b82d3146a1a1c63049b585ae16b24cec737174600a46e4479d8a8a1e724a9c95304e23f424a9ccf504ee30124a1c551031e1ffa49fc4f11f1a21e233fc67f0d8d24e60dd9013022524de10a80b3800e003405949358a3a147c30b43998dd20e62495c92b126309941388c92925731c412f8c6e924b2494495825f04f233aa495ccf304da3392492c27104fe2c22490c921183609e46134921850609dc697491f858e1dea48ac6e91e292076041881c916b020c12b4633965a401453d81128997132c68c827119cd132e132825f19d906ae0d58943127e132c49b407d8c6601f2123c247002200242d08f910e52153c78c48a59b621d1a3c6ce2f10f91b5e0d381550f1a2d821e5c3cb119516a62d486d6912f3d9c13b825f183121fe43f822304422dc243fcb690476302a420cb6b180e08a460f426184c2097c13c8277182d20ee008800b0165207601280b28fef13c45a447d7924a24ac4908e6f11691df60078007029d1cc62a887308ecf006464f42679fe2254a12ec25d04cd1cc62d08e93192a3d8a394c5a10a1909be2ee89f484d3049c0db426784ce09a4140826e84d32ff41348c0c8e27002c09387288c473d1431146b38e6614967a28736887f004400580aa85db00247d742e38a4e14941a142bf99a2331c21f8ccc852f17343594249848e16ac7b8407b87a601ec63b8297194a085c117822d04910a5e1e9807b18ee100c65b8233043208c4124ccc11912403c5c2407b87a60a5c66187130e320fac1bd82bf080632dc17182850522326456e8bed00f6331412486f705da36f2171c2bf07a60a5c66187130e32247415786f7198a3ef454785ff15ba0c04100877f0fae38a46608d330aba24f215fc3d308120f4c652871905c60afa18dc3071f790b8e16e82e3198a0b9417a8cb118963c8c09185cd0ba20b5c194831b19110b8e16e8acb1972312c1718cb0857f0f4c652829719861c4c38c83eb06f60afc6628b2d0bfe2e143bf823b19810afe37b83b90f161df44ac830505f2312c15f8cb0852f0f4c398876718ee17ec149829708122fb479181b918951d9e1e9876719821f862f7877f87a6187c6fc86c11e111d9e1e98767080608bc6524767846632da398c91b0e271c641e987131986))))) (q (q (q (ReplayFast.packedGroup 6 0x2df41408b64851318ec1448dc30f7a198c485c5a3099923fe0aa85451d4123e6005802d136912fe31d828d0bf6357a25ac4b51492294c25f8a56899b18ec2668242895712ac51b48a58c76357a450c3cf04a51336374843c8163355c0584043808606241b68197099921ae2fa8dd890a7117c2ac481f800e3c3a403c25b04a91fe6041828b1e651fae1ac887c8fcb00a45af40ab84b602aa3f1cae71c3d1e9e0ff81fd0b9e35723cdc56f1da51e5e2b88f0085ab3bfc16a479387f63b023c8c20f041a173400382008ee70834107800d1bb913264c5881f099226323b2c00d001201c23aec59f02991d562da8d6a8ea741342ab8374899f209426789a08ea319043a5c2871e5d1c360c78cb28dbf17ec149876c8d1b17e476b464b8dda3fa2318c0251a7918b631d8e5b016a0962301cbd917de13e45fb45ab8ba2175c33145a9989231443648c4c857719442a68599057516760a385ab1c3115961da88148ab72a6c0fe8033033114fe7de87f903f9136e1ea8bdc89ab2f1c03b444584b61112263c6fd114912ce0ee87f2895f15447498c95082111a626a846920863452246c18d1dc511e6456864b114111860918fa6888b3b8c7b4903f1b9910ae04f87e302be058c1fb43f3957a25da1f6c1a7140a258a1edc8070f1e08421e0c3cd0e190ec61b6816503ce15541e7890b06850eb61e78408875305043e6439d880a1fca1b2c00512d50d8e097899a86432aec63541ed87a231aa0edc00512f506563e6857a82e714fc73840db8aa23f72065c005129502e61a78ec280ff21ac002c00509b5015e545854f1d161232002c39d03b625d406586c3000a409c1b183210dca036c1b282c11fca2ab41ee83911ce6093c32d828d208a04ac3f581530ee5001600280db02e60fac03f81ed0752015c0df88bc80af0ea41e085dd0f862ddc3df8d9b019602e4361902701b60d940ca81a7073a05541f68e5f0c5a25243a5899b077604ac40b805709e2168478f894d166215744a8836b8fea2d4a0cac3a900fe22f205cc3eb000a036c0b9807f03da02e40df8b1e81730ea41e0807f01b60d94606819480ff032c813839d0172032c00281db07d601fc06d817308c205b41f086c306a10d4e33c829c86a3385471d432181b60a9e34586a519ee266a065c0cb0642076c1b189650bba1f0c5bb86e301b605cc1f583510ef210ac095868b133615ac103c37710f5032e56782070bba1f0c5bb87b90f7e1e046cd901701b6152c35c8d55054e0ec406588cf07ea0ad419142a78d720d4c36a40db888a21c419080db06d6059400283eb14d61c9206dc3630bba1efc6cd875501b62332103c3b1000a268a0adc42f0b09036e0ad80da832b0ea440b85dd0f961e6c7f641938c36292206dc3ad01b50636058859f098d03ae78c82a081b711141b1887101d6081c06d8fe51a0238ea06dc3eb1fca1dac71d86310fe617743e08d73116606340ca81930562246c55a84b3118613c44cd8e4b01b62c1c5398ac703722a64145821b15e1081e71d83db02c216d410382c106d636541718ac51c1903ae1b1887103b623fc41283eb11fe00145219027016e259448d85dd0f861ee42a18f990d1623f4153898f1f9603aa1e2c14d0c3d0f061d4800512a90d8e00289a083b700147ff41c39d8625520e0cbd31b65056e00287071ffd05662cf87a681db07cc42940d58ea606f2002c47907d603b40028da713362ec41e28bad10e1001641280ed176211e41f5899b06c6035400240ed976223342228159075203b4257895681db20940ac8e7d204e23e423c899b07d60ac40dd82a71cfa25941a988f9016e1d941dd81db0b3a14f42aa85c3097a363c1f98c830f2e1ce411480ec82b31114438902708f2266c1d481590cf6255a0acc3c112c902e633d8974812b111c3044005878a069c3f28d8d161e0fcc0ac815b0d1a1a4c3c88793139e07040e1874f1d6a180c05c80950dbe00121e1d02102310f061b2853d0d6e0f0c2d48edf02ae1d0415e87810fe20f04794447988f2409c7038320891b39d45ad447990e20d945d88a23119a0e744ba848d176221c4190902708f2051409585990a9a1a945e28d690cf63c644b2875d0abe1d443fe89231f9615942ad81bc891b0e748138321091a25d25d8d0270e2e26a2246c1b10919075e0eb8bb0890f00c4243427b8b0209ea323c3e10c8d10062d1840096eb0d2c7b94a2b86de28aa5a3c30119711e1e2c98786942315445a34137806204da4c4c54b1ab511362ab844c8e9b14b44c4457984b61d3213dc57919b9007613d801c8da70d6436949f380a627ca3dac1e90f69037e5ba8a1101be3d6260bc5990a9a0a8414d808316152e9e2e284628d3f1bbc34f4a238a96069c75f83c50d16288c5d34c0d9fde22f2011c165004530161da8946891b1ba427885af0d4a22742468a389807051420e4bfd827635d24c1c5b10d8a260a5a4c46716912d8e3508d6896b7195c44e4b4d905e0e8441b4b49897e3aa25a3c14108390e6e3e68013049a0e6a599c3911eee0e5a3e2c3a111bd13061da88bc8967012c25983ee894f13043e284a6965f106c2854b2da03621ca595c4f1207e37ba3e2c7c50b791fe674987f88833106428549b9874226e21a8c3511ef9121624282a094cb37b433144af8ee2299406181e502c21ebc70f8013027e12ba3cac795061d) (q (ReplayFast.packedGroup 6 0x5b41f086c31da20d4405f807b04f700144b8415980f601fa05fc001019601ee02b80bf058601ec38c81dd04f638240a98f3480f70004161805707b20dd405f81dd02ce1c6406e85b50b6e378c3df87c30f521ee45bb815903624024704833b1f1201ec722866b0a42054c29380b71a1a0b4c19182e115560d644c4841b096a13941b2844313a50b864d784a713610b4e4cd814b19ee04bc74b8c41063a30da0acc0010586015c1ec837503ba059c169815905c2031c2c081af03a614c425d8679138e22241c1415982b20b0c00081dd00ae0f640b382d3017e378c3e083750a8a1c641a9834f138e276444481a90dba2b6c2b3434f86ea16342d389c913b60d3c0d48467195e32dc56d83850f6d05660008057017e378c3e18b770f8235cc161871913d22594712877902f20564686435386a627721b2c4a7095210b44e84353874e2702191c59f0c7a1ef47c842c7898a228a103c7c316ee0d344af405783b602fc00082c300ae3a246f187c316ee151410383a1069a257205fc001058602fc02bc1dd03620f447c2857b08ca015c1ba8c6a8587077400087f3056b14ec4ba427b9bc61f0c5bb8545069a0e842cb89f8840f251c2f58948839f22c41da8882819f21941da8872817f000477540579c6a15ea000c00106a624642378917054e23f402b899b019e02fa02bc69d07be06c437485b500ad033e09787c8817f0d4c000867b12c9015e3fb8b5b04f61b043388da880733a742108f1a80030b1c002896b0072015c37189171bc61f0c5bb800108de0b1c3c0899b0d4a15ac05f81790256081a05fc00112c9015e48b8de30f861ee400082c700ae1ae41ac877915561a2c1bb832280af00141d38a00807300041638039000a073c51f4039858e00042c68005110e1f3c44c4001858e0d9448c83e102da1b0c1a986e30e2a1b9423782c70b6a16dc48b8de3054e1f042b58d730002266c01c878703e2102c5408a9303a61d8c382857d1efe196c32b8f1b0c0e183c0678535007e214a000c35308de1b8c2b583e10d861c540b686e5058e16d42db8005113a196c02b8b5b1e361dbc27286110c0e22cc58c834905f21ca415a8eaf13e6000201cc9171bc61f046b9874f06a6246415383e102da1b0c371871503521b9423782c70b1a266c0978b610f0e024c20580390cae39cc05f403987c205b436185b70c22183c4598b1906920d2c17c82c30f3a014c01c8a6f0fb50d4e163903681d736cc07541cf800a17ac4af40bf839e075438a80bf01fe0d4a48cc2c70a8d1e066f187c316ee001476f895e88df1e0423782c7122e1ba433d81b10b6a378c3e18b770a8e2ad479387f7140a266a48bc2c700fd1e0600282c712320e944b5446f858e00144be82c7000a40d2191cde30f862ddc3df87810a8a3df42378322901736b47e148099552014c555861910122e8c2028b08901329045544681876e245a33fc3a7103511be0958b58858f16fc38c89a70b7e3d3c0d88aad12ca0b1c4388de30f862ddc2f342c78b7e1a040d88aad12ca0fd437683d91c8a11bc404882502ae2ad4126824f04b60fd416383d90e320774635867f067640247048f8906960be46c18521008e3a7474b85cd15fe266c1508c030cc1202612d83d910120774635867f10163432237c5bf0d020f6449d846e8d03281c3408369069616fc438896502ae15146f187c30f722ddc0be8053104a096c4b283d903ba19fc2518aab1a1a07e45c746818d0225d2503c5bf07b2273c6358824939f0edc48d493b83ba2092453c6a7028a0c52405c2f905f6028c37346818b7e1c64340446fa01211bc55a4805900a0e9c40545bf8b6e16fa43fc4f7114d1cc60ee89ce8c631a8450340f181e218c2389ce070e611a36248868c826704cc0a3451785ba145a336c0110e2514662b885188b1313d457645298cda0492253c589094d022e294808a908321fc420445385ba114a2dfc71f10e224ec2df8a23127616d40b688251bc61f0c5bb858d0e8a3cdc4c2812f00ae266a511c93b148616fe4b28de30f862ddc41285bf02f23b7c5118984948719ec48d83a512e924ee6f187c316ee1634521893b12ca295c0bc8edf0256266c31487451499295e49d89651bc61f0c5bb87b90bd624ec4b282ab03ba2aec4ba8e8515562aa450481f91f65290e0ee8de30f862ddc3dc8a57128a290c4b28aab155235440bc8edf06b21864029868b0256266c2bc872908060fe46d684a30e11290e0ee83691485295e6f187c316ee1ee453589650bd6077455d897515562aa40d886e914ae1864029823b072a100c17c892294d707741b48a579486246a02bc4f10dca015a529c4031951290e1b38578944704ac314899a90d30e944344a09837608340b58eba940f10843944a059dbe2592501c12f10b1226e067804911360d1a4e7c3d514563a124dacc5d1a6213e469b47db8fb6004c05f81f10ec5261e77c89869317280c5048b49140d25ee0ec864692a305142a78b2e82b304ac3458159133510662a78418929f253c4cd40b98d7202e2206c40d1495252e133888918d10d3e7a0834e857715542cc814305b20aea445c5551e0d0d3e440834f1115107e054841e82f7016c0bd4923970232a411a8c7081c732945f680e3170911be6d08f8886d711bc1b547bd9e2619d2072cccf195a03945c640219706008465d42819716) (ReplayFast.packedGroup 6 0x35cc1718e7712c90a9e7a789a683af0e9c46040d9933614e40ac81d71a9a03641bb88651336353429c815901b221cc2c6899b0a7205642db80c901ae07ac6a680d90f8235cc15387c30f721a3c73f886686ef266c29c815903ae353406c8873133614e40ac8d4d01b2406a103c58d1cde39dc44240d98f862ddc3e0874f0f7e366c0d3812f02aa3a8c06c8b6083af081c06488bd133614e42c681590b761f046b985b70192035c0f582a703ae16344cd8539019216ec3e08d731c4a213a103c0c9040e23021b9c5a30f310d961da882682b3266c4c0815912ad0d6e3568a5f0c4a380c66a4327814602741938afe86a7256c195cab9128d05660ac882486170a9c0f582e386de0b041e789c31c1a2dec79c8b9902ca0b8c3ca87330e3e12fc3268d690616008a153c2c1079e0da47068b99144a1e520acc32b02b2266c6a687c30f720a9c4b286b913520d5c38c8929134d0d4615589ce854f16dc1e783690646194c38f88af054e394a1a6c90f10ae1c6474a890c865705640b0832b133614e455c896483af03240eb432b8e0e16dc1e7836906461c7c72982a710e10c8e0f1869485c3259473b884a856b259473b89a88547238405c88ea835b2b2c3f2819882b306b438c899b02b20a8c15a83b512910ad64c089c8854706b438c81590546206c4cd8d4d0f861ee429c82b512ee40ac4b242b583c616dc81782ab0d0228c2151c1ad0e32266c0ac8d4d0f8235cc4488e2514610a4e1d083a713d109ee06488bc82b305640d64207874e233a0f8c3a710e5075e50188590f9223aa0d6c1ad12e906be09f8e6f1cb906b60b08e6f1351067637d817682c30324466413f81921f1206dc65d1d8e107a064c00103b500ae0008546804328ec1504001833a00840158001027e075c0f8899b03b205847ce857116261c642a883d903a606bc0d6857d14e216d42db80db0192004c1a585fd009614d435a86c1078a081c7a68a30840f12f42318a2683e302e44b241d7833a000453889c7027e067400081d902c200841ec81d3016e1c64538836f1c56266c518836f08120a8c41b900b19be1f2c09581b90e763b840cc413f833a000401083d9027e07c405c81d7133507c6538807f138d067601081598e320e9c4d3413f80562592077c58d09a203bc2a0409792b626ac0f9896880430084000836f14e20ad2010cabb005600040ec81610b6a2a7c0b381d30ec615f4010803f012e128c10e80290025025e0ce86248043008400081d902c2059c01581a1033235dc2a88625029e00cc251821c804300040ec816103a61d8c0b3813f01ae00ac5388021007e05640138012804300040ec802b02c21024251813f1c56266c6a687c10e9e16dc38f8a9f034a16340cc8d77025618943e981bd0d16025c739821d00420a4c497419d888e1824226413f800204fc0748a71169903a600080e903e2100c0f882ab033907c62db8001027e00ac22481f1018a189455d80c783b2058454f816703a6128c2b885810186031c13d870883e300040ec802b027e0b8422483f9153e059c0f885710afa081a0f8c1d9153e128c0f8870885c305843d78cff033218945d1820d0587001c007813284f737dc57f811b1f021392103c1610b6a18944a085570c4a111c7a283c50d8e3e9c7ae811a83e3160c2b88fbd1f521c120cec13f000207640cc823f005605840d0855119fe18940f8814f001e06720f8c007033b083410e413f827e1634000802b03b205841b78e2b1336212c538883712ca14e47054159833a155c037800b00522b3209fc001145607644fb407f945601fa07ecacb1bee00cc7d540e99576022e031807f83b23a1202bc67f104d00ae000802b06da25ea015c00100560f54538836d03b2059c80881610f1e1f540e9402b8b6e000438f805700fe07640b083d50ec6074c5b787ed027e00aa03fc05703b22dbc0b083d50ec6074c0b3836d0192226a015c58106da067456f81990a3a155c1a38b43007e400c44d806f055e03f4015847680af07641ea836d0e6213ca000c00500020cac03f8de300ae151410340578b6e015c00081f10fe609ec195407f80fe0006438800101161c642a28de30f862ddc1a680e912ce0ed400040e981160b847f287f3064638ea000c8710002378c07481590f862ddc16140e985c206c4000808b0e320374438805702da3f9436187f31c76101405b88b3156a2eec41789590f961cec3e08d731c4a266c03d8b5313b203a44ea4323880a3404459408b90e2378c3e18b770a8a0c8c1a6808b12c90c8e4388de30f862ddc3dc844900020c8c76f8aab133616842af854f1c050c8e0458001128d022e19588711bc604b404587c316ee0542045c44905c20cac1a883d503621ba41cb824f10e20e541678e3b02da015c2da858d06a6266c2d0832301161b143e88745107d0d4e6f187c11ae612821a8c44905c20f540d886e9072e38ec04487f3065600042da8f2704aa1e9c3fb8b290296101403c434f8b4218c42ae841d0bb2189449a432b8002255a191c5a10cae2d8c2ec431d874a2522170c00105690b4e126857a8587179c4a3415980ae000440b40bf876a205a03dc4f10655015e05f807b0002015c06e858d000a0b0c1ad837302b204b46f183a11e763df43ce87c302a627bc0298e0903620f7c7a48e451d76186407f8ba2858701ec000805701ba))) (q (q (ReplayFast.packedGroup 6 0x17345e98aff094107ce0f9836906da159c2b7c857120e24342cb88de8acf07cc1b4836d118a21c4755895683e707cc4b24547880a294a0f9c54706de255c4d381f31341152642b8157120e204c55b8de28a8f23341ba8541934e102c4d0453b8a9e129a29cca131a8514561da89a28a030ed445544f3819203b42a280c90b1a16ec3e187b901da04b479d8f7d0a2a336c47540ed81da2162268cc5103722fda254c6eb0d0a0e342a444a79f261dec7c844a39616060a23dc59f1c523e3c5e5824d001602b401085f7094111de6fb8acb16be141c0058bcb1c5111be2a8859f1c52108428581411a8e308c010442188de108401884a088df02b401085f9094110de2a88df70822142c714814109fe351a1f8cf8f0aa210445e88df7006a3b5414c83f105350e6e0ac82850b6e0c2e2a884f106150cde053828b1f1e21b214ac2cf1cf10a1615384490dda0f4c2058159019216dc14a81eb1c6208ac131859d0066009c142846f10e10a162db80c903d63f94800821d15660bcc7f285b7019207ac550839a84571bb41e982e10456297410e8467050908ae2d986c31fca05bc21b8f131a82119c33a82f1043a0cdc8018b53045510de278873d050a087419b80772006153c115ce0304550a166fb828506d73e3c28642958892102c1558295094e0a9c1e986ed14ba102c0ac82e106d61cdc3f28ba286d721c43768a5d0b1a0ed47c587c30f722ddc23d8736852b0564153840b08920f4c15584090b6e1b0c7f2816f059e129c2518f131a822cf47ca86750542028c083832706d610dc2b682951fea1f0c3dc8b77076a11dc43244a782560b641da8275162d128e1538159081611241e98fe502de0b34155840905c20b642c683b51f161f0c3dc8b7708f611dc2a78419094511ee6fb850b0a9e11de71b894c87370e6c4328055102d119e1428adc85b30ed4432402386de050c2a882c11e72008c18682d90ed907063b881430aa234e418a83110ade07e40e0847b1205102e4e78041054e112480587c30f72150c0ac814307a61bb43b8836f08163be473f89850d1611ec4a8890288170564205896485c318943bf85cd08cd0106438854508ee0d2c020841d034e0a9c2c6858b1f160f8c1dd87c30f722ddc170805508061bb452e880910310b862c683e30a8a0154170447790e216dc064804103d61074237c1a708de1514153858d0b6e1c7c7c586ed14ba1f0c3dc836707c6321c02a82291cd62062237c3bb0b150fc6248890487372e3437b8b8a808310740d382a707e201041cd858d0696014c1f18870885b332c6458223194d0e6e4e782a7083a01040ac82ab085a110c376891f08de29743128709060a0c1c17c81f91c522f4428e85210a6e0e6c02880b71d4205744b2446f803613c42a78eb3055616dc202871f1c7211bc3848305060e0be4714886c88df153c3bf85cd029a119c17d8e28885b0a9c20e80410b6e23fc21680b70c4a0aac202871f02261bb452e80a70e120be454e8390885b05641a582a70b6e23fc58b812b0859119e3bf849f083110b605b801b09e2153c75982ab080a1c7c08c81130dda1364051809d123e004c56985331e122c5421683070e1110b65e88e2905f21c221f1c54502aa0f8c7c54041883a069c153804107e30eec1e9846686a33c9c6cf84ba80830d44153841d08921bb452e8159008211bc1f88ba30e6e1d943b685cf04aa3e3c405839087e31bb452e854f1746017c03287cd072a1cdc1f8842c88df0564312877f0a9e173c2fa814d0bde3e3c12a8083058f3b8c48d40418b6e0a9c718841d08921bb452e85b302b213c42c6846f058e0e442bf8395049e11dc5d1873700a60434080802900e207ec1738e17086e01040228797096a14d42de8a1d0a6e1f0c5bb84a9098911de71486ed123e297462a8ba300be0e6a163c6ed14ba11dc29b8ff50f862ddc253854f0a6e1bb452e87370dda297427882ff03f213cc2cf8ba300a6043423484a9058e1342279c5b710da15b45d18053021a01c421b84b50952134650e84c58c36227a254c15506ce05f223bc6ed14ba11dc253cb470e6d128e3b084a10146041c04e85c50202118a250c2990542093c33044778dda297423b873703830bfc0e0850a88ef1bb448f8bcf12a211dc18a84a10202017c14c824d1c7912862508107013a2e9a250c299030609342808fe288ef25445e786ed123e297417f886d1f1e0934009805f174511be376891f0c4a1dfc2a781fb114e05342f985ef1f1e0a8412681070202171422e44678b16110a226c0751c79110e5928874885b0bfc772413d9732093c12682c10d3e107c186830f028a04f43538dea883f2e641268b7b03f207ec3fa8b26883b0a9c2db841b8ca61c7a205c1430aa2008c0b284f10b661b0c35d8d7f0e6608421f0c0c91ec10f7e30d8a1e8617058438f4207840e225215ac3b510ed05862d981650d761b0c03b4159933614e42c685bb0f8235cc0ac8e4b12ad056606c83df0e32056406b899b0a7203242c685b70b761f046b9830b056a05821efc97502c2036473783858e3226a21c1ca7d11750dde430886285cb23544698e0b11c5047e007811e839b0b940e640d9933626044ab80d9134d0b8e4b38e771355036615380d905c61dac4b2899b0a7216342dd87c30f7240aa171c9a901b20a9c0b0899b0b6e163429c85bb0f82) (ReplayFast.packedGroup 6 0x63c2238708826b16842a882a10e0a2c2c07b8d870ec2047c57d40cf80721c7438c80cd869601b64cd81591426070a033c80112c900e620189a700ce29c401c824b07a207841ba8de902d614847c28a0900da2bfc6e28e8503f20a846e58709004e1b9a036c03900ce07846f480cf02a60d2c0368599026901b6067803900ce29c41e881e111f6092c5048de90a4205ac1ba806d02a606c41a580cd026b2a1c4cd40cf80ce29c443840cd8b5e10dc5958c1680db239c26e83ef00da0e4417d813680cf033401c80670e36021c4cd834b019e0da409a8151025e164c35b8a5f1c7d05464f6892d122104d63d0899a819f00e403380871336033438d834b019e26ac46781690c91033e72080cf17ae23b2067c155150d033601c8067010e266c38d8593069603341b4836d039e0b64440887f026a1adc71f40cd8072019c0f48087019a213c1b780c50d5a236c47b862519a9033601c80670e36021c4cd80cd019e0dbc43940cf8696285c7618958819b00e4033871b010e266c066836f0885033601c81e9010e0dd435680c50c4a0ed47018f8680cf019c06680cf02a2233c03380cd019e05441b484c082a30da401c818912b2069c09681510e821d0c6cd874f1d4616544cb8991125a134c1d7899a83130da40c1c3b512ad033e067806681c7159440740cf904e0da405f40cd80ce0da41b680ce813321441da885880cf1014033406f919a3f2c36b406787f2019a035c0cd1a8a037a033c40300ce0dbc01c806f05f60c147148391049a01ac04c8709041e08341098613185201346c540998c4a13746a2844a80d70c141b780390986009c26e855300d6128c614406f80de00e4033836f0132083c10681bb0426184c0268d8b1336038c17c83910516037c41240e3841e083402682130c26362c14b80070b9a06ec09280e301be286c26e84270459038e401812f042e30fa04cc06f0072019c09b80990a9a0914328843705fa10841268390813300e4033806f026e1c6c1b7834b1336060c17c8ef107220a2c0c480e301be034426b86251082026448788f70329026604c8993079a06e435b8f3f12cd0626401812f188a2de41108c4083072e3c3848dcb0542024c41281830312065635b853d0daa1fbc2ed884f025e3cda0c4c85b12221b4c47641838dae110c439413789ba166c3128709060e0be40fc81fb048a15fc1c88427051a0a2c24e406f8072019c1b784c30ac213742a9806f086e060a037c06706de00e4261899b0ac213747bd806f060e3bc47e5860280df158426e8f7b20261b9a033c403026e00e41ba806f03120654033877d0546351406f8365102d06561ba818f00cd062609b855504ce060e2cc84a2826f06d4050406780de00e41ba85550b5e019c5778eb30312099c2cc83af0ca2060c09b870883130dd401c855500ce066c0b182a300de1c6c0c480df08ed06261ba85550336057c0b185af15de3acc0c486250e120a2c01781948547034c066418986ea15542d78aef1d662b640c4802f0ea5062635687091b96111c01088f912b622f44a387c712b1019e037803900ce0ebc39f84510ca1019e1ba818900de00e438d85550b5e1ab4033870f160a0d6c08f82a30052080c00985cd0ba2011436382d7141e3db42be839485470a842d68c2305ad019e4cd8375031201bc01c82b700ce1f340508f7b0026392427a8ae7071e0b4c7a8856d1ada255c1da81350546265c24d8bd888ef1ab423b42d38b5e2b0c4e640a180220b4a037c03909ba18942cd83750aaa239c38d85af00de06140c780a10e12083c10682130c26362c3be40a186ea03f479185cd0ba21b1c2c4406f80720dd42aa859b0b8602840378267090a1942037c0a100720dd42aa88e701a21ab403780df08ef2084268406f8d5a00e41ba85550b36170c26e85af06b601bc4f18e4880df01bc2bf85ad1bee0a3424e406f871e0e3451a858508fa0a84014806f0406003c2e882d6814300e41ba85550152028423b8a7f033511de01c83750aaa166c2e184dd0142121c32886ad091611fc05485af00de003c1ad847707220a6c27f82d688ef0a2c2d6838f071a2942237c20f041a175400782d688b7069c0d18c048817181445f43ed91960fb44d2403980721c7a171c58d08160b8a1a9c82d076a211a04bc5dd0f861ee42c6854305c60d4c35b809686a7150c36886910a860d4a21bc305060e0be47148bd0882f139425a842c873b009c2ce434d80ca017c3fa8013059a0d22133c55108ee10da0f9c00d0012240206dc4a308f611ba01cc1f307ea0e74538837505f20bec1e981b10dda391420180390b6610146f48f892012149c25880db014e1b9a06dc1f3036210146f48527201200e437685b307a63e24258816b0a6214846f883f5073a29c41ba82f905f639142018ab507de345425680db0e1214c429084c31e96105c22d40db956a09343bf80db0ea908b663c8217924608bc1168b8883e700e41a683d30dda00e40f9836d14ba100c20286ad04ce1dfc2fa81591f9232b4640821719210d364cd836906de1c1c4b28541069a241a133c6ad14be33545a28cac83e710140a586ad1336297c1338c5080730f4c37681f314e20fd455a824d073a0dd448f82c905fa0bec17c84a1080a0f4c6f48f89201214840b5850b00720fba250cab5049e0774155833b1bd2402433a852102d6)) (q (ReplayFast.packedGroup 6 0x22ba025c1f30c4a127c305901d0d2e012c3fa89950fa101be4cd815900dd01d600a804d0966006c15580390cbe0ef405384050c660a82037c86f1c5e232a026c00f06ea006c17e80390d4a0c1c184801505561ba41fc84050e3a0e540d8804d20260494023c923042e2df411d8c7c801f0fe401c871d06da0dbc38c800f04ce0332007c01b007200540f182ab0dfa1bfc1b6871d018a0dbc38c82a1014e01bc154820d0376084c237800f008e0f0a037c62506da0dbc38489430199006e1fc8405003501b625b84b9086a1caa00dc01b0bc20db41b48015096600e4155871d0dd215ac036833106520ccc7148391072a35a4127828f051a15f42bb81b30cb60f942ec80770416240c032855900de3d0c09b406f804e3abc286406580ca044c08d84d914f501b600d836d06d200e400a82ab0dd215ac03685a1094e35a428f85210a9e0d2431282cd00de051c019839d0e1101be436806f0a1901b600d836d06d2005401c82ab0e3a0d2c4cd814b02b222a40978c41188a088c3f489548097017c03281f30fea0d3448187cd065a04a200dc015055600e4374856b0096247c00d81b106763e241cb8395146e030c17c901515fe1c04150401b80721ba40258015055601b42d0889d00ea24e400d40758e8e0a3c17d8390803700e402586e900da227432d85a109ee0dbc00d82dd002a0aac38e81f30ad61c6437a837b04b601d41c8828f051a0c4c095807b00a602543128df50e1a14dc01f8117097a0d2c1f580ad019e284c642817507720af43c587f10fbe1b5436885df0cfa1a62067c58d0f3902b61a5886f111a163426288c6812b017c71e407b89e2044c08d87090c4a111c30484ef089901d62d082f905f618a4286862500df3abc384406d80721ba4025891f06de006c00a82ab0e3a15ac38c806d1c520e441ca8d690afa0a3c146893906260524614802702e2046c3848625088e3ab2036c36f13360be417d804d041e404c092820d0b9a01b2026c99b06960564373809310de1b5c465404b80720054155871d0e320dd406280310199011e2bf8a3c80631ba42b585a1082214246b4868d004300d40754015880600e438e83f9008e005417e80390d4a1a2c1b4836f0dd21c641ca81b113360d2c0ac886f025e14e4465401587f200e4374856b008e0da41b7802103620e5400a80311139005602380390dd200840d8839505f20bec1b48a09080a266c37481b1072e15ac37a837b002a0a3c373401585ba096c1f58014804300e437481f30ad6011c1b4836f00361c640f58021113a00c42bf8391051a0a3c1898e3d0096083c1549013024a06ec0268613166a13a410b8e57096a31ea025c4f115e6153c2198f6300963d4404a807480972bcc0f5804b01be11447ea8eef096e01ae26784c880972064411882910022032018c5a105f60be4314850d0e8e2bcc6ed80ea8043266c023836f03d600e4374856b05ba1bd41bd825b07d6012c6b48e2905f60be400ac2a1004200c400a8c7907721e2c6d581f70d2617b4664404b8072011c1b781eb13361ba448f81f30ad60da400d82dd0dea0dec12d83eb0cb601ac1c883971ebe0b2417c857d0096195c50d83e71ef602b4106817118f21c2400a8af307723d1422b878b1b5605640fb88230d260392035c0390cb6011c1b781eb0dd2247c0f9856b06d20a34147804b029230a4013806b02b2208a025c99b03d6012c8098125041a01b61cf822c809707ac3734047880601b401c86fd15aa093c38c8047080a1fcc38e836d0dfe1a2c37483cf03e60d2c03d804b162201bc350869b0bb21b1406783310652381480e86150afe0e5427484bb0aee1f4403984b51996329c11d8b86819f033c7b28acb0052037c2ae862509da10b417b8822819f0a84579854f161501be4cd815900de26342c7886e80f701b401c86fd15aa093c38c8047080a1fcc37f871d079e0db437480cf0d421a6c2ec807b06521c2c7028615041615fc1ca84bb0f9a02a4275407b8d362b5412786a10bb21b1437481f300f60e541a481b30a421fd47cd80d080f71a6c56a824f0dd20b341c6807b0cee03448028acb069d03461508af30152051c3b0406f8f1a2372036c047080a1fcc0688b1100721ba42b583cf03e602b472482a300921c741b6806f0b4201b46b4406f808e0db43f9834b1336056403788a881a300e402384050e3a0db42f086e9079e034c7148391072a35a4068828d0aee3b7432b833107ca18547a181350fa201cc09bce03042e31f209ac15913c9034e01c871d008e0db420283cf065203442d080ce81a31ba42b58d6900da0e5c2c080cf094e14742a7862509da12dc20b40cf82b22682036c28d051e2bcc29d814b0dcd011e2018046809740140104047808e29c41ba404780da034c0dd8039054603447a8804b008e16c438c83f90e3a0dd406684f10aa2099c29a8095812a1c22036c3f900721ba438c834b06ea1c74067839116661a0c1f8806c819f00e43748135072a15f42bb8375019e154475981b3049e101409b85510dd2196c32f86fd0a123d8c0c2818f028236ec5698902826f00e438c83750e3a1ba41ca857d0aee154475989a904ce06cc7148e7305421a2c350869b1f1a1764481874d087201440c781371e7a255209bc34b0a863c9441e87ee826b11bc1ba80390dd207cc20280cf04ce04d437e85091c3a) (ReplayFast.packedGroup 6 0x2592013cb831a7a03c40138beb0372312200ac00f007200544388355104a01545c180730ac213747bd8fcb17d5017e43a87c7109d01661428872802b00544d389650072268400782850a9101363d2897880730a9c007803909e2154402681651cf62ff47168f0702c21c7c2d78599012a03f42f8821c809b01d401c855109e2003c38f85af012a3acc02683fd00be0872026c5990aa2013439b81ad00b101362a88143057601343b08316812b16643348551088e1894785844f029a18d43558bc480eb00e400783d30dda019452e840900be0874170862502760504544405f88ce016e0e0826680a71d743bf4039801e00e434a80530e3e222c1d88a85059a235a029c6951fca1aec80190010efa066201cc05300b600e44cd800f00ea017c00780950142022c4b383571c8502861e68964812b264c4b28357205220a2045ccf900f70d5c4b24075933610241dd83d3034e01d44b281a3134d01d60d3853d13561a3c4b48e7f0ebe3a4202dc99b001e016c02f83fd12ca0d5c65b83cd1351017e4cd8039001e1c6c06c89630d720d5c5f589a303723cfa02dca71081238c41dd83d309ba1554473853d1352069c02d805f0256022c0a98a46807300e4029ca711199011637687cd072d00e6022800f00720a4450d820d00a6024c4cd8065001e0ff40da81f301421b6403a81a70782259203ac9ab00f604ac6c9821c80cb0f4c37681f280a735147bd8198808b00e41488287001e02a402284dd0aaa0ff431283170722048c3bb81630342404c10e40458e3e00e41488287001e0f4c3768a5d072e06cc3bb8061038900e6007840907a60eec4cd8a710072286c1068053121e233c29e8cf9008a00fa029c0650072266c03a800f143608345388ee900a602540cc8d450e9202b63128ba2812b2c143a48f7a80a7003c20483bb0126014c09587a5132e164c0d3896702ba1d5c0e34053801e102450d820d14e23ba41dd80930332291c02981530116069c4cb81c70eb61ce441380e7186a087c61c408b834e1adc36d839280f7069c2c987b11c2501d6007840907a626a2032c00f1c6101161138239190500fe35b868f0d9a386a01cc00f08120f4c1dd899b14e238c426e85550c4a00e40d08ba302c6083201cc09309ba155447380a9062e04ac31285af1682047c80f8fa7008a1cdc01f81a50afa283c35a803900bf1e9429e88cf00b7292c4b28a590176212201fc12b0cee189404981fb05fe0a2c6be86170d6a00e43d289a6807326ac2c8868f09fa384c47b87b3034e035200dc88f10aa150c103400f8072006c043899b001e016c38e805f025e0da41b781e905560d2c38d8065074e00fc4b2815714aa05ec525403f89c2029c08b811b007e1c3403881f903761b9a032c1e9010e189c26e856d00ea25941d3806514a901d627185e31e0901961d381a914c62964370817280bf0dbc0f8405b801e006c38e8292801f00e400d80871336016c38e836906de003c1a5889112ca04bc7b58a3080b700e400d80871336003c1a5805b0e361c74043805f1462266c1da8e411395016e0f48087001e031438e86250d5a28c41ef8f868037019402d8039003601ec04580751ca20da450981dd05560d2c04a88a912ca055c1e483bf1ce21ff43c18325157633bc0fc8e84812b019402d89a481170dbc1b68abb011501ee032805b00f6241c0078a2d14c22af4437407b80ca0dbc728807580f6019601c805b00ca035c074800f00ea0da40d780ac80eb01d44b2858d0f9e243c32788ae80eb16345198fa50f7e366c4778d4b12c9019606b80e9001e0d2c1b7836d018a01944b287c5100201d2032c54307be01945198ab911dd01964fd806511c9022e06286250556022c063406f92c60f1c465405f856a224a01cc01b0e3a01bc1b4836f0036003c1a58719012a030c02f80cf019a152c01c8962819b0da406640cf908a0324737881280bf017c5168055019216341f188ee80bf017c2df883481870dbc44888a9019239bc42b4095803601bc38c836f069622bc425805514c203242c683e3121d01ee007897280df006c38e800f00f601bc02d800f019e397406880c3012a0e84025887c81a316343c4813e819f28b4056c89111de3aac4e3406f80b6006c007871d06da01bc03dc0c91ca203244b9406f80de01ec05680c3019b3a644b240c387422372056c6e1035239bc1e083a1136502561d0882c80f7243c4dc80759ede27aa037ca3311de019c516406580ca1adc28786d50a8627d40e689c480cb1f9c3f78ebd177e09ba02fc835107220cc400881080b71c6400d4039807239c2026c1f9001215342cc8c030945012e76c815516ad00e62c387fc8037003c153401581922682007c0390e3a006c01c834b0e320054345800f009a12cc1b4807500de1a8434d85a1079e0aac37484050dfa2b5403d804b1eca40140148f9b00ca044c08d851b0a6e02dc255886f0fee0694524890700b63592025c07b15aa093c345834b0542028c2ce804b10de232c0aa804700a60c9c02f87ff0a6e05f415e87f11e4a298203dc68b0696163403d8f65200a00a47cd80650226046c29b80b7097a16e43e187b9012a23fc47b850e812b215c7648ea080f72b54127868b06960a84051859d009601ec2a28de3008e1f0c02987b916ee3b240be407b808e17743e187b9064e017c3ff85371e4a)))) (q (q (ReplayFast.packedGroup 6 0x2764008eab10cd012e00a800f0096078c2294091836a09341cc4059803a016438c80c9121e3aac43a408b8b1a2d3c4574059803a05642d082dd002a0aac00781e3018a024402c809d0042104437e808a813b154400a800f092e144a02cc5510146144c09d80588123005415585a1014e197c045c0970541016604e81328083005400782ab03c6010202ac5a10dd20ffc253404d8e320072025c01503c6003c15583ad0a2e1022020c0a70cbe23f40d682a0807f1fac4d940298b3e104200ec015001e0c8401480150556003c01f81e9010e10244cd83bb003a0f3c026804b00820e9c3d2812f112101060208874809b0054155800f007e07a4204801d079e021c4cd85930a7a0eec01480c5149e2a14095804d121a298c5188b510ff635cc27d840d14a9013609583a7009901061d3870311e1007600e8015007e021c4cd82ab001e07a420483bb00520104025c8cf0e0621ca020c99b0116243c4cd870310e9007600a803f010e266c155800f03d2102400e802907d2005400781e90aaa2c6c0438a2b149e0314155840907761dc43e6801315fe093414c829d03f62d746ce86611afa18e417f8091148e02dc060815300aa233c0d381c70eb21d6c3dc87ab130e262a01fc71f005300740148653054d00a6014871b134100a601485dd0f862ddc3dc82a70dda0f4c2a180150556297440489648053007438d800f002a0aac1538e3103c6213c0208872803b00a44ac801d002a07a4155800f081200a41d3803f079e271a01fc015003a021c38d899b0556003c0f48409077600a401f814b0d1e1ab44a5403f8a7a005406289eb1c0600fa014c01d002a021c4cd82ab001e07a420483a101720ed44b283cf1461007638f801d005225544ac800f073622f2014c51507ae0054155800f0812078c1da856f1d5622b200ec2a7002a0aac0078e3103c60074345805912aa00a43bc804a80b3005400782ab1c62078c02c85148097003c4698285136d00a60078881050a214200ec015001e0aac71881e30e3e007405089e70052012a050c71f01b200a600a800f055638c40f183d301ba2974014839d01521f845d1402987a6037452e800f002a0aac71882e1133a2e8c39b80a1021a03e408080291bee21b414e82030a1615b412785cd0a3a147c25b86750e290076056800f002a0aac71881e301860f4c06e801d0b3a02fc054401d801e00541558e3103c6030c27b83d300f20b8405d8df7066e14041ae812d18b62f7c6328c6718c60ed400e40c39336052c09888a8817f002c051803305321afc6a386bd0ba2308c38a859f095102ee03c8df7051a0daa056c00f002a0aac71881e300b301641b08f8309e50166007805901d902a62ce80a31641028600a800f055638c405382a11bee126408684df0159026662f82e905d60b7c62940978aa237dc7cd8b5f082101d61d088c080df3e6c7c682a080bf1a2c352894e802b00540328001119a005402f80658e3a268202fc01500be0194412806f00ea0256737897480eb017c4d4406f8a86003c1e789a900de17743e187b9034e05644c7813d0fb211644ab406f93521adc00783cf0a8623f434585dd0f861ee40ac86d1027a0d7c4ab4065802a1c7402f8965134220044d4405f8e32005202dc6bf176601e202ac68f09a1012e4cd83b513be26cc43e87eb1cc100e618a8123061d00564d380150072015402581e103ad012e01c805f00aa016c38d804b1e8d016e00a803903ce21cc02a80150072079c80d4055934e019401c8055079e017c00a81e103ce003c14a806f00b61302037c00f079e0a540c182c1027a107c4cd87ad061d019601c801503ce21cc01c8055001e0f3c14a801503ce016c16c405f802a00e40f0805f00ca20541d3881080cb005401c805f00ca079c40280a91051019638d803880bf209c01c8055079e00540f3800f052a02fc02dc41f058204f4706830f013235ea02ac01500721c6c4d381e703c2016c02f805512ca233412489a880bf206440687c71051016e439805f10cd015e1e689aa807300e400089a08073268401c8159002a0c2c0f54039854e0054203803907da005401c81eb07fe056400785dd0a861f0c3dc805b00ae25a445f896705c6116a02bc55109e239ac02b8619202629b4759405b87fe016c1ab835f0a8622fc171894680b717743e187b90a8605642a884f1001e2cdc7598057117e150c171809680af39ac73f86190d16016c39b403980720a9a029c06f12e500e600a840707a61bb452e801503d600e406c89a08073154427883d30dda16cc00780390382050c35382e117461cdc0fc8add168e093c1ca87cd1c2e283a01cc3d300ca003c2a8826701b6014c39b402796762ce403b4015802a00e4007809500ea092c1ea816d03a6015c596805506ce009a03ac0750072028405d80c3018e21cc1f988ce818f030c80d81d70097012c4ba40c39e8e26aa05dc03900ea02844148803101a02a655e881a8143005401c80a10306269a050c00f079e0a5409e84a51c1a3f0404cc29712dd025638f8075854e003c00a83d70e3600e432383ad0ca601d404a805506ce1bb40078b83073a31241158362812b003c1a980e31d560e6c4184075802a194c01c871b164600e400a83d7001e191c7f2816f059a194c1d681590456098c0a390010066087404c8ab307360bcc4404015802a) (q (ReplayFast.packedGroup 6 0xe846b98b770fae0d9c02f80b7062a04ac72c88b880ab008c02a804b02b2168400e800f00b2101c04580bb0d4a02dc01c80b1017201cc77140bb87660c72039c5a109e21bec0c88072816316842788f69124a0eac04f86fd0df6120c0ad8746811716842ee87c10e9e022c01b80b1107602e42638924817336940418191036e190c2f487f681633b8c7b486fd048e3932045c5a109e202dc43d82090256022c0498ee3033a3da2045c58d1fd606f40d488ee80b3008c02581590b420074007857900b21a9405b83150256150c04589d7050609f4746824318fd022e1b3884e80b3114c13a4055809616dc01181590b1a1c6400e800f00aa01641dd83fd011624cc53e894481171a940f585a1011637044058de50e5a196404acfad04be1d9a045c6a50b4213c41048315028a028c37d862d1f6e3da2033c37710990166025800f00cd01562db81eb08a6003c3eb82750af1012e01181590b421c6400e800f1c0e12bc02581e3021601541fe86250b6e114c3eb8e030121012e0ac80230b42059400d85511c0e003c25784f10e3200742db804b07fe0ff422987d714d2028c37d862d031a3da2025c02302b216840b2801b1c0e003c2578719003a16dc025840700b21f5c05880a30bae1a6c1d28505105603bc4de4059803a0e8402c4073908605da02cc00f076624ca02ac1651c5a154409d8b1b07b5008e153801d803a008c0078a290e32003c05c4023879e1124011800f00aa01641b4832313862e647068f39012a394c3518ddf0401016602a83cf0892003c7de8fa91ad21e9c7c74055889201541b482c1061a0c3c095868b0d4a1f4c4cd4055801e0164493805900aa10141b68449079e003c0ac834b0dd21684045868b094e153c312893d1fe501660ac805508060db422483cf00b201ca054c403080a01d603a827104fe32aa03acc7104f231fa02cc5a1080a1ba400783b300ea1bf402c863b163901d6201840514d2003c77180590a9e24fc7c6859d0ec101663128e030a8e09c463e405582b2016422486e9079e003c02a80751226030420380a90d16022e42e87c30f72022a054c00f00ea1ba405d40558892168427880590dd2008c1e7800f017e101c0398f27018a031c05486fd099a146c02a40a99e4e16843748ee30bd2020c3fb838d1b2a3e340548098818f18947018bc70e6e11d421e86cb176a09c45cd40c5880e1684374800f0a9e015437e8ee30bd2041c20a893e817f11241e784090b4213c402c86e90046003c1d98579017e153c25386fd1d8229e4793843d0fee174c1c683a3093e0cfc49f86cb04ba08f414040bf8c4a380c63e823104fa2e240818bf28177015403c854f073a189449e8475178101ce2d083911ed2249416686fd1ac21d1a02cc15908920f3c01181e30812042c0b286e9001e13c42a885a11fb22c6c70081030f9a0e5c79385850c4a016449e8ae280b31a2437e862505e6013e7018ae28047008c38c800f145202ea011c3cf009e0da400786f10b6e0164007804f00460562027c3cf003a003c02780bf123a003c06485b710ba1f0c3dc81590b421ba40f5803700ea249c060808b0d16129c201854f00e5022e2a18f250115030663a82f105e60e745c18235043632ec643860d093d02fe02783cf001e02fc157800f02b2168401b80c90b6e07ac060854f019216dc0f5807281872fa41388be281831684374853f094e29a437e848c817f00741d98958809f05642db80bb017e01341b6800f079e05942d087130dd215442788bc7031a1acc1e28737042213543ea85f1001a013c19c819f0afe0e441ca84cd0e560d446b485030a322d2c27481ab127a11d45e6401b8aa2006a05fc0bb017e056400783cf06da059470882af01631684007871306da15440b284f10182067c0a080a30dfa104405883810d8a12441a3884300ed02c62d080b11aae1112060c5a10e2615440c58d890a121bf405140bf86da0f3c02540bb801e007405cc9590766247205bc09510163652056c4f10b3e02943c240a99b021672051cee30b92249200ec01d0dea1072050cfb51e2a158a04ec33d124902566d68fc681233f342e38fce80eb0d7c42f40738c4a01cc02340678b6e01660f58340809b003c157404b801e0d02020ce8d1f7500c65108344803b0edc00783b51225006e0a08fe6802b1bf4187400f803a1c744d0800f002a0aac00d84db119a0104018809480830e1400e401b801e00c40208059009a012c1f0858d019216dc7d28a7d0f86006c22a8e5f11c9012e064890f0bba1efc6cd8a148083150c018804b009a03242c682e5008227aa02cc01d00620054155800f03c6102438c80c907d1010673789ac806305640078031079e04f40258956806301d40ac801d0d4a23f42d0800f0b9604ac02c80410062019c4278de30f862ddc0bc88be80eb012c02c80410a860cac45e4059803a1c6401881590b42012c00789eb0d4a23f42e5812b0bba1f0c5bb887502f225a2020c015001e07b2018c01d002a0aac00781e3081203140ac85a11c0e15440188b1b0dfa1a6c020806f0a2604ec48480910025012e02580a3019201d2025c159003a012c02c80c90d6e150c2ee87c30f72027405180a111ee2582050c0150556003c05083ac81473aac025887081430b742a780550d160d7c792409d8bba1f0c5bb80590096032404e840b109d) (ReplayFast.packedGroup 6 0x2760f18409001e246c04e804f1dc6020c12a85cf0ba6187c39b820f079e016a04ec1e3001e02745068667149e02e439b8e27041d02e6506879e813b078c38086fd0df61024007809d000e28ac18789e103c61024007891b1ed21d3471086250e6e0cd4024d013009102760f186fd0812003c48d82dd0d7e01e474789091ed2393c215846080e7063c3f1405b801e027448d403580f20b740638521006a1afc6a3805b00e63d8c05c4073801e16aa02dc07905ba016c35f80c7005a00c41c6852d0192296c0398599017101ce16e805b0d7e01e4063802d00620e3429680c914b600246a385d7018202fc039800f0e4616840a540c185ba016c35f8079018e00b4018838d0a5a032452d80c10b4202e2060c2dd00b601e4063802d0062002435f8d470dde14cc1c387150182003c39340c985ba15b403c80c7006a14845e280b98172052a063c2dd00f21afc09180bf028d031613f828317fd03066cf8030817f02e403c40bd809e003c3c9891a8173060417940b784622eba056c59f1f2a143204bcf89202a072c6a9409185062fc2037c00f0b8d013e14d806e800f02dc007804f01221ba404b80b9000e02b4059cfa903fa00bc02f40ad8002003c48d892507f20e5c59981590f9a28447274007801e246c00381fd124a3da438086fd015a02ca024c20d12721e4402480b3124a122c08c40b9801e246c027809703c602ec04886e9017202da05dc0691536380c3128fce81730664007891b0ab624941d58f690e021bf401680e1085202b6248841102b1025e04886e9009e02dc0f183fd072e06d40d984031c3e025c0cc83a902b1025e02e809703310246007831d1235013e05b800f1236078c79387a701222454056806900ba018c081804f04a2090c05c404f801e245479387cd02b21fdc312804e815b024405b81e3015a056457d84030a460662056c1e3001e246c05b8091015a24543d38f27010602e604686890fee0562056c00f1e4e374c121808d0dd2100c0cc82ed0aa223cc3fb4091801e02dc3d3891b03c602440568ee31dda044a056c00f00021dcc3d3808304aa173c2e988d88123003c48d87a71e4e01a402e86251c063f34048808314ea207437482550bd2168c0568f52816f255438e80ca812f00341614059959a08042e886a300b1022e3648d3680ef24942038ec080e70954018405f84c20a7448d405985b60c42018c29f0a22246a013c46b1bda1252010c6bb0e3d006e1538e0702b1004e00d80130562008200dc01300421b142ea801b02ca1544703836d00b20fec0138e0100620c5a02cc36d1c0e168404b80130aa213c40b286c500360d1c399860d16821da2013c3fb12120c5a009c0130e3a00044d040139c0e168404b80210aa213c400d80590a12144c03986fd00ee10e4013805f06fa004c5fe82ad1cb60a7a03bca4f11861c92039c10502060dc202cc13b1c0e168404b86c50b9a006c0b2855109e2022c05b8059149e029c7fb853500ee183c281847300e5016600d85cd016e381c2d080970d8a05942a884f1084a104437c8ff700b214d414f843915fd02de2d086fd0cbe1094208408b855a008203bceb10e09017e04f846d06f9009e087811115b100860b2855109e20084389802700be14940b284f10aa2017c15c4067908617a41d583870321017e36284d4804f008438986c502ca1544278836d00be1ccc306832f065215d42bb8395023a2bdc013822f16a9017e1b68ff700421c4c03382c7004213c42a881651e8a017c37c806700360084278855102ca1b1429a84390e26174c2d08d4900262ff412b806f924a246a033c02109e215440b28f450dfa017e3898509031e1c22010c00f1fee006c278855102ca1b1429a84390042174c02f82a10536020c0098bfd1fad017e70385a1012d008632f800f003605942a885a109e2008414786fd0822017c79540218dfa197c00781650aa2168427885090822008402fcff71d1501662a884f102ca260c51b86c51d1614d42c2851308720234719401b8aa216840a0850900ce006c37e806e803705942d0801b06da0ac402c816509e2154402f86c50a6a183c2d0801b1f1a3e6c0a0836d0a12019c589800903ca1bf4039c5d3053e09647f2872480b301cc278855102ca002450885a11f1a3e6c0a086310a121a6c033805900be2c4c00385d91cea195c2c2806f053e190403b84b901fe072203bc1410a121a6c03385a10aa2195c037816500360db458986cf000e13c421d88c30e4a0794158407380ce0504284869b0b42059458986cf1422154403b865700e601ba03bc4f10aa205942d08b130d9e28444c184e503ca139a039c1110179016602c85d90cae191414f4067828218c42d086cf09e205942a8801b00be188c1b68b131f363e346c48a1100ce13c43158077055a1c22033c5510b42246c0f282b30889017e2d0816500360db47fb40598ba6260c238405580aa09fc13e8bf480ab2f8c1418c7e8097097c5ed84f91825008e13b826b18b213e468d401d97f6303c1198c1480030074153800106da0da41a5801d001e16dc38c8023019216343eb80671f060e8445b4023803a00041b480ba80030004011804b0e320074007805507760ffc02c857906ce21a202cc58d00ce24cc72f838280ab008c02581590b42163438c801d001e16dc02a885d00ce24cc3e087c30a8a))) (q (q (ReplayFast.packedGroup 6 0x7f4005800903fe17442e78fa91ce61ba401e82d7079e299a02bc05704ee09e46158c3109f22f8201ec6e9001e29da011c00f1b5a2ea418d80231f523ee402e4023801e0c6c17c802300c208042fd83f9007901860078ba91b5a0c6c004802f00ba374c0314023801e2ea46d6831b0e52246c0308009005e0174726802280d3180c1358c9b188613e4650404b8096225a031c00f175236b418d87291236008e2018405112e266c011860280bb1ca4007891b0806101402e4061801e2ea46d6831b0e52246c10085cf0bf6100c2028095116a01764cd860304ee015e4da828315d5012e011804b15d5001e003826d1a4234643648d1c80a70044001811302922a2c3b24043879e0da45cc8a251c1900f67148d688077003c03a891a806b003c48d83b71df5008630d8a4a803b0edc4ac401b8bca0bcc07b82f08027097c58040079a6a022c69740038026010c0f1800f00060b14515836f0c6a066409c80070c4a14a42ab8e2100c2149c29880351e6200746e8800f12360084118822517f20a0c1358ce300363362010cdd1001e246c010827d050609ac5ce801b172100865b3821916d10076007891b018a008400e8b6c806b04241fb8ad08043003c48d80c5003a2ffc10d8c08803b3744007891b04fa09ac67e8ce700372bd44858bc8800f000c1b7801303c6003c48d801b000e0074010823518e900865ca826504fa09fc5d58b6d14ea2f0a00ec0070036004c0f1823d04662df2003c01b00860ff40f1801300060dbc0cc896d0c6a003c48d8dad05fe001c03f89ff067e23dc024871d0e36007411e822717422e9418c8964803b0cfc00e8229177a2ee418f8964803b34441db805712c9006e001836f1456004c021800f1236006c5cf82010b9e17ec00e8021044a34fc141826d184a1d2c691402197aa0a0c1368b710e962eba00ecd17050609b4605874b1a15006e02183fd03c6004c001836f033225b4162800f1236035c03f8007172e00d410787730376083415485cd0ba6008401d8b1b0cca198c2aa87190b46006c01e837b003a042402e826500a6348a02ecce9187a341c03e8d0280a7099405b40358026000c1b7800f0086078c4b6819907fa001c5cb807f0c6a0594445832306860c0c00083fd1336003c00d871901423274007891b04ca0dfc5178d088043008468282651a51008613f826d19d1001e17f88e90f21000e00180210026010c0f1800f1236001c201807303c6004c0cc810b13fe3a0471084df0c7e00d44ab4007801e246c6d6823f15b22864039400380a6189408587b51ba2111c021800f1bf6004c0f1891b08060ff40cc8e211a8e149c29680070a22000c793825304aa045456481b51c520e5426f864b122a1c7a003c0430806003c6fd8bc90dfa00d400340538c4a042c2ab8dd1088e010c0078dfb0026078c48d810901761d2c05e8403033238846a3853102be0e4422e8df304e60edc00389588043004c02181e30042004c02181e3001e246c201855b00a6099413f805d04622f0c53a8d2280bb2f5453a8bae80a7078c0218403001e156c63e4021801e246c201855b0ed2097400e826b04fa33a45cd8af919f60a241128ce08027010c201804303c6003c01086df00ba004c1c0807a8027078c0218103021e01a4031802100ba004c36f8a4f03260874000901280271b7c009805280bb01a431240138dbe003c48d801d043a003c809864d141a168c0098efd0ae600f200ecc01184a2a8c5528265043200741448c0a80a7003c33383810e021e7c3268999007a30046128219181500f6007891b04d609f46748af90999008602180fb00d2043c08181e3001e246c010871b0c4a017412e876d0b9a19cc3268cd100a6334c61d8c8d007a2fca02ec021149e01a404384230c4a078c021810f0e3a040c007891b00ba0afc5fa83b70136291202ec02100d21c74527800f12360a944d3404982b2064a010c00f1236010c081802103c60152010c043001e1db42e6864d0bfe36b454d8d3b0206173c02481e307fa018c74280fb00d2017408780211b821f34036871f0b4a1bb42078a8315c901b60078dc11e4e266c6d6891b0e3224540368a83096a02445864053850630b2010c00f12363044010871900363e3c6b4401b80360f2a010c71f0042011400d805280f7193410e404982062ac2021c1e3001e010c3128069009202ec57a84df02350126007804900f60dbc0218dfb12363b8c0418dd104a9010e024807b06de003c3d3807b06de003c48d80b3008602e40348073017f02fc138827f1a6902fe682827919e102e60f180468167012403d836f03c6003c48d8fcd01661c243378112816701a4039c3b31c05010e024807b06da078c0078191010602cc02e80631c3e1f3427a8073071e0b44021900d0cd9010e034868d032e063c1b6836f001e246c02182410ad2173450685070d5e001c0fa8b0305ea2b02059c00f0e1219bc08c848b070224da024c07b001e246c059836d03c60122021c36d001e0174021824109ea0fdc1c040b3801e246c03d836f01663da402780b901771e7c57a862508621244245899e817301ec1b7800f0166246c38483b30175027669a8283183d01ee007891b013a078c2ad8a2b040217ec04a80b9013a003c0f1855b145608042fd85cf12360954041807b124102e60f18409079e00044d0871d054d) (ReplayFast.packedGroup 6 0xe402880b100a901460218e870df603ba01cc00f003600640348043000600b42028441008200e418780f3020204ac01a8093002e0eac16480550df603b42488bcf07ee0dcc5e28537027618340284055801e006c00c8069008600d40498e87022612445e78bc50c3a14dc028cfcf11ee275c0c9404180820002021c70109263a1a020c003003201a400782dd003a0086202811a803b0b7435f8db500f1006e02780198056013401a801907fa101c201800f0e32008400d8dd10e96036402a401b801e006c00e8a7518fa09fc668401d82a6003a00dc00f0036035c00e401b8e3216cc001800f0dda006c02a80f10c763f7c743800d0012004404680c505e601940388e03022a0c5408f84f10291006e37680c70206042407a875114ea04f425c80431fca147c299852f01fa006c2318051096a380c48f83f68043013400c8407001e0084084804080431c640268019080e003c0438103017204e408984910f3e117c06f83b70041037e099800e810f006420380868173349476040b380f2000204bc30f0001021e020800e80cb003c020863b01e2019406280090bf22f3c4cd844102ad010e38a8f09019100de06380df08ca01fc04b401980320ff401b800f00160edc01a89a2806f002c0078159054e3e3c01b83908033003c203804d0166043c02184030006234400580191fa637840a2814d0171006600780c707fa101c0268b7f11a212fc059810f093a1e6c02185710b3e38a4541899b010e0504004807d0bea00620a0c00f018e12742cf899b0932137c40385cf0ba6188400cc40708060064301413f95c22afc27c8ae8817332f4647813f0282086405c8c7e82af31e413e860282ab002c173415398fa09f45f94151801e1c74089879e829b11e41aa8964828b051465e413f827e32f20a2c28317d5050665e8c8f044a2e2a09fcc8f044e334209ecc7b04fe333209dc51d0a42014209ccec1001d04de6eb80ab092602046a486fb01ed04d62fd803300f904ce7418c9d17e609944bf8c7c80db031c06480b500d9046e04a811b04ee09c412f8c6f1eb62f9a08dcc9304d609945f48f5b18e1045e012802d0331032e07880091de9007605d80548003046c065800112aa1c7400e400184f6045c000895a822f003c38c801c80032004000894680bb173c02e4037822e00da082c105001d04c6403800e80d33da403440e189ea0382035cee300d504be0978af104f22bf2097c27104fe2cfa096c12d04f209fc5c9412d976e09c45ce40c3825a09dc061412d818609f46384129818e1612002c3b3074a0012092c6870de5047623a811d046a33b208fc4891b31047611d84748237003c0654005800a26ea02ec5d308d63b32015c1db00ba00ac46681db001e0ecc4ab83b700ba056400089650236381c4008a628237076c02e800112ca20040ed805d001e0edc2c68159000225944578a631f1616843e187b90abe153c77c8a4c80b3096c02c411984b61f7201bc25b006d028e12d80a2822f096c405400f801e246a089c25b1419044612d817e821f096c3d3410d84b6207a085c25b0999041612d88a081ff096c6ea40fd84b61dca07dc25b0b5503e612d8ec481ef096c53240f184b6374a077c25b10f103b612d842881d7096c7db40e984b627f2073c25b1e65039612d843c81c7096c21f40e184b619b206fc25b03a1036e12d817681b3096c5e440d784b6171a00fc25b003d035612d8e4c81a7096c7aa40d184b63bb2067c25b1d25033612d8a0a8193096c78a40c784b63c9a062c25b1d49030612d8204817b096c78140bb84b6090a05cc25b0ee902de12d88c88167096c6e040a784b6367a050c25b1e19027612d8a8e8137096c396409184b636c2047c25b0c5d022e12d82ee8113096c6d2408784b6379a03fc25b1b0101f612d820080f7096c156407384b60aba036c25b04a101ae150891a80d30a6448d406584b6198a031c65f12350186053891a80bb00d44d040598afa15dc2c180811f6e05fc0cc403d801e246c2858060802f005c12f826515e1008e03a80c318e206441328c928017003c0058a8f0dfa00f4011800f123609dc14181b918b9008e011800b0dfa003c2ff8dd5007a1db4007891b124201645b5823d044a02744358c0680b3003c48d8279046e2dca029cbe904f22fd201ec00b0dfa003c2ff8dd50eda2a3c011891b080e383c6f0803d17d62d941128be4807b0a0c0dc8c4e801700f40078dad001617ec10080330e5200244bf891b1336374c025403d801e36b400585fb040200cc394897f1236266c01e840700d100f6007800b0bf6229200cc1b90b51002e011800f1ce600f46ea88c90b9a173c2e8800b080e0ff400c86e906e62a741cb4019801e246c45a80191cd1002e007891b007a37542e785cd0ba2014c45a8095119200bc005802300ca000402c879117450166080881f087e2abc02c4053801e246c3748d6906e62a7404a83ff1f1d00f6739800b001e36b448d805d007a0ffc02986e9113a2a0c030c0571335014e007805d1b82017a01ec05d00be1c7438c800f1b5a00f401982010b9e17d46e182550112023c02984010ce62cd4274806b08590176739800b001e36b420383fd007a0bfc7bc800f12363704707403d801e246c394899b0c060a0c66b8ecb189d002e007891b1f523ee40058a971c1e101c02f400b801e)) (q (ReplayFast.packedGroup 6 0x3fc05b85ff000e09e40094037807600e400c800f006e00ec01c800f010604c42e780fe807700640078095007225fc49540398032003c01d803904ee09ac649403b801e006401f852b0076030c173800f0e02042a01fca8d04ee2b5a01dc03b195609dc5fa403b8506014a00fc01f12fe007200fc01f0016007200fc00f003a2dfc00f403997ce097c5f4401f8072007417f800f011a007c01d8019001e266c173804a8077167c7e14039811a0074007801f01821e8c05e80cf0032010c065800e803f027434183010dfa1ac406780ac803b0064007801d003e01a403580218c761bf4062401f803a1a0c00c800f003e008437e80390812019c53a801b07b20f444f880b901c100e637e82fd1f2d008600c803b003f003c00f8019011a013c0418dd700423744403401f803a1a0c00c800f003e013c2f4812f010600fc1c7838d0072201a010c00f003202fc2028101004204b201cc46b007100fe00c801f00de013a01cc5cf0b0a01742cf86a8803f00743418019001e1bf42fb8493007206441d5801b002e077407182db01ee064400d81e1001e007c37e83ff0b06158c38f4039801e00e405481b1003500e600e86fd07fe003c80380c4806f29d403a401d8082023400c800f003a13c42cf803707fe00e42da81dd007e01a42488747005a03ac5e280a10b063a9a01fc03700720ffc020808d003a167c00780a9007e2f1429080d080730074020801b007200fe00780a9011a167c2788019092212044218585071e027a01cc01b001e032400e8041011a167c5e2851b001e006c31d84f101c900de020808d003a167c27880470032003c01b801b0c7600fc5e280390a36102402c83870d0e036a01fc491018500e62cf850d02460bec6b080c2806f02342cf800f0072012401b4039811a167c03487471b6a0bec397401d808e00d40208019001e014402a80390812007453a801b09960f5403c803f059640ec18a40398082023402a84910906124c028899b008e00640078039003606441c780a914d203842c2903b027d00e61fc8041011a01542488483092601440238019001e059c01c80a903220e3c80a405580aa01460208019001e014431d8a7500ca024c06c403f82b200fa068c0d103a9014620280470032003c00d806903ba0074071903b00a101e61e883d505a901662048387020a0b52023c041011a006400780590e02124c034863b01b2006403c804680b30064007805900d2034c064c38f0191034e0208059003201a431d800f1086021c0724059808229d4046848b0922016400c800f0756006c00b802714e23e7424786fb024901660018019001e15c42c081270152006c03481d900b20db41b789be8153160c2bb857d0ae20e3406d4041801e02a400c804f01a60e341c7806b0106003c09785e9008200b407c808f000611042cf812881a7006402d40bb837e23da010c021023902e631b86f28167122c74340b181320c340004087810e09dc13e8af0815f02bc5538279153102be13b8283167d02ae00782b0813f02ec007408d811a024e38c802a811b3a1c0074087953209c454840798032019600789531f9a1b24202806504fa09dc6764065983609c45ff40558032011a024c00f07a202ea023c0c3001d010e025899a804b16b4000402382863bda010c23d1f45006e00d80210bee1bf400c800f002e01a41d58e870226019401280231ab20e8c0664023803201a400d80210dfa003c74383ab002e17dc03280810922031431b8043003e00ac6a080cd00461c5428f8507085e0c0c1c840238032008a012c019001e01a400d80210dfa3a1c24880c50c6e044c021801f002e0eac07580cd0ca21d84283871f1ab2147c38a802387fe0fe465140218032003c00b80690756006c01180430042011c02a80871bae122c2488029004a04dc05585ef0cb235247e78079062a062c22f804880f3037438f40258032003c0348dd709161244012802d1de60c5403c808d11ea1892046c019001e3f3c6ff8e02810f0154010800f003600640348023002e0eac08b8137003201a402a8021022e003c265801b0086008c00b83ab010e1bec32c80ae810f003c021808701d635240888198810f006420487111dce0e2c5ba809680ab00640078021003601a40218023002e0eac043840900aa03ac2c187110df60194773838b061e046a043c023008e07aa032c0431bda03dc39a86fb091d015618a811a808f008400d8023008d014618a8000808f003c00c806900861c74743848b00a2124451c81511f9e0434071804680a3079c6a74047803a40ec731831508be380a010c405001e006c00c80690086008c00b83ab1bae038c248802106de011c37d80eb0e8e00e2023c023003201a4010836f001e043473183690036044c10a879f0e1100e6034800f133640ec01c4021801e00640104041862a02ca011c01900d2006c007804100460c5420280430e8e266c1f38039926231e2011c04100460fe4187801900d200b400780170756006c028803907160e24247403980060064034802d00460fe4220800f00360eac00b805107fe010401a80b101f640bc77f4023803201a401680410126003c00b83ab003600e4204836905f60e440218051013e10bc24786fb0226034c7e78023008e08bc111824118d900e6001801900d200b42028441001e04ac00b83ab0036) (ReplayFast.packedGroup 5 0xed8013000600d40028001000e00342bf83911c52002c00782e716fe1272001c001006a001400580210836003c00c8007011a00a44908009000625941ac8870800f000446880190022003c01480068023001400f8026800300640098037001200540358107001e04bc02780010106001410480090006003c014801d1c5215fc186808f092a3f84008903a802b003c014801d0162006c01c40018026001400080370012000c0078029003a38a42bf80150d7e0264035814b0a0639b40484009801200740078029003202c401c801b00d600b40514009806e003c5bf8023001225fc0738dd7010a166c2e084948013008c0078b7f01d2266c0058009009a2dfc02f8135019a012a004c0370046079c0078b7f01d2002c17380731336003c5bf800900ae00cc693807d0b9e005a004c00b001e17fc699807d0012005a011c021006e003c5bf800b000a0094006802b02aa006401480130e3e02bc71483f5166207ac01188070b9e34cc04d402b800a009e0098390804b0014005800f005e1fe40868013008a1c7a00bc13100bd003600580050032007c02f838f001e008405782ff0e3e16cc012864101ca00342cf8b7f002d003600c801f00be003c012871f014e002400680af0b661904002838f01ca0084160808b0b4a01f418082f905fe17d430084191a7601c45d14025803e004c002801900be0e3c38f87150a3e008417f8301007a2dfc0074021801e0ecc0004017801e266c6cb8056800b0a9c0058019000a016a00ac09900361afa002c2a7011a003c2d180190df6002c002819101aa022404388430169004e1ff8036800b076c00280130052007c00a40138026076a002c0050055004e03b8020800b1c6437180210b4600c4034804f004e005c32a86591c2e0014012803b0dfa000405284910b66123c01f81b7002611a42d6838905ae2a5438a403f81c204842d6403b800a00c401d4025800a00c4012803b80421c5c01d4025806201a4010804f0dc6009c05280050caa196470b8491002e16cc247848b004a0f747f2839103660b3c7238d570c1e181c7e783790826061c05d4025809e10bc13486fd004900160108ab5000900c603d802180c600c403080ab009d006e04e801b004201a2013c08301020eac00b848e80371bf404e85f714ea3a1c062811901660eac00b8491092618dc01380eb1a9200fc00d8726807f048404e8035149e358481d830903be132c390842f1fca1eea00dc01b03ba00da01dc1ef125500e635f80968053101401b4013828e00a40a740118022031c036807f03661612003c04f00be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26891 : (runProg 6 (evenMask 217) (s26891,get4 s26891 0) p26891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h64 h78 h84 h87 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4405 u23 23) u56 56) u87 87) u120 120)
  have u81 := (R (R (R (R Z4406 u23 23) u56 56) u87 87) u120 120)
  have u33 := (R (R (R (R Z4407 u23 23) u56 56) u87 87) u120 120)
  have u97 := (R (R (R (R Z4408 u23 23) u56 56) u87 87) u120 120)
  have u14 := (R (R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87) u120 120)
  have u20 := (R (R (R (R (R Z5336 u23 23) u56 56) u84 84) u87 87) u120 120)
  have u60 := (R (R (R (R (R Z5581 u23 23) u56 56) u87 87) u120 120) u124 124)
  have good : Claims4 f s26891 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z5670,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1668,Z6941,Z1668,Z1668⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z225 65),Z4989,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,Z6007,Z1114,Z1114⟩,⟨Z1975,(R Z7305 u16 16),Z1975,Z1975⟩,(R u113 Z2924 113)⟩,⟨⟨Z390,Z5298,Z390,Z390⟩,⟨Z1342,Z6340,Z1342,Z1342⟩,⟨Z2199,Z7463,Z2199,Z2199⟩,(R u128 Z3198 128)⟩,⟨⟨Z592,(R (R Z5553 u23 23) u87 87),Z592,Z592⟩,⟨(R u30 Z1471 30),(R Z6767 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u109 Z2326 109),Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4820 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z995 20),Z5726,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1777,Z6978,Z1777,Z1777⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z283,(R (R Z5032 u56 56) u120 120),Z283,Z283⟩,⟨(R Z1147 u94 94),Z6072,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2006,(R Z7330 u16 16),Z2006,Z2006⟩,Z2989⟩,⟨⟨(R u65 Z437 65),Z5432,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,Z6420,Z1383,Z1383⟩,⟨(R u107 Z2230 107),Z7576,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z616,(R (R (R (R Z5577 u23 23) u56 56) u87 87) u120 120),Z616,Z616⟩,⟨(R u30 (R u14 Z1525 14) 30),Z6795,(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,(R u109 Z2361 109),Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4879 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z5790,Z1042,Z1042⟩,⟨Z1853,(R Z7174 u16 16),Z1853,Z1853⟩,(R u113 Z2720 113)⟩,⟨⟨Z330,(R (R Z5224 u23 23) u87 87),Z330,Z330⟩,⟨Z1281,Z6176,Z1281,Z1281⟩,⟨Z2051,(R Z7372 u16 16),Z2051,Z2051⟩,(R u107 Z3042 107)⟩,⟨⟨Z500,Z5483,Z500,Z500⟩,⟨Z1408,Z6480,Z1408,Z1408⟩,⟨(R u43 Z2247 43),Z7819,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3432⟩,⟨⟨(R Z747 u16 16),Z5601,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,Z6843,Z1578,Z1578⟩,(R u128 Z2481 128),Z3759⟩⟩,⟨⟨⟨Z176,Z4955,Z176,Z176⟩,⟨Z1098,(R (R Z5865 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1887,Z7246,Z1887,Z1887⟩,(R Z2781 u120 120)⟩,⟨⟨Z363,Z5245,Z363,Z363⟩,⟨(R u30 Z1312 30),(R Z6266 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2090,Z7406,Z2090,Z2090⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z545 107),(R (R Z5523 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1429 60),Z6680,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2307 45),Z3488⟩,⟨⟨Z813,(R (R Z5639 u56 56) u120 120),Z813,Z813⟩,⟨Z1617,Z6913,Z1617,Z1617⟩,(R u49 Z2525 49),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4747 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z962 u17 17) u23 23),Z5691,(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨(R Z1672 u94 94),Z6949,(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4998 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,Z6020,Z1125,Z1125⟩,⟨Z1983,(R Z7312 u16 16),Z1983,Z1983⟩,Z2942⟩,⟨⟨Z395,Z5305,Z395,Z395⟩,⟨Z1349,Z6356,Z1349,Z1349⟩,⟨Z2204,Z7481,Z2204,Z2204⟩,(R Z3234 u64 64)⟩,⟨⟨Z599,(R (R Z5558 u23 23) u87 87),Z599,Z599⟩,⟨Z1504,(R Z6774 u16 16),Z1504,Z1504⟩,(R u45 Z2331 45),Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4825 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z999 20),Z5738,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1782 u97 97),Z7012,(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2681⟩,⟨⟨Z292,(R (R Z5047 u56 56) u120 120),Z292,Z292⟩,⟨(R (R Z1225 u23 23) u56 56),Z6088,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2021,(R Z7338 u16 16),Z2021,Z2021⟩,(R Z2993 u124 124)⟩,⟨⟨Z455,Z5441,Z455,Z455⟩,⟨Z1388,Z6432,Z1388,Z1388⟩,⟨(R u107 Z2235 107),Z7623,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3318⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R (R (R Z5583 u23 23) u56 56) u87 87) u120 120),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u30 (R u14 Z1531 14) 30),Z6801,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4899 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1067 u17 17),(R (R Z5807 u56 56) u120 120),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1867,(R Z7178 u16 16),Z1867,Z1867⟩,Z2734⟩,⟨⟨Z341,(R (R Z5229 u23 23) u87 87),Z341,Z341⟩,⟨Z1287,Z6188,Z1287,Z1287⟩,⟨Z2058,(R Z7381 u16 16),Z2058,Z2058⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z507 u78 78),(R (R Z5510 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1412,Z6540,Z1412,Z1412⟩,(R u43 Z2251 43),Z3437⟩,⟨⟨Z752,Z5606,Z752,Z752⟩,⟨Z1585,Z6863,Z1585,Z1585⟩,(R u49 Z2499 49),Z3763⟩⟩,⟨⟨⟨Z185,(R (R Z4968 u23 23) u87 87),Z185,Z185⟩,⟨Z1102,(R Z5968 u16 16),Z1102,Z1102⟩,⟨(R u109 Z1918 109),Z7255,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z375 u16 16),(R (R Z5254 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 Z1318 30),(R Z6286 u16 16),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R Z2099 u120 120),Z7418,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z554 107),(R (R Z5531 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1440,Z6717,Z1440,Z1440⟩,(R u109 Z2313 109),Z3496⟩,⟨⟨Z823,(R (R Z5648 u56 56) u120 120),Z823,Z823⟩,⟨(R Z1624 u87 87),(R Z6920 u16 16),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u49 Z2529 49),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R (R Z5698 u56 56) u120 120),(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨(R Z1755 u33 33),Z6963,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2614 113)⟩,⟨⟨Z244,(R (R Z5008 u56 56) u120 120),Z244,Z244⟩,⟨Z1133,Z6042,Z1133,Z1133⟩,⟨Z1988,(R Z7318 u16 16),Z1988,Z1988⟩,(R u60 Z2959 60)⟩,⟨⟨Z399,Z5312,Z399,Z399⟩,⟨(R Z1356 u94 94),Z6392,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2214 43),Z7523,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3241 128)⟩,⟨⟨Z607,(R (R Z5564 u23 23) u87 87),Z607,Z607⟩,⟨(R Z1513 u94 94),Z6780,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 Z2335 45),Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4836,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1003 20),(R (R Z5748 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u107 Z1818 107),Z7032,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z297 u78 78),Z5056,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z6118,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2038,(R Z7345 u16 16),Z2038,Z2038⟩,Z2997⟩,⟨⟨Z475,Z5458,Z475,Z475⟩,⟨Z1394,Z6440,Z1394,Z1394⟩,⟨(R u107 Z2239 107),Z7669,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3328⟩,⟨⟨(R u109 Z660 109),Z5591,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 (R u14 Z1535 14) 30),Z6819,(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,(R u109 (R u107 Z2419 107) 109),Z3710⟩⟩,⟨⟨⟨Z139,Z4924,Z139,Z139⟩,⟨(R (R Z1089 u81 81) u87 87),Z5823,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1876,(R Z7186 u16 16),Z1876,Z1876⟩,Z2759⟩,⟨⟨(R Z350 u87 87),(R (R Z5234 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1299,(R Z6236 u16 16),Z1299,Z1299⟩,⟨Z2067,(R Z7388 u16 16),Z2067,Z2067⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z511 u78 78),(R (R Z5514 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1419,Z6560,Z1419,Z1419⟩,(R u107 Z2272 107),Z3454⟩,⟨⟨Z774,Z5617,Z774,Z774⟩,⟨Z1601,Z6871,Z1601,Z1601⟩,(R u113 Z2508 113),Z3810⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R (R Z4975 u23 23) u56 56) u87 87) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1106 30),Z5980,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z1939 u97 97),(R Z7295 u16 16),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2830⟩,⟨⟨Z380,Z5267,Z380,Z380⟩,⟨(R u30 Z1324 30),Z6302,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7429,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z559,(R (R Z5536 u23 23) u87 87),Z559,Z559⟩,⟨(R (R Z1461 u84 84) u124 124),Z6726,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u109 Z2317 109),Z3517⟩,⟨⟨(R Z829 u78 78),Z5655,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u30 Z1636 30),(R Z6926 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u113 Z2550 113),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4814 u23 23) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z991 20),Z5712,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1771,Z6969,Z1771,Z1771⟩,Z2628⟩,⟨⟨(R u14 Z262 14),Z5020,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1142 u94 94),Z6054,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1992,(R Z7324 u16 16),Z1992,Z1992⟩,Z2971⟩,⟨⟨Z404,(R (R Z5421 u23 23) u87 87),Z404,Z404⟩,⟨Z1361,Z6406,Z1361,Z1361⟩,⟨(R u107 Z2226 107),Z7568,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z3294 128)⟩,⟨⟨Z612,(R (R Z5572 u23 23) u87 87),Z612,Z612⟩,⟨(R Z1517 u94 94),Z6787,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2356 109),Z3618⟩⟩,⟨⟨⟨Z87,Z4858,Z87,Z87⟩,⟨(R u20 Z1007 20),Z5774,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u107 Z1830 107),(R Z7058 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2713 113)⟩,⟨⟨Z302,(R (R Z5218 u56 56) u120 120),Z302,Z302⟩,⟨(R Z1275 u17 17),Z6140,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2046,(R Z7356 u16 16),Z2046,Z2046⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z488,Z5475,Z488,Z488⟩,⟨Z1401,Z6462,Z1401,Z1401⟩,⟨(R u43 Z2243 43),Z7695,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3395⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z5597,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u30 Z1541 30),Z6829,(R u30 Z1541 30),(R u30 Z1541 30)⟩,(R Z2457 u16 16),Z3733⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4935,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5848 u56 56) u120 120),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1882,Z7215,Z1882,Z1882⟩,Z2777⟩,⟨⟨Z354,Z5240,Z354,Z354⟩,⟨(R Z1305 u81 81),(R Z6248 u16 16),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2082,Z7398,Z2082,Z2082⟩,Z3105⟩,⟨⟨(R u43 Z525 43),(R (R Z5519 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 Z1423 60),Z6620,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R Z2294 u124 124),Z3463⟩,⟨⟨Z809,(R (R Z5628 u56 56) u120 120),Z809,Z809⟩,⟨Z1608,(R Z6901 u16 16),Z1608,Z1608⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4981,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1110 30),Z5992,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1959,(R Z7300 u16 16),Z1959,Z1959⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z384,Z5286,Z384,Z384⟩,⟨Z1335,Z6330,Z1335,Z1335⟩,⟨Z2175,Z7442,Z2175,Z2175⟩,(R u128 Z3185 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z5541 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6748 u16 16),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u109 Z2322 109),Z3545⟩,⟨⟨Z926,Z5661,Z926,Z926⟩,⟨(R u128 Z1658 128),Z6932,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2554 113),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4737 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z5678,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u128 Z1669 128),Z6942,(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z226 65),Z4990,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1115 30),Z6008,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1979,(R Z7308 u16 16),Z1979,Z1979⟩,(R u113 Z2928 113)⟩,⟨⟨Z391,(R (R Z5299 u56 56) u120 120),Z391,Z391⟩,⟨Z1343,Z6344,Z1343,Z1343⟩,⟨Z2201,Z7474,Z2201,Z2201⟩,Z3201⟩,⟨⟨Z593,(R (R Z5554 u23 23) u87 87),Z593,Z593⟩,⟨Z1477,(R Z6769 u16 16),Z1477,Z1477⟩,(R u109 Z2327 109),Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4821 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z996 20),Z5727,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1779 u97 97),Z6980,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z285,(R (R Z5038 u56 56) u120 120),Z285,Z285⟩,⟨Z1201,Z6082,Z1201,Z1201⟩,⟨Z2017,(R Z7333 u16 16),Z2017,Z2017⟩,Z2990⟩,⟨⟨(R u65 Z440 65),Z5433,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z6422,Z1384,Z1384⟩,⟨(R u107 Z2232 107),Z7592,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z617,(R (R Z5579 u23 23) u87 87),Z617,Z617⟩,⟨(R u30 Z1526 30),Z6796,(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u109 Z2363 109),Z3637⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4885 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1063 u17 17) u23 23),(R (R Z5792 u56 56) u120 120),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z1856,(R Z7175 u16 16),Z1856,Z1856⟩,(R u113 Z2725 113)⟩,⟨⟨Z331,(R (R Z5225 u23 23) u87 87),Z331,Z331⟩,⟨Z1283,Z6180,Z1283,Z1283⟩,⟨Z2053,(R Z7373 u16 16),Z2053,Z2053⟩,(R u107 Z3044 107)⟩,⟨⟨Z501,Z5489,Z501,Z501⟩,⟨Z1409,Z6484,Z1409,Z1409⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7838,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3433⟩,⟨⟨(R Z748 u16 16),Z5602,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1579,Z6844,Z1579,Z1579⟩,Z2483,Z3760⟩⟩,⟨⟨⟨Z178,Z4965,Z178,Z178⟩,⟨Z1099,(R (R Z5871 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1888,Z7250,Z1888,Z1888⟩,(R Z2782 u120 120)⟩,⟨⟨Z365,Z5246,Z365,Z365⟩,⟨(R u30 Z1313 30),(R Z6276 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2093,Z7407,Z2093,Z2093⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z547 107),(R (R Z5527 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6692,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u45 Z2308 45),Z3491⟩,⟨⟨Z820,Z5641,Z820,Z820⟩,⟨(R Z1620 u87 87),(R Z6917 u16 16),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u49 Z2526 49),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4749,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5693,Z982,Z982⟩,⟨Z1731,Z6954,Z1731,Z1731⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z233 65),Z5000,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,Z6032,Z1127,Z1127⟩,⟨Z1985,(R Z7314 u16 16),Z1985,Z1985⟩,Z2946⟩,⟨⟨Z396,Z5306,Z396,Z396⟩,⟨Z1353,Z6364,Z1353,Z1353⟩,⟨Z2205,Z7496,Z2205,Z2205⟩,(R Z3235 u64 64)⟩,⟨⟨Z602,(R (R Z5559 u23 23) u87 87),Z602,Z602⟩,⟨Z1505,(R Z6775 u16 16),Z1505,Z1505⟩,(R u45 Z2332 45),Z3601⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1000 20),Z5741,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1784,Z7018,Z1784,Z1784⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z294 u78 78),Z5049,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1241,(R Z6108 u16 16),Z1241,Z1241⟩,⟨Z2026,(R Z7339 u16 16),Z2026,Z2026⟩,(R Z2994 u124 124)⟩,⟨⟨Z459,Z5442,Z459,Z459⟩,⟨Z1389,Z6434,Z1389,Z1389⟩,⟨(R u107 Z2236 107),Z7628,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3322⟩,⟨⟨(R u45 Z634 45),(R (R Z5586 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1532 30),Z6808,(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4900 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R Z5812 u56 56) u120 120),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1869,(R Z7180 u16 16),Z1869,Z1869⟩,Z2754⟩,⟨⟨Z344,(R (R Z5230 u23 23) u87 87),Z344,Z344⟩,⟨Z1290,Z6196,Z1290,Z1290⟩,⟨Z2060,(R Z7383 u16 16),Z2060,Z2060⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z508 u78 78),(R (R Z5511 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1413,Z6548,Z1413,Z1413⟩,(R u60 (R u43 Z2252 43) 60),Z3439⟩,⟨⟨Z761,Z5607,Z761,Z761⟩,⟨Z1588,Z6867,Z1588,Z1588⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3764⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4969 u23 23) u87 87),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 Z1103 30),Z5972,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u109 Z1924 109),Z7279,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2787⟩,⟨⟨(R Z377 u16 16),Z5256,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1319 30),Z6296,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2100 u120 120),Z7419,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z556 107),(R (R Z5532 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1442,Z6719,Z1442,Z1442⟩,(R u109 Z2314 109),Z3498⟩,⟨⟨(R Z825 u78 78),(R (R Z5649 u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1625,(R Z6922 u16 16),Z1625,Z1625⟩,(R u49 Z2531 49),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4780 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z986 u81 81) u84 84),Z5701,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1756 u33 33),Z6964,(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2616 113)⟩,⟨⟨Z247,Z5010,Z247,Z247⟩,⟨Z1134,Z6044,Z1134,Z1134⟩,⟨Z1989,(R Z7320 u16 16),Z1989,Z1989⟩,(R u60 Z2960 60)⟩,⟨⟨Z400,(R (R Z5418 u23 23) u87 87),Z400,Z400⟩,⟨(R Z1358 u94 94),Z6396,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2222 43),Z7526,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3246 128)⟩,⟨⟨Z608,(R (R Z5565 u23 23) u87 87),Z608,Z608⟩,⟨(R Z1514 u94 94),Z6781,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 (R u14 Z2336 14) 45),Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4838,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1004 20),(R (R Z5749 u56 56) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u107 Z1819 107),(R Z7037 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z298 u78 78),(R (R Z5208 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1253 u84 84) u120 120),Z6120,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2041,(R Z7348 u16 16),Z2041,Z2041⟩,(R Z2998 u124 124)⟩,⟨⟨(R u14 Z477 14),(R (R Z5460 u56 56) u120 120),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1395,Z6442,Z1395,Z1395⟩,⟨(R u107 Z2240 107),Z7673,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3339⟩,⟨⟨(R u109 Z663 109),Z5593,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 (R u14 Z1536 14) 30),Z6823,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,(R u109 (R u107 Z2420 107) 109),Z3715⟩⟩,⟨⟨⟨Z141,Z4925,Z141,Z141⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z5828 u56 56) u120 120),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1877,Z7191,Z1877,Z1877⟩,(R Z2760 u56 56)⟩,⟨⟨(R Z351 u87 87),Z5235,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1301 u81 81),(R Z6240 u16 16),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2077,(R Z7389 u16 16),Z2077,Z2077⟩,(R u60 Z3076 60)⟩,⟨⟨Z512,(R (R Z5515 u23 23) u87 87),Z512,Z512⟩,⟨(R u60 Z1420 60),Z6604,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u107 Z2273 107),Z3458⟩,⟨⟨Z775,Z5618,Z775,Z775⟩,⟨Z1602,Z6872,Z1602,Z1602⟩,(R u113 Z2511 113),Z3813⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4977 u23 23) u87 87),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1107,Z5982,Z1107,Z1107⟩,⟨Z1943,(R Z7296 u16 16),Z1943,Z1943⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z381,Z5268,Z381,Z381⟩,⟨(R u30 Z1325 30),Z6304,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7430,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3153⟩,⟨⟨Z565,(R (R Z5537 u23 23) u87 87),Z565,Z565⟩,⟨(R Z1462 u124 124),Z6727,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2319 109),Z3521⟩,⟨⟨Z883,Z5657,Z883,Z883⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6927 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2551 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4815 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z992 20),Z5715,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1772,Z6972,Z1772,Z1772⟩,(R u60 (R u20 Z2648 20) 60)⟩,⟨⟨(R u14 Z267 14),Z5023,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1143 u94 94),Z6056,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1993,(R Z7325 u16 16),Z1993,Z1993⟩,Z2978⟩,⟨⟨Z405,(R (R (R (R Z5427 u23 23) u56 56) u87 87) u120 120),Z405,Z405⟩,⟨Z1362,Z6410,Z1362,Z1362⟩,⟨(R u107 Z2227 107),Z7571,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 Z3300 128)⟩,⟨⟨Z613,(R (R (R (R Z5573 u23 23) u56 56) u87 87) u120 120),Z613,Z613⟩,⟨Z1518,Z6788,Z1518,Z1518⟩,(R u109 Z2357 109),Z3619⟩⟩,⟨⟨⟨Z88,Z4866,Z88,Z88⟩,⟨(R u20 Z1008 20),Z5777,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1833 u97 97),(R Z7063 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2714 113)⟩,⟨⟨Z309,Z5221,Z309,Z309⟩,⟨(R Z1276 u17 17),Z6152,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2048,(R Z7357 u16 16),Z2048,Z2048⟩,(R u43 Z3018 43)⟩,⟨⟨Z489,Z5476,Z489,Z489⟩,⟨Z1403,Z6464,Z1403,Z1403⟩,⟨(R u43 Z2244 43),Z7743,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3399⟩,⟨⟨(R u30 (R u14 Z691 14) 30),Z5598,(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨Z1572,Z6833,Z1572,Z1572⟩,(R (R Z2458 u16 16) u64 64),Z3735⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4936,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1095,Z5855,Z1095,Z1095⟩,⟨Z1884,Z7228,Z1884,Z1884⟩,Z2778⟩,⟨⟨Z356,Z5241,Z356,Z356⟩,⟨(R Z1306 u81 81),(R Z6253 u16 16),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2084,Z7399,Z2084,Z2084⟩,(R u45 Z3108 45)⟩,⟨⟨(R u43 Z530 43),(R (R Z5520 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 Z1426 60),Z6624,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2300 45),Z3464⟩,⟨⟨Z810,Z5630,Z810,Z810⟩,⟨Z1610,Z6904,Z1610,Z1610⟩,Z2522,Z3830⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4982,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,Z6000,Z1111,Z1111⟩,⟨Z1962,(R Z7301 u16 16),Z1962,Z1962⟩,Z2893⟩,⟨⟨Z385,Z5287,Z385,Z385⟩,⟨Z1336,Z6332,Z1336,Z1336⟩,⟨Z2177,Z7448,Z2177,Z2177⟩,(R u128 Z3186 128)⟩,⟨⟨Z589,(R (R (R (R Z5547 u23 23) u56 56) u87 87) u120 120),Z589,Z589⟩,⟨Z1466,Z6758,Z1466,Z1466⟩,(R u109 Z2323 109),Z3553⟩,⟨⟨Z927,Z5662,Z927,Z927⟩,⟨Z1659,Z6933,Z1659,Z1659⟩,(R u113 Z2555 113),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4740,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z934 u81 81),Z5682,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u128 Z1670 128),Z6944,(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z227 65),Z4991,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,Z6012,Z1122,Z1122⟩,⟨Z1981,(R Z7309 u16 16),Z1981,Z1981⟩,(R u113 Z2934 113)⟩,⟨⟨Z393,Z5301,Z393,Z393⟩,⟨Z1347,Z6350,Z1347,Z1347⟩,⟨Z2202,Z7479,Z2202,Z2202⟩,(R Z3209 u94 94)⟩,⟨⟨Z594,(R (R (R (R Z5555 u23 23) u56 56) u87 87) u120 120),Z594,Z594⟩,⟨Z1479,(R Z6771 u16 16),Z1479,Z1479⟩,(R u109 Z2328 109),Z3578⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4822 u23 23) u56 56) u87 87) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z997 20),Z5730,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1780 u97 97),Z6996,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z286,Z5042,Z286,Z286⟩,⟨(R u20 Z1213 20),Z6084,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2018,(R Z7335 u16 16),Z2018,Z2018⟩,Z2991⟩,⟨⟨(R u65 Z446 65),Z5438,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,Z6426,Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z7593,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z618,(R (R Z5580 u23 23) u87 87),Z618,Z618⟩,⟨(R u30 (R u14 Z1527 14) 30),Z6798,(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,(R Z2381 u78 78),Z3639⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4894 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1064 u17 17) u23 23),Z5794,(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨Z1862,(R Z7176 u16 16),Z1862,Z1862⟩,(R u113 Z2726 113)⟩,⟨⟨Z333,(R (R Z5227 u23 23) u87 87),Z333,Z333⟩,⟨Z1284,Z6182,Z1284,Z1284⟩,⟨Z2054,(R Z7375 u16 16),Z2054,Z2054⟩,(R u107 Z3045 107)⟩,⟨⟨Z505,(R (R Z5505 u56 56) u120 120),Z505,Z505⟩,⟨Z1410,Z6496,Z1410,Z1410⟩,(R u43 Z2249 43),Z3434⟩,⟨⟨(R Z749 u16 16),Z5603,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,Z6857,Z1582,Z1582⟩,(R u49 Z2492 49),Z3761⟩⟩,⟨⟨⟨Z180,(R (R Z4966 u23 23) u87 87),Z180,Z180⟩,⟨(R u30 Z1100 30),Z5956,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1889,Z7252,Z1889,Z1889⟩,(R Z2783 u120 120)⟩,⟨⟨Z372,Z5247,Z372,Z372⟩,⟨(R u30 Z1314 30),(R Z6280 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2096 u120 120),Z7411,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z548 107),(R (R (R (R Z5528 u23 23) u56 56) u87 87) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 Z1432 60),(R Z6715 u16 16),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2311 45),Z3493⟩,⟨⟨Z821,(R (R Z5643 u56 56) u120 120),Z821,Z821⟩,⟨(R Z1622 u87 87),(R Z6918 u16 16),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u49 Z2527 49),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4770 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z5696,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨Z1742,Z6959,Z1742,Z1742⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z237 65),Z5001,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,(R Z6038 u16 16),Z1128,Z1128⟩,⟨Z1986,(R Z7315 u16 16),Z1986,Z1986⟩,(R u60 Z2949 60)⟩,⟨⟨Z397,(R (R Z5308 u56 56) u120 120),Z397,Z397⟩,⟨(R Z1354 u94 94),Z6372,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2206,Z7502,Z2206,Z2206⟩,(R Z3236 u64 64)⟩,⟨⟨Z603,(R (R Z5561 u23 23) u87 87),Z603,Z603⟩,⟨Z1509,(R Z6777 u16 16),Z1509,Z1509⟩,(R u45 (R u14 Z2333 14) 45),Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1001 20),(R (R Z5743 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u43 Z1789 43),Z7022,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2686 49)⟩,⟨⟨(R Z295 u78 78),(R (R Z5052 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z6112,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2032,(R Z7341 u16 16),Z2032,Z2032⟩,(R Z2995 u124 124)⟩,⟨⟨(R u14 Z471 14),Z5443,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1390,Z6436,Z1390,Z1390⟩,⟨(R u107 Z2237 107),Z7647,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3325⟩,⟨⟨(R u109 Z657 109),Z5587,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R u14 Z1533 14) 30),Z6812,(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4922,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,(R (R Z5813 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1873,(R Z7183 u16 16),Z1873,Z1873⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z347 u87 87),(R (R (R (R Z5231 u23 23) u56 56) u87 87) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1292,Z6204,Z1292,Z1292⟩,⟨Z2062,(R Z7384 u16 16),Z2062,Z2062⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z509,(R (R Z5512 u23 23) u87 87),Z509,Z509⟩,⟨Z1416,Z6552,Z1416,Z1416⟩,(R u107 Z2269 107),Z3451⟩,⟨⟨Z772,Z5609,Z772,Z772⟩,⟨Z1591,Z6869,Z1591,Z1591⟩,(R u113 Z2506 113),Z3765⟩⟩,⟨⟨⟨Z189,(R (R Z4970 u23 23) u87 87),Z189,Z189⟩,⟨(R u30 Z1104 30),Z5976,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u109 Z1925 109),(R Z7293 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨(R Z378 u16 16),Z5257,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1320 30),Z6298,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R Z2101 u120 120),Z7424,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z557 107),(R (R Z5533 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1445,Z6721,Z1445,Z1445⟩,(R u109 Z2315 109),Z3501⟩,⟨⟨(R Z826 u78 78),Z5652,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u30 Z1626 30),(R Z6924 u16 16),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u49 Z2532 49),Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z4782,Z35,Z35⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5704 u56 56) u120 120),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1768,Z6966,Z1768,Z1768⟩,(R u113 Z2617 113)⟩,⟨⟨(R u14 Z258 14),Z5011,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1137,Z6050,Z1137,Z1137⟩,⟨Z1990,(R Z7321 u16 16),Z1990,Z1990⟩,(R u60 Z2962 60)⟩,⟨⟨Z401,(R (R Z5419 u23 23) u87 87),Z401,Z401⟩,⟨(R Z1359 u94 94),Z6402,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2224 43),Z7552,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3263⟩,⟨⟨Z610,(R (R (R (R Z5568 u23 23) u56 56) u87 87) u120 120),Z610,Z610⟩,⟨(R Z1515 u94 94),Z6783,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 (R u14 Z2338 14) 45),Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1005 20),(R (R Z5757 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u107 Z1827 107),(R Z7054 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z299 u78 78),Z5209,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,Z6124,Z1254,Z1254⟩,⟨Z2043,(R Z7351 u16 16),Z2043,Z2043⟩,Z2999⟩,⟨⟨(R u14 Z478 14),Z5473,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1397,Z6452,Z1397,Z1397⟩,⟨(R u107 Z2241 107),Z7678,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3388⟩,⟨⟨(R u109 Z664 109),(R (R Z5594 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 (R u14 Z1538 14) 30),Z6824,(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3716⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4926,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5833 u56 56) u120 120),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1879,Z7192,Z1879,Z1879⟩,Z2768⟩,⟨⟨(R Z352 u87 87),Z5236,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1302 u81 81),(R Z6242 u16 16),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2079,(R Z7390 u16 16),Z2079,Z2079⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z5516 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u20 Z1421 20),Z6612,(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u107 Z2275 107),Z3460⟩,⟨⟨Z776,(R (R Z5621 u56 56) u120 120),Z776,Z776⟩,⟨Z1604,Z6874,Z1604,Z1604⟩,(R u113 Z2512 113),Z3817⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z4978 u23 23) u87 87),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1108,Z5984,Z1108,Z1108⟩,⟨Z1955,(R Z7297 u16 16),Z1955,Z1955⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z382,Z5271,Z382,Z382⟩,⟨(R u30 Z1326 30),Z6312,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7432,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3158⟩,⟨⟨(R Z586 u16 16),(R (R (R (R Z5538 u23 23) u56 56) u87 87) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6732 u16 16),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u109 Z2320 109),Z3522⟩,⟨⟨(R u20 Z894 20),Z5658,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1656,(R Z6928 u16 16),Z1656,Z1656⟩,(R u113 Z2552 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4817 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z993 20),Z5716,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1775,Z6975,Z1775,Z1775⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z276,Z5024,Z276,Z276⟩,⟨(R Z1145 u94 94),Z6064,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1994,(R Z7327 u16 16),Z1994,Z1994⟩,Z2979⟩,⟨⟨Z406,(R (R Z5429 u23 23) u87 87),Z406,Z406⟩,⟨Z1365,Z6412,Z1365,Z1365⟩,⟨(R u107 Z2228 107),Z7573,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3306 128)⟩,⟨⟨Z614,(R (R Z5575 u23 23) u87 87),Z614,Z614⟩,⟨(R u30 (R u14 Z1522 14) 30),Z6789,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,(R u109 Z2358 109),Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4870,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1009 20),Z5778,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1837,Z7077,Z1837,Z1837⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z323 u23 23),(R (R Z5222 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1278 u17 17),Z6160,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2049,(R Z7358 u16 16),Z2049,Z2049⟩,(R u107 Z3037 107)⟩,⟨⟨Z495,(R (R Z5477 u56 56) u120 120),Z495,Z495⟩,⟨Z1404,Z6476,Z1404,Z1404⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7754,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3417⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5599,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1575,Z6840,Z1575,Z1575⟩,(R (R Z2459 u16 16) u64 64),Z3756⟩⟩,⟨⟨⟨Z172,(R (R Z4952 u23 23) u87 87),Z172,Z172⟩,⟨Z1096,Z5856,Z1096,Z1096⟩,⟨Z1885,Z7234,Z1885,Z1885⟩,Z2779⟩,⟨⟨Z357,Z5242,Z357,Z357⟩,⟨Z1307,(R Z6256 u16 16),Z1307,Z1307⟩,⟨Z2086,Z7401,Z2086,Z2086⟩,(R u45 Z3115 45)⟩,⟨⟨(R u43 Z531 43),(R (R Z5521 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u20 Z1427 20),Z6656,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u45 Z2301 45),Z3465⟩,⟨⟨Z811,Z5636,Z811,Z811⟩,⟨Z1611,Z6905,Z1611,Z1611⟩,(R u49 Z2523 49),Z3842⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4986,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1112 30),Z6005,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1972,(R Z7302 u16 16),Z1972,Z1972⟩,(R u49 Z2902 49)⟩,⟨⟨Z386,(R (R Z5288 u56 56) u120 120),Z386,Z386⟩,⟨Z1337,Z6334,Z1337,Z1337⟩,⟨Z2178,Z7449,Z2178,Z2178⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z590 u16 16),(R (R Z5549 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1467 30),(R Z6764 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u109 Z2324 109),Z3557⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5663,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u128 Z1660 128),Z6934,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2556 113),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z5685,Z936,Z936⟩,⟨(R u128 Z1671 128),Z6947,(R u128 Z1671 128),(R u128 Z1671 128)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z231 65),Z4992,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,Z6016,Z1124,Z1124⟩,⟨Z1982,(R Z7310 u16 16),Z1982,Z1982⟩,(R u113 Z2937 113)⟩,⟨⟨Z394,(R (R Z5303 u56 56) u120 120),Z394,Z394⟩,⟨Z1348,Z6354,Z1348,Z1348⟩,⟨Z2203,Z7480,Z2203,Z2203⟩,Z3211⟩,⟨⟨Z597,(R (R Z5557 u23 23) u87 87),Z597,Z597⟩,⟨Z1503,(R Z6773 u16 16),Z1503,Z1503⟩,(R u45 Z2330 45),Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4824 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z998 20),(R (R Z5734 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1781 u97 97),Z6997,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z289,Z5045,Z289,Z289⟩,⟨(R u20 Z1218 20),Z6086,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2020,(R Z7337 u16 16),Z2020,Z2020⟩,Z2992⟩,⟨⟨(R u65 Z449 65),(R (R Z5439 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,Z6430,Z1387,Z1387⟩,⟨(R u107 Z2234 107),Z7608,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R (R (R Z5582 u23 23) u56 56) u87 87) u120 120),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u30 (R u14 Z1529 14) 30),Z6800,(R u30 (R u14 Z1529 14) 30),(R u30 (R u14 Z1529 14) 30)⟩,(R u45 (R u43 Z2383 43) 45),Z3656⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4896,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5798 u56 56) u120 120),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1866,(R Z7177 u16 16),Z1866,Z1866⟩,Z2731⟩,⟨⟨Z335,(R (R Z5228 u23 23) u87 87),Z335,Z335⟩,⟨Z1286,Z6186,Z1286,Z1286⟩,⟨Z2056,(R Z7379 u16 16),Z2056,Z2056⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z506 u78 78),(R (R Z5509 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1411,Z6516,Z1411,Z1411⟩,(R u60 (R u43 Z2250 43) 60),Z3436⟩,⟨⟨Z750,(R (R Z5604 u56 56) u120 120),Z750,Z750⟩,⟨Z1584,Z6858,Z1584,Z1584⟩,(R u49 Z2495 49),Z3762⟩⟩,⟨⟨⟨Z182,(R (R Z4967 u23 23) u87 87),Z182,Z182⟩,⟨Z1101,Z5960,Z1101,Z1101⟩,⟨(R u45 Z1892 45),Z7253,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z374 u16 16),Z5253,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1317,(R Z6284 u16 16),Z1317,Z1317⟩,⟨(R Z2098 u120 120),Z7413,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z551 107),(R (R Z5530 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6716,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u45 Z2312 45),Z3495⟩,⟨⟨Z822,Z5645,Z822,Z822⟩,⟨(R Z1623 u87 87),(R Z6919 u16 16),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u49 Z2528 49),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z5697,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨(R Z1754 u33 33),Z6961,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z239 65),Z5007,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,(R Z6040 u16 16),Z1131,Z1131⟩,⟨Z1987,(R Z7316 u16 16),Z1987,Z1987⟩,(R u60 Z2958 60)⟩,⟨⟨Z398,(R (R Z5309 u56 56) u120 120),Z398,Z398⟩,⟨(R Z1355 u94 94),Z6384,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2213 43),Z7507,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3238 128)⟩,⟨⟨Z605,(R (R (R (R Z5562 u23 23) u56 56) u87 87) u120 120),Z605,Z605⟩,⟨Z1510,Z6779,Z1510,Z1510⟩,(R u45 Z2334 45),Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4834 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1002 20),Z5745,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u107 Z1815 107),Z7027,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2687 49)⟩,⟨⟨Z296,(R (R Z5053 u56 56) u120 120),Z296,Z296⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z6116,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2035,(R Z7343 u16 16),Z2035,Z2035⟩,(R Z2996 u124 124)⟩,⟨⟨(R u14 Z472 14),(R (R Z5450 u56 56) u120 120),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1391,Z6438,Z1391,Z1391⟩,⟨(R u107 Z2238 107),Z7648,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3326⟩,⟨⟨(R u109 Z659 109),Z5590,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1534 30),Z6813,(R u30 Z1534 30),(R u30 Z1534 30)⟩,(R u109 (R u107 Z2409 107) 109),Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4923 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,(R (R Z5819 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1875,(R Z7184 u16 16),Z1875,Z1875⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z349 u87 87),(R (R Z5233 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1293,Z6216,Z1293,Z1293⟩,⟨Z2064,(R Z7386 u16 16),Z2064,Z2064⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z5513 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1417 60),Z6556,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u107 Z2270 107),Z3452⟩,⟨⟨Z773,(R (R Z5613 u56 56) u120 120),Z773,Z773⟩,⟨Z1599,Z6870,Z1599,Z1599⟩,(R u113 Z2507 113),Z3773⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4974 u23 23) u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1105,Z5978,Z1105,Z1105⟩,⟨(R u109 Z1931 109),(R Z7294 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2827⟩,⟨⟨(R Z379 u16 16),(R (R Z5264 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1322,Z6300,Z1322,Z1322⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7426,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z558 107),(R (R Z5535 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1451,Z6725,Z1451,Z1451⟩,(R u109 Z2316 109),Z3512⟩,⟨⟨(R Z827 u78 78),Z5653,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1627 30),(R Z6925 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u113 Z2549 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4813 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z990 20),Z5707,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1770,Z6967,Z1770,Z1770⟩,Z2626⟩,⟨⟨(R u14 Z261 14),Z5019,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1140,Z6052,Z1140,Z1140⟩,⟨Z1991,(R Z7322 u16 16),Z1991,Z1991⟩,Z2965⟩,⟨⟨Z403,(R (R Z5420 u23 23) u87 87),Z403,Z403⟩,⟨Z1360,Z6404,Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z7557,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 Z3293 128)⟩,⟨⟨Z611,(R (R Z5570 u23 23) u87 87),Z611,Z611⟩,⟨(R Z1516 u94 94),Z6785,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u45 (R u14 Z2339 14) 45),Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4855 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1006 20),(R (R Z5770 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u107 Z1828 107),(R Z7056 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2712 113)⟩,⟨⟨Z300,Z5211,Z300,Z300⟩,⟨Z1255,Z6132,Z1255,Z1255⟩,⟨Z2044,(R Z7354 u16 16),Z2044,Z2044⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z483,Z5474,Z483,Z483⟩,⟨Z1400,Z6456,Z1400,Z1400⟩,⟨Z2242,Z7683,Z2242,Z2242⟩,Z3390⟩,⟨⟨(R Z665 u78 78),Z5596,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 (R u14 Z1539 14) 30),Z6825,(R u30 (R u14 Z1539 14) 30),(R u30 (R u14 Z1539 14) 30)⟩,Z2435,Z3719⟩⟩,⟨⟨⟨Z159,(R (R Z4933 u56 56) u120 120),Z159,Z159⟩,⟨(R Z1093 u81 81),(R (R Z5843 u56 56) u120 120),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1880,Z7200,Z1880,Z1880⟩,Z2769⟩,⟨⟨Z353,Z5239,Z353,Z353⟩,⟨(R Z1304 u81 81),(R Z6246 u16 16),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2080,(R Z7393 u16 16),Z2080,Z2080⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u43 Z522 43),(R (R (R (R Z5517 u23 23) u56 56) u87 87) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6616,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u107 Z2277 107),Z3462⟩,⟨⟨Z808,Z5624,Z808,Z808⟩,⟨Z1605,(R Z6885 u16 16),Z1605,Z1605⟩,(R u113 Z2515 113),Z3823⟩⟩,⟨⟨⟨Z194,Z4980,Z194,Z194⟩,⟨(R u30 Z1109 30),Z5988,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1956,(R Z7299 u16 16),Z1956,Z1956⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z383,(R (R Z5281 u56 56) u120 120),Z383,Z383⟩,⟨Z1327,Z6320,Z1327,Z1327⟩,⟨Z2155,Z7434,Z2155,Z2155⟩,(R u30 Z3176 30)⟩,⟨⟨(R Z587 u16 16),(R (R Z5540 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6742,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u109 Z2321 109),Z3524⟩,⟨⟨(R Z908 u17 17),(R (R Z5659 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1657,(R Z6930 u16 16),Z1657,Z1657⟩,(R u113 Z2553 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4818 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z994 20),(R (R Z5721 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1776,Z6977,Z1776,Z1776⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z277,(R (R Z5025 u56 56) u120 120),Z277,Z277⟩,⟨(R Z1146 u94 94),Z6070,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1995,(R Z7328 u16 16),Z1995,Z1995⟩,Z2982⟩,⟨⟨(R u1 Z414 1),(R (R Z5430 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,Z6418,Z1371,Z1371⟩,⟨(R u107 Z2229 107),Z7574,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z615,(R (R Z5576 u23 23) u87 87),Z615,Z615⟩,⟨(R u30 Z1523 30),Z6794,(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R u109 Z2360 109),Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4872 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1014 20),(R (R Z5785 u56 56) u120 120),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1849,(R Z7173 u16 16),Z1849,Z1849⟩,(R u113 Z2719 113)⟩,⟨⟨Z328,(R (R Z5223 u23 23) u87 87),Z328,Z328⟩,⟨(R Z1279 u17 17),(R Z6170 u16 16),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z2050,(R Z7360 u16 16),Z2050,Z2050⟩,(R u107 Z3041 107)⟩,⟨⟨Z499,Z5481,Z499,Z499⟩,⟨Z1407,Z6478,Z1407,Z1407⟩,⟨(R u43 Z2246 43),Z7759,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3418⟩,⟨⟨(R Z746 u16 16),Z5600,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1576,Z6842,Z1576,Z1576⟩,(R (R Z2460 u16 16) u64 64),Z3758⟩⟩,⟨⟨⟨Z174,Z4953,Z174,Z174⟩,⟨(R u30 Z1097 30),(R (R Z5858 u56 56) u120 120),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1886,Z7238,Z1886,Z1886⟩,Z2780⟩,⟨⟨Z359,(R (R Z5243 u56 56) u120 120),Z359,Z359⟩,⟨(R u30 Z1308 30),(R Z6264 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2088,Z7405,Z2088,Z2088⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z542 107),(R (R Z5522 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6676,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u45 Z2306 45),Z3467⟩,⟨⟨Z812,Z5638,Z812,Z812⟩,⟨Z1614,Z6907,Z1614,Z1614⟩,(R u49 Z2524 49),Z3845⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4987 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1113 30),Z6006,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1973,(R Z7303 u16 16),Z1973,Z1973⟩,(R u113 Z2921 113)⟩,⟨⟨Z387,Z5290,Z387,Z387⟩,⟨Z1341,Z6336,Z1341,Z1341⟩,⟨Z2197,Z7451,Z2197,Z2197⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z591 u16 16),(R (R Z5550 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1468 30),(R Z6766 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u109 Z2325 109),Z3561⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5666,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u128 Z1661 128),Z6936,(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u113 Z2557 113),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26891 ok26891)
