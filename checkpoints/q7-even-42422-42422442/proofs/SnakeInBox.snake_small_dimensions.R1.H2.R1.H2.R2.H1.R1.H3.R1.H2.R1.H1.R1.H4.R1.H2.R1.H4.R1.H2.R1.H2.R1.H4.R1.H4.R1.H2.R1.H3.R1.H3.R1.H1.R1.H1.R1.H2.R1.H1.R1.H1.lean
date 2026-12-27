import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s41293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664461525) (lf 130856044576824) (lf 57349)) (node (lf 33537050976269) (lf 3178869) (lf 7674647266661679644710) (lf 33537050976269)) (node (lf 11511025036863824265240) (lf 6420223629252828135454) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2023575) (lf 136352864600136) (lf 2023575) (lf 2023575))) (node (node (lf 79791760605869319544422404) (lf 1139548161054572732) (lf 6936714436824497684488) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 13423370312) (lf 1071971067906097200) (lf 31338833174565)) (node (lf 12953567420) (lf 7600842277067709333544) (lf 12953567420) (lf 12953567420)) (node (lf 876611) (lf 950340894631034892) (lf 876611) (lf 876611))) (node (node (lf 43433863553039) (lf 3227941) (lf 747675606690611214) (lf 43433863553039)) (node (lf 61026184060967) (lf 918817891967795224) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302231115) (lf 1144026467081896012) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 950362885400789012) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013756563) (lf 3342661) (lf 9003056024455457079316) (lf 12013756563)) (node (lf 64324987412501) (lf 1116979577059786780) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843418185) (lf 131953475846196) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762097385646) (lf 122606955462698) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 1204363) (lf 17114800375) (lf 1098981670956818492) (lf 1204363)) (node (lf 303139) (lf 3441021) (lf 9002857875967457067046) (lf 303139)) (node (lf 94905178124558541550600218) (lf 9371729702649489375262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761931) (lf 136353669906516) (lf 761931) (lf 761931))) (node (node (lf 110512261177481) (lf 8523817073) (lf 6936777487219280986120) (lf 110512261177481)) (node (lf 57728186064937) (lf 105562780172304) (lf 8560145031993947045938) (lf 57728186064937)) (node (lf 97926681115943859833552900) (lf 918839888374759464) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 950367282910494732) (lf 7852597349) (lf 7852597349))) (node (node (lf 113810124955787) (lf 3309867) (lf 7231970431693979353102) (lf 113810124955787)) (node (lf 131403384971431) (lf 7822176175558769311768) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 819750793585803310) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 950357388916310052) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235077) (lf 3457359) (lf 855774093315014692) (lf 117108257235077)) (node (lf 103915996995749) (lf 1409052) (lf 103915996995749) (lf 103915996995749)) (node (lf 941365585509941392) (lf 131953610063926) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584194609) (lf 116010422517808) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 11074084997) (lf 113643491687329514818043960) (lf 1071972722945146948) (lf 11074084997)) (node (lf 125906229469349) (lf 107213927677976) (lf 8781496949281563050026) (lf 125906229469349)) (node (lf 138551351550132) (lf 954868684722700318) (lf 138551351550132) (lf 138551351550132)) (node (lf 1728715) (lf 950336496316022792) (lf 1728715) (lf 1728715))) (node (node (lf 13624254603) (lf 3178761) (lf 7674728314962298044424) (lf 13624254603)) (node (lf 58827831894059) (lf 95667175669776) (lf 1071961172301299768) (lf 58827831894059)) (node (lf 15503794375) (lf 139649252048936) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1004396184921784334) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854089) (lf 3375413) (lf 7010510426915794632724) (lf 26939175854089)) (node (lf 1369155862660497448) (lf 7379508360984463310872) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 990906280989769868) (lf 113261375242286) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13429734148749317144652) (lf 1071972720797663268) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268893319) (lf 3359067) (lf 936838887815708708) (lf 10268893319)) (node (lf 31339772796967) (lf 105565330522140) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 16107044922) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8255332403) (lf 14160855088) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 9597689991) (lf 16980599019) (lf 134154579509356) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 138551552737404) (lf 130849266139184) (lf 88859811084653856798556166)) (node (lf 140200686117047) (lf 138549069316126) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353229) (lf 116007603994632) (lf 16980353229) (lf 16980353229))) (node (node (lf 95117487743115) (lf 3408153) (lf 846753699786522636) (lf 95117487743115)) (node (lf 95119232770189) (lf 1116998270368808976) (lf 1044938474891575356) (lf 95119232770189)) (node (lf 128107132035271) (lf 1080962878159061044) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 122605076840462) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059465) (lf 3440955) (lf 855765297222058004) (lf 114908697059465)) (node (lf 133602945163411) (lf 12886147096) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405666967695) (lf 12080070708) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 950367284655325222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 972861642219094152) (lf 3309929) (lf 6936741474914936373286) (lf 972861642219094152)) (node (lf 135802505322663) (lf 131954281152540) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 1080980471687282772) (lf 581655) (lf 581655)) (node (lf 112434676557187077582389300) (lf 936846585403932722) (lf 112434676557187077582389300) (lf 112434676557187077582389300))))) (node (node (node (node (lf 155655) (lf 9298276040563618513076) (lf 950363987596787772) (lf 155655)) (node (lf 86441664369572064459407374) (lf 3252619) (lf 846767993437749286) (lf 86441664369572064459407374)) (node (lf 11511308765289616048152) (lf 92369580261406) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8120901717) (lf 9298113888429124780108) (lf 8120901717) (lf 8120901717))) (node (node (lf 92918464454791) (lf 69826975227967) (lf 747672308692598792) (lf 92918464454791)) (node (lf 26940786663433) (lf 14228676692) (lf 130849266565168) (lf 26940786663433)) (node (lf 614467) (lf 7379508369780556333096) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 950352989259120652) (lf 1925349) (lf 1925349))) (node (node (lf 81604190059559036492267526) (lf 3162407) (lf 6936741461720796839950) (lf 81604190059559036492267526)) (node (lf 34637770743847) (lf 1134990677302804504) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893214411) (lf 1117009267364134996) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 950373880517230612) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 29139004497941) (lf 3424585) (lf 6567788577942053109796) (lf 29139004497941)) (node (lf 31339638464533) (lf 105564390883356) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226405969936) (lf 105565330554934) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584211053) (lf 950367284923760682) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 1089541) (lf 16577880247) (lf 1044951124778221630) (lf 1089541)) (node (lf 1351717) (lf 3408255) (lf 801734195918815274) (lf 1351717)) (node (lf 33539064504349) (lf 9150395795362336374814) (lf 33539064504349) (lf 33539064504349)) (node (lf 614427) (lf 136355548954736) (lf 614427) (lf 614427))) (node (node (lf 7379454313395251101828) (lf 3162371) (lf 846751500763332616) (lf 7379454313395251101828)) (node (lf 89464347826477860678582280) (lf 864783497095872528) (lf 9002947954557074407474) (lf 89464347826477860678582280)) (node (lf 125907571875973) (lf 1116998271979421736) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 1044957718492545036) (lf 7315693637) (lf 7315693637))) (node (node (lf 113811198828687) (lf 3457327) (lf 8781496933888400261134) (lf 113811198828687)) (node (lf 105015105872015) (lf 810742501127651352) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 9371765740242601426990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960523) (lf 122606552809508) (lf 7449960523) (lf 7449960523))) (node (node (lf 954846693886673028) (lf 3375445) (lf 1098968476816900132) (lf 954846693886673028)) (node (lf 134702322573477) (lf 105564793585692) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 112163071557690) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 14160429104) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 13221601413) (lf 136905708437736) (lf 1044957723055947856) (lf 13221601413)) (node (lf 810742502202318980) (lf 13087473688) (lf 846774590507466800) (lf 810742502202318980)) (node (lf 34638576148527) (lf 1144019869072605214) (lf 34638576148527) (lf 34638576148527)) (node (lf 1663131) (lf 950340894362599432) (lf 1663131) (lf 1663131))) (node (node (lf 11476885643) (lf 3178765) (lf 9002947931467330224136) (lf 11476885643)) (node (lf 10994736874783047434250) (lf 98965710602256) (lf 114356457701432) (lf 10994736874783047434250)) (node (lf 8486430125394151096454) (lf 95669054816302) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 116008006647822) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140957193) (lf 3522869) (lf 846758097833033748) (lf 1140957193)) (node (lf 1369155862660448272) (lf 8855247886883911794712) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 61028331806735) (lf 131953073193006) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 950352991003951142) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3539291) (lf 1098968476816965668) (lf 10671546503)) (node (lf 31339772698647) (lf 954863182198259740) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 13423345736) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 134154579509296) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208351879) (lf 8389615733) (lf 5239505895649074839560) (lf 11208351879)) (node (lf 100616656707719) (lf 1144021519413788718) (lf 936852081955274800) (lf 100616656707719)) (node (lf 105015642808479) (lf 783720904437121064) (lf 105015642808479) (lf 105015642808479)) (node (lf 1040479) (lf 1004407179635572744) (lf 1040479) (lf 1040479))) (node (node (lf 112709673787525) (lf 3391773) (lf 1071933684510556172) (lf 112709673787525)) (node (lf 103365704237220) (lf 116557896908816) (lf 8781695118660283990078) (lf 103365704237220)) (node (lf 128107668906181) (lf 1116992774689718326) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 738671708319547412) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 936828446616682632) (lf 3178813) (lf 1098959680723943444) (lf 936828446616682632)) (node (lf 133052988022930) (lf 109961363914776) (lf 133052988022930) (lf 133052988022930)) (node (lf 8781650092566125297862) (lf 12886376500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735727) (lf 1044951123167608870) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118757524668552) (lf 3244397) (lf 91263223595046) (lf 118757524668552)) (node (lf 1107986125593821334) (lf 13422362652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 16107700336) (lf 1827033) (lf 1827033)) (node (lf 139104933028083) (lf 1098994319501459506) (lf 139104933028083) (lf 139104933028083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298276040562678857908) (lf 1044951124644003900) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 3449251) (lf 1044926379994841126) (lf 999903581552459918)) (node (lf 67624193466427) (lf 918828892587393054) (lf 67624193466427) (lf 67624193466427)) (node (lf 8120901657) (lf 139651667968076) (lf 8120901657) (lf 8120901657))) (node (node (lf 110512261111943) (lf 140204310388927) (lf 6936741458422261956616) (lf 110512261111943)) (node (lf 57727112241161) (lf 17047249022) (lf 1044932977064607794) (lf 57727112241161)) (node (lf 1613893) (lf 819747495050919976) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 950357387305697292) (lf 1990887) (lf 1990887))) (node (node (lf 113809185431691) (lf 3326247) (lf 1098956382188994574) (lf 113809185431691)) (node (lf 61026049810447) (lf 7822131139562495524888) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 17047060606) (lf 13893197963) (lf 13893197963)) (node (lf 132506789159081) (lf 1071972719723921428) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 3342667) (lf 7674593222366639472676) (lf 46732801187861)) (node (lf 64325524299813) (lf 11274616860) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178595529) (lf 1116998272918945846) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 1044951123436044330) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1409392645) (lf 9372063017957968363702) (lf 1071972722542493758) (lf 1409392645)) (node (lf 10773348927599102173218) (lf 3244417) (lf 9002812842170206535722) (lf 10773348927599102173218)) (node (lf 1423171021246464028) (lf 100066161770526) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1810643) (lf 139654620758136) (lf 1810643) (lf 1810643))) (node (node (lf 1138699) (lf 3252619) (lf 1098953083654176776) (lf 1138699)) (node (lf 128104447385737) (lf 783720902826508304) (lf 855787287454646328) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 113260972589096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1071979316256817164) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600842271574581174410) (lf 3260721) (lf 738671706507608084) (lf 7600842271574581174410)) (node (lf 1071961176664260774) (lf 11543969816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114897932) (lf 1144009971319914542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 950367284521107492) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087250813060) (lf 3490133) (lf 7231925407792333471780) (lf 954862087250813060)) (node (lf 134702859460757) (lf 1135002771930857500) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728707) (lf 131954281152570) (lf 1728707) (lf 1728707)) (node (lf 132507124957392) (lf 116011227922480) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 7231862348606289805445) (lf 136905574121688) (lf 1098994321514725456) (lf 7231862348606289805445)) (node (lf 1026919682631049348) (lf 13087522846) (lf 97863783039024) (lf 1026919682631049348)) (node (lf 69823216705583) (lf 113260301500446) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241820749) (lf 950350789967396872) (lf 6241820749) (lf 6241820749))) (node (node (lf 15944059559947) (lf 3326221) (lf 6567779557548658819084) (lf 15944059559947)) (node (lf 129204227498123) (lf 100065222246416) (lf 8560145037491505184828) (lf 129204227498123)) (node (lf 57729259970569) (lf 1080959579624177710) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 950363984509779982) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957261) (lf 3473719) (lf 1071938082557001748) (lf 5435957261)) (node (lf 32439284424723) (lf 7822239225953552613400) (lf 32439284424723) (lf 32439284424723)) (node (lf 100948774286038799349235726) (lf 9298239972726016966702) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324271) (lf 950357389050527782) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1677893641) (lf 3195235) (lf 846766897147379748) (lf 1677893641)) (node (lf 93696104730989123407855654) (lf 12885377052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 13691781196) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 846774592051052594) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7305658333200028598407) (lf 68727329366077) (lf 639585917098639368) (lf 7305658333200028598407)) (node (lf 127005338427527) (lf 13087719478) (lf 1098981670956531760) (lf 127005338427527)) (node (lf 864796144030826654) (lf 11544100904) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826975) (lf 1044951121154342920) (lf 1826975) (lf 1826975))) (node (node (lf 918813498284261508) (lf 3359007) (lf 8560136003903971360780) (lf 918813498284261508)) (node (lf 103365704188044) (lf 138548129792016) (lf 1098986069003436100) (lf 103365704188044)) (node (lf 128107668906121) (lf 131952938975290) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 950352989795991572) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3422724115) (lf 3309885) (lf 8560145015501272629268) (lf 3422724115)) (node (lf 31339638579237) (lf 116558433779736) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092016033906830) (lf 109963242962996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407411798191) (lf 1071972720931880998) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 3959676955) (lf 3162479) (lf 936839987327270950) (lf 3959676955)) (node (lf 66524279136309) (lf 1080980466318344220) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728711) (lf 1117024661869101168) (lf 1728711) (lf 1728711)) (node (lf 139104664576181) (lf 122608297689144) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1597573) (lf 8121147447) (lf 1071972722408276028) (lf 1597573)) (node (lf 2080612369) (lf 3219847) (lf 7674692302657953431590) (lf 2080612369)) (node (lf 32439015923739) (lf 864786796570329118) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 138552290541646) (lf 16711885001) (lf 16711885001))) (node (node (lf 92919001325701) (lf 1148553160883421374) (lf 846751500763267080) (lf 92919001325701)) (node (lf 31338833158153) (lf 8855121781696298680336) (lf 7010609522600271380530) (lf 31338833158153)) (node (lf 55531042086981) (lf 100066832859176) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 950362884863918092) (lf 1990851) (lf 1990851))) (node (node (lf 96217938927759) (lf 3162411) (lf 846754799298215950) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 6715371531134182948888) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 7527082325669036064814) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855486620552901755048) (lf 1004393987374891044) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 99516071190675) (lf 3490125) (lf 9002776810074652622884) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 100067101294620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724066449) (lf 112162400469046) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584194665) (lf 1071979318270083114) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 4630683653) (lf 8121131065) (lf 1044951125180874820) (lf 4630683653)) (node (lf 99517413531813) (lf 107215269789712) (lf 7231970447087142141994) (lf 99517413531813)) (node (lf 139101174472885) (lf 954849988058759198) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827027) (lf 116009886015530) (lf 1827027) (lf 1827027))) (node (node (lf 2885804043) (lf 3318163) (lf 846751503984590856) (lf 2885804043)) (node (lf 127554691580040) (lf 918828891647868944) (lf 103361341259832) (lf 127554691580040)) (node (lf 5302198343) (lf 9150539916047970631720) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 950349690858405902) (lf 16443547845) (lf 16443547845))) (node (node (lf 9346855575561) (lf 3227955) (lf 9002749779680795328532) (lf 9346855575561)) (node (lf 62125695688745) (lf 864786796167675928) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510062301325) (lf 1135012670891589678) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792478797) (lf 1044951123033391140) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3691241495) (lf 3424599) (lf 8781451909986754379812) (lf 3691241495)) (node (lf 1098977826827436180) (lf 12080021532) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327403610181) (lf 13422362682) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124957392) (lf 116012436029488) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 4764803079) (lf 8523833403) (lf 1071984269629177960) (lf 4764803079)) (node (lf 30239724199943) (lf 112163273670732) (lf 104457765847088) (lf 30239724199943)) (node (lf 69823216672799) (lf 9150539910550412492830) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241755165) (lf 74772361117704) (lf 6241755165) (lf 6241755165))) (node (node (lf 9887580933094851559428) (lf 3178773) (lf 747674507715854348) (lf 9887580933094851559428)) (node (lf 1053937981860438154) (lf 900825488254631952) (lf 8560172059089269456956) (lf 1053937981860438154)) (node (lf 99135754527523827993837576) (lf 105565197271092) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 1004417075643023374) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398537) (lf 3227961) (lf 7674647256766074994708) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 105563317288984) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858300615) (lf 100067638165556) (lf 114912858300615) (lf 114912858300615)) (node (lf 110620845065368920025317422) (lf 950362886608748582) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84628054252196339615170568) (lf 3178857) (lf 8781505953182282924068) (lf 84628054252196339615170568)) (node (lf 105015642841255) (lf 112163071557660) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 13825998926) (lf 729159) (lf 729159)) (node (lf 68727597867061) (lf 1004407182454145074) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 40134926082057) (lf 139105000128732) (lf 6936642379230459625480) (lf 40134926082057)) (node (lf 1035927981128999046) (lf 1572931) (lf 1044942872669356080) (lf 1035927981128999046)) (node (lf 1144019320927797406) (lf 6715398561528040243240) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 876647) (lf 1071972718918615048) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 3490079) (lf 666610813934665742) (lf 1171471)) (node (lf 26941189349391) (lf 94568200765464) (lf 1071984262045859944) (lf 26941189349391)) (node (lf 8560262138234951729288) (lf 954875282731991116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803303) (lf 122605479002132) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10134659219) (lf 3195205) (lf 8560172037099036901396) (lf 10134659219)) (node (lf 33538661834773) (lf 138548666662936) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523155985) (lf 113261777895476) (lf 44535523155985) (lf 44535523155985)) (node (lf 9372026984762366017742) (lf 116009885630506) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 33537051025429) (lf 3342703) (lf 1098969576328527910) (lf 33537051025429)) (node (lf 31339638497305) (lf 16912449564) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023647) (lf 112163608428616) (lf 2023647) (lf 2023647)) (node (lf 139104933028021) (lf 127557509644344) (lf 139104933028021) (lf 139104933028021)))))) (node (node (node (node (node (lf 90117) (lf 139104664461493) (lf 130856849883192) (lf 90117)) (node (lf 85837127663780156267462668) (lf 3195253) (lf 801732000385220646) (lf 85837127663780156267462668)) (node (lf 11511308765289750364200) (lf 6715371534432717832222) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9076798002143725928598) (lf 138551887888456) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 79791760605869320014209030) (lf 139104597278908) (lf 7010501413119470108680) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 954875284275494988) (lf 127550597431344) (lf 22542605918217)) (node (lf 1581246) (lf 95668786282536) (lf 1581246) (lf 1581246)) (node (lf 942147) (lf 1004384090159480844) (lf 942147) (lf 942147))) (node (node (lf 43432789794827) (lf 3260709) (lf 747675607227482126) (lf 43432789794827)) (node (lf 34637904994319) (lf 954846689523630104) (lf 34637904994319) (lf 34637904994319)) (node (lf 7181279307) (lf 13825835086) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803301) (lf 950363984912433172) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7748434236364146507923) (lf 3293511) (lf 1071938082557493268) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 783718697226534940) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535388905489) (lf 136351522422836) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372022478413690945710) (lf 950362886877184042) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1597579) (lf 16712130791) (lf 1099000917242314812) (lf 1597579)) (node (lf 319523) (lf 3506557) (lf 8560226090190170095654) (lf 319523)) (node (lf 94905178115550791936065562) (lf 6715425577628246376478) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 778315) (lf 138552693194836) (lf 778315) (lf 778315))) (node (node (lf 110512261243017) (lf 8389599345) (lf 7010564463514253410312) (lf 110512261243017)) (node (lf 57727649128457) (lf 9663905808) (lf 855781792983531570) (lf 57727649128457)) (node (lf 117111747322053) (lf 954868685393788968) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1004410478438940684) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 3326251) (lf 7674692289463813898254) (lf 96217938911367)) (node (lf 105015105904783) (lf 92369177608216) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928820162573) (lf 864791195690647598) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1004400584444756004) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 3490127) (lf 936838887815643172) (lf 117110136316053)) (node (lf 103915996995733) (lf 131952938975260) (lf 103915996995733) (lf 103915996995733)) (node (lf 1080978823360118928) (lf 136351656640566) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129722499121) (lf 97862910623792) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13221568645) (lf 136905775554793) (lf 1071979320014913604) (lf 13221568645)) (node (lf 99517413499013) (lf 810731500307120152) (lf 7231979454286396899370) (lf 99517413499013)) (node (lf 138551351550124) (lf 12886196254) (lf 138551351550124) (lf 138551351550124)) (node (lf 2056403) (lf 1004379691844468744) (lf 2056403) (lf 2056403))) (node (node (lf 10403045515) (lf 3227913) (lf 8560226073697495678984) (lf 10403045515)) (node (lf 58827831861259) (lf 8855220860888101011472) (lf 1098982770468175928) (lf 58827831861259)) (node (lf 13490512007) (lf 9372080988917983051816) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 116008006582286) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 3391797) (lf 765693304271880212) (lf 44531361898505)) (node (lf 11216124826914795094032) (lf 7600869289869380583448) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 990904631520952460) (lf 8855364992568851546158) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429788193594314408012) (lf 1071979317867429924) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 12282175639) (lf 3391835) (lf 1044925280483213348) (lf 12282175639)) (node (lf 31339772796951) (lf 900819985864507420) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762089264516544363790356) (lf 16643981370) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111830139851395719213236274) (lf 14966161456) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 10134560903) (lf 17114816755) (lf 134155384815724) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 107214061125678) (lf 134148203675696) (lf 88859811120682653817520134)) (node (lf 106115691307167) (lf 139648580960286) (lf 106115691307167) (lf 106115691307167)) (node (lf 138553297895628) (lf 122604673761288) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 112709673787531) (lf 3473689) (lf 801717703244398604) (lf 112709673787531)) (node (lf 103915460059277) (lf 1135012668878323728) (lf 9003056046445689634876) (lf 103915460059277)) (node (lf 128106595147913) (lf 100067101327414) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500754985) (lf 1071972719321268238) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 114908697043081) (lf 3473723) (lf 882786895388934164) (lf 114908697043081)) (node (lf 100067639189650) (lf 1080969473886650392) (lf 100067639189650) (lf 100067639189650)) (node (lf 131405532717255) (lf 900825490670551092) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058063) (lf 1004410480183771174) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118757524684948) (lf 3342697) (lf 7231889380094826070054) (lf 118757524684948)) (node (lf 855784546461073558) (lf 136352327729180) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974871) (lf 1117009268706312276) (lf 974871) (lf 974871)) (node (lf 112434528969722038816768052) (lf 1044951123972915250) (lf 112434528969722038816768052) (lf 112434528969722038816768052))))) (node (node (node (node (lf 155659) (lf 9298276040563618382004) (lf 1004407183125233724) (lf 155659)) (node (lf 105014032031887) (lf 3375481) (lf 855775192826708006) (lf 105014032031887)) (node (lf 34638710399027) (lf 9297915704756752678942) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 131955086458956) (lf 5973385241) (lf 5973385241))) (node (node (lf 110510650499207) (lf 115457101795695841518534718) (lf 6936723444023752441864) (lf 110510650499207)) (node (lf 57727649128487) (lf 16107724912) (lf 846774590507515954) (lf 57727649128487)) (node (lf 1614019) (lf 98967321215016) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1004396184787566604) (lf 1990885) (lf 1990885))) (node (node (lf 81605370723237347941498886) (lf 3211559) (lf 801718802353356814) (lf 81605370723237347941498886)) (node (lf 25841409253391) (lf 6420178589958019465240) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772262603) (lf 16107536496) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899561) (lf 1044951121959649300) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190542357) (lf 3457353) (lf 747687701855387684) (lf 46731190542357)) (node (lf 64325255864357) (lf 900812289282998300) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858317001) (lf 12214288438) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946257) (lf 1004410480452206634) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 872488965) (lf 17114783975) (lf 1044957721847988286) (lf 872488965)) (node (lf 29139809902597) (lf 3441023) (lf 6936777505910978658346) (lf 29139809902597)) (node (lf 68723570860085) (lf 819741997492781086) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007643) (lf 138554572243056) (lf 1007643) (lf 1007643))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 855758700152291336) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 7379454313390888255504) (lf 9003056040948131495986) (lf 92919941079177)) (node (lf 125908377247941) (lf 1135012670488936488) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 116007872856076) (lf 7315693605) (lf 7315693605))) (node (node (lf 6420178585566483398790) (lf 3178801) (lf 6125057704176870785044) (lf 6420178585566483398790)) (node (lf 131404458746023) (lf 819749700382408728) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 105564793684014) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 1004406082002976804) (lf 7449960491) (lf 7449960491))) (node (node (lf 954862087250813074) (lf 3391829) (lf 801730897383931940) (lf 954862087250813074)) (node (lf 134702322573461) (lf 918829986595848220) (lf 134702322573461) (lf 134702322573461)) (node (lf 696403) (lf 113262583201850) (lf 696403) (lf 696403)) (node (lf 7583965233) (lf 14965735472) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 11074183301) (lf 136905708437720) (lf 116012436258896) (lf 11074183301)) (node (lf 1026919682631073957) (lf 1597468) (lf 855781789896425520) (lf 1026919682631073957)) (node (lf 34638576148511) (lf 109961766567966) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 738665111249780744) (lf 2056347) (lf 2056347))) (node (node (lf 13624500363) (lf 3195149) (lf 639588116121894924) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 8855247882485865283600) (lf 1098992666072973368) (lf 10994736881380117200906)) (node (lf 1646665) (lf 105564794617902) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 122605076414478) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175837705) (lf 3359031) (lf 855765297221992468) (lf 26939175837705)) (node (lf 1466419) (lf 9150395792063801491480) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 136351119769646) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 1004396186532397094) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282224791) (lf 3318163) (lf 7010609514903689986084) (lf 12282224791)) (node (lf 65424767508519) (lf 12214255644) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206549) (lf 1080973874617516104) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 134155384815664) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355835527) (lf 8389566573) (lf 630578717843881992) (lf 13355835527)) (node (lf 127005875314855) (lf 13087703092) (lf 1044938474622779440) (lf 127005875314855)) (node (lf 140200551833775) (lf 94569274753064) (lf 140200551833775) (lf 140200551833775)) (node (lf 778271) (lf 950367282642059272) (lf 778271) (lf 778271))) (node (node (lf 112711552868493) (lf 3440925) (lf 1098955282677432332) (lf 112711552868493)) (node (lf 95119165653132) (lf 9150539902853831098384) (lf 9002947964452679057476) (lf 95119165653132)) (node (lf 128106595131529) (lf 1144014372453990454) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 950349691261059092) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114358941237388) (lf 3195197) (lf 7010609506107596963860) (lf 114358941237388)) (node (lf 133053122240658) (lf 7822338305145354944536) (lf 133053122240658) (lf 133053122240658)) (node (lf 8191291231262545068174) (lf 1080969475765698612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191861423) (lf 1044957720237375526) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1269787) (lf 3260781) (lf 846767993437683750) (lf 1269787)) (node (lf 1107989974220062870) (lf 13690830876) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 16644571256) (lf 1777863) (lf 1777863)) (node (lf 136905641320661) (lf 116011093688376) (lf 136905641320661) (lf 136905641320661))))) (node (node (node (node (lf 1106053) (lf 2023543) (lf 1044957721713770556) (lf 1106053)) (node (lf 999903581552427150) (lf 3473785) (lf 91266713321510) (lf 999903581552427150)) (node (lf 33539064487979) (lf 11544018974) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 9298276018015710412876) (lf 14564368585) (lf 14564368585))) (node (node (lf 84122371432581) (lf 1148555360443678942) (lf 7010528434717234380808) (lf 84122371432581)) (node (lf 31339370061861) (lf 774702708455309328) (lf 97863783088178) (lf 31339370061861)) (node (lf 46734412161093) (lf 864791195287994408) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1004400582834143244) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 3375401) (lf 6936777490517815869454) (lf 87420906365063)) (node (lf 61027123585063) (lf 86871619387416) (lf 61027123585063) (lf 61027123585063)) (node (lf 8634004080183119200394) (lf 6715425586424339398702) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835670185) (lf 1098994317488193556) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83417800140907063963435012) (lf 3375437) (lf 8560036937906308562980) (lf 83417800140907063963435012)) (node (lf 64325524299797) (lf 1080956277062172700) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858284177) (lf 1135012671428460598) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913457) (lf 116009886122026) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2483134469) (lf 2039929) (lf 1099000917376532542) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 3277185) (lf 846770192461004842) (lf 10773348921001831055364)) (node (lf 1423205656064114740) (lf 9150404802561591132190) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1810635) (lf 139654889193596) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3260675) (lf 7231970428395444469768) (lf 1006739467)) (node (lf 92919873962120) (lf 810742500590780432) (lf 882808885621522488) (lf 92919873962120)) (node (lf 8412670170696942895236) (lf 9298086847040151207976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1098994316951322636) (lf 16443580645) (lf 16443580645))) (node (node (lf 7600842271574581174406) (lf 3326257) (lf 7010501419716539875348) (lf 7600842271574581174406)) (node (lf 1071952929991475342) (lf 1080958478770372632) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082829) (lf 12886327342) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 1004410480049553444) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237015) (lf 3539285) (lf 7674647265562168016932) (lf 1237015)) (node (lf 134702322458773) (lf 819754091852234780) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 136352327729210) (lf 1990867) (lf 1990867)) (node (lf 16175186152) (lf 122608297689136) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 1105927) (lf 2056315) (lf 127557509677160) (lf 1105927)) (node (lf 1368103) (lf 13087604776) (lf 1071954575231434800) (lf 1368103)) (node (lf 69823216705567) (lf 9150512888952648220702) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369941) (lf 1004393985495842824) (lf 8389369941) (lf 8389369941))) (node (node (lf 15944059559941) (lf 3162383) (lf 738667308461096972) (lf 15944059559941)) (node (lf 129204361715851) (lf 9150404794865009737744) (lf 855787290541670460) (lf 129204361715851)) (node (lf 57729796874249) (lf 1116988376643207214) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 1004407180038225934) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398541) (lf 3506487) (lf 1098959680723877908) (lf 44533509398541)) (node (lf 63225878470707) (lf 100065759117336) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929465358) (lf 9372026949020989390894) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291535) (lf 91265035599910) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3825410069) (lf 3228003) (lf 8781496945983028166692) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 475164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 1080976073640771660) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 64329148440629) (lf 950362887414054962) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1122313) (lf 114852565098911132447113276) (lf 6936615357632695353352) (lf 1122313)) (node (lf 819750800968704134) (lf 1597498) (lf 1044939574134423600) (lf 819750800968704134)) (node (lf 1144019871287656622) (lf 1080958479844114472) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 843877) (lf 1044957718224109576) (lf 843877) (lf 843877))) (node (node (lf 918828891648401546) (lf 3408159) (lf 846753703007846412) (lf 918828891648401546)) (node (lf 1433647) (lf 139647641436176) (lf 1044949470007853136) (lf 1433647)) (node (lf 8560262142083443769540) (lf 1573036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 1004396185324437524) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422740499) (lf 3350935) (lf 855765300309114900) (lf 3422740499)) (node (lf 31339638579221) (lf 9150539907251877609496) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 9298059832039456702516) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 1071979318001647654) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671579283) (lf 3211631) (lf 1044926379994775590) (lf 10671579283)) (node (lf 31339772715033) (lf 1135023662652096540) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023635) (lf 1135039060378615920) (lf 2023635) (lf 2023635)) (node (lf 134706483601589) (lf 107757710114872) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1138823) (lf 8523800631) (lf 1071979319478042684) (lf 1138823)) (node (lf 2080579601) (lf 3375485) (lf 8560136018197622521894) (lf 2080579601)) (node (lf 94902964506261946789871642) (lf 95668115193886) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564270233) (lf 139651802185806) (lf 14564270233) (lf 14564270233))) (node (node (lf 110511187370117) (lf 9408965512754617893054) (lf 936823494652854280) (lf 110511187370117)) (node (lf 57728185999397) (lf 756683904920027152) (lf 8781496953679609561138) (lf 57728185999397)) (node (lf 46734412128261) (lf 105564391030824) (lf 46734412128261) (lf 46734412128261)) (node (lf 1089999768121016514) (lf 1004406080392364044) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 113810124972175) (lf 3195179) (lf 1071934784022183950) (lf 113810124972175)) (node (lf 91277957943849737030778894) (lf 756688304174596120) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 42336231399437) (lf 98967723868206) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 950352990869733412) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117108257235091) (lf 3359055) (lf 801730896981262372) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 11543199772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579089) (lf 113261912113206) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695761) (lf 1098994318964588586) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630814725) (lf 66528306077753) (lf 1044957722250641476) (lf 4630814725)) (node (lf 95119098552453) (lf 13087408144) (lf 7674692304856976687146) (lf 95119098552453)) (node (lf 139101174472877) (lf 10603675678) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827019) (lf 14965956656) (lf 1827019) (lf 1827019))) (node (node (lf 9597722763) (lf 3326211) (lf 8781496930589865377800) (lf 9597722763)) (node (lf 127554691563656) (lf 11543904272) (lf 1071960072789655608) (lf 127554691563656)) (node (lf 6912811079) (lf 131952670539816) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 1004392886386851854) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140973581) (lf 3277107) (lf 747678905225494548) (lf 1140973581)) (node (lf 62125695688721) (lf 95667712540696) (lf 62125695688721) (lf 62125695688721)) (node (lf 990906280989769924) (lf 1144019870146347054) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930637) (lf 1044957720103157796) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3691175943) (lf 3473751) (lf 9002812838871671652388) (lf 3691175943)) (node (lf 1098981675319459988) (lf 1080962874132037660) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48933972254741) (lf 13690830906) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175136976) (lf 122609505796144) (lf 16175136976) (lf 16175136976)))) (node (node (node (lf 1543626759) (lf 8255266875) (lf 1099005866588143720) (lf 1543626759)) (node (lf 56628540203047) (lf 1597612) (lf 114354578456624) (lf 56628540203047)) (node (lf 69823216607263) (lf 9298113863140357341214) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369885) (lf 116007603929096) (lf 8389369885) (lf 8389369885))) (node (node (lf 9887797105876965343236) (lf 3227925) (lf 6936723446222775697420) (lf 9887797105876965343236)) (node (lf 128654404575370) (lf 918839886764146704) (lf 882808888305942588) (lf 128654404575370)) (node (lf 99135754527527676485877768) (lf 900818893063913524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781927) (lf 1044951121556996110) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219409) (lf 3277113) (lf 801722104780570644) (lf 5436219409)) (node (lf 92487031319405306755432466) (lf 10201022488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405666967755) (lf 9371765743541136310324) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735787) (lf 1004406082137194534) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84122774184073) (lf 3211625) (lf 9002866882067200196644) (lf 84122774184073)) (node (lf 135802505322675) (lf 113262583201820) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 1117005970171428942) (lf 729111) (lf 729111)) (node (lf 66528305913909) (lf 950367285460631602) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 79790579942186610048679940) (lf 139105000128700) (lf 7674512142180183867400) (lf 79790579942186610048679940)) (node (lf 1035927981531652230) (lf 1597632) (lf 1071964470836232240) (lf 1035927981531652230)) (node (lf 12953567420) (lf 783718698031890472) (lf 12953567420) (lf 12953567420)) (node (lf 942183) (lf 1071979315988381704) (lf 942183) (lf 942183))) (node (node (lf 43431850270727) (lf 3293473) (lf 738668407435853838) (lf 43431850270727)) (node (lf 61026184060971) (lf 810731499300290584) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769480) (lf 13691617356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 950357387842568212) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403094675) (lf 3227973) (lf 882786898073387028) (lf 10403094675)) (node (lf 64325524299827) (lf 139648178307096) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843434569) (lf 116560312827956) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017710) (lf 122606955397162) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1946329101) (lf 3457393) (lf 801731996895559718) (lf 1946329101)) (node (lf 66524279119913) (lf 17046683676) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826967) (lf 113263120072776) (lf 1826967) (lf 1826967)) (node (lf 136905641205973) (lf 127558314950712) (lf 136905641205973) (lf 136905641205973)))))) (node (node (node (node (node (lf 155653) (lf 139104664330421) (lf 134154579509304) (lf 155653)) (node (lf 1302559) (lf 3228021) (lf 8781451911086266007590) (lf 1302559)) (node (lf 11511308765289750364184) (lf 756691602709479454) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1777753) (lf 139651399532616) (lf 1777753) (lf 1777753))) (node (node (lf 79791760605869320014209028) (lf 2089087) (lf 8560027915313891016712) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 13691805772) (lf 1071984262045827120) (lf 57727112241189)) (node (lf 1581244) (lf 9371729708147047514152) (lf 1581244) (lf 1581244)) (node (lf 106994141370981130044981282) (lf 1004392886252634124) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789794823) (lf 3309861) (lf 6936723447322287325198) (lf 43432789794823)) (node (lf 61027123601455) (lf 10200776728) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302214667) (lf 14228488276) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388489) (lf 950367283447365652) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 3375433) (lf 1098959680724369428) (lf 1220629)) (node (lf 33538930286613) (lf 819747494782369820) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843418129) (lf 138550545711156) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 950363986388828202) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1597587) (lf 16712130743) (lf 1004410481794383934) (lf 1597587)) (node (lf 352291) (lf 3359103) (lf 846770192460939306) (lf 352291)) (node (lf 94905178124557991190806554) (lf 7822230222052832739358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 680011) (lf 139652204838996) (lf 680011) (lf 680011))) (node (node (lf 6198790635083801870468) (lf 211114689265784) (lf 7674647250169005228040) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 86871082516496) (lf 8781505960878864318514) (lf 57728185999369)) (node (lf 125908377215173) (lf 12886278184) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 950373879980359692) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955783) (lf 3408175) (lf 8560136005003482988558) (lf 113810124955783)) (node (lf 131404458746027) (lf 9150341748868272947224) (lf 131404458746027) (lf 131404458746027)) (node (lf 51132458639373) (lf 100067235512366) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742795) (lf 90165523972132) (lf 7315742795) (lf 7315742795))) (node (node (lf 117110136283269) (lf 3539279) (lf 1044925280483147812) (lf 117110136283269)) (node (lf 134702859460787) (lf 136350985551900) (lf 134702859460787) (lf 134702859460787)) (node (lf 1080978823360086160) (lf 138550679928886) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584161873) (lf 122607492284464) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 10000375941) (lf 136905641238745) (lf 1098994320709419076) (lf 10000375941)) (node (lf 125906229502117) (lf 878300893584719896) (lf 8560145027595900534826) (lf 125906229502117)) (node (lf 138551150149804) (lf 1116998271308333086) (lf 138551150149804) (lf 138551150149804)) (node (lf 1728667) (lf 950337595827666952) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3293449) (lf 936823496532164616) (lf 11476787339)) (node (lf 10994520702000933650442) (lf 6715425569931664982032) (lf 1098986069003108408) (lf 10994520702000933650442)) (node (lf 15503843527) (lf 810743601981456430) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 122605076348942) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288473615) (lf 3424565) (lf 801722100888240148) (lf 3288473615)) (node (lf 1369155862660497424) (lf 7822230218754297856024) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 990906280989720716) (lf 9371873826633658515502) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13429788191944845590604) (lf 1098994318561935396) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10671546515) (lf 3440987) (lf 90167201693732) (lf 10671546515)) (node (lf 65424767508531) (lf 918834384642424860) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632852) (lf 16912449594) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 130856044576816) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208302727) (lf 17114816747) (lf 1099009165123027054) (lf 11208302727)) (node (lf 100617059377319) (lf 105564793757742) (lf 855787287454646320) (lf 100617059377319)) (node (lf 140200686117039) (lf 9150666011339979096094) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 950362884595482632) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835723) (lf 3490073) (lf 9002812825677532119052) (lf 112711552835723)) (node (lf 103915460010125) (lf 109960827043856) (lf 1071960072790048828) (lf 103915460010125)) (node (lf 128107132035269) (lf 12215222326) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642341) (lf 1071979316391034894) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 79724123619464) (lf 3506491) (lf 936830091722686484) (lf 79724123619464)) (node (lf 133053122248883) (lf 1116998270905679896) (lf 133053122248883) (lf 133053122248883)) (node (lf 131405532717199) (lf 927847088434823220) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058031) (lf 950373881725190182) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972861642219094152) (lf 3178861) (lf 8781415882289246978086) (lf 972861642219094152)) (node (lf 1107989974220161190) (lf 138551351017500) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038938879508502) (lf 1135023667215827028) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434676543674628493180980) (lf 116010422992946) (lf 112434676543674628493180980) (lf 112434676543674628493180980))))) (node (node (node (node (lf 548875) (lf 9150688575524852891828) (lf 950367286131720252) (lf 548875)) (node (lf 999886538786652302) (lf 3408249) (lf 882796790993584166) (lf 999886538786652302)) (node (lf 34638710399019) (lf 783720903766032414) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 136353133035596) (lf 8120901705) (lf 8120901705))) (node (node (lf 92919001325703) (lf 140204578889919) (lf 7674593206973476683784) (lf 92919001325703)) (node (lf 31338833174537) (lf 16644595832) (lf 855781789896474674) (lf 31338833174537)) (node (lf 1630403) (lf 8855247895680004816936) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 116007872364556) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365067) (lf 3227943) (lf 78069084061710) (lf 87420906365067)) (node (lf 61026049810471) (lf 6641539518842936737816) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 16644407416) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 116008409726996) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46732801155093) (lf 3490121) (lf 6936723459416915230756) (lf 46732801155093)) (node (lf 64325255864341) (lf 918826688060915740) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595533) (lf 1116992771199549494) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946225) (lf 950373881993625642) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2483101701) (lf 17114783927) (lf 116011228299326) (lf 2483101701)) (node (lf 55528894308389) (lf 3473791) (lf 801734199408476202) (lf 55528894308389)) (node (lf 68723570860061) (lf 864791194616905758) (lf 68723570860061) (lf 68723570860061)) (node (lf 104576584825608356753915930) (lf 139654083887216) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379454317793767399558) (lf 3219847) (lf 936823494652919816) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 92368640737296) (lf 1098976173398786098) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 7822338313941447966760) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 122604942622732) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600770206283894702214) (lf 3211569) (lf 738671705970737172) (lf 7600770206283894702214)) (node (lf 131403384938639) (lf 918828892184739864) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 11677417518) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 950363985986175012) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230218758660702340) (lf 3424597) (lf 6936777502612443775012) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 11677319196) (lf 103915996881045) (lf 103915996881045)) (node (lf 679955) (lf 116561118134330) (lf 679955) (lf 679955)) (node (lf 111225344864161882050265136) (lf 116011093688368) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 13221666949) (lf 1121531563521933528) (lf 122609506025552) (lf 13221666949)) (node (lf 1026915284316102788) (lf 138551552344092) (lf 936846584397054000) (lf 1026915284316102788)) (node (lf 69823216705591) (lf 112160789856286) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 950349690455752712) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7453250302387237781643) (lf 3244301) (lf 6936615359831718608908) (lf 7453250302387237781643)) (node (lf 96218878664843) (lf 9150395787665754980368) (lf 127550597431352) (lf 96218878664843)) (node (lf 57729796874309) (lf 918829993038544942) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 950362884998135822) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 3408183) (lf 882786895388868628) (lf 44531361882121)) (node (lf 32439284441139) (lf 9371756720948718764056) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556239) (lf 138550143057966) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 116009617195046) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282159239) (lf 3514795) (lf 7231970443788607258660) (lf 12282159239)) (node (lf 34638307680295) (lf 1080963973643681820) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 1144024269400817736) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 116010422566962) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208417415) (lf 8389566525) (lf 6936606350433440595976) (lf 11208417415)) (node (lf 100617059360903) (lf 12214255651) (lf 103361341259824) (lf 100617059360903)) (node (lf 140200551833759) (lf 918828893258481704) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 950373879711924232) (lf 1827023) (lf 1827023))) (node (node (lf 112711552835717) (lf 3490077) (lf 7231970430594467725324) (lf 112711552835717)) (node (lf 103365704237196) (lf 131951059927056) (lf 1044942872938086468) (lf 103365704237196)) (node (lf 128107668971721) (lf 112161729380410) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 1004392886789505044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 114358941237384) (lf 3244349) (lf 9002857866071852417044) (lf 114358941237384)) (node (lf 1482805) (lf 112160387203096) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 1116998272784728116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 116009617686566) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080612379) (lf 3309933) (lf 855775192826642470) (lf 2080612379)) (node (lf 31339772813353) (lf 13825064988) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023641) (lf 16913006716) (lf 2023641) (lf 2023641)) (node (lf 136905641320629) (lf 122608163455032) (lf 136905641320629) (lf 136905641320629))))) (node (node (node (node (lf 1138821) (lf 8523817079) (lf 116011094081596) (lf 1138821)) (node (lf 8191210140077751713934) (lf 3539321) (lf 1098969576328593446) (lf 8191210140077751713934)) (node (lf 67624059232299) (lf 6715398556030482104350) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711885013) (lf 116562057658446) (lf 16711885013) (lf 16711885013))) (node (node (lf 92918464454789) (lf 1148555360443547838) (lf 7674611221371986198536) (lf 92918464454789)) (node (lf 26940786647049) (lf 6641512492847125954576) (lf 1071954575231483954) (lf 26940786647049)) (node (lf 55530505183301) (lf 7527091329569755938856) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990891) (lf 76971384438796) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387271) (lf 3457321) (lf 8781451897892126474254) (lf 96216999387271)) (node (lf 61026049777679) (lf 9150296712871999160344) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 810743594331045934) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 1098959680724262932) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 83418980840614172431630340) (lf 3391821) (lf 6567806592340562624548) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 1134999473395925020) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595473) (lf 1144019870683217974) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584210993) (lf 122606955888682) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 4630618117) (lf 66528440393785) (lf 950373883738456132) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 3309953) (lf 1071950177184972842) (lf 88255274414891845003001860)) (node (lf 1423205656064065564) (lf 9371765731446508404766) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 2056413) (lf 9298276037806919712880) (lf 2056413) (lf 2056413))) (node (node (lf 2885787659) (lf 3285391) (lf 7674692286165279014920) (lf 2885787659)) (node (lf 127554691580068) (lf 819749699845537808) (lf 936852081955274808) (lf 127554691580068)) (node (lf 8412670172895966150788) (lf 9371873823335123632168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1099000914021089292) (lf 15638241477) (lf 15638241477))) (node (node (lf 7600842271574514024582) (lf 3162419) (lf 7674584206371291693076) (lf 7600842271574514024582)) (node (lf 1071961176664260750) (lf 1116987275789402136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 112713566560397) (lf 1080969475363045422) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 950373881590972452) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080579607) (lf 3359063) (lf 8560090981101837107236) (lf 2080579607)) (node (lf 846776247694688404) (lf 105565196288028) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728659) (lf 138551351017530) (lf 1728659) (lf 1728659)) (node (lf 132507124957392) (lf 116011630624816) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 1006706695) (lf 8523849851) (lf 127558314983528) (lf 1006706695)) (node (lf 30239724216359) (lf 1144021519011135528) (lf 1098976173398310960) (lf 30239724216359)) (node (lf 34638307647519) (lf 9371873817837565493278) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820701) (lf 950352988990685192) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143965709) (lf 3293455) (lf 9002749775282748817420) (lf 42333143965709)) (node (lf 95669055742090) (lf 105562780418064) (lf 9002866895261339729980) (lf 95669055742090)) (node (lf 99135754527527676485877828) (lf 819754099771097140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 950367283044712462) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473609) (lf 3178809) (lf 801722101290909716) (lf 3288473609)) (node (lf 92484965266054652776169490) (lf 9150404799263056248856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929432590) (lf 9298276001523035996206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 116009617260582) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 31337759285257) (lf 3309923) (lf 9002857874867945439268) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 138546787074076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 1117004870659801164) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867109) (lf 846774592856358962) (lf 68727597867109) (lf 68727597867109)))) (node (node (node (lf 40134925950981) (lf 139105067245757) (lf 7674485120582419595272) (lf 40134925950981)) (node (lf 1035927981531660455) (lf 112163273834572) (lf 104460852903984) (lf 1035927981531660455)) (node (lf 1144019871287656606) (lf 1116987276863143976) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876645) (lf 116007604420616) (lf 876645) (lf 876645))) (node (node (lf 918828891447050372) (lf 3440927) (lf 8781496932788888633356) (lf 918828891447050372)) (node (lf 26941189349415) (lf 9298275985030361579536) (lf 8781695128555888640080) (lf 26941189349415)) (node (lf 7969930299079227113608) (lf 131954281644144) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487591464) (lf 81369430884372) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3422773267) (lf 3547567) (lf 8781505944386189901844) (lf 3422773267)) (node (lf 64325255864371) (lf 131951596797976) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523156041) (lf 112162266251316) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452463) (lf 1098994318696153126) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671579275) (lf 3244399) (lf 91266713255974) (lf 10671579275)) (node (lf 66524279136297) (lf 16107044892) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728663) (lf 1144046259633373296) (lf 1728663) (lf 1728663)) (node (lf 139104933028069) (lf 116011630624824) (lf 139104933028069) (lf 139104933028069))))) (node (node (node (node (lf 1204359) (lf 7986798647) (lf 1098981670956720188) (lf 1204359)) (node (lf 1946361873) (lf 3391869) (lf 846767996659007526) (lf 1946361873)) (node (lf 94905178124558541550665770) (lf 8855220868584682405918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711884953) (lf 9298276019115222040654) (lf 16711884953) (lf 16711884953))) (node (node (lf 92919001391241) (lf 8523849849) (lf 1044909887320358920) (lf 92919001391241)) (node (lf 57727112224777) (lf 94567663894544) (lf 9002857882564526833714) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 11274764328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 950363984375562252) (lf 1876069) (lf 1876069))) (node (node (lf 113811198713999) (lf 3244331) (lf 1098956382189060110) (lf 113811198713999)) (node (lf 105015105904807) (lf 864783497632743448) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928551710733) (lf 8855247898978539700270) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579047833768) (lf 1004396186398179364) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117110136283283) (lf 3408207) (lf 90163711967268) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 112161729380380) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178546321) (lf 9371873831031705026614) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695729) (lf 1099000916034355242) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 9463472261) (lf 66528305946681) (lf 116011630952516) (lf 9463472261)) (node (lf 125905692598437) (lf 878288798956634136) (lf 8560136020396645777450) (lf 125905692598437)) (node (lf 139100905971885) (lf 1116979577060016158) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056415) (lf 14160748592) (lf 2056415) (lf 2056415))) (node (node (lf 10403029131) (lf 3350935) (lf 9002857859474782650376) (lf 10403029131)) (node (lf 1400875) (lf 1080958478233501712) (lf 1098981670956531768) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 136350717116456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 950350790370050062) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 3309875) (lf 747678905762365460) (lf 26939175854093)) (node (lf 62125695639569) (lf 6715425574329711493144) (lf 62125695639569) (lf 62125695639569)) (node (lf 8117504253868195217548) (lf 109962840309806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792429645) (lf 116009483468836) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268893331) (lf 3490135) (lf 846766893926121508) (lf 10268893331)) (node (lf 1499191) (lf 1135006070465789980) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 13825065018) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 127557509644336) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2617368583) (lf 17114833147) (lf 130856044576876) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 131954482970736) (lf 127550328602672) (lf 88858040197222780681601030)) (node (lf 106115691372719) (lf 131951999451166) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832804045) (lf 122604673695752) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797112474035109892) (lf 3277077) (lf 7010510422517748121612) (lf 9887797112474035109892)) (node (lf 128654538793098) (lf 927847086018904080) (lf 8781532987974186729532) (lf 128654538793098)) (node (lf 99135754527527676485861384) (lf 918833291573428276) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 1044957718626762766) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 3359035) (lf 9002812830075578630164) (lf 79724190736521)) (node (lf 100617462112403) (lf 918839887301017624) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405666967751) (lf 105565196337204) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 950363986120392742) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 119307280490633) (lf 3228009) (lf 9002947946860493013028) (lf 119307280490633)) (node (lf 135801968418983) (lf 116561118134300) (lf 135801968418983) (lf 135801968418983)) (node (lf 680007) (lf 1144027567935701070) (lf 680007) (lf 680007)) (node (lf 68727329169461) (lf 1004410480989077554) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 79791760533807327459983364) (lf 1139548161054572732) (lf 6567779555349635563528) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 131954483134576) (lf 1044949469739221040) (lf 1384489)) (node (lf 12953567420) (lf 864786797241417768) (lf 12953567420) (lf 12953567420)) (node (lf 843843) (lf 1098994316682887176) (lf 843843) (lf 843843))) (node (node (lf 25840603766799) (lf 3178789) (lf 6567779558648170446862) (lf 25840603766799)) (node (lf 34637904994343) (lf 819738698689249304) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443753096) (lf 1080976072298594380) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404841) (lf 116008409301012) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013707411) (lf 3260741) (lf 9002893894868871446548) (lf 12013707411)) (node (lf 29140480991253) (lf 105563719712796) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523123217) (lf 9150539922645040398388) (lf 44535523123217) (lf 44535523123217)) (node (lf 8855513644349823500462) (lf 950357389318963242) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4093878293) (lf 3482023) (lf 6936777503711955402790) (lf 4093878293)) (node (lf 66524279119897) (lf 1117024657037197340) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023623) (lf 116561655005256) (lf 2023623) (lf 2023623)) (node (lf 136905641205941) (lf 14160855096) (lf 136905641205941) (lf 136905641205941)))))) (node (node (node (node (node (lf 90119) (lf 9298276040563618513108) (lf 134155384815672) (lf 90119)) (node (lf 4228112399) (lf 3277173) (lf 9002812839971183280166) (lf 4228112399)) (node (lf 11511308765289750265880) (lf 864783498035396638) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 5973385289) (lf 116561923440716) (lf 5973385289) (lf 5973385289))) (node (node (lf 84122371432583) (lf 8523735103) (lf 747672308155727880) (lf 84122371432583)) (node (lf 31339370061863) (lf 13826023502) (lf 1099005860212703280) (lf 31339370061863)) (node (lf 565315) (lf 864790095776350248) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1004393985764278284) (lf 1892581) (lf 1892581))) (node (node (lf 43433863667727) (lf 3326245) (lf 8781397854696597929998) (lf 43433863667727)) (node (lf 61026184060943) (lf 1080947480969052184) (lf 61026184060943) (lf 61026184060943)) (node (lf 99740291179273090748661770) (lf 1080980470345105492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388457) (lf 1004410478975811604) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46731190509587) (lf 3408201) (lf 747687701318516772) (lf 46731190509587)) (node (lf 64325524332597) (lf 92362869375004) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843385361) (lf 139650057355316) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 1004407181917274154) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 873778601320824964) (lf 17114783987) (lf 1004417078864248894) (lf 873778601320824964)) (node (lf 417827) (lf 3383707) (lf 882798990016774186) (lf 417827)) (node (lf 1548349) (lf 98966650126366) (lf 1548349) (lf 1548349)) (node (lf 1007691) (lf 9372081013107238862932) (lf 1007691) (lf 1007691))) (node (node (lf 7379382255801213173892) (lf 211114555015280) (lf 9002812823478508863496) (lf 7379382255801213173892)) (node (lf 89464347826474012186542088) (lf 6715371526736136437776) (lf 9002893911361545863218) (lf 89464347826474012186542088)) (node (lf 117111478853765) (lf 1080969474960392232) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1044951121422778380) (lf 7852630117) (lf 7852630117))) (node (node (lf 113811198697607) (lf 3440943) (lf 846754802519474190) (lf 113811198697607)) (node (lf 131403384971407) (lf 783720903363379224) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 9150404811357684154414) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 116009483042852) (lf 7315742763) (lf 7315742763))) (node (node (lf 810731505810817156) (lf 3211601) (lf 1071946878650023972) (lf 810731505810817156)) (node (lf 99517816152213) (lf 819750793317302300) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080978823225868432) (lf 139650191573046) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584161841) (lf 5570494512) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 11074117765) (lf 1121531563521933528) (lf 1099000917779185732) (lf 11074117765)) (node (lf 125905692565637) (lf 878301993096364056) (lf 97860293378096) (lf 125905692565637)) (node (lf 1564735) (lf 1135012669817847838) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 1004380791356112904) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3326217) (lf 8781587002582412951560) (lf 13624270987)) (node (lf 10994736881380318601250) (lf 7527082309176361648144) (lf 1044949469739221048) (lf 10994736881380318601250)) (node (lf 13893165191) (lf 819750801236213806) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 950357387439915022) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398543) (lf 3506485) (lf 81367618945044) (lf 44533509398543)) (node (lf 11216124826914795094032) (lf 98966247473176) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1695823) (lf 116559910174766) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314358860) (lf 1099000915631702052) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12282159251) (lf 3490139) (lf 1071946878650089508) (lf 12282159251)) (node (lf 34638441930791) (lf 927841584031383580) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 17046683706) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846332147) (lf 130856849883184) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13355786375) (lf 2072701) (lf 1099009165928333422) (lf 13355786375)) (node (lf 96218610196615) (lf 13087653934) (lf 882808885621522480) (lf 96218610196615)) (node (lf 140200686117023) (lf 9298275992726942973982) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 950363984107126792) (lf 778319) (lf 778319))) (node (node (lf 95117487743109) (lf 3375389) (lf 846753699786588172) (lf 95117487743109)) (node (lf 846771849111306380) (lf 112159850332176) (lf 1044939574403203134) (lf 846771849111306380)) (node (lf 114912455598217) (lf 1080963977670688822) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 1098994317085540366) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 936828446616682632) (lf 3522875) (lf 81371108671508) (lf 936828446616682632)) (node (lf 1089971177462849682) (lf 1135012669415194648) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 131405532684431) (lf 954868686199095348) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 1004417077253636134) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118757524684936) (lf 3195245) (lf 801731996492890150) (lf 118757524684936)) (node (lf 1107989974220161174) (lf 139650862661660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 1144030866470584404) (lf 1777875) (lf 1777875)) (node (lf 112434676557187076642734132) (lf 122607492759602) (lf 112434676557187076642734132) (lf 112434676557187076642734132))))) (node (node (node (node (lf 548883) (lf 9298262528114529304756) (lf 950373883201585212) (lf 548883)) (node (lf 999903581552459926) (lf 3424633) (lf 936839987327336486) (lf 999903581552459926)) (node (lf 34638710399003) (lf 819749700785061918) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973286937) (lf 138552156323916) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187370119) (lf 140204578824383) (lf 8560036922513145774088) (lf 110511187370119)) (node (lf 57728185999399) (lf 16913031292) (lf 936846584397103154) (lf 57728185999399)) (node (lf 1663171) (lf 9150395800859894513704) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 122604942131212) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387275) (lf 3260711) (lf 846754799298150414) (lf 96216999387275)) (node (lf 34637770743823) (lf 6715326495137909162008) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772278987) (lf 16912842876) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803241) (lf 122605479493652) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46731190509573) (lf 3162443) (lf 7010510435711887654948) (lf 46731190509573)) (node (lf 33538661720085) (lf 954855485616750620) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858316945) (lf 12886392886) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584211049) (lf 1004417077522071594) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 4630585349) (lf 16577781943) (lf 122608298065982) (lf 4630585349)) (node (lf 10773132748219717271556) (lf 3178881) (lf 8781451913285289263146) (lf 10773132748219717271556)) (node (lf 68723570810909) (lf 7600878300367170224158) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827037) (lf 138555109113976) (lf 1827037) (lf 1827037))) (node (node (lf 7379454317793767399556) (lf 3227907) (lf 1044909887320424456) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 9371702673355143708688) (lf 9003083062545895768114) (lf 128104447402121)) (node (lf 7822338331541218279556) (lf 8855355982071061905448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 1071972719187050508) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600842263877932630150) (lf 3244337) (lf 6567779561946705330196) (lf 7600842263877932630150)) (node (lf 131404458745999) (lf 954857689203769368) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 1116988373153038382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1004407181514620964) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087049461892) (lf 3473749) (lf 7010564478907416199204) (lf 954862087049461892)) (node (lf 134702859460773) (lf 1080959575597105180) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745107) (lf 1572922) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 122608163455024) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221798021) (lf 136905708339416) (lf 1071979320820219984) (lf 13221798021)) (node (lf 1026919682362613892) (lf 819741998096760862) (lf 1044932977064558640) (lf 1026919682362613892)) (node (lf 34638576082975) (lf 9150503881753393463326) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810525) (lf 1004392885984198664) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3293453) (lf 666609714423037964) (lf 1155085)) (node (lf 129204361732267) (lf 9297969740255699828752) (lf 1099005860212703288) (lf 129204361732267)) (node (lf 44535120437257) (lf 11678351406) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1004406080526581774) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288473613) (lf 3424567) (lf 1044916484390125588) (lf 3288473613)) (node (lf 63225878454323) (lf 864791194214252568) (lf 63225878454323) (lf 63225878454323)) (node (lf 100949364644900102929465414) (lf 139649654702126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856700463) (lf 122606686961702) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253401) (lf 3162467) (lf 7674692301558441803812) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 1135007169977434140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 954875284074168396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 122607492333618) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13356032135) (lf 8389500989) (lf 7674476113383164837896) (lf 13356032135)) (node (lf 127005875364007) (lf 12214362166) (lf 1071960072789655600) (lf 127005875364007)) (node (lf 140200551768223) (lf 954857690277511208) (lf 140200551768223) (lf 140200551768223)) (node (lf 2089183) (lf 1004417075240370184) (lf 2089183) (lf 2089183))) (node (node (lf 774698310208405636) (lf 3522845) (lf 7674692288364302270476) (lf 774698310208405636)) (node (lf 846771849111306380) (lf 136349106503696) (lf 1071964470836559940) (lf 846771849111306380)) (node (lf 128107132035209) (lf 1409082) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 950350790772703252) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 114358941221000) (lf 3277117) (lf 7231979442191768993812) (lf 114358941221000)) (node (lf 33538930286643) (lf 113259898847256) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781650092566125265038) (lf 1135012671294242868) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 122606687453222) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3959660571) (lf 3342701) (lf 882796790993518630) (lf 3959660571)) (node (lf 31339772813337) (lf 14227767324) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777815) (lf 17047224446) (lf 1777815) (lf 1777815)) (node (lf 139104664576213) (lf 116011227922488) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1204357) (lf 8121147495) (lf 122608163848252) (lf 1204357)) (node (lf 2080612377) (lf 3187075) (lf 7231970444888118886438) (lf 2080612377)) (node (lf 34638576115755) (lf 783713200473751582) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 136353267253326) (lf 14564368537) (lf 14564368537))) (node (node (lf 110510650499205) (lf 1148555359906676926) (lf 74770549178376) (lf 110510650499205)) (node (lf 57727649128485) (lf 83572547584016) (lf 1098976173398360114) (lf 57727649128485)) (node (lf 42336097181701) (lf 7822239234749645635624) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925315) (lf 116007872430092) (lf 1925315) (lf 1925315))) (node (node (lf 113809185431687) (lf 3506473) (lf 9002812826777043746830) (lf 113809185431687)) (node (lf 61027123585039) (lf 6641584554839210524696) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535388921869) (lf 864790096179003438) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579048063144) (lf 950350791846445092) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 83418980840616371656237060) (lf 3457357) (lf 765702100364902436) (lf 83418980840616371656237060)) (node (lf 93089501971846011145191444) (lf 95669054717980) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178579145) (lf 109963377180726) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856716849) (lf 1071972721200316458) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483200005) (lf 8121131113) (lf 1004417079266902084) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 810727101253836816) (lf 1098971775351849002) (lf 10773348927598900822020)) (node (lf 106115557138605) (lf 105563719942174) (lf 106115557138605) (lf 106115557138605)) (node (lf 1810587) (lf 9372081032898448162936) (lf 1810587) (lf 1810587))) (node (node (lf 5033271307) (lf 3293443) (lf 8560136001704948105224) (lf 5033271307)) (node (lf 1044928033423917192) (lf 105564660170768) (lf 1044938474622779448) (lf 1044928033423917192)) (node (lf 1630279) (lf 116559507521576) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 950340894765252622) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 3195187) (lf 738671709997269012) (lf 1187857)) (node (lf 26941189333009) (lf 6715398552731947221016) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912724033677) (lf 1116998272382074926) (lf 114912724033677) (lf 114912724033677)) (node (lf 1126030764498567338) (lf 1004417077119418404) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3691192343) (lf 3408215) (lf 801730900873592868) (lf 3691192343)) (node (lf 1098981675319574676) (lf 954862082686615580) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 139650862661690) (lf 1744981) (lf 1744981)) (node (lf 16175186128) (lf 122608700391472) (lf 16175186128) (lf 16175186128)))) (node (node (node (lf 2617319431) (lf 8389615675) (lf 1071984268823871592) (lf 2617319431)) (node (lf 56628540153895) (lf 98967589773364) (lf 103358120001584) (lf 56628540153895)) (node (lf 69823216672815) (lf 116558836432926) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369933) (lf 1004396184519131144) (lf 8389369933) (lf 8389369933))) (node (node (lf 42333143932933) (lf 3424531) (lf 747674507178983436) (lf 42333143932933)) (node (lf 128654538801323) (lf 9664151568) (lf 7674728343549600366652) (lf 128654538801323)) (node (lf 99135164195684672269221896) (lf 98967589699636) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1004410478573158414) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957257) (lf 3211577) (lf 7010564470111323176980) (lf 5435957257)) (node (lf 92487031319406406334308386) (lf 9371765728147973521432) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644899552838074382) (lf 864791196093300788) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110621361578709332567834670) (lf 122606687027238) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3825410057) (lf 3342691) (lf 855774096402137124) (lf 3825410057)) (node (lf 93696104730988573316399126) (lf 109964048269340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 1135019269169315916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 950363986925699122) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 40134926016521) (lf 139104664395965) (lf 666607515399782408) (lf 40134926016521)) (node (lf 1035923583082487942) (lf 1572899) (lf 1071961172301299760) (lf 1035923583082487942)) (node (lf 1144019871287591070) (lf 6641611585233067819048) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 942181) (lf 122604674187272) (lf 942181) (lf 942181))) (node (node (lf 918828891648401540) (lf 3473695) (lf 666610813397794830) (lf 918828891648401540)) (node (lf 34637904994347) (lf 756688302966538264) (lf 1071971067906326608) (lf 34637904994347)) (node (lf 8560226109437932765320) (lf 13423181896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205353373736) (lf 116008409235476) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 82814444134824463330082835) (lf 3178821) (lf 9002866873271107174420) (lf 82814444134824463330082835)) (node (lf 33538661834789) (lf 136349643374616) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434573) (lf 9150503893848021368884) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773255855) (lf 1099000915765919782) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 86871821664394) (lf 3285391) (lf 1071947978161651750) (lf 86871821664394)) (node (lf 66524279136281) (lf 16643981340) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827015) (lf 1135043458425127032) (lf 1827015) (lf 1827015)) (node (lf 139104933028053) (lf 116012436029496) (lf 139104933028053) (lf 139104933028053))))) (node (node (node (node (lf 1597575) (lf 16712130803) (lf 1098994320172548156) (lf 1597575)) (node (lf 158331687862288) (lf 3416479) (lf 8781496947082539794470) (lf 158331687862288)) (node (lf 94905178124558541550665754) (lf 9150368773764572102686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018828214424) (lf 131955623329876) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 110511187435657) (lf 8523849841) (lf 801715504221143048) (lf 110511187435657)) (node (lf 31339370061833) (lf 783705503086903312) (lf 7231979458684443410482) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 1144006672785031208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1004407179904008204) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911371) (lf 3260715) (lf 7010609502809062080526) (lf 96217938911371)) (node (lf 96218744414351) (lf 7527028270378879615000) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 9297969756748374245422) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 122606552743972) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 99516071190661) (lf 3440975) (lf 846766893926055972) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 116559775957020) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1080978823360118984) (lf 116560447045686) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7584194641) (lf 97862105317424) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 10000343173) (lf 8121032761) (lf 122608700719172) (lf 10000343173)) (node (lf 99517145063557) (lf 756688304778575896) (lf 846770195682263082) (lf 99517145063557)) (node (lf 105565801316524) (lf 1144001175226892318) (lf 105565801316524) (lf 105565801316524)) (node (lf 1826971) (lf 130856044576863) (lf 1826971) (lf 1826971))) (node (node (lf 11476770955) (lf 3514795) (lf 7674701293364533772296) (lf 11476770955)) (node (lf 32438747488267) (lf 6641611572038928285712) (lf 104460852903992) (lf 32438747488267)) (node (lf 13893181639) (lf 138549740404776) (lf 13893181639) (lf 13893181639)) (node (lf 1099005867796758692) (lf 950352989393338382) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1140973577) (lf 3326259) (lf 6936723450620822208532) (lf 1140973577)) (node (lf 1369121227842846736) (lf 864790094702608408) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 936861435992506508) (lf 112161863598126) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13429788193594314408036) (lf 122606553235492) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10671562903) (lf 3539287) (lf 855774093315080228) (lf 10671562903)) (node (lf 34638441930803) (lf 100059450884124) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327135043605) (lf 14227767354) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 127558314950704) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764852231) (lf 16980599027) (lf 130856849883244) (lf 4764852231)) (node (lf 88859811120685952419553314) (lf 136350985551939) (lf 7248216112) (lf 88859811120685952419553314)) (node (lf 106115691372703) (lf 136350046027806) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353237) (lf 950357387037261832) (lf 16980353237) (lf 16980353237))) (node (node (lf 9887797112474236461060) (lf 3375385) (lf 801717702841729036) (lf 9887797112474236461060)) (node (lf 103915460059301) (lf 12886081552) (lf 936852083834486844) (lf 103915460059301)) (node (lf 128106595147973) (lf 12081004596) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 116008007073806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059469) (lf 3391803) (lf 846758097833099284) (lf 114908697059469)) (node (lf 133602945179827) (lf 954868684320047128) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858267791) (lf 918833285130829876) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090799) (lf 1004407181648838694) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84122707067016) (lf 3260777) (lf 765703199339659302) (lf 84122707067016)) (node (lf 105015642742935) (lf 1572892) (lf 105015642742935) (lf 105015642742935)) (node (lf 974919) (lf 14228652116) (lf 974919) (lf 974919)) (node (lf 64328208916533) (lf 950373882530496562) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 79791760605864921497911300) (lf 139104999932092) (lf 738665109437841416) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 138551552901244) (lf 114356457701424) (lf 26940786663461)) (node (lf 12953567420) (lf 7379481348182792060968) (lf 12953567420) (lf 12953567420)) (node (lf 942187) (lf 1004380791624548364) (lf 942187) (lf 942187))) (node (node (lf 43432789811215) (lf 3195173) (lf 6936714440123032567822) (lf 43432789811215)) (node (lf 26941189316623) (lf 105563317043224) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 1117004869317623884) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 122605479067668) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013723795) (lf 3293509) (lf 936830093601931284) (lf 12013723795)) (node (lf 64324987412517) (lf 10603446300) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434513) (lf 9298113875234985246772) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372026984762365821102) (lf 116009885696042) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 4093878285) (lf 3424627) (lf 7010564480006927826982) (lf 4093878285)) (node (lf 66524279021593) (lf 1135043453861691420) (lf 66524279021593) (lf 66524279021593)) (node (lf 1630359) (lf 131954818023496) (lf 1630359) (lf 1630359)) (node (lf 136905641074869) (lf 14966161464) (lf 136905641074869) (lf 136905641074869)))))))
set_option maxRecDepth 524288 in
private def p41293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f64987437ba18a0dec852836d0dae43241c6935920f51b5e4f7909506f642949be90b505ca41bc05a872704fa4d0c1b6909b0f920d949cf82c9123222ac495939d27010dee856837521920dcc83d934313de0dec84a8413216a0b9483780b5218a1c9c8568417217e08ec11e827d06da426c7368e6f275e4e5c15690c30d3e1e743a089e513ce22ac456891913b60b2417982f905f641d486380690db24c2c1ef83e10dae4eb4406884f0c3a06c29d6d0c321361eec9d645678ace180a9d6c6990d2a43143ce877b08c220fc6e986f50a7e132c2595397a12a1c9c38f82c9123222ac495938093df0b7c85a937d275a429245ec8bd13dd4df69cb817d26f94e5e1b69396a74b4edc1a05347942e24229a1c36d044a089c84a90a5215a4d0c16f90b5070a0e1c83d934721914d0e11390a506da4d0c9c8d07b009605f49d2538f91724e349c890c8a6fb4e3c83d437b86da4df49dd90c1090e431445c90c90d4e4ec49c69391212a0dec1278029008e012c837907b016a149c99f936105950dee9be88b921924e349c8909527624314353836d2776430484d868b0d6e430c3ce93bd20de0b9485a837b072621c4852907b261e4bfc4f2939f115624649c353bd816a149c99b82caa777013c35e824ea71b22e4864836d0492012c9c6907aa76322e486490c506da426c39087230e4e431c84a939126a609248608015008e0b64837853f064e4eae2938ab8a7230b7c9ca48b9a18a0db435d824b049e00a4023804f009641bc860907b119e22e43939390919f4eec86248b9a18a1aa429384870e8227a44f688b1117225ec46784a10322037405a9391a72242529bed09b04fa4df485293b1215a4eac84a9387218a2464455892b06824eee3d0909aa77314544f28740a76f24bc12f890d9162243267ec2510d7a4304862909b20de14fc2938cfd1571275e34288bd13ad4ed60238250a7670db41b9837520f64ea486453b1a6fa42941b6909b275a425438f82ad215a430c1b7837306ea42d483d90c900961aec12882e520de431405a869f0f3a1c9c1658919115627943a093af8a2a149c98f90c0a75b42b49d5c36d06de0dcc1ba90b520f6432416f93a980964e9e35d82508daf17242e6860309ee01ae246806b0ace1b5c26453a584a21a2c1b45395a72a42d29d1c727058d4e8624f90c0a73f42549cf909aa6fb4df483d836d26b14e7e38f82f707b242fa9acc17d06c6012c9ac539d855a430c3ce8340a72f4d149cb539b86824e664848a1712554e5e8649395870e42b29c9c1cd07d54df69be909526864e4616f90b5271f0e14856534386da4d0a9c6c38d21594e2e4958342a7131aec3e48251002e0d9a9c1c7c910114df69be938321594e1e16393858e4e43129c1c23d057a09f41b6909b070a0e3485a90c905ca1f2483790c5016a1c9c1658919115624ac4ec89e527020ab4861869f0f3a1cfc3a088670a2a149c40490c110664da426586f4a70309f484d871f26ff1e841a0537da15a0e34864836d26814dee48593799432246a9bbc40d082e42941d090b4a6eb05c41aa493b916a24ea9b9c2d90e62431a9b8c201016a10c4162936fa6c225a29b6ca1712a94dae1d09334a6d3122c02786bd09614d9e2db85bf21824d96245804f0d7a12ca9b1c6150ba94d7e837907b04024d7c8605361942e24629afd0c50a7e149c5ce535d9216286449b535b844e00240298359077a09e227ec227051e0f0427e5359835e069c0e1861703cd13f627e854580120d6229fc5450c6614fa9abc9cb119d4d56504897aa6a7013c35e824ca6a3011c077534f878242b29a6c9e92697282448053498d5600dc11b534782fa4d163e48368a68742b41b9838d214a43249a0c6bb0f920da400b825099fb031437082510d120b6486283270f3a1ed467e533f919225dc06e81910941274e45889d30d094cf617f8301267741d486380c526731cc416c53378e82246450b89e4a66b0d8c1b280170d16094255cd06f20ea05a409e8ab8a667149c6ea5331844a0174185826091e3289c47841338d9a4c22098c131003604ca57ac7c907522032575c3f507fe2d3a566cacd15d61f7457a532d906e4cb2997c0570d8a0982996c79910d638d2995c2b905661adc38a532981961932664c4131991284e509898b93fa262a38fd08d21360bd484a471d8e3e1a1c38e53138cda4c4a993c321259913a627484df0c054b36398877ca4bf3edc7da86029d3b3a7474f8602a44f1a5416e51efa3de1ea43d192cca3df49743cd925ea3c7478c18582ff244d478e8f782f923c54c969868215264707d401353218982130c13d44fd8d8a098a27bc4fd0bd613da98fc48b0b9a1ae425a531d8e5e1cb4326531b8c36079298cc61b03cd1bde50f89aa8deb1bdc33986f4a62f07d406649a3935a2844475452b8a0214aa45fc8bf13454c5633684bf0a12162c2b55313897e15ba988c5090a751f363e68368a10f421c84b828f21391e0639882dc8eff1e04347877e934f18740f3497983de10a420f41e98e6a19320efc1e90bde077a2c4c4cf093a16244bc8a19134d4c3e393873ea61b07140f98214a6170cb413d53098d661c52983c34d07a54c162fe85ed014613e2981cb651b220fbc6b65301a0f6074c85640c1a18e43143c6909a817b02f4060864ca5ff05f41b352fd844208ca97dc04501e1) (q (ReplayFast.packedGroup 6 0x2afc63686a706f641bc12384df214a0e9c83d8201086a25b44b788b1116a28144f587450e8e19fc9af44df92fa233c85a88b9219243144388abf18da0dec83782470696137c4f588b5140d137e24588b92192233c85a90c510e21a9c84d8e6d1cde1d143a387210f0a1e7406090c30d9a1a6c38b8719103e137c3e7864710c61dec3bc83270ad525f684d88cf216a22e486490c510e22afc63686a706f641bc12390c1090e00d42938ccd20f6012c12783a7214a1efc4be849d09964d8c45a89eb0e8e1e143ce80c121864dbe3668718a6c70dec83790c51172432446790b510e2091c503c96f03fe10d24bec8b92192233c85a90c510e21a9c123909b12f625f445888b513d2281c3a3935f8fc21e143ce80c11066430c99fc6cd0e2d357e4be8d1993ee281a666c527006a121c43886a7040216fc21a84a126aa25b255fc37b119e42d49a98abf00964d7a55cc8b921924314353837b119e0af4176935315710dee46790b5117243241238047157e0b8484a837b218a08944388c6d049e333483d83a7214a104c9c3936f0865337650b8968999b233c85a8047157e22e486490c510e231b435382e1212a1c9c1238ccd0b6e16fc860848b096a14543a289eb116a25bc0fe8434999b426c46790b5008e2afc45c90c9218a21c463686a705c24254393822506f6091c66682a1050e430c8468cdd0e7e27944f488ab1162246446d8a0505921f9c001800b07fe065266ec6d31172432446790b5218a21c43538727044a091c3c280c10e2e20cc3f38a01115624649c382c9081a02e485f907506564e52666c8b92192233c85a90c510e21a9c3938225008e091c84d8c750f0a1e7406090c30d9a1c5c41987e71402280c50288ab115a22c448c892d13d20b2419f8745016204dc646c51501e131d639f8c73868231be9c789e698db4314123909b0d6e0914861879d05421eec6464abfa136093435b90c3218a1e7415087bb18e5233e45c90c9213639b446783ad20f642b455f804705ca09349a986b72182430c2df82a1107631bc9b18c74957f233c85683a1214a0eb483d88b92192091c8378031157e4d4c86084870d5a16fc56384a10a4e4312635c6d9065609da563c1710f7e089c4bb897d115622d449a88dd140e2b1c1ac4ab9a18241bc84d90c50a7e149c4b58c6d157233340608287065a423255fc8cf075a41ec01883a1214a05c445c90c90f7e089c856824705be090c1228437212a0dec8628727016a1a9c1648919123a22ac45888c911b22794500893906b60d649bb83c1217e423455f85150a4e430424584b50b6e2b1e3f183f703292afe862909b0e82036c060833d065631f2467c8b92192091c84d93bb21821ab446786b7218643143ce89ef20de14fc2938cdd05be42541bd896a93df011c172824892d71c9c11280b50a4e27ba467c8b921924eec86086ad090e092c12782df05ca00a4025909506f641bc862907b044a02d439385270b7e0b242508919142e25da45cc6bb1172233c85a83af05be092a467c8b918d60b84467906f271a2afc563824721360ecc1d4907b215a42941008031044e05c4218896912d625b445588ad116224d449688db26ea0d041f98192958f41bc86282472776430429f85271abd2afe45c8c6b05c241bc86286bb048e426c55f8d192776093c860853f002e149c9a290a5081642fc191907502d204f45634d19a0de426c1d490ad214a102c85f8323063a41d40b4908d027a0a1c1e08aa708ba2aa255fd38d117231ac46782e121362afc062878105ba431c3479395211a088c3638d19075242b48528287267e4e9268cd06f218a091c9dd90c10a7e149c68c539580d209da55fd06f048e426c83a8169027a02cc55f83b320f6080401880d9068a4e46465938f943224b29c6c8b921360bcc9c0908d268609dc00d80690f0241d418390c6a7030bcc84d830105fe431c83a937d818a1e029a1c2f321361a3c36c82dd218e03141839074a67f0ef41e0908d266f09cc13a801b0d1e0b72635c8b90d76091c9a9824b049a0ecc1d480150052011c83d90ad214a41bc1008c6b20de430484d840b05aa42fc19190c50a7e4eaa635c22702e210c44b4896d115622c449a88db26ea064c1f98c6a91731aec1239095044a0dec45c824b049a0ecc1d483af008e41ec85290b520de104c9b848b986f6425411286bb048e426c86288cf0e4e4cdc85a82ed1172011c9c3824f123224741d983a9115622c483d90ad214a24ac4f2893902e20d149ba835b068204dc1de83c10cee0a8484687412186145436980f1003609e299bd095218a1c9c467837b044a0ebc17293bb20de430405a85270d5227be99b82c89173425435d842708260bb485280470752093a1bdd09521361c7c17c837b00d241d21bdd09521360bcc38f82fb04ee1b64863424786f6091c45c90c8848f0db41bd8247049e012c83d804720de00a400b89ef2776430424393430d5a0e041c990a5216a0d8c16f939f212a43149d880b50a4e0b249b0933e848f27bc35d90c9048e41bc1729394848f27bc1bd938f212a426c35b90c3218a1e7435d90c92762091c34e868706da4eec8608487268600d405a85270e8227944f488ab116224644bd82c909420bcc38f85b70b7e09dc83d801d035d27be9c6837b86da0dec85693b3214a4d04864838d27210dee1bd90ac8daf) (ReplayFast.packedGroup 6 0xcbc83790bf0402280a467c8b1214a00545cb837b05721adc12883a1018209f499d8919115623241d3907b1cda42344679094a69f00545cb837b05721adc128933b123222ac46488b1214a0e841d3907b1cda0304846909504fa19e4467d33120ea02ec467533b9cda28dc05880c10e3e423484a822506f609f416282c926ee19e439590bf2662431c19790749cdb02c4060871f212a089473648b18162030438f9095044a22c4736c90b115a246c66448b181621514060871f1cd91516060871f211a4254112837b04fa091c33c867b0592246c48e88ad116242b448589390782151412e4e6da11a4254112837b04fa4d3c12f4ce7818242541128cc9a70a0b225cbc0b101821c7c8469095044a0dec13e8b9719924314176872701760b2483a8cd1923a24349984cc986f609f4060871f212a0894058867905922464455892b21362e5c19f8e6d05d92e5e1bd80b101821c7c84a822504fa426c172906f218a1c9c1648919115624ac0a7833e946f42b41bd80b101821c7c8469095044a09f41238a37214a0f0486287270592246c48e88ad1162242c49c825f04ba19ec2a24a37946e2e5c1bd823901620084060871f211a4254112827d218a1c9c164891b115a242c12f83bd06c52e5e1bd8a37047202c401080c10e3e4254112867905922464455895506c64d641de837b04fa2b2e123930108012ad634a877a95630e9c9a790a4946f030438f8a3720ea426c0a2816d156122a64548010946f030484a8247198a02ec8378a37216a332485283a720f608045cb4a3786f6091c662824118da41ec0fd8b96818328dc84d8cd1217e0304846831d156a02fc062906f02d241d409e8ab1060e431c55bc73105ad2ad666890bf0182423418e8ce68183334485f8acb146e42b41bd827d21362ad41e090a507420ea485a938121922adc16a82db064a1c8486280c10d4e21c463a4ab7a15a2ad41e090a527020ef41118a3706f609f484d8021017e03141b5906f20ea1a5409e82d7067e4e649c64ab599a242fc51b909b267602fc062906f02d241d409e82ff15622adc22e8ab4a677088c66890bf215a0dec13e909b19ce0bcc192832320ea4e3468ec909115624ac67ac0c10681339e51b82d499a328dc856837b04fa426c68e88ab12123344846822305fa0f1c9b1825f04ba1b1c02e933a99a34e9467a8cd1017e03149d54cd1946e0dec84d93b319ce33441329372a7670dec15690c321364ec63ce90c499a333441328ce699eb0dec15690c3274a111c5658a37215a426c1df90a5074243143ce847d19e94ebe18f806905b21a3c13d53aba0de0dec15690c3146e426c83a8169060604f45588abd06421e4c86353a59a3a22ac4848a37215a0dec13e909b274a02fc062906f02d241d409e830315624d8c84682ad06421ee29d2cd1d115624249d28a3705b54e96856837b04fa426c39890c70f6a0c14156908d04460f1c363825ea6e70c149b94d1d925634741bd827d213602fc062906f20ea0c0c9cec13d067d3476495837b04fa426c68e8731218e030499ec30506813476495837b159608fc51b827d21360b641798341067e030409b832701de41d409e906e959728dc5658d1d0d6e09440238ab3064e0c8c85f80c126792ace8378247213641d40b4813d15654cf61bd8d1d055a423456582f3215a09f49d2909a9a3b2b2c51b837b048e426c86182b9064233f6863879327392b2e51b837b048e4cf484682ad21862b2c16c873101824e72565ccfd146f0dec123909b05c208e48378a37018a41d40b4813d159128de51b909b05c241bc862837b0472091c9d5908d055a430c3ce8d1d20ea05a409e8acb0f021ed268ed09b218a0dec9d5908d055a430c3ce824705c208e451b80690f02431c3da8d1d1ad60c1485f93b10d1e09ec22f93aea76328dc16e53af82de04aa9d5ca3706f608e43c093aaa75b088c1e08356a757426c12390c701820c043db8d1c946f426c856837b04fa0bcc51b8327063e0c8c060908d217e4e961a0939926c528de179909b215a0b84837837b047209f4123907502d204f451b833f125622ac484938d211a0ab419080c10f6a2b2a9c6c2f326c6017485f938d04c133f600a80bf19f925b6504896ca67b091c84d933d19894e763da8ce0a72f4da4860538d8d8e0c94863536385e6088c1e3825f04ba1b1c02e90c7064e41d29afc7930ddd4d0e399864c9cdf28244f44e6d817633760a29074999b121c35685bf094131b602583ad04a12afe455893506b12ae650b893494071034218437b86f642b24bec6470a8125be49c8a091239220e66e893490f721ec31a8882919f41bc05a90b52136080401884de917307fc21844df829e036225ac48b09690dee1bd906f119e42d445c90c9048e39b473790c50d4e21c455f8c6d12fa122c02793bb14060bb417984df0a2a12d49b485b70c2625bc1d390a50f7e1f9450288b112da10cc2059381217e42349a1933704ee0f841ef8a0780de180a501c97d2776013c245909b119e42d445c90c9218a21c455f8c6d0d4e0dec83782471572425426f8515096a4da42db861312de0e9c85287bf0fca280c50288ad116224b44b6843501aa1e841a2496f8b6e432443886a71cda41ec2e982010062197c21a8b9512da22c446d8a05032e0ffc3f344df92fa4eec84d88cf216a22e486490c510e2))) (q (ReplayFast.packedGroup 6 0x5c441d8851119e0ef449b8359126a22ac4ec8a0115961bd2428c37b058642b415690c3075e432441d83a1214a003436190c7156642fc1958cd3109321242f6885095670dec85680c1212a089413e824726ee0efc163840326da2462006c0c1212a426c55990b5156a42fc17b8abf074200348524abf86f60b0c856909b156a42fc060909505ee091c662826519aa0efc99a90a4956b2acc85a82c3156a42946068937119e0ef466480c1212a089412383ad075e41ec86481710f7e2afc5cb4cc985860dec15682470f763382606c2c3156642d455a90a506f60ab4861824721360034662832b19f900361bd82c3055a430c0609095044a0eb41d7907b21921efc3508b97115624644e782c9001a1a125cbc37b058642b415690c310761a8413e824713b228043798acb8fc6132c9b34ab587b24daa559c37b05860ab486190ad04fa426c2198a0307524324350883b14ae42fc1ec88cf1562431c3c983410dde24bc4eeca0913b92ac616183d9119e0dec85682ad2186432441d832b0db2334c13d801d06d61f2c42448cf8586030484a88cf2135295e21980c1212a426c17b937714ad280e0609095214a104c5014a5786f6426c16182ad2186030484a822504fa0b1c51bc919115624ac9d8834094070dec16182ad126e1eec6784937a7660b0a219c0c1212a091c21990a50826335a219d09b06f60b0c0609095044a091c49b90bf05ee103466282c704ca24649c488ab219225a421949378586030484a8247213628dc1ec88cf85f60be486390750e3f1b64034930a8a8b014c01342c381821c7c8469095044a0dec13e8247215a0ae435b8545058642941e0825f121622b448d8937119e42d420993ad0cfe0b1a467c8b101824254112824718da41ec0b883590cfe1efc16490c9016a0ebc9da906e9163030484a8225270e339c20980b5216a0b9483742c38a8a42b4060871f211a4254112837b04fa0b0c85f83c704be242c456891b11624e1c20690b505ca41bc86280b50e4e0b22458c37b04fa030484a8225211a1c7c2a290ad058642fc1e3825f121222ac4b4824711620e841d49377216a4324219c86d086522c61bd827d215a423416190bf078e091c84d80c1212a089438f854504be24244558955080620cc49583410f0a242c456891b12ee0ae435b8a57198a09441988029008e013c02586cd20de430483d932b016a132c16486752682127c2df90c885870b0c2a288b101821c7c846909506f609f4123909b140642d451b823f074e0ea483d90c9218a1c9c4388ab1115624ac4b4833f119e10d251bca3719b12ac611289091232098400382c8946f331422e933494070e849b58cc508ba3362161c54501821c7c8469095044a0dec13e82c3218e1cac5018261000e0b2448c88ab125603041bd871f04fa33d484d4a0386f609f468e909a85870dec2a282b901821c7c8469095044a09f436682c3077a097c484890b115622b4495891b140641d405c8cc894070ef41bd823901821c7c13e824721360cbc5588d17003a0d0423083690f0a2ad2161c0c10e3e42541128a03270e28dc1618ab2946f030438f9095044a280c66448cb9432232a501c0c10e3e2464455892b06f609f484d937f2189151685680c10e3e423433c86c7218e280c2a283bd07820f1c85290bf15662464455892b146d2ace1bd8239018242541128247059202d405c836520de41d43e482e5065e432485a90c510e221ec68f4a37a15a42342a283c7217e0f0485283bd06f6280c11c86c7218e1b0445880c10e3e09f4123909b06820cfc3c2813719ba0cbc68b8363003a04ac233877b0d2a0d922a2c37b211a030438f9095044a09f484d8545000e097448488ab218a24ac9bf467d8d2a0da22a2c37b140608e411d908d0d8219f433c8673215a22c4060871f212a089413e82472136151416490a51232246c45588ad125625544bb890b04ba00040298a370682100c200907b0f0a20cc0e7817d035a4cac01385b70996122c9d04ab19162030438f837b04fa091c84d832f1a260cfc68b813708be04aa51bc18501821c7c84a822506f609f433c82c9123222ac4aa8acb2159280e84686c7218e1b0433e86790ce60dec15c86b7215a030438f9095044a09f4123909b140600a4023804f009608fc8378ab3218241ec66280b5065e151416490bf214a24641e388ab125625544bb834108061e14419932b0996127c2db85bf15ea4322501ca0306f60ae435b8251211a1b1c8638679215a030438f9095044a09f4123909b146e0b1c1649377000e02e485f825d20ea0cbc4848ccb198e22ac22f892b12aa303419f821b080128de8568a0306f60ae435b8251211a030438f9095044a09f41238919123622ac45689551216100412e80070a8a42941d393009407030438f90ad06f60ae435b8679211a1b1c8638251078242941d083c7217e42541128a031156246416480b920ea0cbc2428cca9407426c856837b05721adc128908d078242941d090b507524324558907b1162030438f827d125625a419f8e6d119f04dc10080ef20dd22c645890a5172e28dc00a80c10e3e42341bd827d21360ae435b8251074e0e841d4907b216a432499d8919115624ac4b489e5067e04dc9a788cf0ce61b1c8638a0320ea04f483780f70a2a431443887449cdb091c43684349407030484a82470176) (q (ReplayFast.packedGroup 6 0x1864a27c70d108d08463388210a89b00f4052544b872a41daa24c1b707a912962d788010949429641590a4a88f20043f79340a88b1b3c38d54438c02078aa20c66d097e180aa1fd3cf11e550f60f181e703364f6a98fc671263d50ee2718602a87316fc7e44e6f8e8225ee737897aa86f027c511c1bf2631266651189cd133150d625c852b09ae430e8618994a8671adc38c543183860792a17c8211096213c3f6909aa85b26ac26a53dda7ba2102086c10d0226009a9f1c6110cb64f8a683c1a327d12cce599818b1a0d50ae0c281e2a853218442f869a931328444c454278ff221ea477c97511dd509642e846f27fd508e12a91e89273282449c5421904a42fe3fc884a92bf42fc4af541f904a213aa0ec859089a4ef2a0dc66f0ece224c44b85fd105a11c408e856ea70b19c425f8593270950663768077092613729dbc617276d33f6338846d19f9505e33887670236224c2fe856ea82b03a401345c38b56170aa09c4b909b54e8630a93a0a823213c3688602a81f208442548b78022272c45b53b7900a4eda2e9c5af0cbe174aa06c09f0b3a05b29cbc4bf272d502e2ff81e091c7262c47149b1939a26c24cdca271335502622b93f2a80f211c9c4909aa7ff19bc9ff53a18b5e4e82a02cd05280716ac30481910fb619542e253738b5e4dca68bc5af1a2d5006376860d00ee12e42be84daa7ff1da444b49fb93fa27ea9fec5ef0c02212a9fdc8230df2211a9fcc603108e1c3426451dfa3be440418891f68b9f198443c44a5894a173a9fbc66f104222529d0c7f727414ede2d7865f276d4fd60df8671041a079c0f1810d27e9421e8f982a5210d4fd60cc93daa7e709541ea492993fa24a29f8c5af276d4f8e2d5818b27c506760d2819d004d4fbe284864ca7db066c01343e58fde1a6a1f1c3e30c020f929f5c82d27854fa60e193e78c2e078a9e1c66f27854f962d593e38fae17129f0c56102614f7e04f9318a7bb1bdc50653db8126021c01353d983e24f529ebc85727ab0f4c9e9c41f27a325349e7ca1f12bd4f362d584930b81252e513894aa7971dbc9e449b5944e26d42f253c9904e20ac34d45d38c2e174a9e3ca2d134327f44d053c58b3615029e1c85d11294f06402865f10f94c1e40c83f1260d4efe21c8484a77b0d344bc53b78346174a9d9c0bd004d15be2ca856ea763209442553ab8e061a6c9d2c86110f14e8632f85d2929f28444a7539f9046207c34d4a05941228129cbc7670ad14e3e3378467112a192c107538d90ca218c34d53898b66218c3e75387862249ba9c2c11b0ad54e062d7865d0ba54dde2d785d2a6e7128c2e7536d8b1e142429e536b8b5e173a9b3c17d06c502be337846f0ed22262056c0ad002602ba84dc70321354d8e3b787750d354d663f687fd0d354d3e410866f0fd21fd442e889326831d6c3b0869aa67718740f1533987de0f4a99ac61d21294c7e0fa810d04194c2e30c870d109d28965138a24a6031c343dd50c98cc221fa50eca1f1439431e1a6839aa18b13744d5c9ab2187287c4c350c1869a107a856c61d215926b650889aca17f287c51448e19356287c47050ad837e078a852c6cd1125426e410866f0df21a6c432875b112542560e181e2a11b16bc3fd931d0d3541ee3f487f50d3523e64e688f891d3287c4745075838620b41f3506f904239b63ff8d1f8c2a212a68ec1f5041d08ce01d82329a2f197425185d09a2702fc19093388dbb1b7436d860299fb20b444a42478dba091a67ac69503020da2678c68f19cf019413b4ce1808a03d2472c9cd11c9337635c85cd10213366359871699af1ad4274871a9997088420b93a2999314543a04c6998d231dc21b8c7c972f4e3c47f40f78da62e5a079c0f3002a03da4b6c21d080124064b68900998b18643014c0d8c3a07925cbc06904f52b2e30081e4957f1ae440447e190721f8248dc72b062202e4164490980ba0c2c110890904c219cc33c8231146e2aca484c2211212242c50b8a1911fa246c118867515652ad60be83ab26892ace05c830b05912ac630c87131099295e2438527094128de9b088fc92ff272c4bf4a03a68e23f2500c7270e89277e367869a90a31e1c42849378986009a49ac4870b7e127a48cc68f0d2a09ec00e836a919f080420648b18036008413d869106d50e4611086af072208c2455c62d129a287c4e148518e461cfa206c0b3027a03621bdc6b30e310b0e02685cd035d091e03782788183013498f400da1360dec13e80c1212a089416182ad2186091c42890b5001a42fc2068a37270d003684d837b0586214485a8247001a08e415690c30182425413e90c50e4e1e7434f8c75068221c449590c91156246445890a507b222d63e48364915b0cac13d4851848e0dec00682c3055a430c0609095044a09f484d82e5218a41bc393879d016a0b24219c919115624ac1a04247801a0dec16182ad218642b4060909504fa091c46783bd273e24dc852843308260b0485a82e5218a41bc34f88510806255c4ad88ad116a279c4ef87410dea145429384cb272d21461bd82c3055a430c41f90ac88670dec0068239048e3582006c0c1212a4e141bd82c3055a430c00686c3218e214485a84331406295c1d48ab1217d2146428893719912146006867b0ce60dec16182ad218642b40609095044a09f412383a1075a0ebc852907b2192) (ReplayFast.packedGroup 6 0x551e0a28348942b252450a49b19362251a863c42b218d55160db93d1869a113440d941d27a20f4aaa1d3791259550605181c3263154fe401887aaa7b1da444c553b911654e63a487b2aa6f209498541b18cc214ea0d5c1b1002e06aaa9ac6d304f554ce22e847caa63031401353af818a4ebaa97d49d0aa954b62c687b6aa57123c32655298ece15a2a93c6cd271954963008214aa47225444c940f109e219443195218d9a1acc34d551fa71a224aa8ec8a11a21546e13382b2aa331c4c4275517a6aa1272a8acd050c162cc2a89c8a31a1d54464c08906aa1f1dcc3b6869aaa1b20641f88840aa17284c4205509832250b2090c1f502420832a83c4c90c0554162e089970a61540e42b8972a2db1f740c8842f22d954063488808a9ff1ae4256450d8a1a150aa7ec7c7101153ee0e080a8a9af197c3fb94d6a9f302ec07754f7897e15a2a7ac1c303cd53ce98f8a10a9e350a443c54ef83864c6aa76c327259953ae04681c1181953a604f81dea9cf1d9c44954e58a0225ca565c5ed1595538e2cd87baa9c3012425754df8c3a510ca6954dd8c921502a6dc04929b31ae425954d78c3a516aa6ac4b926e1534e30e94d18e1e213aa67c09d0575533608b8026a9971c3c4244123842a047e08f8123004d4c462c69310a993208442754c7813a077aa62c85d29872084449540b813a079a45dc5eb2815004645d8010a9831c2c34d54bf8e22167427b82bb009a52f635e84b4a8470cdca1154bb8c02079aa5cc1bf03cd52de11f8026a96b1dd43b7907aa967019415a54b18bfa15c2a57c46d041d52b650984daa18b124c32890c50b8552ae02484b0a913522451654a98c02083aa53c59129015296329818d0fba1712a51c6470a855286416846d1135527e00e81a6a93b268447b549ba8521932a4cc5fd109d525e021803d0a7d525623493a2a92720a41af87cea92317944c584daa91f1d7434d548d8e461a7c37887412917272c4ed54899342154aa43c021034d5216348880689bb13744d5c9ab0b8151be0e3946ea9074f244494565a63a15942895481897e15aa4dfc6ef137e276aa3fc043095d51f605d80f4943f073450f547ba78e153a4cbc997135d51e623793f6a85b1944249942d0b85430e26a90c30a5151de0bd820ca8eb071401354738c9215c2a38c98f1456222aa37c35d030551b635c84b090231d3c2aa480b90221a2c405546ba5fa2e5c1a454698a021542a33c1c5030550f636c827aa8374c743be541990ba225aa0bc8b7138150264168894a7571ad425853a384ca0faa9c9c26927254e5e3b3937590ba224a9b8c5010a9d4d261d382ad07d14cbe02684b0a64b1ad4256508d848208fc25a4ac7915e2332559c8251099295e01f80430ba128ce0e6806780ce180a513c4ab26d5287e0e3802694331be49d54a178fd64232508c617287916262438588941f1874a174a09a82e506a4ffc375158d27f6112937093f319c499249f78c0e50624f8c81b2811279e2c893968adf19b42b742338d6208ca428c69f10a1278e1118ab293ab1aa452b49d1844e4dd24e7c291265d273611293a292eb08849a4425d844609721acc22706b10d5e113835686b7089c1ad4355844e0d52130c22304c1097e111825e8593089416442c5844a0b12165c22505950b1e11282c6893b121c24e449f890e127a250c487094108c61108230846f088411b45518cce15422e2c5ab0b8917062d585c08b8f16ac2e342098cd60822445c6691115155e33385568aab199c2aa454f8cce153a2a9c6670aa508d61108234845f0884117496792ea259a4a4c975129126ee4e689ba930727344c148ed939a23b24c6c9cd131922be50488ae91b7282446d48c39412230a4acca0912b126fe50c89be91ff286447f49cb9432279a4cbc9fd132d24564fe89148f8728443e1498f9422263a0bbca1102ed26e65088a0e928b28444a249b7943e26da4caca1f1329250e50f894292e7289c4dc495d944e257245dc973117527264b989f8938f25cc4f1498192e6260225ec9cb097923ee4e588fa91ab272c46a48c5939623124e2c9f71465256e4fb895a91bb27dc46e4685942e1a12283ca170a0d22a650b88a89387285c4f848d3942e234a3e1c9ff0f851a164e786849383275434249bf93a21a12316c9c90c5926f64e2862c9377271c31649b9938218b24dbc9c30c5917964dd85e4932326fc2f2498f937217924c1c9bd0bc9235e4db85e48a0f263c28348bb9322141a25ec983097905de46b8176802322ec00848b391660042457c8af0021519636282638446098a9b9c6130cba4dcaa31c1bf041d129632f84a4a14b19bc852541f8c3a507aa30c85d27fd34763388d1c999b00e4666491b844a246a57ac6bb15e94c9e36c9326895b122c25644b3891612ca3e7c5b30f9d060e2da81828baf16bc2eb45d18b5e17422eac5af0ba9144e2478512895f122c25744b1891612c22b5c66d0ad5132624684c88adb19b42b645698cda15a22b8c66d0ae1226e337889a912719bc44948978cde225aa2fc1c3134d084e3388212841b19c4106420f8ce2083a44ac66f112922663378898a7ef21749fb53eb88c24faa9c4c82727114c36338930ca8bb06f40f054198b065062a2dc84b10924fec40f93aaa8b30ce4a1142158ce20852a2bc4c10c05515625f859309f5514e2848540a8a3)))) (q (q (ReplayFast.packedGroup 6 0x3a1478f8f3f017e19b43378c352cc2599cb258ebb2cd23cec6a28f4327171cc436c87829a8b1e74336866f0ce21c8c18386c3184235143ab80ff13864e2ab34d64b1d763c7c33796651e860c1c6a756679e3e3c6415a96651e861c8c3c6830113e95996336866f0e621b343c156618cde330261ace9b1d0a3c7c79f82e3017e17e433785fb0ce25984b328f43064a0c847978f1907d63ca41e38c34accb19bc33882f30e461e344fa8f19063a598e2408c48acc30bcc78f8f3f1d0a02fcb3096631e8527d6336867113e9598619283272cc1598e33686710e461e34b318f1913eb1b1c3ab89f51386243449582610686014c02e8137025a3aeab31c31d063e598679782071d75597e22c8c90acbb213c42586f926b1596e5c48cab085a326ab29c9c712213ab6030812c9d3708e4b2a82390c7a17ec31785e91d36109c0f183b32ca63ad4756888110e232fa74dc5fb0bd23a6c0f1565783c65956b2b965917213a6e1d68e9b2ca7595411c96532cae596610b8b22acaf19c46045653847217ec33885e903ce0664604821914a6594c556565584722e42b29c0e127b559460e98af6ac9f1b649ca56398f2a053cb1c564d806608bab25c66d0ce2592a7ccc2f30cda19c417b83031f323b94b25c0c500d204d2b23d6471ff63eac14b8f288dd31ba419c83f524b9592630e884eac8f591c7df829b1e3d591e14982a11e750f468e492cf052e498a1e7c3d10bc60f3ab22c297053a425ab21c6190c3a02aab20c02d25f958fe03780690ad558f63559637269a1d02b1dc6c32b5d58e605a9632ab5f1a94ad7963780664bf2b1ac4e726d158ce39582fb0686550c164562d80ba58b2b18c3432c5f4e4406d562d8d8a58ae17f962986864e6413056278ce619e43a056259302231ab11c0b505ea0b221c7d62322aa0e3c8d5562386f20ddc898554587de5512abec4632af92a0e5418026ac43180444988950db20cac1ef827aa2cb1f241b35135a26a45948e0837d251d587e01e815d2b9d45661c48373233544d689a9159071246ca89ac37106e644d28e2d1c507120dcc8db51c5a38a0df4949561d8ad215c40b085a6ac37185432f87f726d558663b184c50ad112ae255853aa9371984a4d561789d61ad402184b2aa0b181ca82561582f6030c01356138b2a1ed2b08c1cb08be084ab07c8190dda2102b06c617012606840f042d785ae0b7405f82f0a75b1efc9d6560b80861ad427584b0a5934b2492d879d258d5826170804701e9581e12a845724152c661fd83f107fa2c62ac9cc5f2b262fdab02c6b910f5580e00b80f0ac0300fc05555ff8ad61df2afec6e923e557ee009801d035157e60fb864cabef2a2c540857b150d57d65568b91043a2c8aaf9c83f21cd092e35d824aabdb1f6caf655f1aaaa1c5aaf7c321156d57b6a018191136625241cf55eb979657a6ac18b52abcf2b5c10c8c3aab3f30a4acf8c32abcb360c6e1834d1b45575e0f8956b0896575aaf1c021035d57865608bad043a2cea897d5e12bc646ec1c6912eabc70e2c1c4915cabc34a5c8aa839523554aaeaf092ab10724a42af0c83f106e4a5aaefc025279157763ed93dcabb701140d755d980324f22aebc94d279e106aaeac65f100221e2ae9c4670219574602495cf817603c2ae6c0bf01e1572e2d095c98f7615843d955c78096175aae2c04b009e1742ae1c6930d2e1df2312c58d0c495706a2387b6ab7f165c3dd55bda6d64ddc02681a6ab77167438884faa9fb50a4a7e55b9802603c2adbc6dd04f507262ff81c90ad614440134d178c26345aadac92b06910b6616c87310f6d56ce02280490ba151ee3aa84b90a0251ec445410dab420432ad8d2e109a24b6a086c10d26475684109821103924c8a9e5d3c9113104560878115004d270604a8089004d1ee605d812e8c4b1d9c28487b90ad21bf438385fd2a3d140e44a93cb112d12f62c887670f71016631285010a0626d44e08059097956be37889c7120d56b64c4883709a956ae25c942d09aa261c4ca81fb0a5556a62f785ff09f1569e460807eab4b131c08b856aab471a54406556181425582ad0c1f3038a083aacfc34d18795446a88849cab3b16740b7559b97f2566644e8bfaa8cf07cca33559783e210ac42b957aab2b112c0dc956b03e2254c47c8208ab27085c5bb5591a8060644214834d1361563e378807f2b1b23144f0558b83e61932ac4c5610b45561e01e80f0ab0b14042a95583843a2b42ac0c21d15d155fe3238896a8eb0724a3a557d82320842abdc34d08964f4cab5557988c6046410955778bda17bc9c7557588ce2252ab9c7690f65524633384b929214f7630493dd0b8955ae0dc956a9323259c4c855718a261932ab7c34d089610ac94c556d820e54bea978208aa0b19442499504966f113c59b556b88964c1aab4c5c5136326c41cd5567864e0b52ab2d34b1199558e4d890c6aac31c442ce84f698571f643eb8d7a982f371444e8dc6982b305c60a845b08a230aa60acc1508a6348260bd55f089a116460b555f88aa112422b8c3ea8e312e4a38555d8ca21712270c4ed09c2180aaadc6d10d9e180aaacd5552851555e328852f132e1712aaac6b310f524061a68ad0886b08c44808434aaa7046c10655518ce219bc23c554f8926170a567c7db159d553640a88191b4d552e710889d1c49552605c82f90589) (q (ReplayFast.packedGroup 6 0x3dba602cf6b10a23b72601c7850cda19bc80b901b0f3a1cc43bc86cd20251d4e20182c706da300c617903f0ea6323460283410f1a37ec73b4c05826e38ec1a1878d1ced0e461108233045e08c41c880370d4a301271dc13702c638ec1a14dfb8cda1e143c687931c7616942779054991b02fc1b682f306020c1c6fd8e471dc200f43c686ab0e460d241188137120e22f464687409bf719b433881312c960574729475386da30bc33686711bf60bcc1838753026204dc0af8e3b06911d4e016822f120e22f47708ecf0d561c8c3a94dfb86da30bc6fd83411c771e5c3c6904c9bf70db4016822f120a231405f8c2f1c76132c7518dfb026e057c1a1807f0f1a01547704dfb8cda37ec2d14ea3805a19b433880eb02aa0d0c03f878d00a601540968ee09c7719b465a80eb0b4a37ee3c28d9d82aa0d0a65ac66d0b4232d42cf4d318e560b2265ac785026e0d0a659c66d0af2160c6fd4c9f82ba3ab262acf4b1d8230fe03480bb026930d60348329026930be110892f269608cc1178231005a301e01b86a50d5e30163558f2b20a9300e74d82f094ab08bc52a8230955f0bcc18083071d0e592c73f4a4f86820bcc5274a558d5e3ad43528ea90d623a8c01680371c8630d47414a4f8cda19c41a08349060e04dc0988e7e9113017418a96288d0b19bc338847688073a6c20182e8886b10d47e3832b065e3d3c4848ec4886b0bcc395891b05923b140038329081f58a47a74403881e3ecc74782c71d360db47e186ab046223f49a3840305e60c8c18e83251d8a3d3c7e3805d2c51100e05f868508061e047e3866f0ce210d43aa8c628f87019401344358cda19c46284403817e3ecc1b68fc30d5608c4481895b1f5e17e42fd82d72aa21a2434a8697077a3eac20084031066074c10b81d71df210d472e886710e23f2c40383ab033a01941f447538f1221bc39f46859f6619bc3388685077a11e2342c67118360db47e186ab0462240c4ad8fab0802085c5d64665889634c2207d03f058e0db47478faf1f861aac11888fd12064d1c4ad9633081e3d3c20883c71f551046179825f04ba1b1c02e8fc7064e3b12207cfaf06da3f0c355823111fa4d1c481895b2c660bcc48388bd138602fc110866d0cde19c4190831f1f8e3b146598a5504ca2abc207841118aa113461744118cda19bc229844b1b39103e2a682071c763ebc223866f0ce2598c208840b081e1c8c3328671089a22243a9874b149e1a143a0873f0cae21c43e189bc955f19bc3388207110e30fa52ac671180629541038c0494ab3ebc223866d0cde102c7d2835d180e114c65a8a5501fe009c0738aae980f19c423d8c0698071c8c3388279193e1b043698fbf0f0e1d5c2268453180532ce7e187231f5e19b431e866f0c5e00741368267193e102c7d2836b0f923f2c44088710e7e330c3a58cb2993f19bc3388c052cbe327ab19c0bf0cde0b743c0868f0d2a1a5c7e396331e9e592c76283171802599c00e826906d630547d2840b1a61599e223836d0bf217ec13d83bd07ce3eac1ae8401004e00f40228e5d03aa3be2b19c66d0ce21b1c189826100a6017409a8ec4a07f3a6c1744c018cde19c463d8c8508a63002795ce771e1e418c81f8c358b9a585a428c05d04c10b1e74d8e8510a2599c7958f431e3e3c7479f872705e619bc33882e9086e3cdc3c28341125e24ac4869361058e0b2400380b91d760cbc1968f2f186a3c64624844b04b93cde3d08de89e573cacb33966b1e3e1d241798f1d0cda19c419a8331017601a4096813702be057479b8e4f0f2e58cc1a18003000e24bc4618f292cdb075c03d566bacce3c7478f966b06523aec05c8795028a58cab35d6671e3e1d24179866d0cde19c478c83330d8e02ec23a8795077a097c9a3892b068604dc096806102aa393ab33cf1f1e563c74337867108ee3cbc17b8d32ac531b1c1304f3388ee3cba60ac66f0ce23052795c43705d1351623a8f2e986b3cbc17985f90bf619c41a0892b26c22734229844d180e4e8c61648519d363a141718f2b1e7e3c7c61a8d45059e58a479f8f3b0d3e3c7c3ce82f305c63cac3368341125e24b44ee890d1396599cb358f430f6a1c8c36187410de2145426585a101ce058c72784d11e6612c442886b910e23d1ab35c2f3064e0c8475d8f1900ba1b1413056679e7e1e74795863d0c5e21fc4378e2aac5358a478c8321063a3d0c4438f2eac530bcc336866f2c523aecb358f430d9a1de43c296670ce619e44378c74acd71e34b30c6c72ccd58a617980bf0cda19c41938f430f1a1b1c1a0892f121a09840298057025a05747274d459e3e3cfc05f866d0ce23514b328f430f1a598478c83010d8e599c75d8131026a04dc0299628accf01749cd8260acc359947a18f1f2c963aec1838c832c963aec15796651e863c7c18382e31e52393c2fd85e903ce075c2428b389a8b3c7c79f8f3b0f3a3514b258ebb27163d0c39183070d865984b338137068624ac4e187590a923cdcb34c1630575599e79d8f430d863c7c1838f3f0e461a7c3ce866d2cd20d0c561892f125a599c3da56698d3e1e7433681471e6e0d04497892d2ccf27744e586f10e82132c28a85a0acc33c7c7a1830719054e2e336866f2715351679f8f1f1e761e7433685fb0ce217a46a28ebb0262057415b81e72ca9351678c8f3b1e3e0514b164c359d36) (ReplayFast.packedGroup 6 0xc4c16380cf05d60bcc33882cd063e0c9c79f8f191e861e5439186c7068227d4497890d04be100e22c844d186d0c4e18782f7060a0bf478e8f4327163c62187c66f0ce234ac60c84531a750b46163819d06263aec059843706da19bc3388f1f061e053c1688001000a00c477683b107460cfc7a38f23125e24ac3df893911a60d641ad8109077a112c6a243138bf617a411c83ad2cad0c3e0ce8437058e3aec78f80b3029e0b4419f892d119603642fc85e903f63bb41d88f291e8e212c41c8dea85a319bc33882f306063cca0cec19d058e08a406782ea833b06741b682c72c9a23f44699347045210dc168830f06263f1c2018fb3081e3d3c2088ec5063e592a208c0b300aa04e41038108881f015cb1444038cde19c423b8475063a0ef42088f4e862719bc33883131f660c9423b4313861e01cc3378313064e0c847628f4f0166015409c8109082211641c8c44b1b6d0c4e600966527160ada187c66d0cde19c417984771f66557c1878fc70e621e0c9c586c11d5a3d3a187c2f3062e0c4c762964b1e9d0b460ce836d058e593447f892d0722052c71d419d86da0b1cb2688ff125a08a421b80cf08060c3c17582d1033a02c4059840f0f42053c1a1440f8cde19c41798477185e1e0476983051dc90b4647f892d05a2053c20788511cd20bcc18287811cf5214647f892d11fa4d1c1a1879510a239ea207c66f0ce211dc19282f31cf61e541a142d18cde19c406282cd1c8e053c23b8a4f1cd1067616380cf0452100c21b803306da5934482935705d60c3c47f892d0cde19c40ce82cd08ee28dc28a85230a4e053c2078a4f204e409427382d0949f0c0c19f42d18ce219bc21b82cd08ee19b465a859f06064094b0582d0881f03143368ed91dae582c27382d10b3d06761b6964d120a4d5c0198a3706da593447f892d0c5e17a428a85230a4e103c81b848b2c16010c824879d149e132c25784b10d121ae416e937705e606741a18061027a3b62527d63b2b5e413c362878106423d9a207c5270a2a103c26584ef09ce40ec3ce963b2b5e410c362878106423d8a207c66d0b3e16843c2813706910c3e163843700660db4b26890526ae100c18788fd268e19b42fb85f90bf617a472e8f7b081e28dc28a85230a4e3eec92f960b09ce167c2d0813701b207ec168848b008612bc77c819d03460224b2a42d18cda19bc00a82d1059a12c434387830f65103e058800701663b1461782f3064e0c7c2078fc6946f19c406d8c3f01b92426227845118911de603287538db209da21ac417077e0d5a201cfc307230db4163964d045210dc06782eb029e23fc49688fd268e0e4482f840310a20d0a201c66f0ce20bcc23b938b205e0bf47b743918cde19c43ca834305e60c1423b902e861f08a4184c0cf19190b1e1b6866f0ce23a6c1638391086e0c2420182e30ef223f49a39361061e10d43a98e771f2a40bc64f84771dc2242448d8f6f0656417a21acf7b086a3eca3a9c77911fe24b448388bd11fa4d841718c030ea61c9c16480b90f4202c435583430e8204dc28a80f1002600f462a8e468ea7395c3d08c9f06860514760430f86da1de447f892d061e28dc3a9937f1f291d4e1b6877911fe24b447e93610ea6327c9bf8e768ea71d4c9bf8ee08ef30884119822f180e08c23a9c36d121219b4337875312361c8433a87270462417c7b788ff0db224b43bc8785068128de72e8fc31ef6327c35587271d8a08c451b8752861f300c72e8f7b193e0c3c76244039d1e295447e88ff268e24b46468e8b149e2abc2018eb0949f293c75888510681293e3ca8a4e991b0af41754c558cda19c40588003025a08bc09b88ff125a0d0a3a9c30f01720b22184c75306123a3a61fc21918850c263a9836d058e00b411788fd26c24d1c1c884370cda19c41718fc31ef610d47d98c55061e0bcc1848ec5187e3d3a62ac7270d560db4016822f120e22f448288c512fe23f49b0866d0592001c05c8ec518aa1d0428a8ccb1f4a0e8c77c8fab03aa020403d84cb026e32cc2d08fba886b19bc338843508ed315633687850f121e7c7e38fbb02be56242d285150a6e132c24e8fb68ea70db4163802d045e23fc49688fd268e0e4421b8e9b0ea60bac6fd8c038cda19bc33882f308ee300c17b830305fa3152601c2f30cda19c47c382f905ea3b4c61f8f5e8ea70b8c3a98eb10f2a2abc6ce47538806300c4288ea9068659940a083271cfd100e337867105e64e2c23b8e8705fa3a7a1c8ce9b05e23a6c16384030ea60e441b6802d045e23fc49682e90cda19c405f8dfb05e6323409b814102621e047724c8d88060e441b682c7005a08bc47f892d1d360ba46fd8c8d1ca53ab602b82629d4702fc3c04e5388061d4c1c8836d058e00b411788ff125a417c71dc7a1069137ee0aa833e87233a6c1c882e8993f19b433880bb193d300e6018e8706424e2a601c66d0ce21b14130805300ba39fc062832702690e463a98403058e3a6c1b6866d05e202fc1c888ff125a300c1798c8d1cf6417c6178ee52a8e1e143ce87a320b2413c27781630b49323605f82f30f0130be3368671180b018409a439184620e4435590169807300c09b833e98070db433683410f0a300c1c888fd268e214473d905f0f3a1e8c82c904f09de1692428c7850cda19bc398877f264e1de419386c10d9a30143ce8ee110a2))) (q (ReplayFast.packedGroup 6 0x330e0629566946f001451b8c711d16330c55d867118263a7e10c8ba09d370ca41594e8b800a3a6a675cceb181e114c6714a379d1628da74ecb31042e2e82745ce8b08213a6e3388e939742304c747c21716613a2e7438cb32c8e54cc3424e87800a33ca742c7650ebe1a6a741c47704ca0fa273fcca919461f5c6554cc38bf617a4a054aaf955e330a73dc7370d3539de3638e7380ba58aa4e7c223139d39a603280a49cc71adc023824c9cbb1b4c13a4e578f7e0d6a727c29718e1332e359871a98031adc158804104991a1615786849213332c4848f2895072414462807a9213398c14e8ffa85a323144824271859e0b3413882d104f1233e36c827890db00c446747bd98c218ee10b8b788823104431d8f1f0532397231dc29f0526393a208cfab1e520a54731419d89de02a2002c005090a0672182c63d0c761d7c39b419d800a0c140ce87bd08223ecc60089090766395a208c411033a0014182886d121339dc51b486d800a395c1d98a8310da37b2208c19d0f7a24242fc85fb0bd20f9c73983a708212426337867108ea24247344e77863a0ba2739cff105263cba600ca831801242613e866f0ce211d47d98ff1050e0a7c4844e699fe20a848154e578bf617a4208c1e30822394e5ef8db7842e2d826cec21b160909c63498271004d350e3698278980330046f64d2980ca01841994a838c7a18bc43e47bd88221ef46a140058cde10dc002841112df37bc3dec4531b5d17de33786710bee100c1c8c391189117de3378671185a3654187c4531b110b1e6948dec800b19c43378437061e11d4182819d06da0b1c54187bd1e3e3a3c1718fc31ef61aac2fb8a37077a0ca419583d91d8a3f1c0028fa48bef2a0c74782e31ef63f0c1638f1f0ce219bc21b8475060a06741b685f71f960ca419583b11d8a3f1c77c8d9d12351ef618786710cde10dc23a8305033a0db43de829312de17dc194831d06563e048038ecb20060ec448d8eff1ffe367648e934b12e925be0ce8293058e19c4337843708ea0c141b6896f0d5e0ef4194831d06560f647c08fcf1d96400c002c7bf123624749a58939046e00141ac47bd861e2a0c1638437060a067474282e31e7e3c7479b87850f7a1a9c4b7832906563aec7a1891b124622f4435930e9aa70f641dc47bd861e0b1c21b8a831d0a3cfc79b878505c63c7439386710cde11d41de830505e606741b6863d0c7617dc7a3832906560f6413783b11d761cdc7a18f232c8e3ca4776891b0d660a7c0b8891d12464d847278939117a24ac01e83590f7a19dc34d8741004614540788137068931560fd840c95070b1c182819d019e28dc18e82ea946f25bc7d58f1f05023d3a4b7c96f1e320a4c7ab496f850e09fc79445f78bf217ec1f483a51b3a3f2a163c6710cde10dc23a83bd060a0bcc1b6863f0c7617e42fd862f0bd2090c16f83a1075e0eb417283e9058e060c9bb832b04da0334013848b0a8617dc7e18ef91f963a3c4b78fb68bef18bc2f493770bee3ad47ce906320ce411c3c6896b8d5225aa2fbc62f0c76150c31f80cd0bf6060c2fb8ef31f2a3a2c7c5896f8b7e149c54145f7946e17dc7498e831d6225bc73f4a379fce417c7878ee112df1efc0b8891b12de0d622fbc0b50e4e0b2448e892112724d5c2fb80350a4e28da2fbcfdd1e0e1efc0b88358861f0c14179819d0bee17e42fd862f0bd20c3c79782df075e0eb41728fb31f0e40bc7f8903326ee3a74150829f0f421a9c8158e6912d6585c812430f833a0c3c7f849099ebe39a4342c6d300ca09e2332c72705910c3e1498fb2860b06743378671060a10dc23b8685061e1992342c305086e34ca332c5f90bf632cc62a83a107cd0c3e338830f08b6114461b430f8cde19c4624844f1b6d0c16332830f1212067413e868518aa0c1417e82f71aa63d5c7b98f4b054259947b54d53860a391c7cc4685861e5542332c30f2aa20674187866518a90c3e24286851aa60914484819d0cde19c423b827d0bf217ec1f3830f06be3fc4150829f205639a4189ccf106251a162fc85fb0d0a0faa484c4850d0a24226a9ccb3033924262428fb3061f19bc3388d5312120c3a723c6d904e925c69ab89709c770664a374dfb80d209ca6ced007050e3dda6a9c66f0ce20c3c61b845b1b6d34a66948d438cde37ba694c89f1bd130766108d52958719b43388ac3183a03fc6a14c21913e352260ac7230e8119963378671182a30843328d2898ab09f47d98ff1050e0a7c1508c551ebd351644e8d4a9997332c15282991e75332e739829b1c9d32d601f80a886271b4c1894cb3ac8e332c65a8cb31f55332eb23827d1e3e3ca4143829f1e32301c7274cb584fa09fc14982951eae301c7314cb385020a6413e96471e9e301c72e4c5584ea09cc36980651ce530fe0328272985f550c1a24c0780ca300e369827690db21b4811886b202d21b6437886d20c530067d7886d1f95214631e862f10fd0676428819d09092abe65f889d1979295609e8348949f053c1a441398272015403d49f587822e12469c79306812146652841117be17ec2f48219042e2b7ca058b60882319c4621431384ee0b4600f869a833b10dc0ce823919490b1e337867108ee17e433785fb0ce211d419483e8833b0b440ce8437058e19bc3388f1f06263cbc23b832f06463d0cb1c8f1c862710dc0ce82d11e3e) (q (ReplayFast.packedGroup 6 0x59ae4dd896495f314242c7854095ef2be411c8af6ab8b01a409544a7892659aca6a4051894e295cad995c500a15a662fe8892a9ab15d4a6a4b578ca62d5ab4bd59717955a56075816ead2702ec0b7567b8ed259eab48c55d0c055a3e4a2839a957f174455f9376ad1716743dd430f88b20c3ab35d66b2d155a36249968b8c1219442e05685ad0a30ac6c25457905e515ab44c85d207e11c444a5047897e164c823568790b23ffab42c36d18561f6c711568390061fc434d56818e6a144ab3fc5790a554b5e96b852721dd24de24689369aaf0ff41fb8d56acfb0b3c39b567b905a11ac44d5679905a11aca9e5677905a224ab3ac9b711e514c611c8530ace71da419956718a0240eab37c8030fe24d8a989c593262552762bb810704125274964566b934226bab33c501133625cc2ee9370accb1d9ca2e566382de15840b2565f8d760baab2bc047290554063439500ab5356a40f056558db20ae2b25c6dd04f1591615980f705753dae349848d0d2e123c7b5563b87ea3562b19d5971b3d58b6232953c87c70fac1f1882906d1567604f959cac57139c27282bb297b013ca5e5629895e12b49b480430d6a0aeab10c98f1379583eb0284acac134294af855f98096093aaebc17d06d14f96139827500da1b72310c0cb05b90226044951a8a63022413482b28a5b14b43108530a7574eac229844b1b4d4eae6e384591b150de692b8379248d356e27293aa96af18249f24b4d96ae2d341fb8d5a96af0ff41f88b568987130c04884f8ab5f018405255a388c25022abdc6890d2a201a441c8830861559e1ec836aa8df51bc5a383fb1645071e1f183eb038e0da28e2c6b9009212d289bd1c522ce44dc1b8915aaabf20b444c554f8bd21932aa3cb4708562d6a81bc66b206d54ce304860d1bf9540eacb8c9ca99b130c27d54bf814252faa60c111299952ce4d689bca95f04740b554a58d0e093aa41c6bb049d116ea41845308b634b2a41cdc7089e353aa37c3fd07fe322aa2ec5950ad912f63b384bca887217443f542d8ed604742b6542184d2009a25ec9e7097a191c287870529051b7ea1082ba8983130436f5421a966029a9d6c46108fd4ea625f8eb4a7470194054538b8d7620229bfc56d0ae212fc2d352f58d12568a979ca5703c14b263a79584a58f1bf4383938ca54b4a943ec87d71acd4a966b787db1bc9497e7e090530f264172916c2db0d120942911c48d0b62180a901c0e101ce009a8f7c61703365172846d08d0575478e2f385f503c14766344868f0e35060e0de8182a38f179c2fa81e2a18b17b4a215067838201c2831c5f30b660da41f44a61838629840f35059a4ce49a428f926ca093130c0384f95813e3e547af504789f613d435a84b4a087018401e80a8a07f21743b488929d973b2c7648602a07716ac32889b6935726ac26a40858346531a041c0830002021281bc1f12a0540ce0e1940aa05711ac41681c327450eee1dd83b50f920daa813c593290140960e584690425408e324820ca0371944aa7501787ea583a809c28b2c59401e8f792c8a0070d34aeb4fff83e255ea7fdc60721893f9e303942c9f4b18447d24fdd886e12027e7c29b2c893f2e1ba93ac8b5b071410641778b5a05da283c4890a0d3f1e21c9426883b1ae420e4fc380da58827dfc0bf2c113eee0e594ae9f6f182ca5249e78cde279a119c2210465275601a89d49f570ecc9d444a58c2612922b2c82b104e4e349a08896818f193406385649f4b20641fb88409f3b06fc0f3931f27b53e6695c90e70a4e4aca530c5ed07d1296652c8a609f2b1a4c346871b1e661c5a52ec09d0e31296652c873b14b93e2e21b84849f0f2084b244f8188ca120a7bdd2c724fa0a1c9114f7783b6180a7b9d2f324fa1e3497a4f6fa25e45a41b891389ed71dec2b84f678c9621fa7b1c61f0c0529a63a7874b14d13b0676084849e6716747994f5f8916123430d84f89eaf56a498c4f4f9496086451d4f4b8e1e0ae27a3c43b090906c62cd81b09e8723bc1014f3f85ae0ba277fc82d1dfd3cee933912105f248e279bc58d0363122c24781b09e67122c246809f0c3613d2795c5951e53123c24695289e3f10f443d4f1d8c3a508278cc6150ba13c3e2f685d09e0f18742d8848d104a3bfe0e186029df31864a8c4ec58d363b1453d4ef38c3a503a776d2c123b20dc49524edd9dba3bb48e3837725753bb61b8836f23a53b9612a91fa9dbb46e494a838325353b5e524821714953b4e95d83c1243d3b1634d848509063b142328a91113e3b045474ec5888e109c0128023003e299c7608a8f113e2a44233846114a229cc16e836b14e209ec0dc8ec5069a29ac767c43714b53b16547885703e2123c246841f12ca23e410480f901fa041c51d8a870ad6163c542873b24a248b417a92029d8310ec52d4ebb804622845488a7b0906119c2328a5105ba299c7628ebb1d813b164508a9114f6228c547848308ca299c00f93eb04f6119c5288785091e1234ae18ec101f203f42b58a3b0b1e164c5428a8109061194533846710ba19bc245848f0b62009401191e309262a2432f95f89d8329ec4508a9111462a3c2418a7308ce29449f58a712b2a4efc5354ebb891e123407c81070ae22a1a75ac1110a2215aa758c7490c571b843d9441d8b9a12ca20dc41d0c56106a754c70129813a2e366872d0d35) (ReplayFast.packedGroup 6 0x34be0b08c6583e60832629c1e329f6077a627c2e51cc5064e0b8819292032b5c4808ac887570eac97f4c3d803a00840974131865a1c7c36c81312b861dfc3be8cfd0d124e325e2cf431365288e0bd81f6934b2f146d2410f813e4c640ef81bd0382043c7ca920302ca269408a804b09060c8c17549a5813e4c640de81c1021e3e549018a2303be2694b64801518c9043e04f81df2632070c0de89a50c36043cb618c3d2d51043e04f89a52632070c0e081bd144634bc0b28c4f021e314c11c823b179a009a697c09f03be5a544d294bf263207040de92030d2e2a34693cebb151531967c581ae98a70acc1948482989f027c0b29319038206f451181df0c3640cc21d847b189e5b0cb648015035d313e19482b3047230f611d81ae9867091c13c86d309f1307e0dc93d0934b027c30d89a51f2a02148198a231e8e2f365398a71151a2a3c535959714a1269604f91ef134a36ac9014bc7a7ca09d43698908974f4eec12786b709f12e0606282dc934b3d1c04f816f0b26059407c959d23de5a5498c81df144606cc0e181a3034204542428427134a2e045d3977103da2f1c22a8bcd11463604aca8dc0979b38ac70c949d1c1d2f1e6968d1b2b2e35325d3cd25174e113c6c54bc5914636825c0cb811a4e36342278ba697032f146978d5508962e025e2c455178a38745ff8e131c6a07b4a4e4bc59b862e0642b81f12e9a23cc9e795e5083d26965e28c33189e314c6338b8118ca30f4acf8c1f2086215c0f78449083e259c4d24bc598c22efe4518c5c974f2e9c0f68d251b363664a4e8da0974f2f1c5d38bc5179a2efc0f8949caee32ee4aca8bd2aedf11e4241576d85760ad4032827aaed74d1c55c8ead0cf60d62b12c6a309a2020cb12849c9c5b22744518e2caed30bb412457678c1235eabb2c46709055d7ebaf820ea71f06fc410938eaec74e3c2f6975eaec31874bafc1e703c6018401f9614aebb0104badc6b7049d11fe222847eaeb309546455757a98e027463682b2aeab16d42d781aeaea73fe441c905aaea3117c24152f38c2e0684979574f837e4c7c106816d03e64f6aba6c1f10372112c104574b90ba33f21f2c65f2baa0f9443c55f9876657e2ba4c015025d54960639524a7e31f5c42047338c2e4fc2028c61300a10e0e39982da86ef0ddc8dd929d07064a5a1bbc37723aa0dc495e437786de0ddc8e45747869a0fb48fd574587da09541a691faae87118441686152a455c06411881f0d3641ecb8057418ece5312b9fc61d109548b64078f19101119f61d082df0cfa0da4010922cae7b00c410080d8ae77017417f8260ae73019415580aaae6f46748e1828b23155cd6898838123915cce36e9506ae633a143d9572f887a509ab96c65f10ba21e2b95c17b034d5ca62d785b3101d4fce40c83f527e55c9e41682dd0e66224ab92c5ff04195c8e0df82128cfb005c00a82df0cfa0b6ab90c4d109395c7e1b18365003a1a4413d571d9b92161c6f453f5a7ea07cc7ce53ff9042534a9fdd34f2d894b2638486ff2719289e3fd8615144d410e2bb92c8a02f183480b501b88ca4ffa48cc607203522c60ae90428b5b07cc2d646218e6a1882311c3d9063a22c448c82dc80b3188c02c53f9a7f64fe2a3dc57528f507260e281c8aa13181ca8444dd8c0e1372a1ac5752869162601785889d771a4c75d562d904258b2a58d4b111315c6e2858736ae2b1854b8a571987525c5e3e4880eae2b1fdc9d854998bd65262b89c70310995c462cb8540ae1f0fbc6c9570d9046213ab85c6ff109d5c2674287b6ae0f16d42d98366ae0b1be434d49f187e627c2b81cea905754e0630a9380ae031c0c42455a9814656a26abcd57167e0fc45a753a98b264ea2b7ec7052df956a630d95a8adff113c6c456fd8df61a6aa95c5b12a555bee0e18e82adf3165c29d56f78b662032b7ac11d0b1e14242b656f38b6a16cc1b5506784ce419a9f7c66d27dd5bc668b8ab526e55bbe2f08554addb14242c594f6add720b42308898aa5314242c69528add31654a9456e78cc24f129d9c5f503824ecab72c749066536ae0e093de9acb35942148daaa88f2174aea944727134e249a056e390ba4322b70c18b0b8915460678550adbf062c6b356dd90ba2822b6dc0a12d295b669bb85d70c264da22b2c56511295b5e0c281d8990f321c58e83fb167d321e1fe83ff190d5b5601686ab04695b4e53082b302fa012c0d756d189262dc2b67d20302c91076026841ca97717b4a5d49c993922442b66c5d128da4ddab65c66101d62be24f9c9cb13e55b260b2816f0b2604d22a8c16502de03e42b98550ad8f166c3db440f8512103a824c26920915a562cc9694ad8b21742e756c384725aa226bc4b90aea135ab60c1c327bd5afe0678202a82701a413c53f3837211549f948e383b2238ca0956b38af612e408396b2ad7b2254449876908e15aee2278d3aad7306e410456b7813a05bab5ac46109055ace227874f2a5d55869dd8542902312e4408508d81421c448469560a87f50fc21056b180c2009ab57c1f1037223c44a5895d04120f5421080f904a60af419956ad8b3605bab55c0272406043c0b256a9813a079cb53c2bb05660704a9a56a58132067c0ef54e18a6e5382b51c09d05655a86043920302d55a7e2cd853e9d073a0c1f3569d905a11ac44a47f38fe61f3ab4dc59b02d5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c049c694c30e925eac67b982719e65d8c609952708c233940dc8cef03e2215c68584470dc26084667833b01fa161c07f974d1a0623cc47b876d279e27ec9ac87ad19be21bc86054e98c0e171289dc0851042592452d973f0d66549cc138cf308c23394bb18c130c3a60846678c7130360954c148d0b18e20ce467986b314b612141d892a503be2e8489d821903f62aec86b94e927b622c438c80bf0d9a477ac14cc7119ca33bc6678cdf116a544ac13c08510425cfcb2486b30c3a60846678a5b10ce19bc9ff8a0f2f1a4c2c84d8c7119be5ca43b387c919de544c67281c307d22b3c0379732aa270ef412a8e9f87da0d34c0d91fa810b33cc52d97631826021474f8aba810b608466788672a26342c52d8cf32ec6304cb4c8d0d090611846728cef2b2a5d3466f88f311ea1bdc4a793f318e2531c042818516ae3412c12c34d07da4a3ac11c5990a81549e41097852a4e2252bc6c8212f1a59223bac8210ee960867c08cf2b03f47ac887830b244960762499434b03719bc72393e50c86530ac07c255301d60661958e46b02f01342575815b012337ab43c34d03e210ac9ea54a9884e10e4b4340af88ce406c057864b29514f4e9e983cead3303e407e81071576340c3b396650ade191cb4c581384ea391c4159374ad0f3444677968719bd604610982110c02192caba580f889247fac06c94f079d54ae011802503ee54aa7fdc07903163feac05c21915d157760c895dc8497092c43d55dd8caa5772470c8e103b14f661a693d8b01334445988ce5174255146775807830a431ac02cd0d1a2222746875513aa263432a8ecd0d2a3a342ac01c65f2885600652d934eab1b0154268807f2b1a1bd2bffc3750d5d5ff629b8d5aaff71ad4a5557f98d8a0a3c02e830b2ca501f602a802f0d52133cbbf814300f95fde30b936a926b00e449a4f9582e23e52bfac65d2b8d395e0b88e56afe71b14b2949ff8b7e00d44ff89d496d7149c2df8b6aafe30ebc9d357ef813a269abf6c11f13f15dd6b52802693af275cbba55198c322094a8c57dbafb62462bf5d47b1ae9571e02795c6afd310ec43f57e7843a2d1aa50cfbb0c965282bf2c11920491546412861d283e0dec425452b897214042a8852a8afb02740b24555897215f42aa54079042501a7a6cfa91f420f047a657e38f1a1e7482b57e19f5a21c47e457df8316170abeec65f0fee21e2bedc9a91336535252bc119021a56cc52b8164aaff1954b7054b1aafe52c29c0c7ff27015f6600d80f0af8b1c4cbe257d78eaa222ab3fc65901aa59fabeac65f0c995f4e30e93f48e671ffc39957d18c3a027c04e93db109e212c2da86b32ab61c62697c1bf263e34bc9ed477588ca18743ba57cfa96a5312be6c09d03c95f2e3978512af431df434386cd2f415f2630c94408f8f1f1c32657c788a21d5442c888aaf8b186427d5259a37e482c13f9258aba314dcae857c38ac21dfaafcc6bb2bf15f0630184e303cd5efe4508cbaaf7b227c65f57218d465c82bddc00b000e0f041ac867b04c55ee60a4966ca6634d1c9b093310cf2278ab29c2612ca61bbabdbc65d094614eab8bc46f0252226c323864b0ae217fc10a52c5904a1874a0f884b0d665c5a956c0a326314a960de8199267549de08f83232b4149d61a683ef06ca4a2a939c3712559432e24992c4a0d7019465a4d37837e0832633cae11be20cec69b4c5b95b60cf46e94c5998b6319c3ee8c5898b71f643ed8c5a918f49cc93b878724e901f64c088c700f93bfe09f813b20d52b3e3378efe80cf07040334acd959a2b3c5744de3a54a37dc6f187dd1ad941c683881492195348e6958c190896348abdac1c3037e11c29d9c1bd27652b3e3eb8aceaf671db475457b18b36356a662c7190e2e209466257af913e3532b04c85d2c1146b6bd78375071646b2bd7d1bd06fe4a2a3e6c461105a41d43e68894aa5f124c26e54f78eba53da07fc4b90afa03fca9757adac921acc77957ab8c3a5462bd4c7af2f1958de35596368eb30c043ac57a7904a0f9abd2c1c307cd5e8e99a945f007e06babd0c80f109955b625c956c93332664439576388ce06fca31976304255e7e231847aaec35d8410947759132503c44a884f0eea1acc9c6579d88ba120abcdc0cf2f215e6642b842d03de107abcbccfd2f2b192c7dd57938fa20ee2bc8c2ed075a0baabafd75f2e455e3e0378276af1b426c43194c299e3517c99a81c30c3a208442e93f7281e530ca0f846b0fd21fd455a86cd0d360fa41578cf0af1707040479318ad9b295cb66578981ca03b401357878396083a668ccd113c55e164108898af070c7c36993949cf716c42d986410c8639eabc0cde91bde227c6f644b38d6a12cabbfc51f099e1272bbec4e50959357e2df89351abe1f8abbdcdeb1bd222846f757798e4e0b2abbbc24704f201b4301577591a2036a70ec4eb1c395dce6e4857d1bb15dc66218bdf04322b7abb5c01b002a02a2b64cb7b16f25b0e44e8b76ab872bcc44e8af0aa3f006c00a80a4982b1e3460a54fb82e20652357c7bf06b108d63578395006e08d2a5fc01b002a09dc166824ca0871a9411a4f9587825daa7a1c28104692446488892304c2001c1644ebb8c96085271ac7672792547a70ec6b50e3524de30d8937004e023c27a4e1382361654ba74dab86020f3a6c6c0610f7135560df81e71f3a) (q (ReplayFast.packedGroup 6 0x19a452d82d310ce2cc40e78833269a3f1c4538ba11a0a337c5188a2f146a19540c885ab121a23ec6778859089a4ef40f7842912ca4f3c47689bb1452080c44580b7071e304c10f8e8f01aa333cbe387510a0d0e3e42c844d10364ef49e78a291116259447c8961129e0d340dc974d27a20f5c1f68888849333cc124979d199d0926679838f069633bcba8824886270abc603424998262e840f8969905a64efc5d080851a222cc416982f30626343440a951d08a221640e1866919be09240f384590bd6185c4d48d05144a16ac32a888b2f8e25cc3a48d0309fe16542b4424999be02146888b3105a60c4c686881503864f7c67b809d012631c41248cb30dda0fecaee8d050b5e185c28883e9105e2aecb9b925d04fe484255dc65f288a3874400936a8a23070c36e95ac8627070c30e8825283e5cfca2f903307d21acc3f48312871f33bc1798b310386296c1698085071e2aecba88c1303e21444a8e861d104a507cb8a8f1d28be5e8c8198c01004231c465997d08a232cc40428d1108a2216417982d3090a2e849df842719be107c4b093cf135a28a422c809d010e1444686861d104a5cfc99a91f104ee5b82288c4590126114442c81c314b62054a0197c711163414681874927d2066c5088595298214442b644598386079ca2f8617280a34321c7cba12ea2086460942d58cc24c42169cfab18e2343c0428d1110aa2cc4c02861d071e5cfc9d8881319ca0b4c66f83ed05aa304c22c90d719dd43de90a918b06fe47ea86bc1b92d0d0b56042980516620e3cb9f881f218a33cc30e93b105a64bfc66f8ce51f5631c4a8a8e8f19de5d1466742d396620214c02838f2e7e4314a5d803f29be3004679861d276233946878d11113e342c3868fab18e2545452d82d318263a3c9fa8ccf15765dac0548255066e03bc16a806123be461c8f490d70f5e054487b42d3810a60146878d11113e342ca6f8b31071e5cfc8628ba1254a52ec01f861d23e21c0c52d881f0d3633cc9d89515040a0b4cb4cc21915750e3e04298051a1e344444f8d0b29be1c0ca8a8b310c3a47c452d8cf32d324cd499d81df037e06f4609838f0fda4d645d082191576024c169d3db090611e4742811505a60cca1c7c0851a2260145989699266a339499d81bf1826116440d94df03be30040de81b31f5631c4687885519be45941f6838f27b233bac0ad18b06fa47eac04d13d04fe451ab4cd69919e5600632994e8adc3070cb6bcab507d10eae3e483aaa9bf2cc4042980519e65924862969910913eaea8a8d0f010a344444f8d0b300a2cc4a65870f056a3eaca6f55159a1e0214688889f1a1633ccc028b312a2a532ca6f9699890a0ec42225515810a6014598861d1a1e344444f8d0b23e233cca8a95ad8386079cbce8ce6aa2b56b40429805166218746878d11113e342c8f89514ab5b0214c028b310c3a343c688889f1a1647c4b24941f0c0209e403281e6aa2b09e434293058382079a8f8c8230df2213a8d1c45d19cd46468c8925b241e09fc8e05191a1ee468c1439190a1ef0a0414991f08183180498280a301824c6a4f8c1b713e13a7684b908904fe41fa747c46309052cc60428b3117423a3c66f821718265454c044e8f96622e84747821718253a3e0428e9d300a343c688889f1a163a3c424870d29964ff45d0885519e6545467781ef085a43daa8ad75119e543de5988cf70c1e31c403c8ce5036e206c1f9844d27aa0d2c87b84632af202b485550f798e20fcc0db8ccf1cba09544f8908912a6300447296d707713a3e74e8d0f1742196c0428d1110aa2cc467998050fa23a3c10e8c131576120c242844708c6117c2138cef088a333c67281ef0ffe0ec440d95151a0a5b840c589a912ba289421097c711160c4468182fb023643da74ece9d19e556464a1894caa47197cb0d87f71092347c24586b5104653c274ece9d077a02149df9814a96b1a44417949d86d20f9a74ece9d19ca5d44609545b81764bea9a6c65f0c2a1fdca2d52938fb60fc4ac849b1a80610a40c889b0a07f4d341194cfb88ce55dca914cf1a5261e64948443fab5a267a042c0852eca33ca042ce93087e3434c158cdf182633bc0428d0f19e23394aca834d07e233ec3a49375104e0d9481f9821199d40fe183924699f710fc686982b19be33c467283f119de0d346099595010a343c67d8d0b19e63e04667810701fa340c55d903f156e1dcca4e836526ce1a2ca638c710e2e1ba2a4ed22905f2491a81fd375252a209c1b24cfb887e3434c158cdf19e233941f88cef069a304caca80851a1e5a64667903f0ed2209c86295d7252933c60428d0f27d633ca21fccef182607c40428d0f14b64fdca628447305a52d43fa87e9199e543c681843f3002342ca4e81b503722cc46788ce4887f33ec21f8ba0ae4300bcb90443f94b6021468793fb1a161984c1687f5298a1fa4a878d03296a333c3a493f7088e2084c158cef182607c442e821716621874b24887f087e4fac672982903721c4c67b857b2ad960b64108c132e7e3a72c15ccf3010a4efc68758278eb61cdaab1c7dd031a3edc1f79562aeaf1854427513b90421864964884e810b33cc24184671826021474e40ffa4220a5c8f4408594b60214410973f2c921acc679913b0e024e3407f8abb013a1214bab8fc3134d03fe0428a5b10425cfcb2486b32276) (ReplayFast.packedGroup 6 0x1a5c34982f30eaa1e0c3468a37147a03e4ba8875508a20bcc34c80250d26007c1b58a4704f6206cbe38a2d12520c6c5208a69240a0d342098a45086e487a534c2f524a60f04930431b8d2e008c17982dd063629a49174a3d8d2e008c17982dd0d320094349801f2c220dac523827b158628f491791e514d30f0491a4a3d86160be48fb4a3787563b5c51e468d910a1a4c34b82f30f062a1c1d5868d1dae2942346c75508a21a343388019004a072c22f8f6f258206a40e991748d1b1144538881b2f8e28ac4a78d0f14d6206cbe38a29279e007c34982f304f61d5422893bf151e292c21697991d9e3b4a1d5cf7b147629ec534938f004a1a6451b83bd06d63dec543869700461a4c00f868d280a3a3c1d5827b025e1e0c0808ac30eaa2a42561d11522360f04883468d8d2e1a64349868d1d8a2a2a534cf7b14b33d3c528447d88ca11f21bbc377070e46b251bca7b1ef6187454386970b6212340118693003e28dc52c8a71159e3c1c4128d1508ba534c09682dd0f062b0c2d295f714d12b0e05187131ebd29a68278ed91f1e29a41888ac294b33dec51b8a710c3a2a1c2458019091e1a5c34c85b1004a12340118693003e070c5678f07104a34541f383eb0c5e04b41b48265217e00143c180ef29a6150c2d18a5920be3b842a4904ca80b008c00f81bf1d1e04bc1094a3794e2501400c8699004a1a340e18f07104a0f9c1b48005049a28dc1d19334a80b1a640128693003e070c7838825266a117413b83e906d20e8c1d38a369ef729ec7bd8699004a1a4c00f8a8b090a4a5c9fa836b14e209e47678a5300321a34535824f0a214fd630e8825266a56b4b7093b0a52f1874a69860128154a1e9fe933aa4b7192c43c520f8cae16ac2498607206e264c4d4852910d61702900c1852f253f86b97821e9ef71a5c34c86930d1a3b127b7c615104a488a7b3c6150ffe1752686c7ff1a19350630b85d09a1b185c6864d3f869a4a5a69ed12f1ede0dcc1be91c89a430ac4bae4d15904a19c40e59222999f18dc7b34c85aab221fa640c65f274a4dac245869a98ff497441c928698f720fc9314109a6ae235406d8001021131de35d971898431c9cb11443b88760eac23184671842353a21dc4631a9a10ec242452f8cce14044b9852e94c7181c4708918932b42644c4c14520e51ee605d95b90f71176e0d780132e910f2e1d794828757118c69683cb037e0eac22f846308ce353c6a58bad0bb622746a645db9a4a26546a38617276e197c68d83f1283a0d3421493d112c2176c2f089451312298c3e8883726ee4dac9b3849103ce4aac03984eb09b234f2531c3f128560e6a4cad2931a7e346a46bc1a327cd0f2e1e584632bc117964ae97988757118c2f2846708c6353c696885907962b0422f8d25088e346c46b8b3b037e4cec242818507562eb49de896511da141c3a489951a9a10ee21d8cce932b34b45d681ef084e346c1a6865b0406053c92383ed1906264638787b291af118c696845f1a4a346c23394051a9d0f2e22f846308ce0f2c6928d2d1a9e51fc2f2cf8b199d14ae3338575097216ac328849311ae26d42f28995130a268429543cb8796118c59d45eb85da2c9a1e5c46308ce353c23185eb1a9634fc1e545eb8796118c53397d2879735042db81bf08be118c23394d1269a187499d93df0bd6079c9b38093187e298c63d8d5527ea046c1e5899118f10f2e1e58c7713234644bad948310910f2e2d5834d304a48047f0928f18fe32045c18c8507960f2430384b91322507263dc025035d298e0df81e7187e024c6908a631a2a31ec6aa83ed2322496c907975b05163deaa68c4631a5a117c2318d2529a2118c6a554d188c6346c6a0929308c62eb26a0c1bf263e118c5338a111a8d34fe44e93bf1a9917ae0df93df08c617aca688d3d1a8215d469f80eb199d17ae2b981bf0236083432481f30ad617ac2468f9ca9a315cc23194d10236299cba754d18ae606fc9ef931f08c6299c69e8d41142215ec2ba816f1a9234fc04994e3096614faa54c7490f6d525604e9380a8ff346ca02d545175941e6a02915f03ae41e2a02c1d303a242a29facd552e9d4e06159953505754d360df97eea673046c2b751df8e1e1eea8adca2d134253527d5c28124b93c7641294d09a1f06dc1a693389a1b068c2ea4d03809a356a67bc1192e4533be0d1938099cb53fc2568cdf8d6a2122609c1bf0146269a297c9930a5d2cc60df820f041a04642394abb94065902295c4d700e614aa52dc81b08ae51ea51ac1cb104a5252517d81728fe077a4d5c1f12cea5d324afcfc311f7281cb9947518c0e124c2ba84b9135514461f6834d2e8e46ac13f924685a716d4ac542498fb626c210fc2d319e64efc1248ce5010a344410f844d19dd087e66f8085043e2e84685824919ca3444677834d0a0e1e543c4851126ce4942288c21f1a160214688824919ca0b4c598951d1742337c67785070f120d349d090c51a0a5cfc0c888b522b5141e40d8859283a257c44543ababae0eac40f973e843f087c6868cf3010a092467282d30a0e304ca5484848a0f2e846798b311d1e333c0df8249010a344410f8d0d05a6141c9df8cde8a0f3394677844d10b2206c1b683f1069a50744b093cf135a253c5149403079e222c68283010c2e078c22cd367248d087e3c28cf3010a34441248ce51036))) (q (ReplayFast.packedGroup 6 0x1efc7e58173001205d413186cb09421b242dc898312ca108442b87e08943128428d85250fca1f8c42b8835107a5882a39c5b30b6a0e8c1b4419783a607ec2df81968de716cc2da83a506d10a0eabf80811f1200ec48288c5050251cc72a4081920a23140408e890506241c4e382810b5e1bccadd8e552c2e139c7c894d90d8a3e6c7c9883b0dde1e747bc55bb80660a04a39c0572f710a0e021804d1caa3bc402b814905051bce0408e8900660a047c686f30086013472a8ef100ae053414146f39f1a3a2448389c7120a231432085af0c621bcc7c886c528e6132c2a084aea8e71bc43d48f788de716bcb0b84b31caa132c02b94728103241c4e38905118a0a042d780490de63e34add8f912c2e12cc72a84cb005a015c0eb80808de701242d797fd0a6e3e448e284af0d8a3e6c265883b0de556ee2d78f9300921b143cd86f10dde132c41d94d91f3555fe1408f43805208c2000c00100531aac7c940018002243c4ad890b11fe17cc2fa825307d6562c7c283c7050216bc2da8f43005200dc7788401039e06a2000c5f30bea094c1f5958b1f0a0f1c14085af2afe2ae447e800128ca098c7c886731e8600ec0168f892c2e3952000c2810b5e000402b8f43208639543588f912c2e3e22ac5c36d06e25c1c7be557f9f0a0f1c140958b2afe097aac5cf85078e0a0433d95bb1efa0d64004958aab7717cc2fa825307d65bcaadcc5b506d5562e12e957f85fa3de2aacc03d0b6216d405d96b0aa9f3c0c0ea8e66aa6b3c040ea8e64aa3b3bdc0ea8e5aaa2b179caa74283850600b41c481d515063d0a939c38b24e540d62939034aa231a1c344877aa9ff148c81e54f7aea620fc80254df803e008c09554d19bde22746f653cd8c0e4f326fccdf90b0a2b92a58c4712cee11daa3fc1c307d14dee359880c85a300b411782d101014136119904d25b5273612e937b139951ce0a6807e93bf20a44ef542b82fa06a2a02cb6127f72b7c10e8bdea7f34fe4942879925114fe63c4878f25054fc63eb968c957b165c2cc8abc8d2702ec0af856100d21a4a62ac03118a94f1e0179624a73318249f850878076421a09cc02b02711d4632887508a0f1134283537d90ca609a833c08d20cd4b0630597dea4c33cdc9fd52358d525dfa917c8212f5948463558a00a0c716d48314e578702395a902c15f2ba147de305957ea3e7143ca7b49358d5a24d28f2c0412e7141260e690489ed73dac05740cb81965a02513c65d144d3ca679480ae9e573cac0574f379e6e02ba02cc48900b146b622596aea34f02bc9fc51a3ada606aa8c9d0332d51238e30788e2a30f199cb335175ac5658a2831c5f520c5455607582f0a25f1984b7c511b814256ea824c091209115569e38554a22b1e844395107aaa209ec0368a06a1f71b4c15791a30d0942fe41186d32c914276343869110461c04bab880ea12f165c980508f807a53e24c0c727016a25dc4bf898126c227b446882cb0e8a10b406e50878d625444119505f88e610ec23c504f865a593a826c6ab25f940ee17c80b90cc93eae1d28181268933d667a931c9f1f2bc410e8bf89ef72bb45ba821d17e93dbe56497e717710a6e14482871d390a4665d97bd19810a161428291210e0a8414f908e85230a1484491e905464842142c28505220a2414590ae85230a1484b829124b90a16143828f051a427207fc0ff050a5cdc143828f234903fe7b780ff05260a6c8f94f6fa316461c1509192850b09fc1428faa9ebf17d41064f4f8d565902799c5430b41026e30d809b03c13b868c391a7062a43ea769c32726f9394e1be83950712491c45a926287c7072c1f14d2783a6100226fc1fb09bd31161a0939904bd31066238c410fae311268ace5318852a1e3bb9716950b11bc3bb812929612a063bb81bf08de04a4b8b82150bfa51ca533c61d297128ee0d78027038228424dec2f304ea603a34bcd4d2a2632fa057c0af14e50c6e0d385d6836306448be40af86362a3405786971a4d02be53d8a870cce02bc5258a4903de085c10e8a51147606c454285010cb23b4cbb28a9110b2205468a8a81151216ac81d89bd145226b4be3940314ce29ac21c979e9db316aca5993e29da72a3c52482171da629420d8c1b1151e3b4ebb2889d15213456226845114e25f945334a819a2a3b4c2f78a812af251ec5334ed38c26345632f848b003200942e88d1526d53b060df9578815f29ec0578a871db23b4c5388ec115223e045288a7b150e299c083959514d63e2c0424ec19d8222745474ed3950e29ec0578f331502122c241844708c211745488a6710b220547694ed9aea206fcabc8a672eca29c422488191e662a042458a9110b23b4ea3d8a8507572b0c10f40af94f61a640128a3b14b202bc5488ed306d629c41d58ed89da729647698a7a9db3501453d40af8046007c0574ed788ce518a057c467015e04bcc084ed388be5012767d7bf198134f630d8ace9a2b20140d34ac38b3603ac29f4a698c2e52e2522c5b1091a185c5674a418b2e5eda51ec1f12d65154e0808552946f11b467e81cb1d751a4e196812e875704dc543869700461a4c00f843b08c604043aa8783025e09ec561431b86362a4452583ab14f6292410b976514a124a61f7834d22a91a3669e912f06ea0dfcb9a431b94f61a3418d8a510876120a346c3ab1dad0c6e44283ab150e) (q (ReplayFast.packedGroup 6 0xc0c3f18f7f01f6103c0c385f30bea0e9c7be847b03fe088687d8f4907d227d207dcf7f0fc6000478d81871ef23e4415080fb0766088207dcf791efe3e4415080fb0fc70c0c7c18e89030e000478d85f30bce08e415582b11efe3e443f18ef104021f941d48f9b109a20ec5d247e59e923dfc2f985f51efa0fa41e08b988fc73e447a48f7f00023c6c2f985f50bce0ecc1d38f9b109a3df41f485b990760f046744303830e000478d85f50bce16e411f87e303ce0c0a2dcce5505da16e23f1ce551ef23dfc14f8f831d12061c0008f1b0bea179c77881e504021bce0ea8af68d93074457b45b99ef231c414f8f7e8a4b0a1c269c3c11925103e1768cf2832f17d42f381e6830f16cc2da8369032e061c7bf8e891efa3e0c0008f1b0be617d41b783e90b72395402082ab2ed1061e7be8f8300023c6c2f985f5008e1b247bf83e906de061c156975a830f000478d80470de6061a0cbc5b30b6a0da47be8f8309a616cc2da83691efa065c7448f7f0d9239540008f1b008e3de414f840f2eb61492207cf831ef21b2472a80011e361bcc1568f490782055420746f39caa000478d8f930c8618c47c880dd0d96358c66d97e9047a5ca46b988711f351b2e2d785f10bce13e427d853729791b267bc8f8300023c6c7c980471a4255647c88ebf0f3a134c7bf82a1030e0aac7a486c505fe0f0462241879ef23e4415080011e36520c0c341978b6616d41b48f7d1f06000478d80cf0d923954020976905563d247bf83c106de3e0c0cb8ef104022eca364c5b30b6a0da47be8f8309a616e60398f8300023c6c2fa85e71efe16e477881e50402075457d45b98b5e16d42fa85e7009606b60f381ac8a4b3e4403980011e3617c42f393bb1f1213e42688c8889a70dbc7bf440f80023c6c2d785b50bea179c1b78cd5158a08eca0581ad167a075477843038b5e16d40d442838d8a5cea131c16305d508d6180840e800300047bf40dd8b5e08d206cc5bf0a4e33e2040d4d11bd5000611480011e92020406e8f7905260364131890311fe256c49684d3067e0bcc2928ebf06063e141748cf318e243ec72a81d70505149636980f7272a0ef4157840103ae3952269cf7907763afc0aa814f1caa556474443bb826e04f40a081471d1239547c6803d00ca0abc0ce42639ef20a4c0408f4281b33de414980dd010208a47c886a5046223fc4968f9305d21e7463883490576051475f95591d1200cc7bc8293010203747c186a5046224149ab82290b6216d474482e7029e07fc7278a9d01b202c44e042219f3617cc2f38f91109a20ec65e40fb9d123bc48e381fb2ca1037604080011e923de414980dd1d12053cb2688ff125a0d2407d82210f4e3e4207dcf791d12053c14980812c9a23fc496833f05e62414462890312b600cc0008f491caa075c07d840100f61b4c1de805304f503767bc829301ba17d42f382631caa079c0eb815505062c7421b8c70850739540168f79052602047c996d5120a0a0c462805300f50a0e1498229045e240c47f895b125a100419f83bd05e64e02131cf790526037404080011e920194aac8ebf028a098c1578f910d4a08c447f892d0f4e0d22131c5b10b6a31c421b9203155108d626584d109a63e24a708f8c844308a415782eb18e103ee7c88f7904520aec1758e4e81bb037477881d301ba471c07d41879f2217cc2f38f9b109a20ec64740fb8102290c2d78b4500023d2411a8e5500ca037477880370452088432085b10b6a3de41498b17055e3e4482188fd1f2614943ce803d2ab22ca45a480271d7e480c0588a950dbe2beca538187168603ec454423581ba3bc404085af0bea179c039829903aa07945a282631f3608d42df89051f1223141418f790776149611482eb16510eee2d7804909665ff42658f8d02b2020a141cf9b0be6179c7c8884d10762d2a131c0810bce03742fa807303ca3bc40ea8299162e00dc0008f4904523e4cb6a890512fe23141318e8905063afc02a813f00f50a0e7c980730c8619042d885b500d202ec01380491f1248d47c686930e6e16cc2d885af05765c0c9bd4263845205d6067817385d6087a06ec5af035617d42f385b5035e00fc0f340818b660db41c483711de2575c7be4029808a5d52000c25300020db4831958a800300a400083c11efa16cc1de95b880030374744957f01023e2401d8905118a23f49a380010502094c114817504c605cc72a80571d5a09743638f9705063afc17f8f78850739547c482831ef2395432282b307764f842b087af0efe3eec0aa8aa6877739547c485f10bce3e3427a84cf02b22aaa141c13702be01fc2678f8c82e73de4141825d00ba05ca141c2ff02e5098e179825f04ba1b1c02e8f97065e3afa0bacf910d8a5194756805d1caa05ceaac8ebe81bb55fc0408f89007624149ab89031a32256c46e88fd15724d1c000828104520a0c0b980dd1efa05d41de85af1a4e100477881cf007e50aa0bac22905020004abf88fd268e2ae4482935701023e2401d82831206237468c817301ba5bcc7be40dd83fe0f0412985f30bea0d2c1f481751de200fcbdd85af0b6a03745c28bc90352028c2498bc2832f00fcbaa4175884e16d40c2820107762eca0b9c97f1f0605cc7cd86f31efa05d477881d303f6064a0bac03f07625d520b9cf83088e38e42d481971de251cc7be83c12ffe) (ReplayFast.packedGroup 6 0x2d477e8f5505ea23243328ffc919300c405a88c8801f003c77e80b500621a0c0b88031016a0db41ad867f059623261e58920886b191432085b10b6a1b6438f8279019a52da007c0b506da003c16288c9086a234e01884de910716cc2d886d904ee1a6c1208f3c886b0db405a800f058a23f433b8f011dd60ebc21a893b123e5de478644359e261efc1b680b5058a24ac7e58357086a3bbc1de8f030e3e606475b827d05f24e72162d36115720b2c16295490cfe0bd41ab835b077a05c475b871f1ddd003e00780b506da3c4480c817111063d0433b88fd26c22ae4165867f06b5220e01880b5075e419472b8683927a0f2e9ab84de801f02d415e80cf06da19042d7863105f6094448e9361269624ac00783cb1e0219dc77583af1e2603743f28f048cef00cc149822e879724e49a580b5044a0db401881711cae27441ad83bd07820efc33b8683046e22bc02983cb04fa350c41ecf591eea0ebc78b43cba73a0f2c75c8f171e5a0ca407b400f85f602d41289361125620d448e893926961cac112836d001e3c2c808905b006205c41d7835b1e7219dc14992fc906b0a84469400f8f7e395c1ad8f0b001e0a843c986c30d4220ec4df43cb87960ab411c823f1eb25fc47ba43cb98e2350c1218f5907963dd207dc6b7000217cc2fa80fb01ba20d41568239107a31b49a483a71f5a3e847a6841319c520f67d485af0be617d42f381e5107a3bdca8e83a10b7e3d341f48b50907b3ea47d685af0bea179c0f28ef72a3a16fc1008b02906b03ec06e80cf0c62124432085430b5e17d42f3883503ca3bdc7d48fc12a3a2daa41ac0fb01ba5e6c35b85f50bce093402581e5099a3bdc3f1c0cf0c62124432085430b5e16fc5978cf903aa149c7fe44cd819e18c424886410a8616bc73a80d91c91037607d8491019e1adc32085af0c62150c1c684cd1cea149c06e824d19f2012c2df8e4881bb39d429380cf0c621244320854305da5e4421b80dd1c9113360678631092219042a185af0bea179c26682ed2f2210dc0f287e3053e20d478685bf03aa2c8241ac52719411f8e0678631092219042a18ffd1dfa149c06ec5bf01b913360678631092219042a185af049a31c4025829f1dfa03647fe438d8472087a181c8711cc9094617d8d3081f703ec60080cf05d903ee1588c010922033c32085af0c620eb41d084370a86094407d8fcd1fca3bec7a88fa10a4e16fc1438cac81f717cc2fa825107d2033c31884910c82150c15880fb0b7e3bf477b8f0d0a4e3bbc14383c11929094615886b70be617d43698ce70d0a39ec19583e681f7033c31884910c82150c2d78dcf056216bc2f985f50a42149c7e0904b1ffa13bc07d83e91eda0a1c1e08c9681f70ac435b85b30b621b4c673869b0e321d7c73d40dd8b5e373a000c5af00023c6c07d80dd04a23004690961705ca0ebc1d683a11f123a247c98f9b1efe3bc47be86ad13fd09460008f1b01f603741c68f9b099a09447c48f911ef216bc2f985e71efe2134150883b06060eb477885bf15d232e404e81d316e50c0e0008f1b01f60e347cd8f911efe20ec2f385f3109a0c0c74482511f1219043188f930a860eec2938f7d06ea35da1c6c5b30b5e17cc2f386bb075e0e32266c3031d12053c7bc438d909e2032181c0dd1ef2556475f838d028a0c0a1c6c0011e36037402080fb05ca5fc47cd82511f123e442d785f30bce00a47788f7f109a16fc1c6883b1af90c0e0008f1b01ba010407d82e52fe23e6c7c882511f121a8c2d7836d075a0e847bf8ef11efa20ec2df80390f7e2ba46af8163099a3e32128cf9100023c6c06e804101f63de42d785f30bea179c9b286bd09ce3e3418182e52ab24ed412697f11d7e0e8415580a11f3621340a38250860716bc0008f1b26ca037427394bd0c8218c42a042519efe3df41f48f4910760f0456940dd81ba3dfa0d6c527278d037672a80fb00023c6c2fa85e7035a3bc40f281d504a23e4418187e31d12011c17286cb01ba5fc45a0838d1f351f8e1288f911caa000478d80fb035a3bc40ea85e70bea07947bc85af0be2052c3f194bd26ca13ec2cb85991f261e7454c47e39ef239540a582511f22000478d80fb035a3bc40ea829f1f124f1c2938f92860709447c88e5500023c6c07d81ad1de207542f385f503ca3de414f85f3075e3e6c426883b164a08e459a42519caa000478d80fb035a3bc40ea85e70bea07947bc829f0c8216bc31882511d120c0c1568b210fc60ebc7cd85bf1f121f96a5e936509ca15023f1ce8900023c6c320863127763e242a18f930a4e2c7a0d6c5af0b6a17d42f3804b075a06b2181cf4900ae00ac7bc814b053e075403d88c106060eec7be83731f290eee2d985b506d10c0e7bc829f01f6000478d836d07423e547be425180023c6c35b8e5501f617cc2fa85e7008e0b94627825118da0ab41d08ef103ca3d241f48f7d030f07541e08b2a81f70c0c24280fb030e000478d86430c623dfc679823910fe3de42d885b519560a84143829f1f223d2472a80652ab2480c75f83bb15c5103e28a94bc86073e0c4378f9284430efc205888313a103ee181840f1ef23dfc07d8221050e3d2487d847a84430c0c2d780fb2c2e3e247bf87e3081e3a240c38f8300023c6c2f985f50fca3bc41008b8f0b7e3e6c1d48f7d170e102c1108f848fcb000478d8f831d12)))) (q (q (ReplayFast.packedGroup 6 0x2c41dc83590e6216cc2d886d9035a1a6c25d86bf0c8616bc2f988950ef61e0c3dd858d22e912ee39885b10b661b6434d86430be61c1c44a877a86b30d6425ac6d90642128613b843580361e021acc5b30b6a0dac769836d0b5e17cc2fa85e707d60c944258c6906b217cc2f3884b0b5e39fc773435985fe39fc7ba40b1801200041d08ed3086e0b9c398836d074a106405882b501fe0d6475c8f171e7a3ce41e5c13d0f3a404a1acc5f30bea0fa4000873108323b4c33b88fd120a4d1c9ab8359016604f406d8c9307963d441418fe2879714542d783c1077e3db47ae8527064a3d843c086b9002a12d21acc5f30bea0fa476384d31d7905d628e963c81630024000873108320e9476982e706da16cc2d886d906421a6c3c0869d0d72006c058827704f609f41de83cb0cee23f455c81751d8e3adc76f8edb1daa05c43ce852706b219fcb1e41758cee24149ab80010e6216c42d9869b0d7204f406d817508633c342938f0487970b9c7758eb91e7a3c8479c8f31027a05c43ce852701b623344688939117a0d6433f874087430024000873107960ee4af783a1083316cc2d89520879716cc2da85f30bea2adc1b583b786420c941f543a1856a03fc63843298542471cb2840f788f633ca004c009057a033c07b83a102e50b9e01980311dd50b161508f2681f71484a7f40839ffa148c7fb400980123bec04180f7857a033c05ac2ed043d020e01880b5057a020c79080f706da19dc7e640838b5e17cc2f383af1f9a3fa40418fdb01f616fc4268fe3054220ec65c82391a11020e01885af297a4d9428a84cb058a036c46689dd11860b9c72f829f03aa020a173c4cb0b5e585c2738fe31fbe0a8441d87a90de90b160a9814b1fbe139c72f423fa00a16fc7fa41ad8b6616d4ab3400f8d861a8400741938d86003e150883b26bd002605a82bd069600242138413001e3bf41da83b70d76064c78882fb04a224749b0890d125627d441a8eef1e161b4c73d41938012104c05a836d058a25a445c400f884e02d415e80cf06da08045cd82e704722e1c4fe83372e7a25c42184009801208a400741758cee03de1e5890481bb1b6445640098012003e15e8174801323240078417057a033c2fa85e711a600240c980dd2012406419586d904ba0794a9a85ea81bb232446980090326003c20b834b06da17cc2fa85e7075e037407b86d9035a0f9c195825d03ca08fa12ec2ab19cd08fe1b6800f03260ebc07b834b0be617d420b81ad07ce0cac1de86d9047e09740eb813d1cfa39243df817106b22ae4495833e84bb0ebc05a822506da09f4150829f04ee39f47248e710026014c3df803102e21adc1268359086e24f453288b6847f2c9c21b8b38835b02d415e8225019e17d42f3843500a601940f281ad1e06399caa7803102e20a7c09c88c126c21a0445441ad8be6179c1959819055a08e44268b27198e0fdc66940f7827a106405a82250b5216bc71f8f1120ca00c40b887bf01ee0b2448e892112724d5450293570d5e036c1e18515297a410424386ad126a16fc4e984bb094103de393905c81bb0ebc46488d30012064c0078417016a03740d68f11206241940188171065203dc1de825c81bb0ebc20b80b5044a3adc7718ed11dce00c40b886d9065603741de97ff1276247c33d8665059209a43908882832702d415e8225019e191432085b10b6a0bcc17c80f7077a064c1d784df019a3adc7718ee7006205c436c97ff127619ec11f94208cf73adc2fa85e704ee339c02981e51c8a22cc14f81d5147d137e1d783bd016a06b47889065006205c412ec6832ffd06b61c6904e832716bc2f885e71e024064766904f04fa0ab411c82ab2022478c7329535202a052c0d68af715261e748068b3322364d9207bc0dd20321c7c76640dd875e471c06e8eb71dc6074c0fd8e4704fa2bda06ed1c70be6179c38f80f71bf63c4482b9065109a08e40e9883b1669002646480b506da002417a8eef0062137c0e981fb119a236c0c9400991920d2c2f985f507d20db406e8287078219ec49f893b0d5e00240b8825d1e1a242c9bc8c20927f243c48f89830cf2588a33dc3c1057a033c1b6867b075e3c0417681fb173119ee1e08f1320c205c4610891d127224341ac867b1305037641e8f6d057a16bc353893f0f461e747b28f6901ba3d842729364927f02d43328923117a1c9c2d789fe91a7232405a82fb04a22474490890d26ae24fc4fa88d31ddd27fe4b58741081e3d824fac2870782097e363825e93070a1c1e0825e927f02d4128936112560bec3a4893f13ea09144ff86d314860ebc41a80b504a2248c45e8921123a1cac2d7898320b6414ca5e86a70f1a3322521c0b504a224849ab88d31e0127fe15e8e7a93eb24fc05a82511242247439582bd18e24d4c150829f130630047328e6b075e03ec73e4983816a08941b68f0b202240e40188171075e260c82d493f84fa58e2464c0b511923c9c49f825112424d5c4698efc93071efc49c84870d5a22dc4e986c126b524fe49f800f082e02d4112836d1dfa3fac7f79001006205c41d786d9065640141c6827704ea014c1de86af127a24ec45b891f0d031a04164493f801e0db42d782fb05820be477e8feb20023b240b883af209e1c7c80282ad04720aac1de8ff923c6398435786a1127e3ff43f188bd0f3a1d042078ff49193) (q (ReplayFast.packedGroup 6 0xa1c04180090002033c32085b10b6a18c41108efd20023ff47308ff900620804180804118020d642a18ff50d52149c0858bab13da0b349ab8027081a0184764422181b20a2c1448287001200047308feb05be30047fc40d98442036406786410b5e18c411b94bd26ca0d642a08f6909ce0a8c728423781b23db411082291dde00c40418f711ec21aa4293810b13d227b49aa9357199a20f4100814f01bd088606c8f1705263d52085c78d0e46149c3a040d984fa020c004800106da16bc11b803101b20904bc1810b05260a5473096171ffa25d411089051dc641049ab80b3027a149c06d42218b5e585c1b686ab12ea1e343918905120e4d5c45e87410a4e315476a410b84fa5e0c2d78f411d72042c4f68f3d0f1a1c8c1418f312c2e0882141c283058b1aa43a0410b827a02cc018935702163cc406d82838a4e3cf2085c8d526ae0c1c09e80b30b5e585c35a8e4d00aa042c2a480db1e6a1454bbe424181b209041628f3884830a4c14b8ff88443393414f8f2681b308dc13e80090002033c32085af0c620904110828304ba01941e6831d04f20b34a5f93530d76150c1d09015203e036480643a18b6617cc2fa867d07cd0a0e1108009000209f414183a11cca39f416f9353099a39aa1d0c22105060024000823704fa17d42f3829f1fd60b7c9a9900503ca1f8c7fa4283875e399414f8fea844300240008241046e09f404180cf06da1904318820107420a0c1d486bb297e0f3473c8e751cbe39841508e7104425e0c1ac8e671c8a150c735831d060e149c5d542838402109c32185b30b6218c444083c70d3652fc1e68e791cea39f41418871059e4e545d883071c890f362d885b500821f0a1e3c245043d0ee682983b790e2416a1d0c27d053e0a8c1d082010062033c1d48fcd1ff2089c0b8978306b23b241db8ff487430e8480243b7816601542068487158d0e863188643084e220406786410b5e3fe41ac85431fea3ff411f88710a4e38221acc6410b5e18c43f242418da6090414f82a31ff10bf62df903884831b4c1208e7105423982141c5af26a62e7c2df8e6a84831b4c120905305423ff2120c009000201042d885b500ca009c06286d304823b6c1508ec8848309f400480010d0e010412685b10b6a019401382cd266e0b7c36982370106179c09e824120ae40443c6830704022a7c5d787b50b3a42548f24241827a09f400480010d0e010412685b10b6a019401382cd05be1b4c11b808305421e748008feb060e080454f8baf0f6a16748e391e4846f08dc3698f0b05423bf211bc36d0012000411b808304fa0904724829f1df9090606786450c8619042d885b50be617d4318804104ba0194013831f063a0b3444d82151e064d4c218854319da30442298d00846f09f42d782e71dd60a5c14a8f0b1c925e0cb0b8eb71e0a02cc09e86b1046e24149ab843101b502c636c832119cd020e04180b11df9020e00480011da6020a0d6c28b050503de178821e810703dc17380b106da020c7938ec904fe0bfc11788ff125a4e72041c0f705ce02c4004800106da16bc7938ec91eaa3ff4059813d0db20c844ba8781120a006c9ab827701b61454041852722ea3fd207bc00900021cc40d680b106da16cc77e8ff904823fbc07b8feb05be19f41d78cc32bde3f348028ec91eaa05c41e6828b05064d7435740f7816209047f78efd00120004213820101ee1cc40d68ff90b6616c411c82451ffa1a6c3ce86d91eaa0a2c17e8b931d0a2e0a120c00900021cc40d680b11ff23bf42d985b10b6a17d42f3832506b23fac100824104720914121869b0db23d541458b8305fe3b24062802700c239840f286c886b30c9416f8ab684830c9455b41ad8b6616c436686b70d3502c60588009000219142d985f30bea06b416f867d198657bc1f48ab7064a08541208f511d7a3d741df8207181d090600480010e6202c40d682df0b6619f41d78cc32bde2adc17985f30bea0fa42d8828718e2090434d86c10d9a0d642f385f3109a3b6c77385b91d8d0d66143973b268e24ac9ce41ad8162002400087310b6616c40d686d906421a6c1228ab6835b02c400480010e6216cc2d881ad0d36090412286b706b231c20d6c6cd06b202c400480011da606b41928ab704720e841db83b904022e0c17f83291db50ee67669011079640521dbceb71e160f2c78643a186b23d647778f691d7a3db401882010f3a10349c88a54835b00240008ed30d9a1b0434380b10c8a16cc2d885b50be617d41f5821506d606b411c8ab726c60e847a88f591eba0efc2058ce2874316cc2da836b07420f1c67543a19fae402478183c104022e620d6c5f30bea0fac1ac800900020db46388243074206b47689029079640b20d6cc710b6216d41e382fd18f206b41668544874316cc2da85f30bea0fac1b58f511eb23d741df840b19210d6614382a11ed106b6130890b121e4d1c465895b125606b41e3833f12da2e120d6d0091e0621b476840b181620e8406782f08163002400085b30b6a02c41dc836b06b206b413e8287053e0a4c78b87791c990d662f985f5076d06b60048001074210f421b80b107720d642d985b506d60ef4769873106da16c42f985f5035a0ad41f586cd0d361c1c3bd846d09761004269c1cf1a2912ee4ab895b11fe24c433b8eb91e2e0bfc9ce41ad87420024000843d086e) (ReplayFast.packedGroup 6 0x10c64478482881f37146308e2f1b4a10a47ff440d911e21742418dec8817005c054440990ba36121e6c6dd220d0ee602e86c505fe594a1d0cc99069a327211fc23f111e04e2194c617157d0bf69dd936a804b009400c848b034e3c62173c20f1a290b16325946285074eec35d922c84bf012cbad423f90c6187411bc1c320ea08beaeb81e2842b0c2c188921e83270c541869113170248aa09cc86310ca190c33781c30c3a507c89d978d1d52556c2a841098396046410a40fb869a4a2a06fc0fb206a412a06cd4c71a29020e42b81ef2cd61082018c5f30bea0f9a004c031019e03dc00480830c8617cc44980df0212087c21b843d01b21c3c04040d9810604e41b680d900620b9c11788ff125a037c10f843d086e1e8432185f31126240c4ad82370e4658f40c98be0846f16bc788900117c237d46f98de1113a062c20441098f66087c21b843d2fc6190c2f988930bce213c6fa8df3113a37c206fc00906da036401882e7027208bc48389c70106417410f8437087a037c82986a50d864d7c41f8ffc81bf0db406c803105ce04e411788ff125a020c82e8795267a40b41a0905d0c8617cc44985b30b5e0bcc18084731eda354c35988070e1e5e02004c08300121e543d0905c8013020c09c836d01b200c4173822f120e22f4004800118e210dc21e80df11fe24b447e9347120a16bc65387b70ae608dc786905d267a40b40848515030e40f41a4814b01aa0f3473a4109a0ba31c432185f3112625fc11f82cf296211cc10283bd04be3db4bc18edf016604f4183810884bf0c0412f423f8b6616c411f9061199a40f435a869b0df2020211fc5b30b6216bc141423798e210f42d985b10b5e1aac11b823f0e821d1c390886b20ca0a0e3599705100d08fe2d785150a4e061c820423798e210dc391963d1712064e06a8348830f1ad4bbe40df8f66037c653413980620b9c06c8083001200047a081871e721e4c10f8139086e1ecc653821f1e7a10f479c87930b5e064c75c80b3027a0c1cb1885150a46149c79a91751e6104e6018813883273ce434f86c30b6216bc2da80c5056a0c7c03482dd004e3c9c15d80431e62042c4f489dd26be064c419957b1e89089e1838342830f00c477581fb0062020c7a08f3d0f1a04e406c8187174610dc5f04187843e10dc21e81871e8a21ac5f241878b6616bc35988070e1e2e2209cc0cf01ed037ebf1925e80630e3409c80df006203640418187044e3c2c82982012fc608fa113c08301b200c406f8139030e089c11f82011e223c3411b86c30d3e042ca45935e847f1ecc5c942378b5e3c447868f050d8652f49b2851509965232113c79d24bd061e2d7901520324044bf187230d861a7c37789db1396042c3a0840f201904e606c838d18e2091441980df006216cc2d78187100e04e47858f1310763bf209cc8330b5e16cc403813904022e3c5ca87d707720ca480241878c62037c321887e827340447f5883b203d037e01883af01be04e40c390528273037c2f38031075e17cc426800900020b7c06c85af02724d4c65c82219e1a41842df903c8273037c1d785b30012000433e82df00620364041836d20a63c3482e8fe520c23ff40b887bf0d42064c4ec89e1268e2ae446286af09fa0ef47b693af05563b7c73a81d50271061e830883b1ff9037e018800900020b7c04180cf0c8216bc31880df297a4d942a097e3029e2af206fc5e700620ebc2f9884d0b660024000867d05be109c06c8083019e1904318854301be061c293840b208240e47ed90451fea1c8c361869f044e1efc41d8a5f137d061e63885e70be6213411485af19f233fc11f818720ca416c8228fe90f1a1c8c361869f291a1d0426889e51cfa4d1c15584011079061e41d82fc81bf033c31886410a86179c2f9884d1e1610c47898efd107633fa018c0d90106002400080cf06da19042d985f50c62179c1ac854301be0b7c33e83af180207940188c71055a061c7888e491e0a10c43c68723046e0b120c3c5f30bea0fa41108e6b1fb63fd40c38f60844316bc2938cf9165a16fc11f81d51cf900c62f385f503ca033c1ac85af1e1a39d481e8fe520c23ff401885bf03aa53ec59088d9055a3e547b640df819e0d6406c80830442037c141843101f608041d0840b207a103415883cc881b39d48f186f31ff9102e293878d20810e865c9823917450a0e04180d904420e8406fc0cf0c6219041ac8543202a406480680df0f1a149c1588cae8443033c318864106b2150c06c8283202a3c04806852703f60882200c30113e90a0e14182b1019e18c41ac80d90c860e8421880fb04020f3481e887f10de2e521e6c5af171e149c249904b09de2e2a1d0c0cf0c6219041ac854301b207fc1104283819e18c432083590a86036404180df050639247358e750402149c11042838f0a033c318835901b2190c0a58283086208041d0903d10fe087c437823917290e86067835901f616bc293904b043e08e45c78a9b092616745c54283819e18c432083590a860364041822104023c4478682371e0a0906354810a846f00ac0a589e513da22f49a39357126608d406d83431dde02cc17982ad0da64e5475b4221971a08e45ce40dfa02a39947809019201a052c01586a90a4e042c4f489ed26aa230c9ab89d501b6037c003818b00f5036606c827f050e3c9c06c828b0512))) (q (ReplayFast.packedGroup 6 0x4a742258219088a107c577810f12c238044d698008d5f192c76b865b0c0a185cb5a823f0fba06442e288a3135257946d18c5f12ba112cbcc423f9c4258cc62b41398c963b5c09c96b5032504e6545886310ca3e1c30e823f1d521dd409c8da11976544c6a444c584322b22177c2ef090603ea177c2c5086218a407d8461111e11946c0864b1dae309c6ac8d1b043206e45648a6b0c963b5c613886310ca217432386430cde228c6c18ef31f0e1874917913b101e3b146b8955b0da228f40de8d790ad215c40b094c10342077a0c9ce291b42565c62e40fb85de03ec0c9823f1b1d064e6b482ef01f621742208431058a18a42168863077a0d94262861d104206fc1de864b28c62194321866f111e064a262c431058a18a42168863077a0d9442e84411ad20d347ea8fd105de07bc32d864710a6310c225956f2ee229ec9de888f08e2259494d88f913765d3407c854d1bb2599481396f50ada15c46f48dc91ba215cc25b84c50f1e5424379938c850757e4141423f8cde3c1c11f40fb81f6192c35746f3904218d43528dde8d931cec6f440fb90c60ef41b28431058a18a442e84411ad210b407d8b6085df35a436482ef10c6192c1b283bd0d5d1b26177885d088210c41628629085a192c357834d01f64a2c1f88b648d8706440c48b5e8d5f34547dd8d8e879b0054a4342ef8d5e18d442e886306520684aeb81850c2e35a42208431058a18a421681ef0cb6219442983cd2ee237ac3ec8c432b2e363c45190331bd23294b3c83fb1a66113c361839f1282251c4ae88ed084233cc15e96bf2ed20bba361c2291e7e33ca1e6c42d10ca192c321866f037e3eeca31888f111a064e23783cd1b1e34cc1a6929b032647f2357cd6910ba110421882c50c5210b40f788630c96191c42986351bc6202c810901d0d5e3eec1b286a125391abebb88deb0cb6377c4518191280637a44d489b3135a25cc4778a21040621cc067851d278a3742350c34d1b1d18a66d786a11b821abc410843110c629cc84d964916b6085c61d86290d911a9630a86a48d5f0b142188d610d86085c35746c9843a2b5a361cdc316b61f64217865b0c96191c42986351dae30ec33581ed0d8636fc2d58191280626a44d989ad12e623bc5108219040621cc56b80cf0a3a4f146dd46c38c963b5c31a8c3b03da29cc431885d0c2e0ca40c2819b0f9a362c40c83f10372086456b86c11a5a1154361820911e623d44a1894f073e4fcc1ea8229193a094cb5146c38c8e03e408396651b791b06432863508ca1da42d893ca8d7f12340578f2b29be1d9c2b846a19ac236bc53986a10d7e10c44318865042e2d6c7c3861d0eea08dc7548e5d1a5a362c64e83ed28b11afe6d786afaeca30ea352c4fd0ff6211a350c2c50d2f228c6e14683842e2d6a218c43117a5154e84d8f868863192c5ef85531dae218c341836517720b1443284310d2e3e1c30e978508ca292c5e58bad1d52544c5c8469797ee5a5c5bf45538aa62c12218c43117bd1a0eb5a8bde846f218c23082368d03426ca6441399042218c42e866f06ca4b1426681388aa72ee4162855317a210ac42e8441039e218c3258d151f7649d45e0455397720b1443188531f022f4c21596b506ca154c44784670d0103ee1f780fa8d03111c5d68bcb16fe0fbc1a681f1252a107c4b09247129e36aa2a9d6b50aa62ee45e98821058a19bcbc28a4b17961334ab18bee8cfb0fbc86346779042347a314c8632c5a5e541b284672f0a4d04432885d0c96574c108957709022e04a03844501ce597a2a9cbb9058a218c33b8bf717a61f641fe85532f2a0d9469f8bca8aa72f7c33b846710c6217432595010cfa154c7dd8b9117a60d945e5834d1379154e33e886310ba202434e86b30d724e2c1628bdf0cee2f4c2158bf707fa119c429827d0d022fd43dd87b30ae61d243b38bed2f2a0d945e581b7069a2064224930727aa4a7c8d7924b12a618a401d946b117e154a340cbf711460b1233ec86310ba202435982c517ee2eb4ab9867a8cef2f7c162886310ba2fdc5bf8bd3036a565c5e586770cfa202435986810cf5086e10d8aa28d032f4c0f886472cf25bac5d687490ece113c5f68107041223dc4d087bb0ae655b4ac28be914822faa33ecbdf058a2f4c5fb8b7f2b2e2f2c23083fd0fb2228c5fa9679175a113c961467b91462fd233bcbdf058a2f4c5fb8b7f2b2e2f2c23087d9039e21740d5880b17de06348bb88a3089e2fd4b3c8bac8bd706345ee44df8c9618d410795a10bde56f2207c3fd031a1f6c8b442c590ba0b145fc440d90c65e147c3922f1d1510261a683f125190b1632584df081e3b5c204885d1b6a10a422084df081e06fc206886310ca214c321866f29420d946c9834d25360b14223888d08de25e469c819312c247f44a783cd079e18741f88df6858b103c16284de881f137c206840910ba37b4431886510ba214cb758365081e36946e28a8f1f0e18743ba8ea90d2d16e618092468b631ecc27ec6b50d664daa26fc4fd09be21742a4c21718c113f626f840910ba13f42208db5085221746da88630c963eec1b28d932e1e03ea27ec409081a137c42e864b10a6119cbc28dc51c5e10a40f783fd09fa55f47dd820f1a9a36940d984490a8b0d3440c93d489fb21747c744df90ba2de2266c64b0c6a185468f884f0d9a285a25dc389235d) (q (ReplayFast.packedGroup 6 0x844abb88212f0a046cbd042f7a2ae45141cd8d9f1a4a3edc17b89a912ba108a1cdc4492ac6351a05bc86306ca2c4c59d8b5316e2119c1a684490322455a012c04308fe02dc58980b7006e010c07d82c50c6a0e6c0128b7511462dda1cdc0b7006e010c5ba886306ca02dc09c804308620b14314842d03de196c5a9834d089606e4acb979912ca257447c8a1b14922cec5bb82090cee041c5b787d11042218c429863510e61a943d087892a1e494a05bc04301f618d405b839b004b0094ba1439b858a0e6c4518431042e11fc62f439b88fe10c410b803718b902de218847f006e133423f82c5086202dc10b88a318bd02de4318365086204e423f8043058a18a443288530c6a208401286770d4a1f4434d8189085a07bc262834d07de1de41cd8c1b0e0202da262c217186111fe02180fb10c6219442e86350cde119c262847e87370624216865b069a0fbc1cd8945144221cc3d08799249d11fe3258635041e568410884df0bde2e049c58abf034e56cc175847e827303ecbb28138847f08fc58941c790c620b40e396eb0db209dc00e81cd293913ae2248c1a899b085c62e44c590425e1401284cc896f228c6c0403781f65d9401b432990c621949a093ca816f08ac6044037816e010c3148431058a00dc09c8297042e30c40c4842d03de214c1a681b707de317c3ec881907364f544a18449141a306c7d287690c550a5e58995932b2e2d4a09cc043168e10c410b8c26806f00dc43180430c6a009430a8680806f03ec43180b706ca010c21882c50c52191c0d583292c5a1afc1a78037052e2c445878b0b096e06441a684490272455a14bc189125230c201bc2172c5a12dc01b844b166d00de43183650f0a2174424880f0d3a1ae435d87b3111e00dc5a881910432452c8b8916f22660a5c01d946a806f0d3410c91af2496455c9508037052e51aa25bc863213510361f6834d04550d3e11b8c26865321744058329046e308c6128b0d18520fdc3eb818b22d10ca6216886306ca2174405868d04520ca410b834f0fb2565c5238b51032257b458c883f258e46021a7cb5516e60d340c887dd22b90ca64058c5906522c545889293161d0ca60c4915d22d20ff4acf42ef8026527a141c217047f086454b4237842e2d1a116c21d154908ae224825527a502deb5a80fa810b03ac2a040438086218c0428a6b0aa618d407d808514d6192c76b8c27008610c41628629085a218c43288531b0602dc23296790ed254f46ac93cb0bda204c2d88c2b0f665bf49638d7119160fd480b91ad141502de04280fb1b0629ac3258ed7184e010c21882c50c52191c68d80b7030a08b40cd87cd1ab2086456482372e9a23d44a793f319164b1c115423781f2041cb328d78845b192c76b8c271b0619ac32d86471af65d9c2d58b572d6a35644d48219037220644789037136a2b24ba684b70a965ba46bc40b78c9603ec76b8635010a309c6c18431058a218c42e8329101630acb5a84c51ab2346ca6381df191630fc1fa82552429021607d80430c6a192c76b862908620b14431885d016e06140c8808506525ad411f40b7808603ec3258ed70c5210c41628863016e29442a9864b1dae317c11696b5186108b63ec864b1dae2944429929307e2315c8638617128225749de84490d82306a05bc04301f6192c76b8431058a18a4216885d0c8e214c05b83bd1ffe112c10c93bd12ca23e4ba680f9045a185c0428bcd15de59943608e17020e352a116c629058a02dc43183bd06ca214c218842d1ffe03ec3258ed710ba08b4779922f101d08b6405823f0fba1bca05bc0fb2d6a03ec0218431058a18a405b804301f608ae2418139911e1eca05bc635010a368c3ec8a6d14de21743258ed7179a10b443188530dc24b1c64c83fb027208dc115822d016e367c30b84fd10120a0a05bc7d9085a07bc32d85ab280626c4aee8219135226cc4d6834f102e40dc4778a21040621cc05b87250a3a275a141d2c710c6217432186350cde185c19484fd0d824e3472e955b03b6485414d9262846f18d442e8863010a192c76b8bcd258e04e46d18c9907f657b46cf861709fa20248e441399b4632641fd822927165d6caf695c71b3d02163258ed710c6191cb168f870d7e426a021c0fb08620b1431482ef02721abc30e823710c60d94141922f10ba3bcc40787d11f0e18d4432864710a602140c2933b245a077c0d985ff0916010c27596cd1a4210346cb8ea90eea3a2c6298d25147a366c2c78568881b061421681ef0cb60d3422581fb083e257450d88730f3e1e8489a97fd21bd0a0e30e8f870c963b5c431886514a230c475487751812544c60d40859de61f44917861d1f0e208431a842d03de196c431886510ba191c42986430cde1de4538840d25923aa43ba938d1d16111c6cb82831a4a504436881b3147a366c2b880f91702082447988e90406033c17580848ef310b40f7865b069a112c10c841f12c225944ae894511da23e450d839d0736080cba6887300660fb4059873b2c6e559406d46af858a10c431480fb05de04e431a864b1dae10b40f7865b10c6217442986af046e0d943bc8329030a228caf28da318be112c10c841f15de25844b28945129e23b447c82032e9a033c07c857d197a0fb41e7839704aa09fc6a5846524951de6405823f0fba064445186f3885a07bcaf28da318be) (ReplayFast.packedGroup 6 0x2fbc5b8958116832c5410f40e981d22dc45f78e1f1682388c5208dbf2ea25d946cf8e252a8a4efc6bd4b4197de2a2444f8e251482208467d4b3d9f1635ea4f0ca991c4503a65f78a991c42388c44e8e2516e22784544821718ae5604ae9859b01d2525cb5649e19c42387c4508b351c490b562c682d52c0a27822aad7c70eaa04042aa4b39830a5afa59bc7e52a2632da2b2d76318ad0ca61948564966b5d945204b33b016315a594cb112fa62ca2597c6711e0e5f4a189c61d109a079418983ea965b32342104b11837e166c56180eb16212cae00a82dc96234f7c5884b29888a1212593c59b1586585c3dd4b258c3a163c52e81e703be06f4aed816e94bb027c52e4b2196325dba58fd42921912c66a0f870f0c3a47c49fa4b1790b2215c7134b158b362b0c07594e32c2e05ba588c7bb26ca585c0b4c16905d52c3e039945e961b0094a614b0b837e3474bba4811820e2042581c6b70d76213246dc59b11b52bee2b880ae95ef0b3c17648dbadce1eec2e7850b11b5038e071941495a74e7c3014ac788ce205a404c09f10112b161ef83e111f52afe023975a8d875b7c59f45eb8d8617ac57f4abd9aba35bc2168bb4956f41ec43d41c9823627d42ca81c902d705b401e816a955727d44e0816c9553324c1f78b1c954f605489e437da2c246fc1be928c953f2a7c886830b23d12a7e17a82f9220515be3b3811b0b2a15b42b786492e49072608d80270392408cad24a9d990e35b254dc7c510612a667a3821e952b4e9c43d40f58026006c07a4a9380ae1b14ac74a8ba4820c1c8844a6f805e56324fac48f13e929b615686d328252996998892a8ad312342478569015d29860838bec94bf4eac6188c3b089a318a52ac6910df22032528c079031a298a523cfbf02c9290e32893cc9483085c62b4a3f92ce1eda4ffc9670f0127f63db86cd0f7521f632f885f0fde21f24fac48d0ad602ba4b3c76b015e3a1222dc96708b6306c2288c6293db199cb3843798dfa50a21b7c37906de451a1bcc37906df0dbc1c2837324910dbe8a4836f228905a60b48ed30f6d278632396192851275e9a283e893ab0bfc8f049bf97222c8c10b8c0892ff25fc0d549bd8b5e5f522b5c5950ad526d65e986838d0630ea4d8cb7b1347318c10b8bfa898b55142624983a2b6222a4bfd42907c925e630e91f120f65c04b9f497583ba5d547bb4971803a004c0d7496d842e2dea4b4c1910caa2f14a01496788b630ea4adc11f2645255e02280470d19251e4818a22927f4e7c425452d8b02124c296493d8236517249dc0c9041924c60ae820c9253010460093a71091175e32f85d68e532364a6540118e52004248fc0a30e260aea487d55b0e3523560c488d492171b74aad80fe8713242c1c4914706fa491a1c4c38906e24512485d19d22b244b2028c65f00a1240e00a95e291fb0dd479048e9807e069a466c3bb1199236e37c907a91b31fa43fa870f2e6123561fc91308977235425d915691ab0dc41b9913291a718749d848d18c5e18f443c48cd9f561932464c76b2a5923063439484917f1adc38b48b99fba205a27bc6d319ce13da456c84309c113de0e1945f26321c72254c4a909ed22a641681cb07d65284827821291371b74673488d9d9e32f2441c0212c0521b6afc8d211091219633088808e4b1c94604483da562472c41e838b07124b5455a916a907b4ac48e583712531071e0e39408906b05d465f43e3ab42072c10983e3296a4e5240bc821004a2252392cb9104322ab2316c5990a7d0a663168299053e4692316d25d052a470a23ec1bf2ec2518a0bacc0910ce08140ba8cbd102e20d46524175993205d464e43d7886e11f20bac205172207b432d81b910ce329433588570896596441e88351982322c1d0829110364ef41c785070f0a08644b0896512ce4d1c3a487e5129e23e4495848307ae5d34242847904a60c5407c8445068e0ccc7cf82df05c618b4928919b21be1c940ba4853a7b6038cb0b969e907b3bcc3e8922f0896215c5298775190620d46458025277a530c4b288f92e9a041c658950f0ece1fac65d8cb703221de241acf8b18e1205e6458c99197e540c604450d8cba1432404c61b28a91f961b288b50f965cfa2edcc3d0bb51f8e08d816a8f9f4d3c34e47cd91f60fa23a2c6a90c5225ec3a246f3abb2577c0d743a18742322a360cd230d82112422a8c368d835bfc61646b98be65492357c6af0d7249541b891a88d730e2c1ba919a8d5f498c8ce837f248d1a7630c8821289d048e0e5846902451a062f9931d273d19de4d18918864f0c9c030856102c204ba315c3a9290518a63548035093904be062812e8b632c7464983f71951154e3f487ce8a9719842a044df94c23452266c6150c0512ae32e945288ff5cfc68a44318c3213d2211c87f0cc203c217bc2ad209d0b160a0813985f240ecaa1834281f703ec10b8bbe81f7228c5ba40b785d2087a021c6470c6a12aa012c0251f0203ea01bc86310ca4d8c9e54025808600940d58139006e03ec3148431058a02dc17b821716e22d4c0c887dd10a61de45ba42f7842e11845ba8b3b16e2113c0c8914b0f4245ca05bc0fb2d6a010c01281ab027200dc07d8431058a18a405b82f71b42558c70f42f785ee315c1cdd56318610bde0c4886306ca10b40f7886510ba192c429846705ee0d34ac188a31b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f445d4844917812b9e2c08ae69b7f371c6d384491a9d36ae5b696d116d11a863508dae847f08fc6f64c5b98b63282364c621268508fe3648dd0845b08b411f4d7d9b5a36cc3eb8db49af700f436f422d842e08b26bbc21718c535ce6598bae8aa342fc2a84d6f819e5ada6b6c21915e1358e10c8c609abf372c2498dd295f303ac32e8af89abb08645774d5384322b426a3c0eb2d3534fe29392d89a63057c1754d278a125eda691c7f703550f8e22f83e29a3b0fe41f78c989a33525c08980aa9667117c3388b329557072c98f820d0c9207cc6678bbf13822aac17292030f5e09a415b4d1784720ada686c23d173914c6298843d199e38ea684c0af023627d47b5435d83320d74a334d05a5262a222c4c51f0b1133be67780bb26a20aca38bc6090dda124c2ba95aa891f19c4246848f015e488c08d85711122084a253c4fd0e2d10fe253843f29a90b0642d82c1084106ee12c81ba9a0303acb5641bb83760f52254c097095133feb50816c82d32c9c07581688eb31b1c3ac4a558d0e2952454c46d115118b6075862c99f72a64b6e4cf987464d9a314c5270c51154e40f855299df0574847410988d20422676c655258133ae017923497bb03a45ee4ce980925ff2671c59123e5336e3b0875b0ece02bc34d4cd5a98a1d6c3b09741015e41ea669c44b27b1333630d97c099930db47294cc78bf64eca661c2ff2cc132e679495c0996f345c1d89372995f06fc46b4cad904e5af264bc46f006d3256264801b03ed3246b5397cc8087197c2cd85cf008627f4a784c8f903621644a5895d144a0f542108c8f111514c621e853095f706fca794503891a123c57d4037806e140a647c253057a5b923fdc8210ff61ffc3f59341161907360e6826907d1231e46387a70f2a4ba2646d2c3237e0dfc9464c89a9824c4a641c0af0b2a15a23fdc6150ff65c4a042c59b010931b63ff93fd18d910c625f843098f34d64a654c7186421e0a611cc23268931b63ff81a31a1a33bc606960b109131a63b394c298cb01e46dc48fb8e2623ea62cceb50391315e7838a1085af0b5c05b4c558c2a1fdca074c53904a39b2627c5ef041931160578114987b199ca724c3998ca0722615c21918bd30a62c891f32c325a0a298c5310472480c17843b5833e090c1da4c25a73e5972611c8fb02524c32610c73105d53046386968a981f166c5b64c0b9f524f948f447cd837e19c430e8f9d0f9a07ccaa94bef904a5e925f0cbaf07d12f3633094f0979311a41f383eb06ba09b4bf64bc5859a0cca5e1c1c1010e079a5dfc165262e02544e0947518c92ece330936c975f180c36e978e8f9b06fc30e8825165e4cd4bd194370b6a05f43e64bab88d25e1a1bdc84b06f6213a5d2c4b90aea266ca344ba38e225a2a5cfc02519f92e7634387072ed92e6e25c85751fcd20462bd8810973311bc54295a1015e256a5cad10f270e48925c9c899112e180475d4b8f83f6452249dc6a3077101f685492b925664ad403e911885db1e04769893a85d30ba455f82ec971b00740de950697170ba4b2b82ec8d7f123c35f4b878f3e49a25c2c4e111f52d0e3488b4297071ddc057936296e74e34a614b6ba01e40443cd901496ab19141064b5189ee0fa25a5d7591ab12d260ba8c0a96871a543be4b37802608ec04a9380824b04840928026966b1c1c3dd4b198a2a587a58bc09d05712a260748dde8a1f143c39b40e981d22fba4f0c61b013e411a429d5cd05d11dd6b49816c81d336fc54c8b1910a62cd43ba976501d2381c4f08e8f215a061458b81ef0cb2388c7128d9f1a8e10b45448ae901aa080c10f88e71f162574a0e8d7a95132a240df93df1c2637f452d8e1493c31dd4bb289e096673c1c23e4b19aea21dd24f0d54b1c451dd654c8dbf1666388c4298b350eea38943348b17026e27843c280e91c0e196444e8c571c42114c58c84831b3e11e440d8b49166e35ec3f2941d071e435c1a68b42969313fc2808e15168b1654a164b3d8ed61eda3bace2318ae214c59a8857085a5ad43ba8d9f1c423ffc6bd8b379f16341259ace1f1b7e214c59a8b372eca38944508e2115125d4423e8d9f08761d342838fc71af52cde59e8b352eca389259acb37166a387a5a1c3ed12ca4d1c4dd892b06923e7a5a0c23923252cd659a8b3d913e388a59acb35166f3d1c6824b359b7e389470f885301d2381cb5a86591c462cd46cf842d10ae1cec4518e210c3a503c3e888731a0a286c4ae93bd16792cd662b844b1b3d2ca600997d8958f1144a3d49e183da07bc61c485397de36fc5b8885313c2367c10b8c57148235ecaa28ac71c4929067c5821e93c32dc4ba88a4090a7214c4f04b25804a568a429cbef1c4222747128b3516e103a607489e08acb10ec23e40e981d215946df8bef1512219c5928b191b3e1dd4712885318ae2ca48568a67007e087c7c590971af606bc283801d0e92264465a485396321dd47128d9f1b7e2a240dc88531af64f4410c83ed15d232dc2cd91de90a7081458c92a504322ba42cd88530ffa1fb4b84976e90a75cfc424885329751dd66cf861d1b7e2a243ba942f27fe351c59b8d7a964b03a45f788670aca2a2470f889f1c4a4e3c3ba8ef31f0e48bc62b821f1f16009440794c3214a1a5410c877d164a2ba22b2c9e101d22a24710889d1c4a15945f7980b11462d0470f40e981d2) (q (ReplayFast.packedGroup 6 0x1d044f289e926c24d544f1849d221e00e405d95af2292066453d89369d77426493490e1029a2b7a146cebb21320a3492b4ebb85123aea820d035207f47ac8c68293241140d6140919f050e46f2818c15b15bd0a06140827f24ad01fe02b807e9f8f5cac1064315862a433409f906c9f073f1c6a44cc59f0621ea10ac041147e13bc6628214a053185430c936492fb18d44be50238c6a528a810c20d1a2940760ef8d14a03318dca6e4417a192191c2a543bf877e105c6c4500ba6323452804c46f2ee13eeebbd96091c533eec6f448a1914238a21c1c3832191400643087369fff4dd4aaa94449fef13bcbb544a18db212827f3c84f0c3202b27eec6b726dd3f565bc889f16f522864508e31113e38ba450c8a1114638ca7e8d5351fd53f2e36c904f1c8e09dc230882d00de2254323872d2bfd1dee366877f0ef65444397948126dd3f1e6a588a31a993eee7b88dea9bf3161c6fc45098a1258fa7cdd4992f892b4ebb98ade895f1c0c30e8ad2895b12bc25680130d0e09da7cbc83f2ff10de6aaa83788a43321c1fc8b64862b04ec0a49072861b0c3496f831521e50c5e8e990ff062e472a188d09121760c4483944cd8b5e133218ac52125b50c3696b85230a3e43b210ac215243e47841889104842b0c5410a830d22510c569208315221133460238fbf01e2489405d872719a2443a3bec7310d9a1adc7be877c9f2b0c9401b42db8eee02dc16d8f7d0e1216927c9c6c50ddd3e463cc926a9f1f49ac14792568287050c887424b849621ea7c6c0f702c60ada595d48316562e2a73ccf5d1cde20fc73c4f8980463cdc0784f858e624b349d482dc803321ec3fc86cd157e5d6c05a80191efd3e0e3fc9482849702dc5c5824a9eff1cc455b42db8ede1ddc05b80f71efa02fc38482db01d6167a7bec777015e0c94a934f79803600540554f1b8fd6347a0a9cf1b02a5389e0af87ba8b131aa42c44aa197522e2419b8aa08dab1b3436a884e89e30104278884926b2520a278c0412eb6389c2789359281d3dde90c851f242d281e33782b327023f0c5034f71914637b27b5c0b70e620b5a3d5c7a10f564b7a65dccbb183a0cdc5764f658d6e4cfa7aec7a10f4e4b827a6d09d10913d0e7a192d89e9337246ef97db1bb13d0e8909013242d3cd63dd85a12b922b7c0a28f349e8343b409e91209e7b4d64b2b4f398bee402a79ac14f21993cc641f933292bf1d9c05787610eb619bc66d93c9271a16cc4af49d593aa442417a910493ab0be44ea4f21a0e60be48484f1b82b2052c8774f198d9a1adc38d4f17940642d40a390729e230ad436c976c98e31cc436c8c709af735ec15d4e69808239a2488ca1f07d11b1e36389109237008c64180f0922314543918e630a6e0b8493392250d520c343a089e5117a4d84488891b051a443c45890989e0720e44358df69aa317cc321889299a706e46694c1d983a354203fc02b00fd3bc687a830121b539b6235955e818b03147364e7780123a62739d2dd216644841448e7693e739cc90f82ff22512726acd8bf68eb32f645eb8bdb0ea22f72085c9c920da42e485d90b321161c8c354875913e6042a775d221242e16fc89f4ee3a0da42e429390b282a741b40a9800c9daf12145ef49c9829643d487989c921b53b46ae18aee9d9f052c85d4ebf815202b430e80669d7b3af475482a325c53af6754886b05464b8275dc287215138b614f92089a8b353c6a28d4c9c5338a47168e2a9d73407c80685bf1e01100685d90a9211610048504eb5a0e60a8c8924eada5b6448481d92389d5342e443590bc9d173a2c85b829f256d3a2e15182a1215126260aa89889d134b5443592d29d0b424485c903b20e539e6854911925720b149194a8b95160bec17c91289cdf48f485b92e1058a449264fc6ab0a2a14dc3a0903f24cd04be07b8533016e1ecc2c680af01d603b405f8e6f193e0184458812d004e04bc37e870f0e0e07cc64b848529360202739c301060e4412738cce91caa42cc8398233060e23fa737d5591cc923fe47f892d068139b618f95c49ccf4b7c8e88159005a01fc26584cf2ff64b6a501c1590282448a4e4c7231391089e50187a1044e280e97291d1046a00b4501904c844f089c8e98b97846a0c049cd49058f421e549724423a852108a462d121221e44a488f8233172e4cf2113cf4f11fe24b40aa834880ab1ac48cf91cd23a646f487f8141005e089c02a892f118659b2358c7850d6200b496d926722421aac73646b18466241446286b1005a1e147338055027e01ec73781d724ad39be358802d28d5399e0168e669cdb0504a354d3ba4de499444383171a75399e887815528d5055e0ab966c9caf25ec24e4e4d827a404a71cc6bb12cd33160308e38947f13bc726482980ca3954369868519ce02a405284e309e2070c3018cc5105228fa689c7311a260c8479f4c6f8f46051c17f8e73068631bcb134e5580ca0abc0ce4e539cde5c82727c4e526d139363d78e26833b00f40b1819c9c8b147c84346f185ea1b143788e3f938e244271dc15f2b96169a4e4c23513921d62113c141044d38e60b080a89c4f1b3415894329c4b363c6998255194914ae303852a9c2b1584a764e13994a37a419c8d329c1337446fecddf092637226facadf1bd20cf46524dcf861e37ba5c9c46f0ed22e4a06ec43501b9372e0808bda9783) (ReplayFast.packedGroup 6 0x273e91e81ad221103be02387bb0f0a281407780bb240a03c428a85971252273c17a923d247205542688ad8939f015c1a0892f125a24344e589cf04c2589c9704929a4da489493592670d3e1c9c72940ef808e28143df828d24da443c912926b01de1a7c998872727710a361468e6e81df49b466886c524d5008e097819d008e1ecc00280ef29f2008c05f87bf150634cc3af87651526280c63c8928952721ecb418a9495070ae4002419d856a0012097c785000a09f437e87070e1e1c4409782b1008e278c1708a0506de02ec078819d14f60204963862515a629fc3d78769247649a417a8d3294ff224cb8d93c886df001402389e304720b84388870f0e0e1bf43df8a3f06de280e04087691a650dbe3d780470dc221ec0ce8f890fa253f4078887f0042197c0d78af51ad234cc6e8836f0ed6280c56e8ad90ea22ba251fc3331a65281684c90b921220bd41a0892f125624b4486936113963a1433280bb000e03c413085152c4d278e38786fd01e633bc077819d017e02043df96731a6504be00287110e1e1bf43c2827d016e02fc4ea8073007a561c27180ef14f602043128ad313c61edc0978721224e49b466192e493c702043d7876924d234cc6c682ff22451c86002870f14f602049638073016e1c44383878504fa1edc097889327921c841678d3313e6327c77049d5856600120a1c14324d123fe3c287af19d242ec859830111fe08ca4c4c989027e443a444c87b109238a2016c02d15063d3a3f3c23321651e363c68b968fc31eac5c3926c8f7f2754c0f479f8082520a363d26d23d649ac92b910f244a1a7c7cb453fad06092a271c0f7016e00f40ce95cc89673d747c8926c89170524870430da4da4264935926705b31a7c268802f152502ce55780b319790a369cd89ce833324140cc926c85031fc466d422781ee1edc6748226833b55547c48b1e8167227466040a9a4da1aac93787b702be443c55d8888800b00142428ca4800b00148f580b3090a0a041468041033a33146908c010d6e00148f5921d0f4202a476b97811be641bc43596171bc2488490b95f9227e062c5b18df5013e0c3452e8d5f20464292146c005207d067605482d8800b00147c7828b050e4ada002c281206a01040548005050e0b6466292b90f4206742428d212f02208483796171f32374c29f9023147e224a0cec7a1180206742428df4800b0a0481a80410152001416c8cc5090a43849368d212f0241bcb0b92670a4e0a3451f926f29861e248118dd2851b49b487092670a4e49a429f879f1ba500169368281206a3004690804101520b64662800501d63e2c11f4005890a0012031c843108a0a32002cfad000a5e04410906f1d7e585c30c84ef09c6499c93486030a3e1e7c0318dd314fa513407281bd126d0b662428fba851b50ec75f4281851a0a0210ac87b2f0102b6056914883331e2493740a9833247ac05480b3a4360a8490440a985b202a40cc903f1802348435b804123d6487418680b521b602cc3db92190e62148c10a848b090a3742245d69f091640a46124215890a0852059c1370f0a05843d797b1220a27cc90b80b3068a00d4293962e861b058c0758f8b2c163ddc6e842d983320a068f58e2d2115074e16c87690101066614680a90f0a0a040cc828b050e4adc8de92b9180201040ce830d198a121438680411a42300435b92b91fda074c95e886b14fe1b1c81484b326d25ec4425865d20321a043db46c7ad3e3e646eb41d38ffe585c59381d2861b121402082150b365ec40e9cf991ba1067609b82e102ba48cc4ea9119185e40ea0ccc281233e495c147926b090a010492b926d033233140ce927110d637b20cec70d1a4230043ff9617164e38249334199a4da06648a495f924e221ec781419998021adc936819901d6058cb0589fd24d2074c933871b0a3e027c5ae41999dae02b60fd90e0815341040cc89e3211601047ad8f5923d648743c292090542486c35b8d2106da0674419870d015a02a475f8c6d003e210c9cf961724421c8443586a70e7e27a450287e10fce1efc77583a723f90676820819923d64824150921b13c6422c242921d033a44fcafc887b1e0648820cecc010d6e48743c286c705c206748f089fd0e4e387438d92171eee132c354830c8d8f1b1c76b49e3833238b48f546c783f6436a0ccc48503310c3601c8e570e8106668208199051a0c34363828b050e4adc020870d015201848739119027a2b7a363c0b5051a3e3c7d68faf00821adc600870d01523afc00f8061104a20849cf910f0e620b3c2398d3a861b0664820828d0d8e0a2c14392b70082398c35b8abf0e1a0b8445880ad0152275430e801f061a3092363cf8f1f5a3ebc0208e630d6e1c3417088b101523afcc0f801f273e0c36699875f066506668208ed7051a066410a830d05160a1c95b80410d6e300469084ef000a02b4054871b00c6439c7f5955b03ba07ec8af430d851a085476b90e11f1e3eb47d780410d6e13bc05680a90e36018caad81dd171d08564fe87bb1c3a0c3429f8dd08333410414681990d8e0a2c14392b7033b398c3d7819d05c234a410a8d328d8f0664146926d24ae01043c2828f24d63fdc3d784ef01e21b1c9374199851a27f43db87bb1c3a3c640cc828720624ad20ccc7bb1cc60b842658abf00821e14936926924ce4894354851f0e4e))) (q (ReplayFast.packedGroup 6 0xbc11c80af0102009453f412fa412056456f81d71b9237ac5b084cf1072531c90b841d244103be011921d23d61e84002827d220a0dbc16291e1017e3efc17080ee82171d0c33a874680bb02fc1709350805f3cdc58f4023890a0014011802f01ee017415884b31bd10176011802f019603dc05a800500ba066425987e10e621b3438580a91c2a3b142d986991e362adcbc082c70efa4e347be855b01e6198c2c780ac81e719340648780819703dc002977b1c52217443f86610cbe52f406582b1096637c40a48dd2819738a4bbd885d10fe18cc07b887b0d7602d46f4819909661f8439886cd1c2a1c5476287c5112a0c949669027015b0c5456f402f8046001401780ad00ba066425987e105621c0438580b70e623b1434c8f7f2f020b6c7b540ad805e008c00280ad00ba066425987e10d9a1c2c054815f13aa032c075858f276a02bca139781271a22543be87bf1a661dbc237935908fd032e00284b30e261c2c0cc86cd0fc2167c7df87bf01963b1434c8ab72f021ddc69940cb8ee234ca056c02f0046001402e819909661f8438985a50ac201fa054c8431042085203fcadf1312265202ec0231bd100be011805d005e058c3f08de8805f001415c805d026e008c714977b10ba21fc32f866110f64714002827d214a555498484cb00fe3efc05487e102be1efc01787a1067e48fc5329126805f42649129267221e015c01793312b4d02a642e887f0cc23efc32f887b008e3b5c5448633019e29f46f88db103de25a46b582392d061fc4a3e873717061efc69a407f816e37a40cc87311d8a1f1444a8325259a164c3d581d280bb008c714977b10ba21fc330800504fa0174ac3961f017e02dc15884b30d8d01760118de9096600140118e292ef6217443f86610cbe03cc43d90a52aaa4c24265805d008e0b8411c80f1101a02ec3e287bf112a4024699405d800a3b5c0118e292ef6217443f86610cbe2a246f4887b238a09f405b80bf01e2011402e85a300fe24143d095890eee449c17f8d3280ff467c84c914900ae06440c582d080bb001413e81d30f5637a2011ced7000a09f43c28023016a03dc02e81371746032c419870f23be1ecc2cd85950e624da4057807f013a02540b094cb0d764e7c42785ef0c2a02a47048f4281533454056820d07665caa03fc137061a042c1a4892f13ba230c097807f2b6202a496c86c50d3e1bba097d0b721661b1435186ee8197017409b802301ee1e14002827d01960ac43dd859b02c258d409781571e8602a49708e4d224d032e00280cb0571042e87890f320da0b6487640cb80ba008cb56802301ee0014383805d174604dc05a878504fa4da40b787af0b2a320c065810b02a60d24497890d1186098411a80811a660c8c1944261860242ec95d92dd03ae015c017807a82a70014011805d174603dc9b4816f0f5e042c09b878504fa39cc4f98347125e24340a98dd11dc6149c14642358f0a09f4433887b199e0de442889bd15ea100402b823504c24b92146c23525c9054e836823521e9042e93690e124ce02a62938dd080bb008c07b80b50f0a3b5c002827d01521eec3d9873102160104193805d29961aec0a985970b1a02bc9cf884f29a6185405395fb015a055c0a78ade82a703dc13e805d29961aec3d980b50f760c9c39887851dae58d40a98157051a4e7c51c80d514e90a369858f3482a749b4870910f24ce149c09d8ada80bb1ecc05a87bb064e1e140a9858d00ba2b7c0ab813d224a4464113c83f1bd5055e87890f3219a57cc34f83b880bb49b492b926b221e1a7c41f805d15c25fcc0808dda82a703dc76b9635025e054c7a08157027a03548929119107e37520abd0f1219a57cc49d415395b62b840a4cf99107e4b8469f90f0825f49b492b926b21c23cc4933410b950602a601180f7000a1bf4383870f0562087c05487af021616340578b1f01022b7c963889327922bdc699812f1de20c04767412f89164262085c023000a1c4407b82b101521ebc3c293690b42151c097810b15bd04be936909924ce4384293814915b502a607b8ebb02a62b7a011c785000a09f401181371746087c07580a905c24da409787bb1c76058c3df830d1cde0a348099072825f00140118ba3043e03ac054936905c204dc3c2827d0e1e0ac409787af044e0d24497892d121a4d5446189cb065e015c1c192b925be4b6c01781568707015c3c2838305ea280c4338260870748e4675923a84c30984339867918e90cbe85c90912166003439386a90a3e1d02113d26d213249a42c49266825f1edc0af87bf147d02a60118005025e008c10f80eb000a2e8c09b878504fa5fec054815d02be074c1a4892f26964d54461822700ae399c7a791cf19d64732054c023043e03ac002870f016e03844fa80a9013a27040b187b70e620cbc50182f31ed50cbe37e87070d3621ec1bc83e52d061f240d594671a2902a65d197fb026e1e1413e80a90f5e074c1a4892f2696230c11380571cce3d3c87f91cf239a147c63742278fce42020e9d26d233e42649349267099e3912054c7b70152089c47f90808153467c0549098825f3e343dd40ef8b360e0c0e987b680471e14002827d025e1ecc0ce804700460b8407786c72b9202ec0308d8d015e009c096832f2b411b1e3df86c7068224bc495890d26c2273c9989127224a1994362800704c1) (q (ReplayFast.packedGroup 6 0x1eec2cd9369000a00bc82789f502c604dc023878505e60cac991807d0d7621ec6528dc9025a03641518eb51d7a4b441038c4681b3499c268926a80fb00bc3af8005209e03144fa8055016e011c03e40c5816e0014017904f00aa1eec36c80c519ce09dc594819d1a663c8484c40c5800a00bc82780550db2031435d887b010201fc0328e69283e09e2062c02f0ed602bc3af8047000a015403ec6d9049e259c06280811e7a212202ac02f00aa0014156806f816e0c847b54055805e001402a84b501690156002802f209e1ebc36c80550ed21d6c7948c031cba1284009806f146e02dcbad86b7271a336ca4985b31e7a054c78c4055805e001402a83211d450156002802f209e1ebc36c805519ce05b400280551806007c00d802f0db2339c05b8047046a413c3d784230102329456f870d1e2e372403b909880ab02dc55f8e871cc6011c11a8005005e413c3d786d90f0a0bcc3af89670ed616cc34c8055026e03ac0628081194a37443868f3d273e52ac6e4905900fa019434291e52c86070c8d3407d825a01e414f807c818b1fc443d40558b662afc7438047000a2b7c4148f1702864262017c0050f661edc369802f016a03dc15686b72f06140c02a859d0b361c6c7278ca501b203146018e5d00265d6c6298dd11bfa3e64771829f24cd031600280f7055a1b4c35b871b1b9203146e840d9855a1b4c35b871b0d0a34848f293350766234a062c0050da602d407b82ad063a1adc771807916c2187406282cf273e1a6c2d980d911a6070cafc81e481b33ce4bbb40c58d6e0ab41268013009650c46a14055800a02d407b82ad2f0602b415684ef00824e8a017c0050f661edc3c28ce9005e03142cd815f1f7e036413e80551caa42648408e712175036606c802f017e1ecc002812f2e4e3972097c0c519061ecc3db800501b25ea42ce8fff194a00bc09786b30b363efc0af8e55063a2e4c44c88970bda18d427e8ded1d523a240ab886b1882081c8934157a4e20a548ea40d9805e1edc062859b1f7e057c2ce8595190602fc00287b31caa1b4c370823502ae1c3c0408dd110f6333c64287d10c5e18c432f81d3044e34cc06c82470c4611cc562861f0a6235a476e87551bb1091e3d9827d0f6e39546748785062e23143588d3b060e42ea06cc0f519c2036413d84c90519089e0408fbf017e0c7410880d9059e1a6cb4187c91ad23b74443883c83a737746e687511bcd036667080d882af1ecc11a87b7018a057c2ce80051caa1b4c38d8ca502ae3974a2f8dc91a662d8403c909921760c1c8394157800a1ecc3db82350da603142ce871b1caa074cbf2815683a700bc002831d0f663b5c3db82350da603142ce871b194a166c64185730dc2091c6a18013003a01b407a8271059e16cc40f8f39095e13346e48dd116c23fec6ef40c5805e02fc00287b30f6e395402e80c503a6089c18f97272c8904bebc185030da64e341949677063a3972062c02f00ba02fc00287b30f6e3954369823503a61c3c388808114f6333c4288c85025e108c318865f0b42011403f831f018a59142af828c858b11446f7428d8396083c0ef83e11ec508d6aaa87030101074e01780050f661edcbc181d2833b165c652819d15bd00be00287b30f6e39543698785016e0ab402386b72eb639ec743802f026e16740af871b194a372411a8b6100f2098684c8f21025908d6a2f861d29765dda096d099185e3a12017c7b3000a02dc15680470d6e00bc096848d015e54a448d412d8da64e3453f96771652350a017c7b3016e001415687b71caa1b4c0178c03272a2ca456f85971a6632946e48077062100be3d98005016e0ab4023975b0da61adc1138a6d00d202ec078802f1192020453d812d104a287c5e442278f6600143db81d39caa01fa0cec0771b9105664b894ea82af517c68a41539a7a34520a4d781198a5dea097c661190903be36c82771f9614243bf40db946e5dc2065d41f217e09ea03dd5110efe4c549b74023946e3452003c7bb064e1eca002c485000e20cc011921d23d61e84002827d00f603dc86d80db2436293c34f80ca80f7008c90e91eb0f4237a4077803d01b6001c011921d23d61e847ad8f59000a09f43dd87b302c6067402e807b1092572405d80612c3e1aec0578d8d004e04b4299853912ce07cc3e340ef9506036e0118005000e48748f587a10e1e37a2065c92f125a27744e586f50dde132c097962680f747ac8f091050f7e00ae219903a800f121401191eb243a0014003802b016a03dc86d80cb0562486c3dd87b324120c9c41f9105027a2b845d1859b025e3752015c007004648748f587a1000a00acbbd8e2910ba21ec43f86610cbe374c54491c5242e3ddc6af816301463dea015c0230056486c11392088057001c01e8023243a47ac3d0800504fa0ac43838711231a1aac10f802b026e03aca3584b10076485a015c023000a001c158821f016e02fc38886fd007a487407884e30e4229ec04087af0c4a2b4c90c4007800a0ae4011908b243a47ac3d0800504fa03bc07b90db0196052c01587112412087c1a48239125e24b446188cb139604bc08580db10ce21ac0038dd115be488403d969f19ba075489f412f8a2a149c9b4921681df008c90e91eb0f4237a400287110e0e1bf4011908b23d60acc02380ef017604bc90c87af02be017407889e30b1a) (ReplayFast.packedGroup 6 0x363c5ef866b03da215c40c844b0372196cbb881371a2a5b1c6e8840302ea0fd49ea8351077237642808195068a24bc49589c300ea5d344d588f311ea23dc2ee93cf129e26841ea855704ae1d5c395842080eb29dc53c80f9020a040ca0688af1b92035c03a84970c1a50d20cac7692d8e37441dc8dd90a0259e46c783f517be196c6d7844b0cd6109c0ca8fa70105100eb3c8239013a533ca5d92c72d7906566ec8daf2cf2363c5ef81ed1032215c21381b908960fd49ea83510cb619ac3b48501032a3e9c4d541959bb2140415e83f5039e196c0dc881903da19ac53b8a7905e60db421380f9020a040ca0683331b9201b4129860d0e2e1bb425c83d51bbe58844a6895303463bd450e898d032a00e426a4195916e22cc49088dd0cca06543eb8872880336dc62143b99412191c5a243918b56194c4db4383968a37621bcc437043d0dbe2ca87670f6d0d7e10b976518c10d1e10b8c5e867f08a4900432f8d2e3702186c1cf0b6e0c32191c7771cd90c7e2498607097210fa0a4c8570ef104fe249860701aa0524b3f813f174a264a18bc85703de25ca18ad3250f750c460c293a10bd50c3e32b89990a510c360d5880b081d0c062808575241d0bfe61e89932cfd0bde0e18b8507d10b9e412947e85b707c45e842d988862b0c9b28168806f11ac01b42d1902a1552163c7c312210a9642c8420851b30f44d44261904a42540e18198848f091c5b1424d9aae4c0a125c1cf15d60fcc6c842479be20ff46b5424583da30da0a2c1451dfe41c20a2c155028a053c834423588a6114460c414d9f72396c0a68e8c83ef07dc1c88d9483ef0c3c0fb4227a16205549314207ab42256a0fbc4031859055e237811902ae039c99141d3903251220cec1ab17762c1c2078bf083330e8c1f34157823205920a9c34d25210526328981c82872bac2d8412faf2e3452065cce70db6019460180cb1fcd04b66528a99016503d6a5d8d1481df15e46ec40ad8b66218c056889481bb17bc81040db82ba363206cc777015e3e52062cb6107ee363a056c66f111e03ca054d07b127d01fe2d68d1480fb227c6c3407b8fda5cfa037ce771f5901b66e485751bb1017660e97af1a9d01565bd821d17f500be5798aed113e2bc2011c31d01b900666fd8e4700f500162428055005e001402e819909661f8403682ad05ee1adc7dd8fdd0032164cbc080af2a4e0cacc0c84f7004501b6002805d00de066202ac00500aa02d407b806d090a0172036c19909660ab425a4055890a0154002806d055a12cc02e406d80da001468980b680f72a2c5ca405d805e37a202ac00500da01f402a8e47275a001403686d900aa09dc594802f00fa03bc29b8515003e006c00984a119ce413ca88807b084612cc65d805c80ab01f4002805500d901f6002806d209e1b64017807d1c8e09dc00984a1016e036c0a4407d80da001419080b7008e00bc03e84b30fc23eec35b8abf1fba02a400c84ed2f02212c3f68b8280fb001419080b706561b640178ca714fa01fc66297810ede00dc27886b700f901fe0028321016e00bc7b28e292ef62224b37824a80fb3a2c9359257054a4262036c485005e06646f4405d9252426202ac32b090100be2428005005e01543dd807d00ba166c0368ed300fe0aac523407f80fa01543dd805d2cd203da036c0550f7601742cd968b026e00bc03e827d000a1e1405b80b505564da4349806d1cde39e41308349125e24ac4ee93610dea1344756406da132443c92b926724d620fc537405d805e01743b480050db201fc7699771146e10d413d405d80fa01543dd8005005e1b64062805d0b2a5a2c2cd8c71016e02d4155804726d21a4c03680811a663744a658f3b1bfa1ffc30a8f1d109e09eca5d801d16c2069c83c406d80ba01543dd8005005e165463880b50d265a2c2cd80b7008e01f415580c50db21e0c39686950d1202bc43d8ccf10fe18bc318865f015a509c54a806d283e2aac68a406d84f6007403681af08e6303417340ad8556203411c83b301ea531c13d84c9051a345202ec005005e01fc0628ed300fa0364155805d015903667b5802e80ff01f402a87bb005e001405b80b505561a4c03f40c580fa01543dd802f0e920014190875f0ed602dc05782ab018a5a2c2cd936901b202046e894cb0d7638e43f5939f1bfa3d24a6990b303a22d8206cc02f000a0cac19080b5016e011c3b580af065a01543dd80c52646166cb4580cf00fa0aac114875f04ca099c36c8ed710f6236454987d11c725a0c54d8daf1ad2374442892030b6621f40f786591a2a077c5c681850c0a080c4758945135a0e74aae834d1b3d0316002807d005e0c8405b82ab065a01fa03ec0550f76001401786d9209e01f43b387690eb602bc673827704ea1284009801b003a28dc05b80b52ee25a2c2cd80f5018a03641228d151476077a06cc6d90ed209dc00d87670eb6144c00e904f04ea28dc0fb882d002602bc127869b271a257c1af95150fe6198a062c53f10f501f6002802f209e01543dd86d900fa02d41908c7119ce1654056407d80aa1eec002802f0db201f41908c7104ee16342ca8b2880fb0014017904f00aa1eec36c80b7008e03142ca968b0b36058c9b4807d04ee09d43c1806d0d12093c06c80811a6637446298dfd1e75036605b887b199e57e4106901c80fb0154062968b016e)))) (q (q (ReplayFast.packedGroup 6 0x6e440d85ab0cd20454a3841a38b2a1f8a0cacd011a8e166c68c418f8c3a06fc5978825156651441f4870f20d5055e68497d282ab592442483b12189024e049813f86f237b2049c03b012637bc049812f807610dc6884115837216ac0f886070972263cb1088f50a9a5d3204dcc31042e2d4a049c093113e10dc685409791a60ec499a409380765e02041c6eb00f20aa203dc1c317de0e94189403b86f2020c01d807b1bd629ec507407b80f6020c01d8deb0c3a025c0e1882d0136024c99a83b107462d44426409b97be310c30e821920662b7a049c61d08d6098203dc03b1bd620840418a7b012e110cbb892a52c925cfc3fe83b10136077c238807b0d0a024c9ed81151789026e3fe952680f7208403d8b82812f020c04d81bf10424cec1d8973e8107020c21b8e932eca020e68a8097010622a2081c5af0c2a2eba04bcd151b5e2d84041809b1042025c837930b27f632946e480791b1e0fcc0db80db9b92377c5ef82570316298c6e840978106026c221940501b618646c78b61194a0fcc04b8e251c26606c8f4409794f611bc103809702ad036e5ef8de91b1e2d8465283f3036e20846e4810301b65012081cde9194a1bac03c860f1b1e0fcc0db8d331c4a384c22482a91226245c4a588e5131a0f540ec85df030a062c26c8ddf09223d9a06dc6eb00f229ec543846f023237642bd88e3031608441098ddf01af18dc2f78a56813700ec6f54037806e0c8c057408386f22d84269803b1bd6020c410884f0bde21241d783a50762519c53d9405263e270415d408396c2134c01d8deb1b5e1c2c53d8c970e2637243808b731bda41bc6ef865316c22f7c22181ef031608e4a028075010630849ac4083a7fa0bb41754075884e033c07582030cee374201dc07510660de46798ded1b5e00ec04181c31a0e377c04d88a918865dc49ef8e291b92035c58a8dd081af0c041b78dd8813729ec6f6883301ae5dc404d8e2881af20b4236835d27262c2a041c03b06f204ba01dc83306f22f7c6d78ded00ea34cc6c7803b01ae38946528e2901b65dc456f8caf1bbe020c0818dd90ece54b2081c7d7066e112453b8a79084e0404081828d1b92500450990168207199c30487d707ea07bc42b822b06a60d4422488190cb6249449393cf0dee28741c889b9129e0b042e08b5710e614149cc81bb0d52063c08140839bda377c3eb88331c52196c53b8a7914f6109c6e880831bb212f46ef8dc91c121bb403b858309b9020e06a85ab07ea07bc42b822b06a60d4422488190cb6199c61e82ff0af214044f68a0b093612642978083129a4e6439c82bf0376040a06dc83306f201d46f68daf0076035c7148ca51c4a34cc6c7844917be07bc42b8a7b084e068c621847127e60ca44a689530d0e4f3c47c827508425d3417c91ec81af00ec03a883306f234cc6798daf1b1e112440c8bdf14f637b411c96a51c522e7419497b508e2235c95681a31bbe3724a998adf0b561f5c06b8dd10c4a3764bb981010972036c41f813f00e605540ef96450762444209fc4b909b652444c283c30bc9036e3eb80db03be0ec411340db8fae20cc03980db11825db437094ad2731036e931911d029e036c87540d795be2f7c0f78857084e145409f93f11bb226a4090895d01e22cb201dc07510660de46998cf31b5e363c224881917be07bc6f688570cde109c5b08d15280a031430881b727aa0d2c714856f1bb200ec7128ca503a625344a9895112961bdc472891514164f8c6ef81951b9201e4376901703b20cfc153403b90660de467994051a2a38a42b78dd90cce2d845ef8daf03de37b442b865b0472035c6e8850100763b646ef403b90660de467994051c5208e406b8dd11a2a15bc6ec8f7116c218440628d8f103237b403a866f032a069401d40d781d65b1c6a3806d9da60baa01dc56f1bb2372425c86671b1e06dc5ef8daf03de215c32d84270a0201b4b1081d100760ec406b41d18e7a125418740d79a6633cc6d78d8f0892109c5ef81ef036e4f541a59467047209f410e8a7b06da035c0e88e9501c227020d2c6111b1e20646d7885717be196c3e887d5007733cc11c856f1bb200ec2cd80eb0cba0bac3108540807733cc0828dc90972199c3c2823904fa34cc6d78d8f0892109c5ef81ef036e4f541a5821d14f60db46e885012c4208c40d28b9d1e4a3e9c258946b00763fca118c27d043a519c06b81d100e62704a1a931f092217bc2ea41d185b20d24497934b04623ba40e88e4a85b33bd40e88e5881af07ec06b8ef528d63ba2082c61302090a362cb94a90631095e2cd82d8813720b46218daf14f608e404e809b0576377c38892c71b9228244498dd90f5e0c040b48dd0834720cc1bc8e2919e62f7c6d781ef1bda215c32d8caf286e15bc6ef8b111b9237642d58dd1051a4fc20cacd331b5e363c22480c50cce20cc71485af16c22f7c0f78ded10ae196c65b86131ba204142808e2527ca074c7a988aa820b028488d87112642345a081c6e3282d026e0d18617047202749f48c9080eb20cc1bc809b00ea37b204dc46f10660de46f68103037e2a0467b8dd915be518c5cc864b033e5a9404d88d72d3a22546528dc92a66377c6c7881307ea1bb4a0087d72a15040e1bc807508de501408c82110426192c300889480eb0bcc1bc8885084e38a410f88a314f659e43b48c431b5e) (q (ReplayFast.packedGroup 6 0x136a271c61d086a21244258d212975089e05980930c3a121401d8aa317721f9424d91f1090609d423c905f2aa206fc8568a67066e00fcbaa886d01fe018c35740b38126187445c84653036121401d87e517a62eb45e597451771024e05982270906117c049422781665d4427182270a0614166b68c608a073b4410c850289c72724113d6b5016714141138b4914a65d8c05942278a0a089c5388c311b465d8c22142278a1214141138c5f1c5e370c216885703de001401d8d831d1e138a113c5090a0a089c241846308ca0a0c630422787ea120caa885290a5e119c21d8ed1066e09545208c0b23d2185c61f880b2d0a089a297c1ef18c2306c2168857000a103401d8c268a53305c2338c3a8a1314144e4976516fd141610285051f161422290c3fb2c75142610c847e8a0b08147c5848c85fb10d417e4503913a318a27ec85716762d4caa3840d168d11fe23f8aee852f0a5c5ad44f78dda01de03b835c896f12dc6c144f1aa8a38c222bc1ef2a9a110c1a69545036e115c9eb8e32852f0a5c5bc409793da025a26dc85909b513b603c81d98aea183c228875528f6461c2f188df03b113ae5a38b13183e2dea225c44b1862113c692419383263602271c40d1a95112e22584ea89b7206c66944d9902a210226bcd83113a361a26ad6c316f5134e6e28e331b4a3614aa28b78899f2a5c5798ac92a8a2b42263c055043a5b0a259cc171b8512be22f821a8943110c6d1445788ae36fa24dcbf917ea227c5fd449997f22f4c2158bb8892f26946d1449588ce086a247c48b000912365bf8bf917962f4c5dc959717ed122e2408dc508523612240c42f085a358223fcad715e22b24552959715a111ee6e28d4d0892369219cc33915820cf46a443678c16171219cc33706722bb2139c27504e61a4400e836688d71d34715444592da318a141cc63113a317a049c09317ed08b661f8bc6843708b4141821b160908b61168b7e8887369c44e8da488832fdc33d8bf8887f2ad49a2840b03c90cce698833280db03ac2cd8ac32d8e351cb5b93bb00d9102e00e840a887b119440b44398b224c02219c75d0f6d049e0938432886f00943378a9910422c3430e8ef31f0e4ffc98594e70ec21ebc12b861d090a2f0c15f8435240601b467f4435abf21e7c0ef4433898e419a218d7db1d622e6a211c55d0b490bc642982f0884300fc3388cb51d7e01845aa437b837e5fbc410861d286e213c852837a851b06fc98f8671051a3c1c3e64417837e55dc2479762880706149f380e887ef07bc206885710b238dc50883eba52603a20fdca41038a2a647608d09037e4c7c338861d215a299c2428bc323e200fc04f82bf099208c4508861d035e2c446aa81f30cc61eec3db870303f50f560df92ad215a121419f870f29a6477ca658e8f057e5db440f841d0d760b9434d880f0f661cbc2e5875d1e650f0e009801d034d0ee63c39280876b072c22f85af0ce2185441297a71e3a54dc1f58d1f1846040a1d8c7630eba2ada1d7c4291b690eb62cd80eb12fa236a0e2c595075a17fc0e28c58875b046c98f8c38874b164c21843a39036115cbeb439196b210b45b343839b6610b46fb437981d6105a1b7ce471cba1eca06bc4632af2035cabe4019a66e006218bc65b062d0d76328952e863f15d418f435185121e321a3c27d0a410cfe3808f4c84c309848644323807633d20e9c3f703a50c6609b8df8862700ec1da430f9cda5c9a184c2ab1cd10bfe40f8f1a85b300eca9f42d580764f0215fc03b08890aa601d8440854f217c2a942a5807600a214dc03b13dd069e51d81a680873cdc021428d8386315a130cf3705a9095e2da8b8c846300fc4ba422b874a2332108c6710d7107ee2fc868083a3208ca0841c788c2071a0d1c3bb19e9067e29387448333094c14d418f807611ea0abc7131f35055622882a4827f1804bda8894825f1c74374403b807610e421e8cf2823f18cc3238878822b2174a589418807700ec09f409794525f1a03ac0791d3900ee03a803b1bde04bc03ac379007601d404040939aba317a03dc34716ed01d61bc8daf06f2047c03d80750126110c04b8c431b1e29ec30e8c6d254a377cbb88bc3240656746e48607022a37642ca94ae812f025c03a411f812601d41bc807b088629ec0df861d254a4cec0cf83b1023e08340aa973f0c92192c381881f184a259cb3e407b86f2055c03d977082af0de403a861d012600ec53d815708e605d60df975e82af4cd4a2f83b10746063a03dc07500760de40ab84770346110c03d8d8f1a6618749528bc3168209cc0ba82552c0e47b41498bdf14f6463c90183ad21ba07ec8a0407b838620940cc807a83772f2c6a98c30834725bc6214075834601d45ef41a380ea10dc5d0411588a62154329811481b73c443d9407586f250141bc8d1506f236bc1bc8b6100ea363c0f7844d01b6110c0f7865b084e1f443ff83af1bbe062c8fb89a91366257447782a50612080a06dc0930886363c2268b61036e00ec21394cb194a0fcc0d181191a8e323c6e8898511be30446e4860f00f2036c0ec8615030a17549bb84910c66135c1c141a39b1e206c53d8d3308e627c4086894f01ce28ac0d197c71bb101d61bc865b10aa314c6ef940516c234540c585ab012654dc6e48c53088636bc12b81ef1ba201d448c89a90346069661e8dd8822b) (ReplayFast.packedGroup 6 0x224c38f932b214a0ae21e4cbb917a62c145fc956317950ed611680fe8633047462242fd83da5ae2083cb6f020e2cea13acc89015e164c2b4412f825e20d20a8c15115ca2b9c5764183830624da12ccc7f106e31ea111c6430c7a556ca14421b837a45920ddd42910fd063e30b82fc82ef162c69340119e8e00420a8c3191bfe160c705414989ae3612031c5211b060fb46d140119f16018c0088af117f25d446b140638022018c0a4813b89a62fe2031c01100c6052409d81511b0a36945788a8f1b8a38cc283821918c20f54235856482a300445fc413b829200444e48d851b4a38bc6e2848f1c6604ec94983f1069a50742268507037e120c07489610876185c4a781e3079e33e42dc414980225d9409dc50517f1048636482dc81fb0d9445a87cb1095034e380970c81a30244a6640c382822b3202ac08d2609004600897510436018c09080110c3a2094469941f038653d484a82af2dad00467c580111d1e03f40908011087a018c13a821b29a6120c52c881f0e1e5cc43d9823d06560ad2008c063024203443878011018603f424184670f661d240dd8f6f043a57a402a850716b5034600880c301fa120c23381bb043a032a008c0c30ce203f40908063215a299c609861d271e06fc0c29367007e023424197552b6e111c21d80110e1e0f545398a9114e229ac017d5390a0d0046240865b005e14c429c807d03de215c1a693bd12c225944768203029e04ec069815101a203547d18f9f248e479c885924d1376088c1e482590b4a5f0c24481770a8e004492940c38242018c061821b27fe5dba061c21b01fa12040908063000a120c0c784792aa208ec172833f004a3bcc7c394c30fa234840ef89a7030a07040de81af0b9654ac0138a17018605145768ad1154a2b5c0a48ac8831f018c090891f01fa187424184792aa21f9401288211de648bca6187d12e52281c049818f043230ec6138c3118363174625834d0676161c1c4924d084608c20c7c4810cb62bb45688aa512022b5c564979910ae05244ae8185143644541c441219f1603f4090818f2ea20ed47684403842e13521dac2190505063e592812181fa018c0c784b310ae128426b8ed10906111c9de8961279e25144d68a29076a10ec2638857037e4ab42018a8d1c6238041d18e170242108407486172972078c046809927d9108632d81910fba53a2201c7d907e24a4c20190c6876b0ed410d418f81fa063c210849509051086bb2847f004a406cbb28093076b08640c9c48118be30ec6138c310fb20fc440c929303de215c9de834d27aa03a44b081b30c2e2514c0381e2831f03f4241846708fe0cbc0c988a3185503f652080fd00c610e4210870f2996063c0e5845f2a6e2ccc1da97a7268a31dc00b86de831f018c07e842129961f44387833f0872063c45a8a4b17f62ee45e9849917960f541a6844d10362c1468783ef129a4a344a18463073208a4bb64439831e03f403184210e1e126421c8b7f17a607c45fd845310aa2ee43878bcb10360d3420f93cf145254ea21cd41f043510864e4818f9f165d9407e96b500c612349ff821a81fb126c07e818f08c610820c7c49b0436018c07e8465117240ac0c7848c81fb126c07e8461084103f624d80fd08ce108645c844081fb126c5bf844100c6208477c8aa3175a2f4c07e81f1089e2f2c5fa8be903725d3419d8587147a23cc47b8bed279e27ec6ce8a4b10ae3bcc7c3922f0dc21c045b987492a1e1eb43f6886f21822ee2205cd1f01d10fce42482850f3e03fa1ebc3d7004a406a1d0cb2b1e7d02ce41186192e15024e2258c3b089634b422a8d8a80c7024c03184af0905024e03195f500c657ac059806301263e2c092821d0377133c56b412596f22d6c5a381ef07da13f474784ea81973f545ba40938166024c0318b0517a62a8c5fc8bfb07e612147c5842709062ee4ab184db01d22dfc2d786150ce23a3c21d93e5284502ce0498063092a22e2049c0632bd6018c04989c92d9212cc7688f8b098e38ccaa28d8481275d9410d80638126018c0598b330e4902ce0318093090a109c01d8835037e42b4533938f030a4d9c01f8b91193232745298cbf155a330464583a103de215c2b2865b089a4ef4283829112ca1d544768cb1040610e40a7813b0816049488540638126187403181c3266a517c41293b12f3a032cb6b4063812602cc0318485084e00ec6d28a8f1b0a37141f681ef03760bcc21e8565067338cc26d8c608377369401d8d851b8a109c30e8d4d04aa103442c8e330fca3a7a031c0b301261214213803b00c610f427187e50906111c23181bb067208646138c3b18c60fb4a0e834d248e46ac4b0827f30190ce65528ad715e6140c5644275805e08641138c6280c7121401d80930c3a153427187e500c634945688d590a620cdc8f886af09060e2413a847901fe06fc533870d10861082031c093090a00ec2a687e509c6187419c91f1090632cc13a905f08f203fc12a81bf215a299c01f975500c614fc19b91f910d647d229fc53f15ad0ce601d833900ba0954241955118160fb403ec07d1b01153605984850076024c30e940f271e606c45a95e70a9a14be2978c308a9b354c10c853f95825d1456445399b82227c6e345319b42227c6d34227913e3172059c0b3044e1214213803b1d1e2ee4284cbcb17f62f4c5bf850387da))) (q (ReplayFast.packedGroup 6 0x2eb422d88250906064c3368595032a2fac0fd83df0206294407441fb8022035c02e8485024e2094a9b80fb07e601ec422816b1d3a0a6c0b7416ba0c607c46908a332c0202ac00b816b268a03e4553838904120bd4a1f4195802201742ca80eb2d5a12ac593419397d22dfc5d6805d00222fb40e38beb025f03acb568d471ef23012093c0fb0022017454c81271b0a2ee45a38d1b191635640978d8710aa27c44a78a2b042e0e8c61381c51af104be09380fb17725d941a7412781f6049c5918b911932085c60497651982551464e412781f62a640938bf916f204ec54c835e824f03ec008805d01ae049cbb281c5090610ec1b783f30e1a0654097865b0326362c5a98d991b4e365c6cd81ef10ae34740c484ec8327017406b83f30e1a2a6412a83ed024a062489e82ef26ce5804ba28c65211104be5e98bcb17f62fb45f48beb10ae296a093c0fb1532049c2428427065e04465e98bcb02222dfc26d8bfa824f03ec06b8a99161a205c410981908160cbc0938111116a01ea093cbad17222ee45e99745179504461fc83ed15f903ee008805d01ae03ec0fd8b2081f7017400897650d7e10da06bca9901ae04440938e8f0f7a3a3c07d811c824f035c08880fb00222a64760848308ba122c41a80630292128425983391532122c25984a10292120c22381932b2e136c718411181ae2a640938111025e2de4113821707c63182113ca99027504be088812701ae04bc1f1811c825f044409380d71532047410284830876052426a84a1025e13c4259412f9532122ca3784570a51047620182828223049c06b801100ba2a640878483088e04747178a8f1b0a35347198cbf1c060fec40a86ed2bba388c57d976f038637145088859022201b470c947b1c1d0476008812701ae120c223810f00ba2a6432d812f2ea2070c24584b3050605246a2806d03de215c08e8a8d1c02383471881c71c2e16540888a11101603a451785ab0fba10840c88493135226cc975903711de145c10141c78aea51ec3aa85e32ad904460108595022233fa08ec01100ba049c241812f153201b40968149021e22743ec83fb1c22381408e83e1038e202c07484ad2195071e0e180110b5e185cb0695ad294a35ca097c011024e035c2418a99025e342421d81bf09164c7c2598149025a0fdc250412faede049e06b8a992eca071c41a8127069e0a5c1978548824f01740e38a992eca035c41a806309160dbc0938e2f1b0a35346d28dc518c2400caca80f9153d049e008805d15325d9406b81c7106a018c087836f023a024c245819303da21a40938d831a96370c2068da2824f21ac3ec8d1b1696484a08ec07b2a0210d466580fe81f70f5c02e40d795322fe45fb80d72d6a566206bca99091a032e54c9765139101ee90a926304fe0a2414591c921623484967405d9e8e01ec07d80cb18c22fe4715805d042e3f52065c0fb00f6017406b80cb023a085c113411d80f6035c02e80fb0889017603d88a100ba004403ed6c1038601f207dd75100b901f699a97ef104a070c2a896d711a5017603d84850076017403e8e3317f236147158da51b8a141c241874d087501f6008805d00f6121401d842701ae120c450807d0a6214e4223843b069a07bc42b9799081a25841488945129e4d3406583ef0312343c86388130815035e03d849a80bb01ec242803b084e004406b8e3318c22fe409d8a8f1b0a38ac6d28dc50a0e136c3a6874b07da228402e8e1905220474093809d2fde06f4b6740d780f6121401d807d090a00ec03d849b14be109c45085310a720d340f788570906107c23c896112ca25144a788ed01ae032caa28d7681af196c008809b298e02740c294bb0406102c067839d0afa08a474d409b8fca20d427183ed2356491c13f83ce80f7121401d8b2500f6121401d80110136119cad0881706c603ec5478d851b4a37147179293081203a406b847a81f70044ad08363149a2f3c5ea8bbd17fe10242248bb11d82035c584830d01d1026e03d8485007600946308bf91b0a36946e2821716f23e042418d4d01f6026ca6140fb890a371401d8d851b4a2fe4630821716f20d347158427002238bc08783f12b2a400c09782f908b2531a04dc09b0fca20d4c0c97448137208477c803b004a530c21e8011298e02747798f87083a0f5203dc48500762c9417584850076009403d8821102e10f4aba844701f63be420b834f0816026c213865b0d06215c9de896112c625744a289ad1342286c4398423031219f2211c01116262dd45b48b3b10221cec2108b6f16da2be4074441790423be40129575298610f45e98b7f07922eb45e58bf514962fa40dc80e9147a185417f8bed2f66213a205c7d10fba102a07dc485007601ec01288212aea10f41758427106a03ec197c68303de0cbc29740fb97a62dfc5d68bcb1772215c0f8840c80f70bacbb2844101f601ea197c21709f90bae242803b004a0044197843d298618749178ef31f0e4e3c5e186d514ba077c0f385ff037a0b0c1ea936f09c63e1427a859305d602bc90143d58c3a079c0de81df178600ec389919305ca08ecb31816f02ca06bc2cf850d02690cbe00884850076109c22084831f025ad432d8417088e3e0c24b832f096e064c1a681ef10ae5e64acb840d12ca32f447694c716720f5200fc01f07850f56008810f0076009404e857d2976) (q (ReplayFast.packedGroup 6 0x223206bc1c3105e1a449db83e92bae4fa2065c09d2ee1031e063927d25061e2c94240c7818e1e6c3c89288818f0ee493f40af9ee61e5c3d192f881371e4c3d492f681271e543d092f880f71fdc469406d833a2ff202ed5c7063500465208010805f00ec11c9155020a4232008c07b0022017454c802f1b0a01b4bb281c51b0e3a3c2418d7910aa346c223845f0292356440d8ba323be35c42cd97ea80db00bc5dc8a9900f601b40a480c7069d01b60178bb901360d3a017c01100ba2a640178bf900da3184bb281c51d1e120c7198e191b8a353422f87550a0e3692036ca99005e2fe403d806d018e18ea036c0af005e004402e8a99012638cc5fc81ed00f638bc6e2848b10b2114c10b8b79021e40cc03684831c06185c707845d01d235344b481c7019e03ec70c40af805e2a640498bf900f63694057813b018f017494b8010815f06e454c8e331c5e0fc49e88dc481272a640178bf9013618ea017c07b0022017454c802f2eca071405780930e1e0cfc24297511d1e031a049c02f2ea2024c0e7802f2eca2a6406580fd085e3a3c6e38e311a8a2d3422b4093805e017400881c52eca01ec049934d09065d447478b0516a62dec5b78b5b01ae417a049c02f01265d4407ec02f00ba00440e297651532032c74784b3113a35142508e1701af1d54283409380ba004401781c5015e5d9454c8bfb1b8e2dec718975115f60fac221402f80f6004402e8a9901ae00bc07e870f299652643e880930cd221540818f1d0c2a03a42d586531f6e06344d489b3135a23bc5108107085e085c43989b503de0c5c8ef82030b361474626410791e201740088b7f17a606d422981f1206e082427f80f92f3a15ac5308bac8207040c262868282072dfc5e9849917960fbc26d40938126035c4d840fd812600bc06b89a3023a22745fb4093805e035c03d801100ba2a641eb8f2b2d6a024c07e94cb0ff603a41e4821707361a0a07ec48d085e085c3418c5f1862215c0f783fd036e1512017c0d700f6004402e8b0516262d6c42b80fd16f6135438794cb0206185478e802f16a5040e3e88b5b10ae2c140f6866b0cb610bc13e8785026e2dc40d585ab0322040ca8c8b69084226a44d989ad12e623bc510820310e6147460791de82072d6c5a988b5069a0e3c8a293472b6903f65828b5b1626017454c83d72d6a00940498b53052e530c9de876712ca041c47c82fc81af01ec008805d298e027404d818529763404a69810f01ae109c07e889d1c1a380462f8bf7151a370c24181031c42185c8f781a120662f0cb558478820707b432c8919060226cc70b88ef0b2a35bc10140fd81ae109c008805d00f60274a5d94d3021e340404d8bfb1c62371c6318e111c0a07bcacb8da72066185c07489690602033c70d80fb8b2a5ada06bc05d00f6004404e94bb29a6026c54c848f1391031ebb682df05ca477c3d987830e5e2efc0b0871f1e95026e02e807b00220274a5d94d31a02531c54c866f2eca3e0435f96b5004a12144498d0d166e33e4baa93891016172c2e4819b17865b3cb0a80c680f701ec747809b0206026c03d8e8f137e01ecbce80d700f610f4747809b090a109c08884450d06131406b807b087a2a6404d812516a5026e02e80d700f63a3c008843d15321874271806d2f3a47c45e1883504f20fcc386812f015e026c6bc8d591b0e35c461381271ae9026e008805d01ae01ec0978e8f15325e7441a861d178647c413c83f301fa01b4271843d01f605ac04d8da5022e30c204dc0d700f6004402e84e300da18748f88bc32f3a09e47478a99106a0fcc242812f087a03f407d816b084e14242418447283a0d344b0894f0135045e057805d0e1a1c0c7478011153220d46cb8d991b360c042ba811682d702bc02e870d1d1e2a64bce88351b1630ec6dc8dbb1b7a049e0dc881b024d04be2ca8b3c824f017438180110aea14ac08bd19101d21ebc17f869b059e0cca07dcdc70a22369a03dc0fb024e5d4403d8103984e08dc5dc407b824e5d4407d89bf01f62a6403d87bd17f101ee07d801100ba035c09396b50326111432d868310ae07bc412840b2a6e120c08b818907f2085c6258079025e19b42ca8195189a01ec1ef8103035603a418a849322c501ee1fc801100ba035c0938a99091e2094a9b80fb20c60fcc03d884502d605bc1728e9c82d70fe40c48d2114665804c0488d4825f312c60d805d002231440ec812f1899045e008805d01ae049cb5a8193090603ec22d8445085e1a0c42b81ef104a102ca9b8b1303f619b42ca819502d6045c1ec83df02062dc40d583151b560644782914d22fa2f84150884522f1045e02e80d7032a00442ca866d01f62924093882507e61c0c37c81b10eea05b40b7811701ce480c3db891106c2523a0d8c0d700ba0fcc093953701f6582c0d98615108a2dc40d58dab036106ce06b805d07e634840939063104a54dc07d93b1146658040558017268a0e24149828723120dcc895416b8b2a19b459d8a49104a05ac1ef810316e206ac18a8dab0322458a0b5c5950cda209483183f300f621140b5877502da05bc07387b7143e159a0b5d063146605ac05581b3002e275a0fdcb6916262cec02e801116de071c0978b6c8327035c093882508162f4c42b801100ba035c07d8b05024e54dc5f4807916fe06d45e981f107f25ad45fd8a990932) (ReplayFast.packedGroup 6 0x4bea08bd5f90f3e0792054c0a9024a345430e81252ee240cc2318159055102a6054803b024a3454bb8861d00aa531cbf7809d2066533c0ab81bd05ca08ec20e81af004e045c0b7850d081a167a0abd2ad014606f41618f56815304940548d150076055c422933b212a086a054c12508f602a4a639770815311ec389803b024a107405484972c360aa2054c47b024a0aa41ef870f0e02210c422870b007604943fb887710ea02a44a38495087a5bec23a81f72ee20c042474497847634840d78179134d1256337931d29850f7e421803b024a345431c85f10bea4cec11889a684af00ec12b4301892e124c167809d0c3a125498e81bd07be0c040b94497a05a1e847d8449589264c74463850f0662210c47d4493a05e1e847d943df918e0ab4198430185ca546c19741598c3a00ec18083df23e20562247c1251a2a464cbb8448d8c2e5fdc997937689170f641394489a1a20dd486a4485a10a0a8483f44418ce21102116c0ff045a072c6b94481824a5dc21cad07f20ee0e5485843d18b02372214ec3d10532512c83f429985320a8c14e919c83e30eec0f8447f81fe329223ec66d2d2111ee0928d1485470a8c14c4479a51e47041bf92ca88d7363c6d7845f17be2d84aa28dee88cb119c23281fa88cf2b7c2c2843c88cb10f46e896ed1bb215fc56f41a3834609fa182c46510ba5a7217bc8250c3a54dc1f5973f2c9247c43448861059e1d7c28783051cf61edc12bc257268a0bda232d6791c5105660ac827a88c71c3c58b44618336009a206c61d013a269c02a845d037a0ee4206445f8076116e0928d6887230e4457f4459800a10b65ef8daf085a37b2084c085024a0424bc0429b8b5a0a6a225c6a91401042604281252ef62f7c0848fe1074104260928085087a37bc5ef977b0cc200ec6b48daf01d6114c6ec874b0a0e363c0e5828d104a0c4422584450efe042451a86492ac1112e0d58a270fee1854bee8127108d11168c187a122a1031e0af820c815f0e6c106409b818e026c3ce80ae874303f400243198d1e142c18c4085810a116a153c3e509990216042865d07564d9422583ab010a19749b280eb02324eec01d80b5170203ac05a83ab0b361cc43da96170889021608c82a7010a0eac075850b277600ec5c080b4854f0e3415342d38dfa5952153c59b0f76348422c40e38ce20b4c01380e3009e14f2137c825054e0fa4137827e82af4d9c55a88d28183028c38997ab02ae21242c580c0843f0e8410f445d966e087a017c02f043d10de21b821e810b021410f42f185e2087a1bcc379043d0eb61d6821e88b7351c10f44599a02087a189c313043d1036206821e82d305a410f42e985d2087a22bcb8b043d11565a0821e88a75b2c10f444f8c5a087a131c263043d112eb6d821e888b5a5410f432f865e087a221cf1f043d09c6138821e847708ec10f42438486087a172c2e5043d0b86170821e85c70b8c10f40ed81da087a16fc2df043d0b3e167821e859b0b3410f40e581ca087a11ec23d043d0386070821e81cf039c10f44418396515a075c0eb043d10f60928de888771b4c45f4255919e09520c9c193232a46641ba919688730bbcb0042238e6209fa093c1270445060e09381828377049c0dd4105824e041221bc1272f110ec609383b0875b049c1d642c7824e0b1a103c127040d02a609380a88847049c53f4421824e244220fc12716e5105e0938c96881b049cb67440b824e2bea204c1272fd9100e0938c2887ef049c5df40e3824e038a1f9c127156d0fb6093897e87d7049c4bc43e5824e4e7a1f1c12708f9048e093812287bf049c39443d7824e1f3a194c12706510f5609389de834f049c0d343c9824e2f321e1c12713810ee609394c0876b049cb4143a3824e34ba1cdc12728e90e3e093927686e7049c663436f824e5cc21b0c12707c90d7e0938e34869f049cb7e433f824e59ba19cc127288d0cce09384bc865f049c9014323824e287a18dc1271f390c66093949a862f049cb0a410d824e043218ac1272f9d0c36093950e8603049ca6b42ff824e50a2175c12726b10afe0938a188537049c9ed4297824e41ea148c12727910a3e093938c8507049c4fc427f824e1a6a013c127004d09ae18e827684ab350c3d9423f87da0fec6c8423995520fb41fc8b4e8023087c008823e846b08d4b5d8c48846f37246ec857b1bd105ae0b582a8844f09f41da4209990e32a20fdd71d15bd07c60ec8f27200a0dfc7e641d983b223f47a241d986e20e2c7f441b58c3a21320d9c1b321d60dfc87141b386e20e2c87241b19f6a50e477b419d9a3e5cfc0d541958bd217e44254193832648dc1b8923083270e2c1bf9228831b46cc8ee8375238105d6410882508e505b6338864c82d7004415f4149824e54c2043c08703be04ee093801b078504be0ba812794f60496008821e823b009463441178632059204dc09b015d04461478f92821f20744e941079ad20fec6524037948a035c42e865f0b5e185c567882d0cde33f49ba83e5263a1db401b8257192900de42e865f105a4dd452285af0c2e035caea803707ca19bc0838323038655045f041078cbe21fa082c85d27d65d2cb3d81150eb60f92081c7890f1e4b9a07ecd6901f710a46d740d7905e070c30b93b70cbe16bc06b86dd0db209ac369818f2c8e03ec426866f025903ee33787f70f66))))) (q (q (q (ReplayFast.packedGroup 6 0x179c03880410c8616bc2da85f3016a22040a480a3013e023c1278027059a2a840cf8b031bc5067e7898eb30402407a0a4c0711a42191409285f10bce13cc02085f50292345410681612b5d052601480b50c8a04942f380711a4201042da85f5098605248104071824a06cc01484cb033e0b7c0008071033e0b7c22f81b323c6179c2f884f90d6e16cc2d7880d0dfe1c4c73d824f002606ec11c91e3059506ee2da85b306d200c4831832b1805067e2f385f109f21adc2d985af0c6206ec0d9802923c616bc0cf82a3176a2cfc6b3818b03fe3a020ddd729101a1bfc0dd42a385463c4c1c2900485470e1c1c98efc833f16bc75c8fd10545030e2d78ef71f5a3a340d88fc9072608045db4071824a117c2d985b505520da4433807101860b24393819e859716bc2f58efc85933a0475983811d21030e786906107023f92038d0451e0a0e047ed406d8f5e1bec73d40298052049402382af0be2179c16584f909ea2e9c38886b7055a1c4c172806d02be0384038406dab9e16bc2d9880d0592190c318888123c6030c3d0806d1be636048b68e1e818716bc8308edf018639d2165c5f10bce348427981630596028ca0242cb8be2179c69084f302c60abc02380f1238e547a164c6430c6222042d78ef71f5a3f04bf081b11f920e4c6bf42af8c8218c41578542836b06d471442af8b6a10dcbc58113824a038e32286430c8217d431894051a2a166498f820d0226038a151c0e916bd06ce025975480cf019c0d990d2852746ac791800285170f6c418427d874e575a038c5f50be216d4038426f9232265c296425189464dcc89784a50fde142c13f424ba63e16b41e14095812a0432120c2a3090908ce344831884470494598421b8b360de2104c4831949079e42e83392baa1f2466d41d984fa35ca0ebc28b0de103ce19280f2815b209c0564193944a5f1a0acd4b30b85050e16987828257050c09585b0827b372c5d44139acb60e441ff838317c504ae1258b6480e301c401341179eda3dd44388f588207190c3208103076e4042007c00f1539002e9b08ab906aa0d5c005867f059501a605d8069004d04467208e430c99040e82a90530c9901ae366822280c30fc46c7403397560482007c36d068e0822001c003236e1abc3d083770066019c17181930d5e255c3468003237646dc353836d001e46d4030827d050e0a7c8c4907d0da63954673818d05e601ac0ad834480d71c9c495892d26c2272c81d8741163243f2030c37705c6064c35791bb236e1a9c035918900c20bec17c91b921fa1a4c827871f031a0abc1de907d02b6075c1a4892f125a25644e586d7080d01ae17a806198e6040a007d1b70e4e1a9c150883b001e46e4030918905ea04443628e3e80c31b848db8061026e01ac09c90fc80d7057415d904e80c31b848db80610dea132c08189e526c240ec87e80bb065a413c03483170e3e01ac09582bb1af608c41f09462820746dc092930f10ce0aa2030c72713b2276c9b089cb20761d0487e851528b5003e15087270d4e0bec00789d913b6271c9b089cb126640ec3a0834321fa145409b945a8067033c0b98003236e46ec357803300c246e408191b5027a22f4499814f022d04f639191bb0d4e1a343a082410a2a148c8d88d030319045e1a4834504fa0a1c18391892f0643f2081c00f138e24cc1508a4e80c300cc0018061237646d441d86af05421cc4092868d06da21246548df105760ad43dd832706420b7487e83cd027a027457040618066000c8db91bb10d620e421e87af031a148c08589eb138a229a019c6af00061e848db4003a4e6000c3d086ae8007000c033927306e20e2c92a814f0d560a4c019946a80070ddc09282a907160dc41bb92730d5e0b8c0c982930006018439386ab10ce1e8439f40618d5627944f49361269640ecb2091172c3e429a001c37724e60b8c0c987270d5e0a4c4ab868d0d5604941b8838b03b2145415488670cc248444f289e926c24d2c81d92fd0466590488b8003254e429c90280610592094429a92a9062e0bd495787a30c9a481c98e885f209e1b6421e8b3504fd019e0d9848880af1acc487402d80fa00b4033868500ad019e01680a9007610d409282a90fea21d443b87f700fa22d430e845f2c9253242f985f9218a0f9423a81f7128e4c743268eed2ee21cd413187b1020610f202bc02d015200ec21a8125055221d443b87f700fa22d430e845f1086015c23886c102b205bc0ed89472ee24f7c0ab8067022d055e7978fd906e23fc208bc1db0c3a08c40e8864d09920a5c31085630a1d015e01680a9007610d409282a90fea21dc3fb87e900fa22d430e845f062a11d40fb815902de076c4a3821b059e0fac0ab402d815200ec21a8125055221d443b87f700fa22d430e81cf08be52ec0cb81e703be59242fd81bd0382251c6a195db0c9a09bc18a847503ee5dc409b8057022e00b477691a12106475c1a8918e84df18840b9421b862a11d40fb8117066100b622f837123fe428c92592a3050e00b202bd1bf257e42ac92c920b005b015c016416f89760df20accfd71fde0dc4796415784fe10f4249955a822f1fd43f486cd12ce0a5c21e8493263901f630e80a9007604940e1811705521fa43fb88750fea507c09282a90386209401d93352bae25c4481947f07ce300c18e826f06565c6c0b982f700fa) (q (ReplayFast.packedGroup 6 0xb84a2880011cfe326c80f84131fd100e61578029007600241d983a7071a00ac0058053024a016c170800119560494150829f1bae00e40238fdb1fc6397c28f84ef1fbd00e680680391cca147c277900e80b7375c65582a1053e016c75090391cd613bc06f405b8a3e149c7528ea709de3902029c1251fd63fd48028fcd10e2011c00082e11d2e149c6eb4047824a01062098db4805700a400483b30076190c3188880801700a41c6812500120e9c1d985af0be617d4015803107d2002c000831d20c23f047fe804128a239fc150829f20a6301c73a4041801600047e0802900123ff41d990610be617d41d3802b07d20e3409285af096a41740208e7f054210ec8294041801600047e0802900123ff41d3802b006217cc2fa83e9063a0e3409283b30bce213437f978304ba3b7c73a8307053e31f2005cffd005200241d3803b00560ecc1b6800b202900e680f85af0be6179c42680392021002e1de804b00163f9201cc2a11cfd002e09285af0b6a104c6da8dad001625540d481cf080a1f5c830402b80520f1c1c6812500120e9c1d9803b0b5e00ac000901520c23f047fe8fe508260efc0298d7d1b6a362481690530dfe0f0473d9819022d00ae01483c7071a049400483a700963f047fe8fe5005614947b6402b8b6616d42f885e704e2397461f84f8802337dc73f83f51b250026014800900763eb40148125002217d4015931b00120ea401c81bb00023ea47d0951d08262d6201cc5f500564c6c00482af1f523bdc7da8fc11d1a54742938201160100ae004802900760abc0928fad005600040dd8ef71f6a3f0474682010a4e2f62015c4cb005200ec00880091f5a0ea41b685a9044a00acaac8fa91dee38f47da8fa11f823b0c0b88039090e104c35480b92ef2247449c9355115e27441ad849f093a017c02d83c50f8216f42dd85192c4207e401a402b899600ac7488e81082607f401ac12517a100ae092802b1e0a3f6c1008034805700ec092802b03663f9401ac41317a100ae01a86a90a4e26043144009805200441d4803b06da132c2da8041001200040239559071a022c01584ef00da3c048068ecd202a403c01c86a92076147ca8b891c80db00a4000812507520abc03684131fb63f947638fdf0a3e051c56d406d80520e3409286430c8216cc64d8ad5067a0cdc6d88d2b069e38e439b402b824a5564015806d1e163bf477d841300a501b6aac819f00d23f6c7f18fe51ea21a8c393879d03ad01a609285f10be617d42f3841300d23b6c0298eca80d3104c0929549123a24e448689d100d2014c0d68f5480d33fe41e08f6880a70a8464d402ba0223fac76690150f3a0a8417c802a808f00a401d80b500130104014800900221aec0dd8e9700de3a047558ea1007200a426585b30be2179c354838d008e13cc752806b0a3e3abc24e897b1829011e09284ef1d4e0a840fe8b88808300a400486450c8619042fa8631263601040dd8e971d02044414f81d5008d01060148041007639947f5829f1fa217d498d8047824a0e3458e40418c8619140148011075200042fa931b00121904318838d00823a4474b8e810222104c14f81d516350106014800104860e340928011075217d498d85e70be213d427c86bb055e16d42f9806d0082011c05d8069004e1084029807101d20a7c0618b1d03aa3c32074c1251eaa3f3414484131935030e14f812b194e316c3fc873b028101c672f8e751cc2394420982f5050e0f044e640478bea4c6c09286450bea4082020c1250c8a17d40af9020802300447e48029071a049478985f5008239f498d9005053e075458e40418022411402081bb00023f2483086a91e2600e426595591dce0be481d891d26c24d54495849d0a3e4144277905b0f3a40141508340802300a400881b1024a00ec7d686430b5e18c44408fc110e23792008c04103760004023802900760abc321863100e24034092838d078e220481e86a710e2030c0088141261e27949b0903b01d23b520a0cae3067a32aa074c5b52ab201a473582a31ec101c602080290076132c32285af0bea05047808eb9126a25dc9b080710442058c0af91e3041a03a468a42218b6a17c42f3808b09e901c6014803b0b5e17c42f38ae900e213d48079559028e3b32038c5af15d206ec0008029007616bc2f885e7024a0e341e3901500e240ec0368ecd2ab213e20a0c6ad008206ec0008047005200ec15786430c6204941c683c70186220411085bf10e21c9c00881412ab23adc81d8923117a112c39f851f0f3a3c242778f0a828316d47248ae302823adc0348eef05470a246554011844216d42f885e7011613e427a806d002106ee1578fbe833f471c18440c3824a16bc6ef408b81160cba038cca3067a3782037c03b00dd0106014803b055e190c2d7863111020494061819f036606ec6f280410c8618c401d88810b5e01c46f241bb8b5e03344388eb91c0d06ce755901504023c32061c029055e00ec3218631110216bc0618e0717e6033475580091f8103360668527208a21c480640cd9d3221c475940c38052030c02080710051030e7598071801206c2020ce810b7e3a82014c02900e201042f885e71a4213cc06182df019a06cc8e38148819b191432085b501160584066802682930494a0240c3824a01c4061879f01460284a0240c3805206cc31880c3024a) (ReplayFast.packedGroup 6 0x1964334887b084e36bc0f788590406239c4758973135a016a03ecb61031616dc03d8dd10f0a5e040368dc91c1209bc3d087991fc206ac8a79325229901ee045845f00761e14bc08def0092310c03685cf0c9601ec5b0846b06222eac699874d276218540d5821d15be114c3bf844480f7173c42f8daf08be00ec4698d8f00130d94283834d001101c63c2978100da01ec038823708a607ea03dc04918861e14bc08dd10b02119c2bb8dc91bb2047c9c2404980921e14bc0806d1bde377c32f807d1bb21d2c6db873300f602e46b4408f8cbe586c3529605104a11aa03ecdb70cda01b43c297810092377cb0d93a1009a066c03e84a5097e030410c8adf2752164c40482750772009c3bd81c10ee20a9a03ec7852f0201246ef806d00fa0814229977080fb197cb0d87f719be1232024c7852f0201b410b80911ba237bc5b080bb0fa21fe46b4819100fa37640248dc90b0224644d4895d0186023c6c740c39b921f44a0f86e1161e0d72024c66d1ad2064425f80490386209499a97c90462065a024c6550b6e373c6c78049043223cc56f86f7013e171c24883a480fb1e14bc0806d01761fe46b4821716c237bc102874b00fa02e605c8d8e80fb01b43c297810ff235a403e80fb000902ee10b8b611bde02446e887852f0201b405d85d9019a37643a5857726e2030c4ce40cd842e2d8405d86071b92024403688d31b1e373c3c297810b6e37bc02488f301874f3c0614049840a0bf4bb880f9013e164c4f083a50092059a05dcdef042e2d8403687852f0202ec4d4895d0187234c6c78443011e35a205dc7852f0202ec22f887a817701b40488dd1042e2d846f788d31b1e19540c889190b8608646e4849115be027c1d28dd90e9602e62838dae81231e14bc0806d0172085c1028def16c202446c7861d283e1fd40e1812700fa4322048c7f91ad202440c887d10caa08144d485c50b8e181c2488dc9089e5dc205cc7852f02085c32a81ed040a01b4045842708be06446f78b6111a6373c6c781b910365dc405c8203019e02ec4d480710b5619ac3c28dc90c0e170c2488bb3046e376425c874b131e267c515854f0c4e222a05dc08b08be085c5b0806d11a6363c0488dee817337bc03688d31b1e022c22f88e701232574047d41d1b5d022e3c2821480e302cc4248709079101be18886c280db1e14bbd4069863e1e24861405fa486424c268924480b7146467640539ba203bc56f404f81de3742023c28f26fa0a4444940418c32211c26082ea80730fd46c74031847e32a41f88c928057377caf68bde805334844274011885610bc5e8400d824a2b7a005c7310f6500263ca878924a1000600085a702a20534006814b1d49000600481250b5e52f407180090b5e0004b0b81968003002400085af297a16d421b8125008e1b2a000c0090022049400088670b5e52f432085f30c62179c1ac85412e22139c00595f90051004609280110002219c00485af297a1af42d985f3071a203c558802b057213940cb8de31f92418480290510f461c44123402b8c8216d431884e7012210dc2a04011824a16bc00494bd0be2179c15682ab09f6165c0008867009e17cc01591e32eaa0ecc0da40018b6a16bc000803b0012013c0d794bd05ca190431880310a81002e2fa85e703c200e400440018b5e0024a5e86bd0b6617d400580012c2e0494020880f100e0ecc0084041801216bca5e8643219100060058009009e16bca5e86410b6a17c42f985e7008213ec02981250a965564170843701ca000403280d1011e595cafc862b06da1fe4163812b1fd63bf47e680691f51014e2f3800b001216bc35e85b30be6213c4034047811e038a020c00b0b5e0024a5e84e70bea01041d9931b0225010600485b505860024018c1250b5e52f427385f52636038a008cc0d01c5002e2d78009297a190c32085f30c62179c005884d1102049400886cb2e2238a2008c0110016190c3188881024a16bc00494bd0c8216d427385412ab210dc824808f00621eec6f940318c8618c444085f30bce2134803813916d5002e00485e7001616cc00885af2c2e09f4a188030807316bc018c113297900ae2d7800901c652f2008c5b50b660dac005c5af001252f43218865024a002c32085f30bea18c42f3802b002200c41f48039016a0d64c119711063a21346339753107653da01cc5f30bea0fa409285b501d610dc0e6826d1a722b8c19b8caa805716bc00494bd0c8621940928feb1f9a01047fe90050b5e0024a5e86410be618c42f383592e2221349968ff8802316bc00494bd0c86219409286410be618c42f3801106b25c44014c84d1c5100462d78009297a190c4328125001614dc17080eb000200445718db50826056c7ef40118b5e0024a5e85370c862194092800b0be6407c7e99015201e0dd43d18df308b651441c6801080173ea409286430c6222040048fad1f42002c020835880173f242f985e7109a3ef441d8df680130abc014803b00120ecc1d381250056002c01c8fb51f5a3e84bf08dd70a4e3a34020c2e10082000201cc2af005200ec00483b3074e00ac0058053078e19142d986310072011c150829f050e040c08b86d304fe017c12e805b059e39ea02fc3031cf9016e369868504ba0cac0184047807200ac0058029071a049400483a7076600ec15785af0be6328439d80cd194e))) (q (ReplayFast.packedGroup 6 0x5ac43a86450c7e21dc0388a2302e6192401d817b0586150c0f58185024a117c2138bdf2ef637446d78deb0cb237bc42c881500ae1bf43888dc900b6035400681c91bb210c46ef8361059e2b1c699405b824a0af4101896911ce377c4ae836102aa0b3c699405782d600cc03a88750c8a18fc43b8071144604946f58bdf1bde2054324803b02f60b0c2a18dd10cb25dec0b986b30fa206143708ca5020e016c9ee81cb1bbe1fbc2e4806b1216015c3db827f19c616741678dd915be34cc3aa80d521d1029ea0d8b430b5e203203ac033156a049422f817300ea17a433885fb0cde17e431c80a71d060fa41f38ca5063a0762053c66f0ce217dc23a815680eb05ac43a88770d6600ec05380ad00ea26f4b7b864c80eb04945ef87d10066061422f8deb00ea018402d407582d6049401d80330c4237ac39a977b10ea2ad435980d10da61bec52a86fd01ae10e46e48ca5020e01d45b040d187da0d840e1897107d20f9c132826a815b1acc2f986cf153607a41ea40a790ea21dc359808d0be607a4148408da6ea01ec03586210159010e0d08460806705ac092803300865cb46ef81251bd604945ef845f0fb600cc021885d10f2193c4338125032244e46d7845f0fb606448c286ab22d20fec78a8609084e07bc4b49637120e22f404687a122a50236085873f10b601f2021c45f00660494213977b01022f7c6d781ef00861c1c37e82ff0b9e21e46e8865f1bbe0234a638adf01aa03a2046c45f16c2103c6f540438066117c092977b010236bc5ef868d069600ec65280a7280a2d84007808d031223548a38ddf052a175c021960b0729029e22f8033024a02045ef8daf0d1a0d2c2e9808f9bbe023622f803b1bd6041c12440338d6600ec04693830f9221dc43a8365006619bc85281a32ced00ce092808d0d6600ec3e48365101a4fa468a808d1f561acc01d938310ee1f241b2880d07760da40bf8017004221d43388033045605cc04780a70c265bc42e8955b094e356c66b87b705160842053c71b0e3a1b344fe853301a603c2047c08d0d6600ec9c188770f920d947d58671101a0eec1b4817f27d20084019817310ea08ac00b801d011e174430980ed01a2029a076c03b0f920da40bf83651f560acc1ec820e811f14d4a36960b09d20f74159408d8fa2049422f86e10712023c0408bdf10ee21d46d781ef01c602346ef845f0076109c6f58def102a25a4aee814f15be531c08340e3824a5dec5ef845f280a34546f581c51bde2d8440a8dd92a8a0ff43088d8f09b25f9450581931a6502362d781251a82185c071867128ce06fc03892f32ab60794013808d1c39038e22f93e903ee11d40b7408f88be0e2489b87a1087a05ac43b803b004a19bc359832901c605cc07687b70ed21d6c20c808e81db038c0b986b300760ca40b58877004a19bc09287af112635442f68601104e0a44038880d059e1cd42e88115137a13941059467288a078ca0283c302c9038e0b588770076009407192f50eb632e44498ce91e1d038e06786b3007605ac43b845f004a4294092842704fe0a441af836111261ebc07181eb17be377c074c9691bd5039604e958681c7117c89a803b004a19bc2d98071024a1934289816901da14d4a02818315a5000e0a8800306e2063206fc013003600741b183690246489a06cd19d1992451a038c0bd00e1034e338864d0d1e1b4499c851280e301c40b940d18ce200840c08033126205ca066c17b2e56015421b40b38c36184c0d5408b88ea02cc0fb808b00060dc48ed40c388be00ec0f840c18322377a05dc3bd07e20d3423a81f7251902e622f85a702a211e2059c47503ee323204dc877062a4fdc43a808f8c4203ca045c38b06ea0a4a041c09b087901ee06c889280e30324994406d871e16b202dcdaf08be109c6c78def283a0d34b478960809305940a2800c800300045ef40098c3a034a000c7852f0201b402687f9074201b43c29781009a1fdc6ef87d100022d848fb89b311de26bc48a89a912ba1fe46b481910caa16ac6f786690092310c338842710ee21d46d7846b03de216441281cb040625cca0280cf09fe5f941158d3302aa0af4004884f07ce0fa430c951504a6372410583f7194a384c1fc808280135f940e588250fea0fa436982970e6e1dfc08d938507ee1c62000c7852f0201b402687f91ad21fdc6ef81911bde01246218671037e0024146800d07420f8c2348d330e9a0cec02d800103e65e8a02dd41f0c3a02cc38086d3087e0b9a000c8770c3a1fd4a0f8127104a1fe43fb87e90f0a0a5c02d931d0e5e01ac2f885b51dee08c416195db0a8600040b9405b904a18747e284652502193430188ad0ab2095a004c06d0f0a5e040268def1b1e1fe46b487e9001236ba026cdef0092310c3c2978100da01ec02688d30886363c6b4887b1b5e0d3428387490f2a1e243a5874d1bb234cc08f812926fe15b42b883a3117633e4928404d80da1e14bc08049188601ec0268ddf00b62d84305818b1ba219640388def0cd23f840d58daf03de216403e808b1c1233948bd407d8b56149c28e8158809b16bc30a961b0cbe4e84047804d096221ec235887908820bfa02dcb6100f637440388def0092310c3c2978100da16dc0c5807d00b6022a048c21d0019022e30c867110f63f840d5846b1e1a45fc41281cb09c2211a02dc18b0b56) (q (ReplayFast.packedGroup 6 0x296092803b03560bbc21c803f2e5a0294b45800081d3049422f80d500660aec018803b01d24d9c14e8ca481d304940198deb014e4aaa072c12517bd0356092803b01a6205c0128821298605ac7698325009a11c4627884a81a7034ca91816a81a70024001845f000217ac6ef940502d60eb46088dd11b9210c40e28dd881a3000ca02401180220ebc5f2400b801602d205cc0ff087a1eec3d9826306421d4a054c89518d64dd2016c0030076348c0b540099a2a000e016803b0012000c0df861d0f9208ba04cc03b1169022e71381728007022c0018009007600940b5802d19aa0dea045c0030c3a022c0168223063605eca33408b80060a34016400380061874a5c802c800705ac0168003215900b60168008800706fc338800910ea21dc3fb803b00061e7c30e803f2eaa06bc0e8817b0b5a0a5c32682330e6a516c0b94009801205aa000c0010879020e6c78def089a36ba026c63724b50026001812511a6187401d845f281e0654b9f8849103e431412f92ff009a10f415f86370012088c045404d809a2f7a004c03b1092000c469973f103e431412f845f25fe04943578df52e7e207c469803b0c3a000c42490c525fe117c12f86af024a003441182bf0e0632041f5866112064bec0338173059e2a8406a8dd08007000c9438003215a02a2001c0d1297605ac068881f0076209497f85f90012117c04e80a30132020ca6588490e160ac41e480b90b4e000a041c5f90be600ec42187f710ee0a5c0d7817b263a08cc3d985a7010503460b597ab0c3a212c20e94d3001200ecb0d8877052e21d448180d12bb60a94022837302f6269c04e80e527de142c2d2853a81a318744258875001200ec14b88772f561074b0d80d1013a02640149755035e05cc092817b0e6a05b4bb840d18c3a212c30e94b9015103369fb80c782d6001405ec125085902ce3f7880104fd012e0258172815b08ec10340a78d42117a050d0af1f9e41fa046c1bf02324c7c14d816481130644544407d9a660b146d74079a87a11b40e5828280eb117c6f58b6107fa05ac43a803b1b5e00cc03a8cfd116a054c6c7407588be2d846f583fd0c2221d43e8977b1bde216440a84d92bba282c5448a250fde57541b78d3308a25f1c4458dd90e92584ca02405788be37ac5b083fd0c2200ec0218b9f0fa2109c370822917be06246f7839f142a1362021c7d108be00ec21386e1049a00cc1148deb1b1e2d847d28a0d12860e641cf834d03122f42019c1251bd6010c0b580572e5a1b84019812508be00ec5cf80611b1e206422f8bdf2bba2a22019c1250066016e02d81ef0489016e16d8b7c8067010c0b580572e5a04946ef816b008600ec02b80250b9e04946e880332e5a240c0c2845f084e1b843ed86092aba1bdc506950d17be25a40678d8f2d3a59dc3c0817280af05ac0928daf17be07bc01986e11bd6016c02b8def102a2f7c22f803b084e197c33081ab1bbe37444b495dd019e035408396b70019016e0b581251b5e2f7c6f788590cd237ac0f780430066061422f842700ae193c32f86611bbe061c6e885ab0fb6500c4b48609135201f44b9851b25e1015e0b581251bd65dec02188d1006600ec22f8879274a217c1a795d70d5e015c17f86d10da61b3c37e8ca5020e43dc0cc82310871015e0b5812517be5dec021887910be00ec9d2834f1b9200ccaeb8deb1bde205422f86e10d6a1c1c65281072bba377cbfb8b61087201e483f90b106fe427a021c16b0066049422f842710ee21d402b80cf05c60114152804317be5dec6d781ef00b619c46f580bd12d20e6c6ef85cd0b92556c1b080750f5e5c6c39b92fb0c92031a03ac671054a011401d87b7263a1cbcb95853b08164bea02dc1252ee205ac09280431b5e2f7c0f7977b0066015c15280cf10ea21dc55a86b3030a117c21380e101d6288c6e88659040623ac4d6805b13fa1edc03a8ddf280637aa03ac7ef06c2259c98e8477046a055a02dc03302d6015c0708a2301d60494021977b054a0114171887510ee00ec3d782630b2a057c2ce81a702f2016c65291d9082255c202dc033007604ec55a81250dfa0acc07a8e8308ea0cd413d404380ae05ac43a8125214a016c021930919b25dc405082b31f86402a021c16b10ee00cc152866f10ea02f4511864d214a1acc092803b00ea1c6cbb8812519f603ac28997cb25ea045404480431a2901d61718125066601d42ce80eb2f961eda03aca23214a19bc1528045007603c41288423046606ac3798769027e333202dc03300ae0a940b5887710ea19bc05e90a5008a1acc01d84170736016c046871b0666029c078825100e9029e2ce9437197206aa046c2a510ee21d433780bd007601141cd86b3082e2e7c1718ab50e22107404692fb014e32e4205815f1f8d029e4b894950355023620b93110756108c19c8075abb6176ca3b405b8066015c152816b10ee21d433780bd007601141cd86b3082e2e7c85282e326123364059805b01e2108c03a81770eda1bcca204075808a00ec06680a680b750dc05082ef2701015e0b5887510ee1acc019803b00ea191431f864902f60b0c2a1817300e2288c02b90a5011a2e7c20b86010bfa1e04a0c820b0ae2016c9848cd9255a0bbc474938080b705cc3c08033024a1edc02d871b0b3a13bca5d940480b700ec38885a108ba069a02bc03300ea) (ReplayFast.packedGroup 6 0x5c68a80030066007400087bb04c6077a00ec02d024a005c68a8003006605ac22f868d004243149e1801d07b211fa00ed3c326ea00cc0108125303211fa00bc16b005a117c346834b0042049401d807b0d16217c43c865f00fe2e7c20b981306c6007400b80890006503cb218239072a036465282950332462a044c021011101fe0698bdf011e36ba03dc079024a005401d836506d22e7c06980010066022c2d6407980fe01ec03c802d2d8a05aa03fc12501a101e603c8021005a049403f8091007a00ccab98ca5024a2b7c6f58d33066e0962048c079024a034c0199771024a034c00d407f80f20494a029771000600cc00d8125005a501400180212ee23294019803b08be1a345cf80792ae609cc07f4079805a049400a845f0076000403c868d2ee22e7c1b1888302e501e60928001005a005401d803d1c525cb448192fb02e500f601d882103390086016802100664ff4001870b024a005401d845f01a62084012819d0d1a501468a8b9f082e05ac0b9971f0b9e0accb0f824a80430aec0168849024a005401e8e29000221742e7807902e6587c0104079824a00b4424803d1c520004b9697711092000422f803b173e37ac6c78bdf00cb34146d7403d805a212409280150f6605cc15a87bb007a1a4c03282630902006c5c980788063049422f803b2ee237ac0308b9f00365dea016c125002a00b4019807f00620aec0b9815d004303840104031806200b4044c125194a00cc07f4031806200b409280891c5221d403f80010076604c4168b9f0152021c68a4031805a04940448ca500fe0004019801508be0c1407f80310122098c03290070171024614c80a0811300b403f8033024a00543dd81730f66098c2cd859501c2039c15d97cb02d621d443b8089025a242407f822b0db2024413b832b04aa024e19197e51a2a52ec1f3409182d621dc03f801502e6038401680330f661eec2ca859b2f9621d413182bb011204b4484822b024a36bc3e8845f007604ec043838904823f3c071408982d621dc43a807f002a05cc070802d00661ecc3dd85950b365f2c13182bb01ce049401d866f2ae61d840f3822b011220b4bcb842104ee25c480e408980fe00b401980150f76098c15d87b3024a391c23f407f8902022403f8149005a00cc092803b037e00945cf88b50122036c01d8b9f08be363c6f583f1014e33c421e4091802a55cc542846f02e60ad415d8897007a04c4133930d081102260928ca5005a049422f808907f637aa044c08900fe05240168033024a00ec2f6861710164f0cbb8846f08da604c07f408980fe0524092803b08be5dc45cf812f02d636bc04c8d8f08de0d3469998131dc901fe016807b80660494bbd801b2ee101c605485ed105a592a02ad0d9241a149c909402d8006049422f80d302d633540168055226e0e243d0843c80ab049401d88b5173e3452026c0611bd5012e6f5800316c100fe060845e804f005401d95db009606ba011c1e72e59008604e807f0785006ea02801b15be005401d845f084e377c3d98bdf1bd636bc3a4940303de37bc4d48969102a216451280cf029e222c0b98259088e01f40568434803702045ef8def0cbe06fc97986170b5e19c401d845f0f661eec6d787490a0e363c06b801b031e08f417f8361263a07d40f98055004d006e0408bdf1bde117c6d787490a0e363c6f5865f037e4bcc30b85af0ce200540b9801b056a0aec134869301460a0c56283e108f9006e01d8ca5020e03fc827801b08d209b4141401b853203fc338807d045a226c1f090aa802b006c00a82e3004601ec76980488037006c03a80150042000c16f803301fe02c403d401b8042000c16f80330042005401f81bf003601ea01fc0150042000c16f82e3024a5dc404e81651da600cc03d40158042013400a81bf00373b4c109832505d9005600a802305be006c07f807480370054011802105be049401f40158046013476983210f02006c00a875300f201c203ac125194901c601082df024a032c15d404d8042000c16f80330f6601b421e40238042000c16f8032804305ac03a847b007601345cf867100420354a628ed30f02026c0648f5e804305ac03a862108f600ec0268b9f10ba19c416f82e3024a0934019802110ee01c401188931aa21ecc03685ed1056089cbb68ca680473b4c07980231f523ff47fc8f551d920f2c74b407190ba506444a87810be601c203ac16b08f6013416f846f150a5184a3c9419264e00cc07f82b50411013623d816b05be049422f80d301122f7c5b08daf1bde55146c78bab009a01d4370807b1da64092044c621024a034c23d82bd084e00045ef8d331bd62d846d7807d1bde07bc42c881502aa4f3c51497c7111637643a4893d012101ee09287b3000101b69fc87a7012501ae0448bde80cf1eec3db8b3500d500febb8809d056d008606a803305c6049422f803b02d62344074803f00ce1a341b1836500421a2c34a87cb10be0b7403d80010f660c8415a847e80cf030c22f803b26ce07740ed86af00ce053c56f809d0276592c23f403f824a3454074816b009a234406180d50066049401d80a5056a02540d583cd11d200fc32f806d0241025622f868d280a188c04a40a581d205ac02680d50066049422f803b014a1a34a02836301be0d94010801701561a2c34a87cb10be5a2c16e807b2ef5)))) (q (q (ReplayFast.packedGroup 6 0xcfc449806d0c0220ac956803a80d30494699845527e6329201fc01b018d002606380090092049421e807b1bd6372437380c7007e382403f80690f42006c93d813324f101a6092807f1c12031c01f806900f6002497781251bd6372421e86e70ee6006c98492ec80ff04946ef80c700d22f7c21e8dd107a23724004885d0e921e2444985fd00fe541413787d1030a062c08f8b612c3a2b2a03fc12517be07fc0024069824a374403d8bdf0cb210f46f58dc90dce18341e88dd90a0212e403f8ddf1c1201a203fc12517be031c004885d000a0b5407e407b824a01e6063800517be3f8407e400b91c20d9a001c003001501c60018f6a80df000c10f406b80060bc2032c00307610066001801880bb000c10d405780060ba2028c00308ad013600183f28097000c66740498006600a022c0032dc5010e0019442807f000cb07403d8006582201dc0032be100e600182d6806f000caaa4033800621fa018c003251500b600192088057000c17f90c8804f30dc2148b7c804b000c130402390c632b2010cdeb0072329200fcd8f1a6611246d7401d800603dc05b8f6b017e0c3a00dc00310f5005e00180b6800b000c002401180222af200ac00308b1004e00180f6801f02d4001c00f0006002609280008007049400980cd088e000c4198885002e08a422f803b084e00245cf846f02d6219c62a8bdf00de29dc53c804b1b1e36bc6998ddf114a029c1f781ef0caa182cab48a31072e1f7c3e989411296257468782c1021d002600480139bd6003c714801700265cb435d87ef003a1f445ef82290076117c213801b082e2e7c00a8d3300c210f40538daf1bb22064224874f073225044a5895d13360f3c1e993bd08361784313830b0aad006e0078e2900265cb43e880170452117c213801b1b1e0fc40538daf18860e64ac8956a8037004c0078e2917be00dc2004013801e38a45ef885d002e0b94114845f0076109c00f8a891bd61f6caf6940300260fec4d98ca512920e741a580151a2a5dc404e8165298e363c48191a32cee41d4b318c34802b00ec5cf8d8e8027005c114845f084e0fc4af6400f801e00540b5400f8062008c01d8017001e34843dd812517be006c013803f021216742ca8012802b00c4011803b002e003c69087b30e921eec2b982e5024a1e1401295730ec21d6c3b38b9f06c20054b6296350056008200ac03b002e003c69087b30eb600943b083612ae6097401886bb15ea0a4400a402b80762e7c02183a302c206ac00f802a804704946218bdf0046000c6db4023824a00ec00b800f1a421eec6f5816b005a377c01185952ee100b60198d14804700ec00b800f1a421ecc011802c80672f7c00b822908be00ec21395ed2ee20274083400f801e00c601d812501a60474001845f02d60f5c9308c550622004e0928dd91b9237442188dde801f04945ef8125001e1ecc00995730ece05ac0188deb007600943ad876106c2005c172822908be109c6218ddf042e57b45b081072ee2531c09d8165120604d2018c00f0f66004c3ad803b004a1d840b583610ece55cc3a487bb0ae604945cf80310043010c00b822908be109c6f58d8f15be008409e8bc117b62f745e887db069a0e644a0894b13365bbc9834031824a004c01d8b9f001e1ecc3ad80250ec205ac1b087670e921eec00b80850b3a37ac6c7802117b62f745ec831f17ad004e00787b30f76005c1728013005a1584024402d804e0494bb881250f661d243dd859d29c637446f58daf188637646f7896f1b92216440a8982804f0494040865f1b5e1ecc3a487bb002e0b9401d8deb003637bc084859d0b2a216440a8dd126d237246ec94d5134228b4be3888b1a66111c3b2875f011a046498680b300b9004e0928bdf1b5e07bc00787bb002e117c6ef85ab0caa004c6f5801b280637bc0848595135221640d28dd08027009c00781250026329415c87b30f76005c172803b0062345480e8049010e1654481832d0269004e22f83fb07f2012a007c125002e00ec35b802d055a1b4c12f975b0e36004c12a8c032cf20204028802729de003a016c02d00650056092803b007a2e7c021801508be37ac6c7802117522f441a6924723f60bd49144043809a117a01ec1252d120fa409f8d148067049401e8026805b00b4092803b006602043f78043008a015caeb901c80af049426f4045802e29a402b4043802e04946d782e50076117c45a8043039e363c1a680451bd6102c030800d248e427c0a590e2808b04946c78daf08be02ec0254043802e049402b8d14806700ec01290a5005a04940b5810503ce4dd4a5d8042805b005c35b803b005a00ccbfa824f0dfa0f240b5402d805a049401ec45f007637ac030810707fa2d848d181de805b009c016803382d6005c35b803b0cbe5b6443c825f0dfa0bfa016c0170d6e049401d97f5049e1bf401683c9010100b6b96816a804f04940138dea805700548a3914322c6433c8b390f905f225aa013c0170452117c213802a803b217400a801d061a0a449ba402180ca117a00fc06b08bd00763b6850e802f01e40108125002a00ec00b801d01a6000465280330f761ecc07f817304c61b6402280e1003e069c13c827702fa0cac049401d805a005c01e8033007600943378021024a00540b982a502d65cb40d58971004e06f4652807101fd005e03c8125002a) (q (ReplayFast.packedGroup 5 0x182407286550fa20d3c0178057001200940349401130e1bdc0fe85c4802f0e3437e8017076900be370834f00ee015a016c5010eaa5f1c0809488803355cc03887b2802f0b3c00b401581ca10f4039882d26ea01e416c804680170054032843d012a0394005802f08b610a4002400b887a039404a846f007a02342ce8093006250dc005808b008202f400c802c80830b6404c403180ea116c01f806308520d34016848b0061002e386869d10421864c0d800b0ffa0104347841e805f11bc0174099808e1eda04ac43d065210f42ce870509520432011c1250045009e0928026810704940414021824a008203ec12500f9016e092805a812704947124091824a2d82029c12500a5023e0928758811b04946c7408b824a04aa030c12500c102260928174810f049408a4085824a17aa040c1252d1101fe0928bda80f704945ec404d824a2f9a014c12508e5007e0928ba8801f04942384007824a37ba001c07b0292049400d8fe100f61fd40258013001e000c3cf82b1003e001c06e802880073f8402c803f0022013438789910006050a026c1251822015c7f0805900ba006c3fb807b0fa2116c03a804d0dc200142f58759085235946d684311b51013600187b3050a1b64026407b802601ec7f08435003501ee387800307d501e6092845b01f60012039c1251bd9019e092808117be36bc214845b100a110a023c281088500ce31986470065010e09287692cf24dd4a1280432ae6008c4158633006e09fc1678046802b0494033801480db04946f54067800200ee0928067007637aa033c12500ae1834ba58065008a363c6e8804910322f7c6ef8e090cb24a4c6b482d90086110c31987d10fe2290c66d86f726ea28344159017008e329403387b30ae61b8426e884100e652ec0624069824a3762032c1251b5d01662ca80650f6d015e0928dc8807b0494699401180221ecc3b2875f009a00f2008c1250e1e1be402b82cf009a0042027c125009d00fe01d803d824a004600880048077335400d401f80060f92005c69d0ec21d6c1754009824a3742000c125002a0494004804500010026092800900f237aa004c12517be374432c8a77087a00fc3e880c70002217400484cb000a07f40ff803b19fa363c40c8daf085235a416a88031512105c3048d33003e17144d486f71296283401e8b61018a06dc0e98fa500160f4c12d86e50f4a1e641a980592aad00f609280c710ba33f421e8833001206fc9568ca5007a604c7128e132bf900ee092800117be3454004861b2ee2027ca7a8d8f188600140fe8dd10cb210f401f87d11066031c42e8daf085235a49db8a890c1217144d4894b00d2) (ReplayFast.packedGroup 4 0x3efc00487810092006c35d804712061d6c037845b1da652f4007806d0f0a00ecba5800b007a01a43888061001a0404ad4808521f1002600080c7008a0124a5e885d2cee021c3d9803b00121c440108e5d01260152009c0c70002005c021800f0092011400d8785003200740098071238a4dd404387b70bda00ec005803d00d213bc388800d0f722ca40808c3300ea024c19b9100801f00cc9cb876713ce20b4a0c803b0086003a00bc0c70002006c00280e500ca10a422d8017001a001c2ca89fd0f6e1d741da4007818e000402e800900360014072842908b61fc416c806715121f44003803d06de259c37087b70b3a015c3a88068800f03940f7800500ce2a24036800700d2205442c8096802f031c000801b000a0394032842908b61fc40338a8900da001c00b803d00fa00bc018812d005a0024012806905a2015c1a795be805b2054063801b0fa200cc000802d00d2100c27b805680630e3401c402f80020014072842908b6005c01e800710b201b440a8137018e0b640f780671512006c3e880330d1e21840158009043a00b404880690eba100c2878057057a290c4d489af12ba262c21289f7069604b41c6831300d5005e063800100361fc416c803312ce005c1679000802f0004063801b00da0b643f8836f002e04b400280671512))) (q (ReplayFast.packedGroup 3 0x120401f80c70096000c00681491a6e518c044802929a622c4a2f400d8902031c0258001000e0024008803f029254dc0149462801710a40324009800e3f840634007801600242b980c70002019400380370f75001e2b980c7000200cc00d800501ca10a422d87f1001a001cb0c843304fd001e0038052801b27f4015400b801215cc06380010036219c3c28045001e013c006801500161eec3db80230d66336a004c0c70002005c019801b000a004c35d800926fa0a449ba804708b6019421480e48013000400b80c70036004c35d83290086011443387851f7e00244488019002a020200cc0c70002005c0218013008a) (q (ReplayFast.packedGroup 2 0x3f8400180090002006c00880e101ce01641d687f71822536c02b803f08b6012c006800500a21c3c8ef8f1d02c6057c0418029015e017c02d8027001601ec01a801f00fe013420a81c6800700040038003018d003600380c700021874004801b108a1eec02585ef0006057c106847a8013000400380090022) (ReplayFast.packedGroup 1 0x30002002400380c7000a006c7f08c110fa21fdc3fa87e908b60eb402c80e1001a27fc3d986e10016023a006c007018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41293 : (runProg 6 (evenMask 217) (s41293,get4 s41293 0) p41293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 17] [40] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6361 := (m.poolC false [18, 27] [40] 0 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 24] [40] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h32 h48 h64 h78 h81 h88 h92 h93 h112 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2989,(R Z6558 u92 92),(R u1 Z3 1)⟩,⟨Z688,Z3842,Z7516,Z688⟩,⟨(R Z1434 u32 32),Z5194,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u107 Z2240 107),(R (R Z5808 u48 48) u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z165,(R Z3209 u118 118),Z6784,Z165⟩,⟨Z991,(R (R Z4604 u48 48) u112 112),(R Z7675 u88 88),Z991⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z5333,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2500 49),Z6034,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z310,Z3491,(R Z7083 u88 88),Z310⟩,⟨Z1155,(R Z4913 u78 78),Z1155,Z1155⟩,⟨(R u45 Z1892 45),(R Z5487 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2663,Z6198,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z449 65),Z3641,Z7285,(R u65 Z449 65)⟩,⟨Z1317,(R Z5070 u78 78),Z1317,Z1317⟩,⟨Z2061,(R (R Z5643 u48 48) u112 112),Z2061,Z2061⟩,⟨Z2838,(R Z6412 u92 92),Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z3031 107),Z6595,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3876,Z7537,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1490,Z5234,Z1490,Z1490⟩,⟨(R u45 Z2299 45),(R (R Z5854 u48 48) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z186,(R u64 Z3269 64),Z6830,Z186⟩,⟨Z1007,(R (R Z4758 u32 32) u78 78),Z7707,Z1007⟩,⟨Z1756,(R Z5374 u32 32),Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6074,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z341,Z3524,Z7138,Z341⟩,⟨Z1187,Z4946,Z1187,Z1187⟩,⟨Z1956,(R Z5521 u93 93),Z1956,Z1956⟩,⟨Z2681,Z6306,Z2681,Z2681⟩⟩,⟨⟨Z500,Z3684,(R Z7426 u88 88),Z500⟩,⟨Z1338,(R (R (R (R Z5097 u22 22) u48 48) u78 78) u112 112),Z1338,Z1338⟩,⟨(R Z2097 u112 112),(R (R Z5698 u48 48) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u64 Z2855 64),(R Z6450 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3076,Z6642,(R u65 Z64 65)⟩,⟨Z924,(R Z4064 u22 22),Z7602,Z924⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5271 u32 32),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2322 109),Z5954,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3351,Z6863,(R u65 Z227 65)⟩,⟨Z1057,(R (R Z4821 u48 48) u112 112),(R Z7745 u92 92),Z1057⟩,⟨(R u107 Z1818 107),(R (R Z5411 u48 48) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z6120,Z2575,Z2575⟩⟩,⟨⟨Z359,Z3563,Z7207,Z359⟩,⟨(R (R Z1223 u22 22) u32 32),Z4982,(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,⟨(R Z1993 u118 118),(R (R Z5567 u48 48) u112 112),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R Z2757 u22 22),Z6338,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u107 Z547 107),Z3733,(R Z7447 u92 92),(R u107 Z547 107)⟩,⟨Z1362,(R (R Z5128 u32 32) u78 78),Z1362,Z1362⟩,⟨Z2176,(R (R (R Z5743 u48 48) u93 93) u112 112),Z2176,Z2176⟩,⟨(R u49 Z2911 49),(R (R Z6478 u88 88) u118 118),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 Z3139 109),(R Z6694 u118 118),(R u65 Z115 65)⟩,⟨Z959,(R Z4364 u22 22),(R (R Z7649 u88 88) u92 92),Z959⟩,⟨Z1605,(R (R Z5305 u48 48) u112 112),Z1605,Z1605⟩,⟨(R u109 Z2363 109),(R Z5990 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z276,Z3433,(R Z6973 u88 88),Z276⟩,⟨Z1127,(R Z4865 u32 32),(R Z7787 u118 118),Z1127⟩,⟨Z1869,(R Z5439 u22 22),Z1869,Z1869⟩,⟨Z2628,(R Z6156 u118 118),Z2628,Z2628⟩⟩,⟨⟨Z386,Z3593,(R Z7249 u92 92),Z386⟩,⟨Z1296,(R (R (R Z5016 u32 32) u48 48) u112 112),Z1296,Z1296⟩,⟨Z2032,(R (R (R Z5603 u48 48) u93 93) u112 112),Z2032,Z2032⟩,⟨Z2818,Z6374,Z2818,Z2818⟩⟩,⟨⟨(R Z613 u80 80),Z3799,Z7492,(R Z613 u80 80)⟩,⟨Z1404,(R (R Z5153 u32 32) u78 78),Z1404,Z1404⟩,⟨(R u43 Z2223 43),(R Z5775 u32 32),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2968,Z6511,Z2968,Z2968⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2994,Z6570,(R u1 Z9 1)⟩,⟨Z750,Z3854,(R Z7522 u92 92),Z750⟩,⟨(R Z1439 u32 32),(R (R Z5203 u48 48) u112 112),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u43 Z2245 43),Z5826,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z173,Z3229,(R Z6796 u92 92),Z173⟩,⟨Z995,(R (R Z4676 u48 48) u112 112),(R (R Z7682 u88 88) u118 118),Z995⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5343,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2507 113),Z6050,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z321,Z3498,Z7098,Z321⟩,⟨Z1159,(R Z4919 u78 78),Z1159,Z1159⟩,⟨(R u109 Z1918 109),(R Z5496 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,Z6210,Z2668,Z2668⟩⟩,⟨⟨Z471,Z3654,Z7400,Z471⟩,⟨Z1321,(R (R Z5078 u32 32) u78 78),Z1321,Z1321⟩,⟨(R Z2075 u48 48),(R (R Z5653 u32 32) u93 93),(R Z2075 u48 48),(R Z2075 u48 48)⟩,⟨(R u64 Z2842 64),Z6422,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨Z35,(R u107 Z3041 107),Z6610,Z35⟩,⟨Z883,Z3882,(R Z7578 u92 92),Z883⟩,⟨Z1525,Z5244,Z1525,Z1525⟩,⟨(R u45 Z2310 45),(R (R Z5863 u48 48) u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z190,Z3317,(R Z6839 u92 92),Z190⟩,⟨Z1014,(R Z4789 u32 32),Z7721,Z1014⟩,⟨Z1773,(R Z5379 u32 32),Z1773,Z1773⟩,⟨(R u49 Z2528 49),Z6084,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z346,Z3540,Z7142,Z346⟩,⟨Z1191,(R Z4953 u22 22),Z1191,Z1191⟩,⟨Z1964,Z5531,Z1964,Z1964⟩,⟨(R u49 Z2693 49),(R Z6312 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3707,(R Z7432 u88 88),(R Z507 u78 78)⟩,⟨Z1342,(R (R Z5105 u32 32) u78 78),Z1342,Z1342⟩,⟨Z2102,(R (R Z5709 u32 32) u93 93),Z2102,Z2102⟩,⟨Z2859,(R (R Z6454 u88 88) u92 92),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3100 u92 92) u128 128),Z6656,(R u65 Z68 65)⟩,⟨(R Z930 u81 81),(R (R Z4104 u48 48) u112 112),(R Z7634 u88 88),(R Z930 u81 81)⟩,⟨Z1583,(R Z5276 u32 32),Z1583,Z1583⟩,⟨(R u109 Z2326 109),Z5962,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3372,Z6872,(R u65 Z237 65)⟩,⟨(R Z1065 u22 22),(R (R Z4833 u48 48) u112 112),(R (R Z7755 u92 92) u118 118),(R Z1065 u22 22)⟩,⟨Z1833,(R (R Z5420 u22 22) u93 93),Z1833,Z1833⟩,⟨(R u49 Z2590 49),(R Z6130 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3570,(R Z7229 u88 88),(R u16 Z364 16)⟩,⟨(R (R Z1227 u22 22) u32 32),Z4987,(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨Z2006,(R (R Z5577 u48 48) u112 112),Z2006,Z2006⟩,⟨Z2787,Z6350,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),Z3741,(R Z7451 u92 92),(R u107 Z556 107)⟩,⟨Z1368,(R Z5132 u78 78),Z1368,Z1368⟩,⟨Z2197,(R (R (R Z5756 u32 32) u48 48) u112 112),Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R Z6486 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3159 64),Z6713,(R u65 Z126 65)⟩,⟨Z970,Z4420,(R Z7654 u88 88),Z970⟩,⟨Z1615,(R Z5313 u22 22),Z1615,Z1615⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6000,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z286,Z3452,(R Z6998 u92 92),Z286⟩,⟨(R (R Z1143 u88 88) u118 118),(R (R Z4889 u48 48) u112 112),Z7809,(R (R Z1143 u88 88) u118 118)⟩,⟨Z1877,(R Z5451 u22 22),Z1877,Z1877⟩,⟨Z2646,Z6173,Z2646,Z2646⟩⟩,⟨⟨(R Z402 u88 88),Z3598,(R Z7255 u92 92),(R Z402 u88 88)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5024 u48 48) u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2043,(R (R (R Z5612 u32 32) u48 48) u112 112),Z2043,Z2043⟩,⟨Z2822,Z6382,Z2822,Z2822⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3813,(R (R Z7502 u88 88) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1410 u92 92),(R (R (R Z5160 u48 48) u78 78) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2227 107),(R (R (R Z5779 u32 32) u48 48) u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2973,Z6526,Z2973,Z2973⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2998,Z6582,(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z3861,(R Z7526 u92 92),(R Z774 u80 80)⟩,⟨Z1470,(R Z5214 u22 22),Z1470,Z1470⟩,⟨(R u43 Z2252 43),(R (R Z5831 u48 48) u112 112),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z177,Z3255,Z6809,Z177⟩,⟨Z999,(R (R Z4708 u48 48) u112 112),(R Z7692 u92 92),Z999⟩,⟨Z1731,(R Z5352 u93 93),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z6058,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z330,Z3506,(R Z7116 u88 88),Z330⟩,⟨Z1164,Z4931,Z1164,Z1164⟩,⟨(R u109 Z1931 109),(R (R (R Z5502 u22 22) u48 48) u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2673,Z6222,Z2673,Z2673⟩⟩,⟨⟨Z478,Z3670,Z7405,Z478⟩,⟨Z1325,(R (R (R Z5083 u48 48) u78 78) u112 112),Z1325,Z1325⟩,⟨Z2081,(R Z5669 u32 32),Z2081,Z2081⟩,⟨Z2846,Z6430,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3047,Z6618,(R u1 Z40 1)⟩,⟨(R Z905 u22 22),Z3889,Z7586,(R Z905 u22 22)⟩,⟨(R (R Z1540 u22 22) u32 32),(R (R Z5253 u48 48) u112 112),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R u109 Z2314 109),(R (R Z5867 u48 48) u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z194,Z3322,(R Z6846 u92 92),Z194⟩,⟨Z1031,(R Z4799 u22 22),(R Z7733 u92 92),Z1031⟩,⟨Z1780,(R (R Z5398 u48 48) u112 112),Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z6092,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z350,Z3548,(R Z7192 u92 92),Z350⟩,⟨(R Z1196 u88 88),(R (R (R Z4961 u22 22) u48 48) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,(R Z5541 u93 93),Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6322,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3713,Z7437,(R Z511 u78 78)⟩,⟨Z1352,(R Z5113 u78 78),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5713 u32 32) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z6462 u88 88),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3104 u92 92) u128 128),Z6666,Z87⟩,⟨(R Z934 u81 81),(R (R Z4236 u48 48) u112 112),(R (R Z7639 u88 88) u118 118),(R Z934 u81 81)⟩,⟨Z1587,(R (R Z5293 u48 48) u112 112),Z1587,Z1587⟩,⟨(R u45 Z2334 45),Z5974,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z249,Z3380,Z6935,Z249⟩,⟨Z1078,(R (R Z4844 u48 48) u112 112),Z7771,Z1078⟩,⟨Z1853,(R Z5427 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6138,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3577,(R Z7235 u88 88),(R u16 Z368 16)⟩,⟨Z1266,Z4996,Z1266,Z1266⟩,⟨Z2018,Z5582,Z2018,Z2018⟩,⟨Z2802,Z6358,Z2802,Z2802⟩⟩,⟨⟨(R u16 Z576 16),Z3767,(R Z7457 u118 118),(R u16 Z576 16)⟩,⟨Z1382,(R (R (R Z5138 u32 32) u78 78) u93 93),Z1382,Z1382⟩,⟨Z2203,(R (R (R Z5763 u32 32) u48 48) u112 112),Z2203,Z2203⟩,⟨Z2946,Z6497,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z139,Z3176,(R Z6736 u88 88),Z139⟩,⟨Z981,(R (R Z4496 u48 48) u112 112),(R Z7658 u88 88),Z981⟩,⟨(R Z1619 u93 93),(R (R (R Z5322 u22 22) u48 48) u112 112),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6010,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3460,Z7004,(R Z295 u78 78)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z4896 u48 48) u112 112),(R Z7828 u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1883,(R (R Z5460 u22 22) u93 93),Z1883,Z1883⟩,⟨Z2651,Z6182,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z414 1),Z3603,Z7267,(R u1 Z414 1)⟩,⟨Z1309,(R (R Z5042 u48 48) u112 112),Z1309,Z1309⟩,⟨Z2048,(R (R Z5620 u48 48) u112 112),Z2048,Z2048⟩,⟨Z2829,Z6390,Z2829,Z2829⟩⟩,⟨⟨(R u45 Z634 45),Z3818,(R Z7506 u88 88),(R u45 Z634 45)⟩,⟨Z1417,(R Z5179 u78 78),Z1417,Z1417⟩,⟨(R u107 Z2232 107),(R Z5783 u32 32),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2979,(R Z6540 u92 92),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u43 Z3009 43),Z6590,(R u65 Z23 65)⟩,⟨(R u16 Z779 16),Z3868,Z7533,(R u16 Z779 16)⟩,⟨Z1483,(R Z5225 u32 32),Z1483,Z1483⟩,⟨(R u107 Z2276 107),(R (R Z5845 u48 48) u112 112),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z181,(R Z3262 u128 128),(R Z6820 u88 88),Z181⟩,⟨Z1003,Z4747,Z7697,Z1003⟩,⟨Z1748,(R (R Z5358 u48 48) u112 112),Z1748,Z1748⟩,⟨(R u113 Z2518 113),Z6066,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z334,Z3517,(R Z7128 u92 92),Z334⟩,⟨Z1173,Z4940,Z1173,Z1173⟩,⟨Z1949,Z5513,Z1949,Z1949⟩,⟨Z2677,Z6296,Z2677,Z2677⟩⟩,⟨⟨Z488,Z3677,Z7421,Z488⟩,⟨Z1329,(R (R Z5090 u22 22) u78 78),Z1329,Z1329⟩,⟨Z2088,(R (R Z5682 u48 48) u112 112),Z2088,Z2088⟩,⟨(R u64 Z2851 64),Z6440,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3065 64),Z6634,(R u1 Z44 1)⟩,⟨Z920,(R Z4012 u32 32),Z7598,Z920⟩,⟨Z1558,(R Z5262 u93 93),Z1558,Z1558⟩,⟨(R u109 Z2318 109),Z5903,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3326,(R Z6852 u118 118),(R u1 Z206 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4805 u22 22),(R (R Z7737 u92 92) u118 118),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u43 Z1789 43),Z5405,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6110,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z354,Z3557,Z7200,Z354⟩,⟨Z1208,(R Z4969 u32 32),Z1208,Z1208⟩,⟨Z1984,(R Z5549 u32 32),Z1984,Z1984⟩,⟨Z2742,Z6330,Z2742,Z2742⟩⟩,⟨⟨(R u43 Z531 43),Z3719,Z7441,(R u43 Z531 43)⟩,⟨(R Z1357 u92 92),(R (R (R Z5122 u48 48) u78 78) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2169,(R (R (R Z5720 u48 48) u93 93) u112 112),Z2169,Z2169⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6470 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u45 Z3121 45),Z6680,(R u1 Z92 1)⟩,⟨Z953,(R Z4340 u22 22),(R (R Z7644 u88 88) u92 92),Z953⟩,⟨Z1591,Z5300,Z1591,Z1591⟩,⟨(R u45 Z2338 45),(R Z5981 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z268 u22 22),Z3412,(R Z6949 u92 92),(R Z268 u22 22)⟩,⟨(R Z1091 u81 81),(R Z4859 u32 32),Z7777,(R Z1091 u81 81)⟩,⟨Z1861,(R (R Z5433 u22 22) u32 32),Z1861,Z1861⟩,⟨(R u113 Z2614 113),Z6148,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z372,Z3583,Z7242,Z372⟩,⟨Z1278,(R (R Z5002 u32 32) u93 93),Z1278,Z1278⟩,⟨Z2023,(R (R Z5593 u48 48) u112 112),Z2023,Z2023⟩,⟨Z2810,Z6366,Z2810,Z2810⟩⟩,⟨⟨Z589,Z3793,Z7465,Z589⟩,⟨Z1397,(R (R Z5149 u32 32) u78 78),Z1397,Z1397⟩,⟨(R u43 Z2212 43),(R (R (R Z5769 u32 32) u48 48) u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2959,Z6504,Z2959,Z2959⟩⟩⟩,⟨⟨⟨Z161,(R (R Z3205 u118 118) u128 128),Z6755,Z161⟩,⟨(R Z986 u81 81),(R (R (R Z4571 u32 32) u48 48) u112 112),(R Z7668 u88 88),(R Z986 u81 81)⟩,⟨(R Z1624 u93 93),Z5328,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2495 49),Z6018,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z300,Z3465,(R Z7043 u92 92),Z300⟩,⟨Z1151,(R (R Z4906 u22 22) u78 78),(R Z7843 u118 118),Z1151⟩,⟨Z1887,(R Z5482 u22 22),Z1887,Z1887⟩,⟨Z2659,(R Z6188 u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z434 65),Z3633,Z7273,(R u65 Z434 65)⟩,⟨Z1313,(R (R Z5049 u48 48) u112 112),Z1313,Z1313⟩,⟨Z2053,(R (R Z5633 u48 48) u112 112),Z2053,Z2053⟩,⟨Z2834,(R Z6402 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z677,Z3825,(R Z7510 u88 88),Z677⟩,⟨Z1427,(R (R (R Z5185 u48 48) u78 78) u112 112),Z1427,Z1427⟩,⟨(R u107 Z2236 107),(R (R Z5791 u48 48) u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2985,(R Z6550 u92 92),Z2985,Z2985⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2990,(R Z6560 u92 92),(R u1 Z4 1)⟩,⟨Z696,Z3843,(R Z7518 u118 118),Z696⟩,⟨(R Z1435 u32 32),Z5196,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2241 107),(R (R Z5809 u48 48) u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z166,(R (R Z3210 u118 118) u128 128),Z6785,Z166⟩,⟨Z992,Z4628,(R (R Z7678 u88 88) u118 118),Z992⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R Z5335 u48 48) u112 112),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2502 49),Z6036,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z315,Z3493,(R Z7085 u92 92),Z315⟩,⟨Z1156,(R Z4915 u78 78),Z1156,Z1156⟩,⟨(R u45 Z1898 45),(R (R (R Z5489 u22 22) u48 48) u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2665,Z6202,Z2665,Z2665⟩⟩,⟨⟨Z455,Z3649,(R Z7287 u118 118),Z455⟩,⟨Z1318,(R Z5074 u78 78),Z1318,Z1318⟩,⟨Z2062,(R (R Z5644 u48 48) u112 112),Z2062,Z2062⟩,⟨Z2839,Z6414,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u107 Z3033 107),Z6596,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3878,Z7552,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1491,Z5235,Z1491,Z1491⟩,⟨(R u45 Z2303 45),(R (R Z5855 u48 48) u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z187,(R u64 Z3275 64),Z6831,Z187⟩,⟨Z1008,(R (R (R Z4763 u48 48) u78 78) u112 112),(R Z7708 u118 118),Z1008⟩,⟨Z1768,(R Z5376 u32 32),Z1768,Z1768⟩,⟨(R u49 Z2525 49),Z6076,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,Z3525,Z7139,Z343⟩,⟨Z1188,(R (R Z4947 u48 48) u112 112),Z1188,Z1188⟩,⟨Z1959,(R Z5522 u32 32),Z1959,Z1959⟩,⟨(R u49 Z2682 49),Z6308,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z501,Z3686,(R Z7428 u88 88),Z501⟩,⟨Z1339,(R (R Z5098 u22 22) u78 78),Z1339,Z1339⟩,⟨(R Z2099 u112 112),(R (R Z5699 u48 48) u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2856,(R Z6451 u88 88),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3080,Z6644,(R u65 Z65 65)⟩,⟨Z926,Z4071,Z7605,Z926⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R (R Z5272 u32 32) u48 48) u112 112),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2323 109),Z5956,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3353,Z6869,(R u65 Z231 65)⟩,⟨Z1062,Z4822,(R Z7746 u92 92),Z1062⟩,⟨(R u107 Z1819 107),Z5417,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R Z6122 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z3564,(R Z7217 u92 92),Z360⟩,⟨(R Z1224 u22 22),Z4984,(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨(R Z1994 u118 118),Z5568,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R Z2758 u22 22),Z6340,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u107 Z548 107),Z3735,(R Z7448 u92 92),(R u107 Z548 107)⟩,⟨Z1363,(R Z5129 u78 78),Z1363,Z1363⟩,⟨Z2177,(R (R (R Z5744 u48 48) u93 93) u112 112),Z2177,Z2177⟩,⟨Z2916,(R (R Z6480 u88 88) u118 118),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 Z3143 109),(R Z6696 u118 118),(R u65 Z116 65)⟩,⟨Z960,(R Z4380 u93 93),(R (R Z7650 u88 88) u92 92),Z960⟩,⟨Z1606,(R (R Z5306 u48 48) u112 112),Z1606,Z1606⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5992 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z277,Z3436,(R Z6982 u92 92),Z277⟩,⟨Z1129,(R Z4866 u32 32),Z7789,Z1129⟩,⟨Z1873,(R (R Z5443 u22 22) u93 93),Z1873,Z1873⟩,⟨Z2637,Z6158,Z2637,Z2637⟩⟩,⟨⟨Z392,Z3594,(R Z7250 u92 92),Z392⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z5017 u32 32),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2034,(R Z5608 u32 32),Z2034,Z2034⟩,⟨Z2819,Z6376,Z2819,Z2819⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3800,Z7494,(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1407 u92 92),(R (R Z5154 u32 32) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5776 u32 32),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2970,Z6514,Z2970,Z2970⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2995,Z6572,(R u1 Z12 1)⟩,⟨Z764,Z3858,(R Z7523 u92 92),Z764⟩,⟨Z1467,Z5206,Z1467,Z1467⟩,⟨(R u43 Z2246 43),(R (R Z5828 u48 48) u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z174,Z3237,Z6797,Z174⟩,⟨Z996,(R (R Z4696 u48 48) u112 112),(R Z7688 u92 92),Z996⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5347 u48 48) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z6052,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z323,Z3500,(R Z7107 u88 88),Z323⟩,⟨Z1160,Z4923,Z1160,Z1160⟩,⟨(R u109 Z1924 109),(R (R (R Z5499 u22 22) u48 48) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2669,Z6214,Z2669,Z2669⟩⟩,⟨⟨Z472,Z3656,(R Z7401 u92 92),Z472⟩,⟨Z1322,(R Z5079 u78 78),Z1322,Z1322⟩,⟨Z2076,(R (R (R Z5658 u48 48) u93 93) u112 112),Z2076,Z2076⟩,⟨Z2843,Z6424,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z3042 107),Z6612,(R u1 Z36 1)⟩,⟨Z897,Z3883,Z7579,Z897⟩,⟨Z1526,(R Z5247 u93 93),Z1526,Z1526⟩,⟨(R u45 Z2311 45),(R (R Z5864 u48 48) u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z191,Z3318,(R Z6840 u92 92),Z191⟩,⟨Z1018,Z4790,Z7725,Z1018⟩,⟨Z1774,(R Z5380 u32 32),Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R Z6086 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z347,Z3545,Z7188,Z347⟩,⟨Z1192,(R Z4954 u22 22),Z1192,Z1192⟩,⟨Z1965,(R (R Z5532 u32 32) u93 93),Z1965,Z1965⟩,⟨(R u49 Z2694 49),Z6316,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3708,(R Z7434 u92 92),(R Z508 u78 78)⟩,⟨Z1343,(R Z5107 u78 78),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5710 u32 32) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2860 64),(R (R Z6456 u88 88) u92 92),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3101 u92 92) u128 128),(R Z6658 u118 118),(R u65 Z69 65)⟩,⟨(R Z931 u81 81),(R (R (R Z4172 u48 48) u78 78) u112 112),(R Z7635 u88 88),(R Z931 u81 81)⟩,⟨Z1584,(R (R Z5280 u48 48) u112 112),Z1584,Z1584⟩,⟨(R u109 Z2327 109),Z5969,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3373,(R Z6889 u88 88),(R u65 Z239 65)⟩,⟨(R Z1067 u22 22),Z4834,(R Z7757 u92 92),(R Z1067 u22 22)⟩,⟨Z1837,(R (R Z5421 u22 22) u32 32),Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z6132 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z365,Z3572,(R Z7230 u88 88),Z365⟩,⟨Z1254,Z4988,Z1254,Z1254⟩,⟨Z2009,(R (R Z5578 u48 48) u112 112),Z2009,Z2009⟩,⟨Z2795,Z6352,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z557 107),Z3756,Z7453,(R u107 Z557 107)⟩,⟨Z1369,(R (R (R Z5133 u48 48) u78 78) u112 112),Z1369,Z1369⟩,⟨Z2200,(R Z5757 u32 32),Z2200,Z2200⟩,⟨(R u113 Z2934 113),(R Z6488 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3169 64),(R Z6719 u88 88),(R u65 Z127 65)⟩,⟨Z971,(R (R Z4452 u48 48) u112 112),(R Z7655 u88 88),Z971⟩,⟨Z1616,(R (R Z5316 u22 22) u93 93),Z1616,Z1616⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6002,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z289,Z3454,(R Z6999 u92 92),Z289⟩,⟨(R (R Z1144 u88 88) u118 118),Z4891,Z7821,(R (R Z1144 u88 88) u118 118)⟩,⟨Z1879,(R Z5453 u22 22),Z1879,Z1879⟩,⟨Z2647,Z6174,Z2647,Z2647⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3599,Z7257,(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1306 u81 81) u93 93),Z5030,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2044,(R Z5613 u32 32),Z2044,Z2044⟩,⟨Z2823,Z6384,Z2823,Z2823⟩⟩,⟨⟨Z618,Z3814,(R Z7503 u88 88),Z618⟩,⟨(R Z1411 u92 92),(R (R (R Z5167 u48 48) u78 78) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),(R (R (R Z5780 u32 32) u48 48) u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2975,(R Z6534 u92 92),Z2975,Z2975⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2999,Z6584,(R u65 Z19 65)⟩,⟨(R Z775 u80 80),Z3862,(R (R Z7527 u92 92) u118 118),(R Z775 u80 80)⟩,⟨Z1471,(R (R (R Z5217 u22 22) u48 48) u112 112),Z1471,Z1471⟩,⟨(R u107 Z2270 107),Z5835,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z178,(R Z3258 u128 128),Z6810,Z178⟩,⟨Z1000,(R Z4736 u22 22),(R (R Z7693 u92 92) u118 118),Z1000⟩,⟨Z1742,(R Z5353 u32 32),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z6060,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z3508,Z7119,Z331⟩,⟨Z1166,(R (R Z4932 u48 48) u112 112),Z1166,Z1166⟩,⟨Z1939,Z5509,Z1939,Z1939⟩,⟨Z2674,Z6226,Z2674,Z2674⟩⟩,⟨⟨Z480,Z3671,Z7406,Z480⟩,⟨Z1326,(R Z5084 u78 78),Z1326,Z1326⟩,⟨Z2082,(R Z5670 u32 32),Z2082,Z2082⟩,⟨Z2847,(R Z6434 u118 118),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3052,Z6624,(R u1 Z41 1)⟩,⟨(R Z906 u22 22),Z3890,(R Z7588 u92 92),(R Z906 u22 22)⟩,⟨(R (R Z1541 u22 22) u32 32),Z5255,(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u109 Z2315 109),(R (R Z5868 u48 48) u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3323,Z6849,(R u1 Z195 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4800 u22 22),(R Z7734 u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1781,Z5401,Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z6094,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z351,Z3551,Z7194,Z351⟩,⟨(R Z1197 u88 88),(R Z4962 u22 22),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1973,(R (R (R Z5546 u32 32) u48 48) u112 112),Z1973,Z1973⟩,⟨(R u113 Z2725 113),Z6324,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z512,Z3715,Z7438,Z512⟩,⟨Z1353,(R Z5115 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5714 u32 32) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),(R Z6464 u88 88),(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3105,(R Z6674 u118 118),Z88⟩,⟨Z936,(R (R Z4296 u48 48) u112 112),(R Z7640 u88 88),Z936⟩,⟨Z1588,Z5295,Z1588,Z1588⟩,⟨(R u45 Z2335 45),Z5976,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z258,Z3382,(R Z6936 u92 92),Z258⟩,⟨Z1084,Z4846,(R Z7772 u118 118),Z1084⟩,⟨Z1856,(R Z5428 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6140,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z369,Z3578,(R Z7236 u88 88),Z369⟩,⟨Z1267,(R (R Z4997 u48 48) u112 112),Z1267,Z1267⟩,⟨Z2020,Z5583,Z2020,Z2020⟩,⟨Z2804,(R Z6361 u92 92),Z2804,Z2804⟩⟩,⟨⟨(R u16 Z577 16),Z3769,Z7458,(R u16 Z577 16)⟩,⟨Z1383,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),Z1383,Z1383⟩,⟨Z2204,(R Z5764 u32 32),Z2204,Z2204⟩,⟨Z2956,Z6498,Z2956,Z2956⟩⟩⟩,⟨⟨⟨Z141,Z3183,Z6739,Z141⟩,⟨(R Z983 u81 81),(R (R (R Z4536 u48 48) u93 93) u112 112),(R Z7662 u88 88),(R Z983 u81 81)⟩,⟨(R Z1620 u93 93),(R Z5323 u22 22),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2490 49),Z6012,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3462,(R Z7005 u118 118),(R Z297 u78 78)⟩,⟨Z1148,(R (R Z4897 u48 48) u112 112),(R Z7833 u118 118),Z1148⟩,⟨Z1884,(R (R (R (R Z5468 u22 22) u32 32) u48 48) u112 112),Z1884,Z1884⟩,⟨Z2652,Z6184,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z420 1),Z3613,(R Z7268 u118 118),(R u1 Z420 1)⟩,⟨Z1310,Z5044,Z1310,Z1310⟩,⟨Z2049,Z5623,Z2049,Z2049⟩,⟨Z2830,Z6392,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z657 109),Z3820,(R Z7507 u88 88),(R u109 Z657 109)⟩,⟨Z1421,(R Z5181 u78 78),Z1421,Z1421⟩,⟨(R u107 Z2233 107),(R Z5784 u32 32),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2982,(R Z6541 u92 92),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u43 Z3018 43),Z6592,(R u65 Z24 65)⟩,⟨(R u16 Z782 16),Z3873,Z7534,(R u16 Z782 16)⟩,⟨Z1487,(R (R Z5230 u48 48) u112 112),Z1487,Z1487⟩,⟨(R u107 Z2277 107),(R (R Z5846 u48 48) u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z182,Z3263,(R Z6823 u88 88),Z182⟩,⟨Z1004,(R Z4752 u78 78),Z7702,Z1004⟩,⟨Z1749,(R (R Z5363 u32 32) u93 93),Z1749,Z1749⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6068,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z335,Z3519,(R Z7134 u92 92),Z335⟩,⟨Z1174,(R Z4941 u93 93),Z1174,Z1174⟩,⟨Z1950,(R (R Z5516 u48 48) u112 112),Z1950,Z1950⟩,⟨Z2678,Z6298,Z2678,Z2678⟩⟩,⟨⟨Z489,Z3680,(R Z7423 u88 88),Z489⟩,⟨Z1330,(R (R (R Z5091 u22 22) u78 78) u93 93),Z1330,Z1330⟩,⟨Z2091,(R (R Z5688 u48 48) u112 112),Z2091,Z2091⟩,⟨Z2852,Z6442,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3067,Z6636,(R u1 Z45 1)⟩,⟨Z921,(R (R Z4032 u48 48) u112 112),Z7599,Z921⟩,⟨Z1560,(R (R (R Z5263 u48 48) u93 93) u112 112),Z1560,Z1560⟩,⟨(R u109 Z2319 109),(R Z5906 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3327,Z6853,(R u65 Z221 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z4808 u22 22) u48 48) u112 112),(R Z7738 u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u43 Z1792 43),(R (R Z5408 u48 48) u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),Z6112,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3559,(R Z7203 u88 88),(R u16 Z355 16)⟩,⟨Z1211,(R (R Z4974 u48 48) u112 112),Z1211,Z1211⟩,⟨(R Z1990 u118 118),(R Z5550 u32 32),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2748,Z6332,Z2748,Z2748⟩⟩,⟨⟨(R u43 Z532 43),Z3721,Z7442,(R u43 Z532 43)⟩,⟨(R Z1359 u92 92),(R Z5123 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2170,(R (R (R Z5727 u48 48) u93 93) u112 112),Z2170,Z2170⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),(R Z6472 u88 88),(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u45 Z3125 45),Z6682,(R u1 Z99 1)⟩,⟨Z954,(R (R (R Z4352 u22 22) u48 48) u112 112),(R (R Z7646 u88 88) u92 92),Z954⟩,⟨Z1592,Z5301,Z1592,Z1592⟩,⟨(R u45 Z2339 45),(R Z5982 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z270 u22 22),Z3415,Z6950,(R Z270 u22 22)⟩,⟨(R (R Z1093 u81 81) u93 93),(R Z4860 u32 32),(R Z7778 u118 118),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1862,(R Z5434 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z6150,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3585,(R Z7244 u118 118),(R u16 Z373 16)⟩,⟨Z1279,(R (R (R Z5007 u48 48) u93 93) u112 112),Z1279,Z1279⟩,⟨Z2025,Z5597,Z2025,Z2025⟩,⟨Z2815,Z6368,Z2815,Z2815⟩⟩,⟨⟨Z593,Z3794,Z7466,Z593⟩,⟨Z1399,(R (R Z5150 u32 32) u78 78),Z1399,Z1399⟩,⟨(R u43 Z2214 43),(R Z5771 u32 32),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2962,Z6506,Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z162,(R (R Z3206 u118 118) u128 128),Z6758,Z162⟩,⟨(R Z988 u81 81),(R (R (R Z4572 u32 32) u48 48) u112 112),(R Z7670 u88 88),(R Z988 u81 81)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5329 u93 93),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2496 49),Z6020,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z307,Z3473,(R Z7070 u88 88),Z307⟩,⟨Z1152,(R Z4908 u78 78),Z1152,Z1152⟩,⟨Z1888,(R (R (R Z5483 u22 22) u48 48) u112 112),Z1888,Z1888⟩,⟨Z2660,Z6190,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z437 65),Z3635,(R Z7274 u118 118),(R u65 Z437 65)⟩,⟨Z1314,(R (R Z5050 u48 48) u112 112),Z1314,Z1314⟩,⟨Z2055,(R (R Z5638 u48 48) u112 112),Z2055,Z2055⟩,⟨Z2835,(R Z6404 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z682 16),Z3829,(R Z7512 u92 92),(R u16 Z682 16)⟩,⟨Z1428,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1428,Z1428⟩,⟨(R u107 Z2237 107),(R (R Z5797 u48 48) u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2986,(R Z6552 u92 92),Z2986,Z2986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2991,(R Z6562 u92 92),(R u1 Z5 1)⟩,⟨Z724,Z3845,Z7519,Z724⟩,⟨(R Z1436 u32 32),(R Z5197 u93 93),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨Z2242,(R (R Z5810 u48 48) u112 112),Z2242,Z2242⟩⟩,⟨⟨Z167,Z3211,Z6788,Z167⟩,⟨Z993,(R (R Z4632 u48 48) u112 112),(R Z7679 u88 88),Z993⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),Z5339,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2505 49),Z6044,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z318,Z3495,Z7086,Z318⟩,⟨Z1157,(R (R (R Z4916 u48 48) u78 78) u112 112),Z1157,Z1157⟩,⟨(R u45 Z1905 45),(R (R (R Z5494 u22 22) u48 48) u112 112),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2666,Z6206,Z2666,Z2666⟩⟩,⟨⟨Z459,Z3652,(R Z7288 u118 118),Z459⟩,⟨Z1319,(R Z5076 u78 78),Z1319,Z1319⟩,⟨Z2065,(R (R Z5645 u48 48) u112 112),Z2065,Z2065⟩,⟨Z2840,Z6418,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z3035 107),Z6604,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3880,(R Z7569 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1492,Z5241,Z1492,Z1492⟩,⟨(R u45 Z2306 45),(R (R Z5856 u48 48) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z188,(R u64 (R (R Z3287 u32 32) u48 48) 64),Z6833,Z188⟩,⟨Z1009,(R (R Z4779 u48 48) u112 112),Z7709,Z1009⟩,⟨Z1771,(R (R (R Z5377 u32 32) u48 48) u112 112),Z1771,Z1771⟩,⟨(R u49 Z2526 49),Z6078,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z344,Z3538,Z7140,Z344⟩,⟨Z1189,Z4949,Z1189,Z1189⟩,⟨Z1961,(R (R Z5527 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u49 Z2687 49),(R Z6309 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z505,Z3688,(R Z7429 u88 88),Z505⟩,⟨Z1340,(R (R Z5099 u22 22) u78 78),Z1340,Z1340⟩,⟨(R Z2100 u112 112),(R (R Z5700 u48 48) u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u64 Z2857 64),(R Z6452 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3092,Z6646,(R u65 Z66 65)⟩,⟨Z927,Z4072,Z7607,Z927⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5274 u32 32),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2324 109),Z5958,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3357,(R Z6870 u118 118),(R u65 Z232 65)⟩,⟨(R Z1063 u22 22),Z4826,(R Z7752 u92 92),(R Z1063 u22 22)⟩,⟨(R u107 Z1827 107),(R Z5418 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z6124 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3566,(R Z7227 u88 88),(R u16 Z361 16)⟩,⟨(R (R Z1225 u22 22) u32 32),Z4985,(R (R Z1225 u22 22) u32 32),(R (R Z1225 u22 22) u32 32)⟩,⟨(R Z1995 u118 118),Z5571,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R Z2759 u22 22),Z6342,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u107 Z551 107),Z3737,(R (R Z7449 u92 92) u118 118),(R u107 Z551 107)⟩,⟨Z1364,(R Z5130 u78 78),Z1364,Z1364⟩,⟨Z2178,(R (R (R Z5745 u48 48) u93 93) u112 112),Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R Z6482 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 Z3145 109),Z6702,(R u65 Z117 65)⟩,⟨Z967,(R Z4383 u32 32),(R Z7652 u88 88),Z967⟩,⟨Z1607,Z5307,Z1607,Z1607⟩,⟨Z2382,Z5994,Z2382,Z2382⟩⟩,⟨⟨Z283,Z3437,Z6990,Z283⟩,⟨Z1138,(R (R Z4871 u48 48) u112 112),(R Z7791 u118 118),Z1138⟩,⟨Z1875,(R (R (R Z5449 u22 22) u48 48) u112 112),Z1875,Z1875⟩,⟨Z2639,Z6160,Z2639,Z2639⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3595,(R Z7251 u92 92),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z5018 u32 32),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2038,(R Z5610 u32 32),Z2038,Z2038⟩,⟨Z2820,Z6378,Z2820,Z2820⟩⟩,⟨⟨(R Z615 u92 92),Z3810,Z7498,(R Z615 u92 92)⟩,⟨(R Z1408 u92 92),(R (R Z5155 u32 32) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),(R Z5777 u32 32),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2971,(R Z6518 u118 118),Z2971,Z2971⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2996,Z6574,(R u1 Z14 1)⟩,⟨(R Z772 u80 80),Z3859,(R Z7524 u92 92),(R Z772 u80 80)⟩,⟨Z1468,(R Z5208 u22 22),Z1468,Z1468⟩,⟨(R u43 Z2250 43),(R (R Z5829 u48 48) u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z175,Z3250,Z6800,Z175⟩,⟨Z997,(R (R Z4700 u48 48) u112 112),(R Z7689 u92 92),Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5348,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6054 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z328,Z3501,(R (R Z7108 u88 88) u92 92),Z328⟩,⟨Z1161,Z4924,Z1161,Z1161⟩,⟨(R u109 Z1925 109),(R (R (R Z5500 u22 22) u48 48) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2671,(R Z6218 u118 118),Z2671,Z2671⟩⟩,⟨⟨Z475,Z3658,Z7402,Z475⟩,⟨Z1323,(R Z5080 u78 78),Z1323,Z1323⟩,⟨Z2078,(R Z5660 u93 93),Z2078,Z2078⟩,⟨Z2844,Z6426,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u107 Z3044 107),(R Z6614 u118 118),(R u1 Z38 1)⟩,⟨Z898,Z3884,(R Z7584 u118 118),Z898⟩,⟨Z1529,(R Z5248 u32 32),Z1529,Z1529⟩,⟨(R u45 Z2312 45),(R (R Z5865 u48 48) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z192,Z3320,(R Z6842 u92 92),Z192⟩,⟨Z1019,(R (R Z4794 u48 48) u112 112),(R Z7728 u118 118),Z1019⟩,⟨Z1778,Z5391,Z1778,Z1778⟩,⟨(R u49 Z2530 49),(R Z6088 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z348,Z3546,(R Z7190 u88 88),Z348⟩,⟨Z1193,(R Z4958 u22 22),Z1193,Z1193⟩,⟨Z1966,(R (R (R Z5537 u48 48) u93 93) u112 112),Z1966,Z1966⟩,⟨(R u113 Z2718 113),Z6318,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z509,Z3710,Z7435,Z509⟩,⟨Z1350,(R (R (R Z5110 u48 48) u78 78) u112 112),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5711 u32 32) u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2863,(R Z6458 u88 88),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3102 u92 92),(R Z6660 u118 118),(R u65 Z70 65)⟩,⟨(R Z932 u81 81),(R Z4184 u78 78),(R Z7637 u88 88),(R Z932 u81 81)⟩,⟨Z1585,(R (R Z5287 u48 48) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2328 109),Z5970,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z244,Z3375,Z6892,Z244⟩,⟨Z1071,Z4835,(R (R Z7759 u92 92) u118 118),Z1071⟩,⟨Z1849,(R Z5423 u22 22),Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z6134,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z3574,(R Z7231 u88 88),Z366⟩,⟨Z1255,Z4990,Z1255,Z1255⟩,⟨Z2012,(R (R Z5579 u48 48) u112 112),Z2012,Z2012⟩,⟨Z2796,(R Z6354 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u107 Z558 107),Z3763,Z7454,(R u107 Z558 107)⟩,⟨Z1371,(R Z5134 u78 78),Z1371,Z1371⟩,⟨Z2201,(R Z5760 u32 32),Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R Z6494 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3171 64),Z6722,(R u65 Z128 65)⟩,⟨Z979,(R (R Z4493 u48 48) u112 112),(R (R Z7656 u88 88) u118 118),Z979⟩,⟨Z1617,(R Z5319 u22 22),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6006,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z292,Z3456,Z7002,Z292⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z4894 u48 48) u112 112),(R Z7823 u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1880,(R (R Z5456 u22 22) u93 93),Z1880,Z1880⟩,⟨Z2648,Z6176,Z2648,Z2648⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3601,Z7263,(R (R Z404 u80 80) u88 88)⟩,⟨Z1307,(R (R Z5031 u48 48) u112 112),Z1307,Z1307⟩,⟨Z2046,(R Z5614 u32 32),Z2046,Z2046⟩,⟨Z2827,(R Z6386 u118 118),Z2827,Z2827⟩⟩,⟨⟨(R u45 Z622 45),Z3816,(R Z7504 u88 88),(R u45 Z622 45)⟩,⟨Z1415,(R (R (R Z5173 u48 48) u78 78) u112 112),Z1415,Z1415⟩,⟨(R u107 Z2229 107),(R (R (R Z5781 u32 32) u48 48) u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2976,(R Z6536 u92 92),Z2976,Z2976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u43 Z3005 43),(R Z6586 u118 118),(R u65 Z20 65)⟩,⟨Z776,Z3864,(R Z7529 u92 92),Z776⟩,⟨Z1475,Z5223,Z1475,Z1475⟩,⟨(R u107 Z2271 107),(R (R Z5838 u48 48) u112 112),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z179,(R Z3260 u128 128),Z6812,Z179⟩,⟨Z1001,Z4738,(R Z7694 u92 92),Z1001⟩,⟨Z1743,Z5355,Z1743,Z1743⟩,⟨(R u113 Z2515 113),(R Z6061 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z332,Z3512,Z7125,Z332⟩,⟨Z1167,Z4934,Z1167,Z1167⟩,⟨Z1943,(R Z5510 u93 93),Z1943,Z1943⟩,⟨Z2675,Z6227,Z2675,Z2675⟩⟩,⟨⟨Z483,Z3672,Z7412,Z483⟩,⟨Z1327,(R Z5086 u78 78),Z1327,Z1327⟩,⟨Z2085,(R Z5671 u32 32),Z2085,Z2085⟩,⟨(R u64 Z2849 64),(R Z6436 u118 118),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3056,Z6630,(R u1 Z42 1)⟩,⟨Z907,Z3891,(R Z7594 u92 92),Z907⟩,⟨(R (R Z1545 u22 22) u32 32),Z5257,(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u109 Z2316 109),Z5869,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3324,Z6850,(R u1 Z200 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4801 u22 22),(R Z7735 u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1782,Z5402,Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z6096,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z352,Z3553,Z7196,Z352⟩,⟨(R Z1198 u88 88),(R Z4963 u22 22),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1976,(R Z5547 u32 32),Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z6326,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3716,Z7439,(R u43 Z519 43)⟩,⟨(R Z1354 u92 92),(R (R Z5117 u32 32) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5715 u32 32) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2889 u88 88) u118 118),(R Z6466 u88 88),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 Z3108 45),(R Z6676 u118 118),(R u1 Z89 1)⟩,⟨Z941,Z4312,(R Z7641 u88 88),Z941⟩,⟨Z1589,Z5297,Z1589,Z1589⟩,⟨(R u45 Z2336 45),Z5978,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z262,Z3388,Z6944,Z262⟩,⟨(R (R Z1089 u81 81) u93 93),(R (R Z4849 u32 32) u93 93),Z7774,(R (R Z1089 u81 81) u93 93)⟩,⟨Z1858,(R Z5431 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z6142,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3581,(R Z7238 u92 92),(R u16 Z370 16)⟩,⟨Z1275,Z4999,Z1275,Z1275⟩,⟨Z2021,Z5584,Z2021,Z2021⟩,⟨Z2807,(R Z6362 u92 92),Z2807,Z2807⟩⟩,⟨⟨Z579,Z3773,Z7459,Z579⟩,⟨Z1385,(R (R Z5146 u78 78) u93 93),Z1385,Z1385⟩,⟨Z2205,(R Z5765 u32 32),Z2205,Z2205⟩,⟨Z2957,Z6499,Z2957,Z2957⟩⟩⟩,⟨⟨⟨Z157,Z3191,Z6742,Z157⟩,⟨(R Z984 u81 81),(R Z4560 u32 32),(R (R Z7663 u88 88) u118 118),(R Z984 u81 81)⟩,⟨(R Z1621 u93 93),(R Z5324 u22 22),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2491 49),(R Z6014 u118 118),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3463,Z7006,(R Z298 u78 78)⟩,⟨Z1149,Z4901,Z7834,Z1149⟩,⟨Z1885,(R (R Z5469 u22 22) u32 32),Z1885,Z1885⟩,⟨Z2653,(R Z6185 u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z423 1),Z3620,Z7269,(R u1 Z423 1)⟩,⟨Z1311,(R (R Z5047 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2050,(R (R Z5627 u48 48) u112 112),Z2050,Z2050⟩,⟨Z2831,Z6394,Z2831,Z2831⟩⟩,⟨⟨(R u109 Z659 109),Z3821,(R (R Z7508 u88 88) u118 118),(R u109 Z659 109)⟩,⟨Z1422,(R (R (R Z5183 u48 48) u78 78) u112 112),Z1422,Z1422⟩,⟨(R u107 Z2234 107),(R Z5785 u32 32),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2983,(R Z6542 u92 92),Z2983,Z2983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u43 Z3019 43),Z6593,(R u65 Z25 65)⟩,⟨(R u16 Z788 16),Z3874,(R Z7535 u118 118),(R u16 Z788 16)⟩,⟨Z1488,Z5231,Z1488,Z1488⟩,⟨(R u107 Z2278 107),Z5850,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z184,(R u64 Z3265 64),(R Z6824 u88 88),Z184⟩,⟨Z1005,(R (R Z4753 u22 22) u78 78),Z7703,Z1005⟩,⟨Z1754,(R (R (R Z5368 u48 48) u93 93) u112 112),Z1754,Z1754⟩,⟨Z2522,Z6070,Z2522,Z2522⟩⟩,⟨⟨Z336,Z3521,(R Z7135 u92 92),Z336⟩,⟨Z1185,(R Z4942 u32 32),Z1185,Z1185⟩,⟨Z1953,Z5517,Z1953,Z1953⟩,⟨Z2679,Z6300,Z2679,Z2679⟩⟩,⟨⟨Z495,Z3682,(R (R Z7424 u88 88) u92 92),Z495⟩,⟨Z1332,(R (R Z5094 u22 22) u78 78),Z1332,Z1332⟩,⟨Z2094,Z5692,Z2094,Z2094⟩,⟨Z2853,Z6444,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3068,(R Z6638 u118 118),(R u65 Z62 65)⟩,⟨Z922,Z4056,Z7600,Z922⟩,⟨Z1563,(R Z5265 u93 93),Z1563,Z1563⟩,⟨(R u109 Z2320 109),(R Z5907 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3328,Z6854,(R u65 Z225 65)⟩,⟨Z1042,(R Z4809 u22 22),(R Z7739 u92 92),Z1042⟩,⟨Z1807,(R (R Z5409 u48 48) u112 112),Z1807,Z1807⟩,⟨(R u113 Z2558 113),Z6114,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z3560,(R Z7205 u92 92),Z356⟩,⟨Z1220,Z4979,Z1220,Z1220⟩,⟨Z1991,(R (R Z5554 u48 48) u112 112),Z1991,Z1991⟩,⟨Z2751,(R Z6334 u118 118),Z2751,Z2751⟩⟩,⟨⟨(R u107 Z542 107),Z3722,(R Z7444 u92 92),(R u107 Z542 107)⟩,⟨Z1360,(R Z5125 u78 78),Z1360,Z1360⟩,⟨Z2173,(R (R (R Z5733 u48 48) u93 93) u112 112),Z2173,Z2173⟩,⟨Z2893,(R Z6474 u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 Z3134 109),(R Z6690 u118 118),(R u1 Z100 1)⟩,⟨Z957,(R Z4356 u22 22),(R (R Z7647 u88 88) u92 92),Z957⟩,⟨Z1603,(R (R Z5303 u48 48) u112 112),Z1603,Z1603⟩,⟨(R u109 Z2360 109),(R Z5984 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z272 u22 22),Z3417,Z6951,(R Z272 u22 22)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z4861 u32 32),Z7779,(R (R Z1094 u81 81) u93 93)⟩,⟨Z1863,(R Z5435 u22 22),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6152,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z3589,Z7246,Z380⟩,⟨Z1283,(R Z5013 u32 32),Z1283,Z1283⟩,⟨Z2028,(R (R Z5598 u32 32) u93 93),Z2028,Z2028⟩,⟨Z2816,Z6370,Z2816,Z2816⟩⟩,⟨⟨Z606,Z3795,Z7477,Z606⟩,⟨Z1401,(R (R Z5151 u32 32) u78 78),Z1401,Z1401⟩,⟨(R u43 Z2216 43),(R Z5773 u32 32),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2965,Z6508,Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z163,(R Z3207 u128 128),Z6782,Z163⟩,⟨Z989,(R Z4576 u32 32),(R Z7673 u88 88),Z989⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5330 u32 32),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2497 49),Z6022,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z308,Z3488,Z7071,Z308⟩,⟨Z1153,(R Z4909 u78 78),Z1153,Z1153⟩,⟨Z1889,(R Z5484 u22 22),Z1889,Z1889⟩,⟨Z2661,(R Z6194 u92 92),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z440 65),Z3637,Z7276,(R u65 Z440 65)⟩,⟨Z1315,(R (R Z5063 u32 32) u78 78),Z1315,Z1315⟩,⟨Z2056,Z5640,Z2056,Z2056⟩,⟨Z2836,Z6406,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z683 16),Z3830,Z7513,(R u16 Z683 16)⟩,⟨Z1429,(R Z5187 u78 78),Z1429,Z1429⟩,⟨(R u107 Z2238 107),(R (R Z5802 u48 48) u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2987,(R (R Z6554 u92 92) u118 118),Z2987,Z2987⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2993,(R Z6564 u92 92),(R u1 Z8 1)⟩,⟨(R u16 Z732 16),Z3847,Z7520,(R u16 Z732 16)⟩,⟨(R Z1438 u32 32),(R Z5198 u32 32),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u43 Z2244 43),(R (R Z5823 u48 48) u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z172,(R u64 Z3220 64),(R Z6794 u88 88),Z172⟩,⟨Z994,(R (R Z4656 u48 48) u112 112),(R Z7680 u88 88),Z994⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5342 u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6048,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z320,Z3496,Z7092,Z320⟩,⟨Z1158,(R Z4917 u78 78),Z1158,Z1158⟩,⟨Z1913,(R Z5495 u22 22),Z1913,Z1913⟩,⟨Z2667,Z6208,Z2667,Z2667⟩⟩,⟨⟨Z466,Z3653,(R Z7399 u88 88),Z466⟩,⟨Z1320,(R (R Z5077 u78 78) u93 93),Z1320,Z1320⟩,⟨Z2068,(R (R Z5646 u48 48) u112 112),Z2068,Z2068⟩,⟨Z2841,Z6420,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u107 Z3037 107),Z6608,(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3881,(R Z7571 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1519,(R (R Z5242 u48 48) u112 112),Z1519,Z1519⟩,⟨(R u45 Z2309 45),Z5862,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z189,(R u64 (R (R Z3290 u32 32) u48 48) 64),Z6837,Z189⟩,⟨Z1013,Z4787,Z7716,Z1013⟩,⟨Z1772,(R Z5378 u32 32),Z1772,Z1772⟩,⟨(R u49 Z2527 49),Z6082,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z345,Z3539,(R Z7141 u118 118),Z345⟩,⟨Z1190,(R Z4952 u22 22),Z1190,Z1190⟩,⟨Z1962,Z5529,Z1962,Z1962⟩,⟨(R u49 Z2688 49),(R Z6310 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3690,(R Z7431 u88 88),(R Z506 u78 78)⟩,⟨Z1341,(R Z5103 u78 78),Z1341,Z1341⟩,⟨(R Z2101 u112 112),(R (R Z5701 u48 48) u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u64 Z2858 64),(R (R Z6453 u88 88) u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3099 u128 128),Z6648,(R u65 Z67 65)⟩,⟨Z928,Z4076,(R (R Z7633 u88 88) u92 92),Z928⟩,⟨Z1572,(R Z5275 u32 32),Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z5960,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3359,Z6871,(R u65 Z233 65)⟩,⟨(R Z1064 u22 22),Z4830,(R Z7754 u92 92),(R Z1064 u22 22)⟩,⟨(R u107 Z1828 107),(R Z5419 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),Z6126,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z363,Z3569,(R (R Z7228 u88 88) u92 92),Z363⟩,⟨(R Z1226 u32 32),(R (R Z4986 u48 48) u112 112),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z1996,(R (R Z5572 u48 48) u112 112),Z1996,Z1996⟩,⟨(R Z2760 u22 22),Z6344,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u107 Z554 107),Z3739,(R Z7450 u92 92),(R u107 Z554 107)⟩,⟨Z1365,(R Z5131 u78 78),Z1365,Z1365⟩,⟨Z2180,(R (R (R Z5746 u48 48) u93 93) u112 112),Z2180,Z2180⟩,⟨(R u113 Z2924 113),(R Z6484 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3158,Z6704,(R u65 Z118 65)⟩,⟨Z968,(R (R Z4404 u48 48) u112 112),(R Z7653 u88 88),Z968⟩,⟨Z1608,Z5310,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5998,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z285,Z3451,(R Z6992 u92 92),Z285⟩,⟨(R Z1142 u88 88),(R (R Z4878 u48 48) u112 112),(R Z7808 u118 118),(R Z1142 u88 88)⟩,⟨Z1876,(R Z5450 u22 22),Z1876,Z1876⟩,⟨Z2645,Z6162,Z2645,Z2645⟩⟩,⟨⟨(R Z401 u80 80),Z3596,(R (R Z7253 u92 92) u118 118),(R Z401 u80 80)⟩,⟨(R Z1304 u81 81),(R Z5019 u32 32),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2041,(R Z5611 u32 32),Z2041,Z2041⟩,⟨Z2821,Z6380,Z2821,Z2821⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3811,(R Z7501 u88 88),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1409 u92 92),(R (R Z5156 u32 32) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),(R Z5778 u32 32),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2972,(R Z6520 u118 118),Z2972,Z2972⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2997,Z6578,(R u1 Z16 1)⟩,⟨(R Z773 u80 80),Z3860,(R Z7525 u92 92),(R Z773 u80 80)⟩,⟨Z1469,(R Z5210 u22 22),Z1469,Z1469⟩,⟨(R u43 Z2251 43),(R (R Z5830 u48 48) u112 112),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z176,Z3252,Z6801,Z176⟩,⟨Z998,(R (R Z4704 u48 48) u112 112),(R Z7691 u92 92),Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5349,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6056 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z329,Z3503,(R Z7109 u88 88),Z329⟩,⟨Z1162,Z4925,Z1162,Z1162⟩,⟨(R u109 Z1930 109),(R (R (R Z5501 u22 22) u48 48) u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2672,(R Z6220 u118 118),Z2672,Z2672⟩⟩,⟨⟨Z477,Z3661,Z7403,Z477⟩,⟨Z1324,(R Z5082 u78 78),Z1324,Z1324⟩,⟨Z2079,(R (R (R Z5667 u32 32) u48 48) u112 112),Z2079,Z2079⟩,⟨(R u64 Z2845 64),Z6428,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u107 Z3045 107),(R Z6616 u118 118),(R u1 Z39 1)⟩,⟨(R Z904 u22 22),Z3887,Z7585,(R Z904 u22 22)⟩,⟨Z1538,Z5251,Z1538,Z1538⟩,⟨(R u109 Z2313 109),(R (R Z5866 u48 48) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z193,Z3321,(R Z6843 u92 92),Z193⟩,⟨Z1025,Z4798,Z7730,Z1025⟩,⟨Z1779,Z5393,Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z6090,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z349,Z3547,Z7191,Z349⟩,⟨Z1194,(R Z4960 u22 22),Z1194,Z1194⟩,⟨Z1967,(R Z5539 u93 93),Z1967,Z1967⟩,⟨(R u113 Z2719 113),Z6320,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3712,Z7436,(R Z510 u78 78)⟩,⟨Z1351,(R Z5111 u78 78),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R (R Z5712 u32 32) u48 48) u93 93) u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,(R Z6460 u88 88),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3103 u92 92) u128 128),Z6664,(R u65 Z71 65)⟩,⟨(R Z933 u81 81),Z4207,(R Z7638 u88 88),(R Z933 u81 81)⟩,⟨Z1586,Z5289,Z1586,Z1586⟩,⟨Z2329,Z5972,Z2329,Z2329⟩⟩,⟨⟨Z247,Z3378,(R Z6907 u92 92),Z247⟩,⟨Z1072,Z4836,(R Z7761 u92 92),Z1072⟩,⟨Z1850,(R (R (R Z5426 u22 22) u48 48) u112 112),Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6136,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3575,(R Z7233 u88 88),(R u16 Z367 16)⟩,⟨Z1261,(R Z4992 u32 32),Z1261,Z1261⟩,⟨Z2017,(R (R Z5580 u48 48) u112 112),Z2017,Z2017⟩,⟨Z2797,(R Z6356 u88 88),Z2797,Z2797⟩⟩,⟨⟨Z565,Z3765,Z7455,Z565⟩,⟨Z1381,(R Z5136 u78 78),Z1381,Z1381⟩,⟨Z2202,(R Z5762 u32 32),Z2202,Z2202⟩,⟨Z2942,(R Z6496 u92 92),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3173 64),Z6725,(R u65 Z130 65)⟩,⟨Z980,(R (R Z4495 u48 48) u112 112),(R Z7657 u88 88),Z980⟩,⟨Z1618,(R Z5321 u22 22),Z1618,Z1618⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6008,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3458,Z7003,(R Z294 u78 78)⟩,⟨(R Z1146 u118 118),(R (R Z4895 u48 48) u112 112),(R Z7827 u118 118),(R Z1146 u118 118)⟩,⟨Z1882,(R (R (R (R Z5459 u22 22) u48 48) u93 93) u112 112),Z1882,Z1882⟩,⟨Z2650,Z6178,Z2650,Z2650⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3602,Z7265,(R (R Z405 u80 80) u88 88)⟩,⟨Z1308,(R (R Z5037 u48 48) u112 112),Z1308,Z1308⟩,⟨Z2047,(R Z5615 u32 32),Z2047,Z2047⟩,⟨Z2828,(R Z6388 u118 118),Z2828,Z2828⟩⟩,⟨⟨(R u45 Z628 45),Z3817,(R Z7505 u88 88),(R u45 Z628 45)⟩,⟨Z1416,(R (R (R Z5178 u48 48) u78 78) u112 112),Z1416,Z1416⟩,⟨(R u107 Z2230 107),(R (R (R Z5782 u32 32) u48 48) u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2978,(R Z6538 u92 92),Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z3007 43),(R Z6588 u118 118),(R u65 Z21 65)⟩,⟨(R u16 Z778 16),Z3866,Z7532,(R u16 Z778 16)⟩,⟨Z1477,(R Z5224 u93 93),Z1477,Z1477⟩,⟨(R u107 Z2272 107),(R (R Z5844 u48 48) u112 112),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z180,(R Z3261 u128 128),(R (R Z6819 u88 88) u92 92),Z180⟩,⟨Z1002,(R (R Z4746 u48 48) u112 112),(R Z7695 u92 92),Z1002⟩,⟨Z1744,Z5357,Z1744,Z1744⟩,⟨(R u113 Z2516 113),(R Z6062 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z333,Z3514,Z7126,Z333⟩,⟨Z1168,Z4939,Z1168,Z1168⟩,⟨Z1947,(R Z5511 u32 32),Z1947,Z1947⟩,⟨Z2676,Z6294,Z2676,Z2676⟩⟩,⟨⟨Z485,Z3675,(R Z7413 u92 92),Z485⟩,⟨Z1328,(R (R Z5088 u22 22) u78 78),Z1328,Z1328⟩,⟨Z2087,(R (R Z5675 u48 48) u112 112),Z2087,Z2087⟩,⟨Z2850,Z6438,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3063 64),Z6632,(R u1 Z43 1)⟩,⟨(R Z908 u22 22),Z3997,(R Z7595 u92 92),(R Z908 u22 22)⟩,⟨Z1556,(R (R Z5258 u32 32) u93 93),Z1556,Z1556⟩,⟨(R u109 Z2317 109),Z5872,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3325,Z6851,(R u1 Z201 1)⟩,⟨(R Z1038 u88 88),(R (R Z4803 u22 22) u32 32),(R Z7736 u92 92),(R Z1038 u88 88)⟩,⟨Z1784,(R (R Z5403 u48 48) u112 112),Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z6102,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z3555,(R Z7198 u118 118),Z353⟩,⟨Z1207,Z4967,Z1207,Z1207⟩,⟨Z1982,(R Z5548 u32 32),Z1982,Z1982⟩,⟨(R Z2731 u118 118),Z6328,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u43 Z522 43),Z3718,(R Z7440 u118 118),(R u43 Z522 43)⟩,⟨(R Z1356 u92 92),(R Z5121 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2155,(R (R Z5716 u32 32) u93 93),Z2155,Z2155⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),(R Z6468 u88 88),(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u45 Z3115 45),Z6678,(R u1 Z91 1)⟩,⟨Z945,(R Z4319 u22 22),(R (R Z7643 u88 88) u92 92),Z945⟩,⟨Z1590,(R (R Z5298 u48 48) u112 112),Z1590,Z1590⟩,⟨(R u45 Z2337 45),Z5980,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z265,Z3405,(R Z6947 u88 88),Z265⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R (R Z4854 u48 48) u93 93) u112 112),Z7776,(R (R Z1090 u81 81) u93 93)⟩,⟨Z1859,(R (R Z5432 u22 22) u93 93),Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z6144,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3582,Z7240,(R u16 Z371 16)⟩,⟨Z1276,Z5001,Z1276,Z1276⟩,⟨Z2022,(R Z5588 u32 32),Z2022,Z2022⟩,⟨Z2809,(R Z6364 u92 92),Z2809,Z2809⟩⟩,⟨⟨(R u16 Z582 16),Z3774,(R Z7464 u118 118),(R u16 Z582 16)⟩,⟨Z1386,(R (R Z5148 u32 32) u78 78),Z1386,Z1386⟩,⟨Z2206,(R Z5766 u32 32),Z2206,Z2206⟩,⟨Z2958,Z6502,Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z160,Z3203,(R Z6754 u92 92),Z160⟩,⟨(R Z985 u81 81),(R (R (R Z4569 u32 32) u48 48) u112 112),(R Z7664 u88 88),(R Z985 u81 81)⟩,⟨(R Z1622 u93 93),Z5327,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2492 49),(R Z6016 u118 118),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3464,(R Z7041 u88 88),(R Z299 u78 78)⟩,⟨Z1150,(R Z4905 u78 78),(R Z7837 u118 118),Z1150⟩,⟨Z1886,(R (R (R Z5476 u22 22) u48 48) u112 112),Z1886,Z1886⟩,⟨Z2654,(R Z6186 u88 88),Z2654,Z2654⟩⟩,⟨⟨Z429,Z3632,Z7270,Z429⟩,⟨Z1312,(R (R Z5048 u48 48) u112 112),Z1312,Z1312⟩,⟨Z2052,Z5629,Z2052,Z2052⟩,⟨Z2833,Z6396,Z2833,Z2833⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3823,(R Z7509 u88 88),(R (R Z665 u78 78) u93 93)⟩,⟨Z1423,(R (R (R Z5184 u48 48) u78 78) u112 112),Z1423,Z1423⟩,⟨(R u107 Z2235 107),(R Z5786 u32 32),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2984,(R Z6546 u92 92),Z2984,Z2984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u107 Z3028 107),Z6594,(R u65 Z27 65)⟩,⟨(R (R (R u16 Z802 16) u32 32) u48 48),Z3875,Z7536,(R (R (R u16 Z802 16) u32 32) u48 48)⟩,⟨Z1489,Z5232,Z1489,Z1489⟩,⟨(R Z2294 u112 112),(R (R Z5853 u48 48) u112 112),(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨Z185,(R u64 Z3266 64),(R Z6829 u92 92),Z185⟩,⟨Z1006,(R Z4754 u78 78),Z7705,Z1006⟩,⟨Z1755,(R Z5372 u93 93),Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z6072,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z340,Z3522,Z7137,Z340⟩,⟨Z1186,Z4944,Z1186,Z1186⟩,⟨Z1955,Z5519,Z1955,Z1955⟩,⟨Z2680,(R Z6304 u88 88),Z2680,Z2680⟩⟩,⟨⟨Z499,Z3683,(R Z7425 u88 88),Z499⟩,⟨Z1333,(R (R Z5096 u22 22) u78 78),Z1333,Z1333⟩,⟨(R Z2096 u112 112),(R (R Z5693 u48 48) u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u64 Z2854 64),(R Z6449 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3070 64),(R Z6640 u118 118),(R u65 Z63 65)⟩,⟨Z923,Z4059,(R Z7601 u118 118),Z923⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5267 u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2321 109),Z5943,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3337,Z6857,(R u65 Z226 65)⟩,⟨Z1056,Z4813,(R (R Z7744 u92 92) u118 118),Z1056⟩,⟨(R u107 Z1815 107),(R (R Z5410 u48 48) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2574 u118 118),Z6118,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u16 Z358 16),Z3561,Z7206,(R u16 Z358 16)⟩,⟨(R (R Z1222 u22 22) u32 32),(R Z4981 u32 32),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨(R Z1992 u118 118),(R (R Z5561 u48 48) u112 112),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R Z2756 u22 22),(R Z6336 u118 118),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u107 Z545 107),Z3724,(R Z7445 u92 92),(R u107 Z545 107)⟩,⟨Z1361,(R (R Z5127 u78 78) u93 93),Z1361,Z1361⟩,⟨Z2175,(R (R (R Z5738 u48 48) u93 93) u112 112),Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R Z6476 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u109 Z3137 109),(R Z6692 u118 118),(R u1 Z101 1)⟩,⟨Z958,(R Z4359 u22 22),(R (R (R Z7648 u88 88) u92 92) u118 118),Z958⟩,⟨Z1604,(R (R Z5304 u48 48) u112 112),Z1604,Z1604⟩,⟨(R u109 Z2361 109),Z5986,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z273 u22 22),Z3432,(R Z6971 u88 88),(R Z273 u22 22)⟩,⟨Z1126,(R (R (R Z4863 u32 32) u48 48) u112 112),(R Z7783 u118 118),Z1126⟩,⟨Z1866,(R (R (R Z5438 u22 22) u48 48) u112 112),Z1866,Z1866⟩,⟨Z2626,(R Z6154 u118 118),Z2626,Z2626⟩⟩,⟨⟨Z383,Z3591,(R Z7248 u92 92),Z383⟩,⟨Z1284,(R Z5015 u32 32),Z1284,Z1284⟩,⟨Z2029,(R Z5600 u93 93),Z2029,Z2029⟩,⟨Z2817,Z6372,Z2817,Z2817⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3797,(R Z7489 u88 88),(R (R Z612 u80 80) u92 92)⟩,⟨Z1403,(R (R (R (R Z5152 u32 32) u48 48) u78 78) u112 112),Z1403,Z1403⟩,⟨(R u43 Z2222 43),(R (R (R Z5774 u32 32) u48 48) u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2966,Z6510,Z2966,Z2966⟩⟩⟩,⟨⟨⟨Z164,(R (R Z3208 u118 118) u128 128),(R Z6783 u92 92),Z164⟩,⟨Z990,(R Z4584 u32 32),(R (R Z7674 u88 88) u118 118),Z990⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),Z5331,(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨(R u49 Z2499 49),Z6032,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z309,Z3489,Z7073,Z309⟩,⟨Z1154,(R (R Z4911 u32 32) u78 78),Z1154,Z1154⟩,⟨Z1890,(R Z5485 u22 22),Z1890,Z1890⟩,⟨Z2662,(R Z6196 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z446 65),Z3639,(R Z7279 u118 118),(R u65 Z446 65)⟩,⟨Z1316,(R (R (R Z5068 u48 48) u78 78) u112 112),Z1316,Z1316⟩,⟨Z2059,Z5641,Z2059,Z2059⟩,⟨Z2837,(R Z6410 u92 92),Z2837,Z2837⟩⟩,⟨⟨(R u16 Z685 16),Z3837,Z7514,(R u16 Z685 16)⟩,⟨Z1433,(R Z5190 u78 78),Z1433,Z1433⟩,⟨(R u107 Z2239 107),(R (R Z5807 u48 48) u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2988,(R (R Z6556 u92 92) u118 118),Z2988,Z2988⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41293 ok41293)
