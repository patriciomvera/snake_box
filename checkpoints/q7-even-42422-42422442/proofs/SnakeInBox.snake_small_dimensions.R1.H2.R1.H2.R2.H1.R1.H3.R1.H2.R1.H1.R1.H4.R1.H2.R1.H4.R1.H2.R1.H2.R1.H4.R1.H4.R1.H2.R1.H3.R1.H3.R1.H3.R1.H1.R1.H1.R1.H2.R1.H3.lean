import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s38000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884494345342271550) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 105562780467216) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342661) (lf 9371729708147047514152) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 738668408241160206) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 3227943) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154468879) (lf 7084261376612771282968) (lf 3154468879) (lf 3154468879)) (node (lf 15772278987) (lf 139646433230906) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 1153051257985663012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7600842263877932630150) (lf 3178857) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 11677417518) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 1044957720237375526) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 936856480001851452) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 13087801408) (lf 10671546515) (lf 10671546515)) (node (lf 4362575931) (lf 131955086458956) (lf 4362575931) (lf 4362575931)) (node (lf 2023575) (lf 882780298319200264) (lf 2023575) (lf 2023575)) (lf 134705544077493))) (node (node (node (lf 1597587) (lf 141304359002305) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 6641584550441164013584) (lf 7046766631) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 9371810772940340330536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 8707601874500905631764) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3440955) (lf 2885804043) (lf 2885804043)) (node (lf 105015105904807) (lf 819738698957897752) (lf 105015105904807) (lf 105015105904807)) (node (lf 130305886871749) (lf 8855355999663247949896) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 1153025969352065062) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435957257) (lf 3424633) (lf 5435957257) (lf 5435957257)) (node (lf 134702322573477) (lf 113261777895476) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 116012436029500) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584211053) (lf 140753863868476) (lf 7584211053) (lf 7584211053))) (node (node (lf 3959676955) (lf 983107) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956087) (lf 983136) (lf 69823350956087) (lf 69823350956087)) (node (lf 761931) (lf 666609714691473420) (lf 761931) (lf 761931)) (lf 17114783927))) (node (node (node (lf 11074183301) (lf 3178761) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 7527172381168909221904) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 864786790262194222) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 6272640672762163413028) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79174300680324) (lf 3359055) (lf 79174300680324) (lf 79174300680324)) (node (lf 532527) (lf 1143997876692320280) (lf 532527) (lf 532527)) (node (lf 8707854109071898132620) (lf 1004392885984198664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 8707718980185845383210) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 16577454263) (lf 138550679928886) (lf 16577454263) (lf 16577454263)) (node (lf 64327135043605) (lf 140753864745076) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 1153055660595642472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080579601) (lf 98966985719860) (lf 2080579601) (lf 2080579601)) (node (lf 140200686117047) (lf 756691606870229022) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826971) (lf 1153012773467504652) (lf 1826971) (lf 1826971)) (lf 8523833403))) (node (node (node (lf 7305658333200028598407) (lf 3375385) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4093992973) (lf 95667712540696) (lf 4093992973) (lf 4093992973)) (node (lf 128106595131529) (lf 7379562419573154644020) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 936838887815741476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96216999387275) (lf 3359067) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583834153) (lf 95668786282536) (lf 7583834153) (lf 7583834153)) (node (lf 8781650092566125297806) (lf 140751649472524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 936846584397135922) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136283269) (lf 10940039198) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565331554456) (lf 12885688384) (lf 105565331554456) (lf 105565331554456)) (node (lf 729111) (lf 8560027915313891016712) (lf 729111) (lf 729111)) (lf 68727597867123)) (node (node (lf 1351843) (lf 138551552344184) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 1144001175226892318) (lf 532543) (lf 532543)) (node (lf 16980353237) (lf 1062926485121630220) (lf 16980353237) (lf 16980353237)) (lf 141304224768237)))) (node (node (node (node (lf 1138821) (lf 141304358985919) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 116557896908816) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 8855247895680004816936) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 855761998687207438) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111941) (lf 3244337) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468967) (lf 9371657641756916432920) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921925) (lf 900825485033406528) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855486620552901755048) (lf 7010528451209908797478) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187857) (lf 3391851) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 113261375242286) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 122606955495466) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 140750642249788) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 116562057658446) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 140746615652360) (lf 5973385241) (lf 5973385241)) (lf 1103514964915290292))) (node (node (node (lf 2483101701) (lf 1157564759124345024) (lf 2483101701) (lf 2483101701)) (node (lf 7046766601) (lf 8855193839290336739344) (lf 7046766601) (lf 7046766601)) (node (lf 15503843527) (lf 8855355982071061905448) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 9002758786880050085908) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746027) (lf 83569326637080) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323589) (lf 8855392028460266979400) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 7010564482205951082538) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059465) (lf 3539321) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 12080578612) (lf 134702322458773) (lf 134702322458773)) (node (lf 941365585509941392) (lf 129749620613180) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129722695761) (lf 1153055658179723332) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86871821664394) (lf 17046986878) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638576148527) (lf 138554572243056) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007699) (lf 6567779557548658819084) (lf 1007699) (lf 1007699)) (lf 13872496543863466164312))) (node (node (node (lf 1006706695) (lf 3326217) (lf 1006706695) (lf 1006706695)) (node (lf 95668988559498) (lf 9371846788543219826704) (lf 95668988559498) (lf 95668988559498)) (node (lf 99135754527523827993837576) (lf 7379562416274619760686) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 765702100633337892) (lf 7449927719) (lf 7449927719))) (node (node (lf 112159649513604) (lf 3211601) (lf 112159649513604) (lf 112159649513604)) (node (lf 3154452497) (lf 100066161770526) (lf 3154452497) (lf 3154452497)) (node (lf 61028331806791) (lf 140752454746120) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091597) (lf 8707746001783609655338) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220629) (lf 10939924496) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 13690830906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 630578718649188360) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1085498367919587536)) (node (node (lf 6509813777) (lf 109962102112314) (lf 6509813777) (lf 6509813777)) (node (lf 105015642808479) (lf 783713200473751582) (lf 105015642808479) (lf 105015642808479)) (node (lf 2056395) (lf 7231889365801174908940) (lf 2056395) (lf 2056395)) (lf 16980599019))) (node (node (node (lf 40134926016521) (lf 3359007) (lf 40134926016521) (lf 40134926016521)) (node (lf 303117) (lf 105563317338136) (lf 303117) (lf 303117)) (node (lf 128107668906121) (lf 7600977391653600460852) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 1098968476816998436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 105564391079976) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 1004393987374891044) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438094895) (lf 140749434224690) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822230218758660702340) (lf 13087604776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638710399027) (lf 139650862661696) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777875) (lf 747672308961034248) (lf 1777875) (lf 1777875)) (lf 68727597867093)) (node (node (lf 1351717) (lf 684626312090026000) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 9371810767442782191646) (lf 565315) (lf 565315)) (node (lf 778319) (lf 7674728317161321299980) (lf 778319) (lf 778319)) (lf 141304224653533)))) (node (node (node (node (lf 1138823) (lf 140204578824383) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 138548129792016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412634141899923931268) (lf 9371765736944066543656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1071934784022216718) (lf 1925283) (lf 1925283))) (node (node (lf 110512261243017) (lf 3522869) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841409253391) (lf 7527028270378879615000) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 927847082797678656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 1153019372282200102) (lf 1925227) (lf 1925227))) (node (node (lf 139279) (lf 3309935) (lf 139279) (lf 139279)) (node (lf 64325524299813) (lf 11677925422) (lf 64325524299813) (lf 64325524299813)) (node (lf 101553901350691461298454544) (lf 1098994318964588586) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372026984762366017710) (lf 140751447654460) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330573011789929414664) (lf 14228676692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8389107765) (lf 138552290541646) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 8707800026287440527368) (lf 8120901705) (lf 8120901705)) (lf 8121147507))) (node (node (node (lf 4630814725) (lf 141304157569216) (lf 4630814725) (lf 4630814725)) (node (lf 11342766217) (lf 7084333429808762830864) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 1144006672785342504) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 801722101559345172) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 900803496411463704) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 1080976068271931468) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501035) (lf 882798990016872490) (lf 8389501035) (lf 8389501035))) (node (node (lf 936828446616682632) (lf 3391869) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437260579116744491030) (lf 105565330604086) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 696403) (lf 17180549180) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 8781713142954398154832) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86441664369572064459407374) (lf 107212987891742) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705583) (lf 139654889193596) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608356753915930) (lf 8560027917512914272268) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1693419988264484952))) (node (node (node (lf 4765048839) (lf 3162383) (lf 4765048839) (lf 4765048839)) (node (lf 1053937981793255562) (lf 927820694518611984) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 110514274869385) (lf 927837187193028654) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 8707628904894762926116) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 3391829) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583686673) (lf 112160789856286) (lf 7583686673) (lf 7583686673)) (node (lf 100949364644900102929465414) (lf 950352989259120652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152652) (lf 1153035865225297962) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46732801122309) (lf 918841536031588368) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953510057) (lf 16107044922) (lf 12953510057) (lf 12953510057)) (node (lf 8117540287063797563540) (lf 1152998479547695112) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852679219)) (node (node (lf 6510092313) (lf 13087211578) (lf 6510092313) (lf 6510092313)) (node (lf 864796144030826654) (lf 7527082316872943042590) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810525) (lf 8781415867995595816972) (lf 1810525) (lf 1810525)) (lf 2072701))) (node (node (node (lf 79791760605869320014209030) (lf 3522847) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 892941) (lf 116558433779736) (lf 892941) (lf 892941)) (node (lf 8560262138234951729288) (lf 1144014369366425654) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 8707745998485074772004) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 96217938911371) (lf 3490145) (lf 96217938911371) (lf 96217938911371)) (node (lf 100617462112403) (lf 116559507521576) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412361) (lf 122606552842276) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361578709332299202606) (lf 8781713126461723738162) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2080579607) (lf 13087703092) (lf 2080579607) (lf 2080579607)) (node (lf 34638576050203) (lf 13422559304) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777815) (lf 7010528434717234380808) (lf 1777815) (lf 1777815)) (lf 68727329169461)) (node (node (lf 125906229469349) (lf 684626316250775568) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 1080950779504492574) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 8707800028486463782924) (lf 2089183) (lf 2089183)) (lf 1153060609606975708)))) (node (node (node (node (lf 1204363) (lf 9445881521099197104318) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 711647912404434960) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 7379562412976084877352) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 8781713106670514438158) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379454317793767399558) (lf 3506487) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049810447) (lf 6641611576436974796824) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114897932) (lf 1080969471202164800) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1044926379994873894) (lf 16040960235) (lf 16040960235))) (node (node (lf 139277) (lf 3309941) (lf 139277) (lf 139277)) (node (lf 12148170917) (lf 12080070708) (lf 12148170917) (lf 12148170917)) (node (lf 132505178595529) (lf 116011227922492) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372022478413690945710) (lf 1071986461069115452) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14563877013) (lf 1597536) (lf 14563877013) (lf 14563877013)) (node (lf 35738356244511) (lf 14228062292) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 7674485122781442850828) (lf 14564368537) (lf 14564368537)) (lf 8523800631))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 15637749925) (lf 819734300911386640) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874311) (lf 810743596881182766) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1062930883168141332) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167521805) (lf 3424585) (lf 5167521805) (lf 5167521805)) (node (lf 1071952929991475342) (lf 954846691940007960) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629901) (lf 1080977167783559246) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194637) (lf 1071950177185005610) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 116560447045686) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728707) (lf 1062972120357503038) (lf 1728707) (lf 1728707)) (node (lf 141303419363561) (lf 8781713156148537688168) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 999903581552459926) (lf 864783498371137576) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216672799) (lf 7084306415907579953182) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 747674507984289804) (lf 2056413) (lf 2056413)) (lf 8389615723))) (node (node (node (lf 13355786375) (lf 3326223) (lf 13355786375) (lf 13355786375)) (node (lf 892971) (lf 1080943083460100112) (lf 892971) (lf 892971)) (node (lf 128107132035269) (lf 819754092120686644) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 9002812838871671652388) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723237347941498886) (lf 3359063) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 532497) (lf 131951999451166) (lf 532497) (lf 532497)) (node (lf 131405666967695) (lf 122604942229516) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 1153051258388316202) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 10939990040) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953493657) (lf 109964048269376) (lf 12953493657) (lf 12953493657)) (node (lf 729171) (lf 6125057697579801018376) (lf 729171) (lf 729171)) (lf 16577880243)) (node (node (lf 303139) (lf 112163273244748) (lf 303139) (lf 303139)) (node (lf 9371810785588483047582) (lf 819742000042917918) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6241820749) (lf 855760899175579660) (lf 6241820749) (lf 6241820749)) (lf 14020088513050675216444))) (node (node (node (lf 110510650499207) (lf 3309861) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315365901) (lf 138548666662936) (lf 7315365901) (lf 7315365901)) (node (lf 5302231115) (lf 1144014369366736950) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 1153035864822644772) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113810124955783) (lf 3228003) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089971177462849698) (lf 138549740404776) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 62127843434513) (lf 1062972118612672548) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735783) (lf 1062953972912341052) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 1597498) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 139651399532616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827015) (lf 8707628889501600137224) (lf 1827015) (lf 1827015)) (lf 134706483601589)) (node (node (lf 8412526037914533249156) (lf 95667175669776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 6715398561528040243240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 9003074034455920082956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2089087))))) (node (node (node (node (node (lf 90119) (lf 115457101795695841518534718) (lf 90119) (lf 90119)) (node (lf 88858040197222780681601030) (lf 109960827043856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377215173) (lf 7084360464600666636328) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 747675607495917582) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 3309863) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449468971) (lf 711652310450946072) (lf 7449468971) (lf 7449468971)) (node (lf 13893197963) (lf 7527172407557188288576) (lf 13893197963) (lf 13893197963)) (node (lf 132506789159081) (lf 1153055656032239652) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600842271574581174410) (lf 3211625) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33538661834789) (lf 105564793733166) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395921) (lf 140752454991910) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507191861423) (lf 1044942872669356092) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12282159251) (lf 13423108168) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 13691191372) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076798002143725928598) (lf 936823494652952584) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1135041812513980628))) (node (node (node (lf 7158066364012550996100) (lf 141304358904001) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 7084306408210998558736) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 900812290893873192) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 9002749779680795328532) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3506491) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 819738703118647320) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 7822347338732888768584) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 8781713119864653971494) (lf 16040943819) (lf 16040943819))) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 12148056213) (lf 116560312827956) (lf 12148056213) (lf 12148056213)) (node (lf 132505178579089) (lf 127557509644348) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913489) (lf 8560226103384309628990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3959644179) (lf 1597560) (lf 3959644179) (lf 3959644179)) (node (lf 35738356146207) (lf 16912449632) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007709) (lf 8707529812508821061644) (lf 1007709) (lf 1007709)) (lf 16577781943))) (node (node (node (lf 13221666949) (lf 3211529) (lf 13221666949) (lf 13221666949)) (node (lf 3959808043) (lf 900799096754339856) (lf 3959808043) (lf 3959808043)) (node (lf 57729796874249) (lf 95663954542638) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 747687702123823140) (lf 7449944167) (lf 7449944167))) (node (node (lf 918813498284261508) (lf 3440975) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 385041) (lf 92369580261406) (lf 385041) (lf 385041)) (node (lf 8707854107422429315212) (lf 1004393985495842824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 1153025969620500522) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 12282290327) (lf 139650191573046) (lf 12282290327) (lf 12282290327)) (node (lf 102762974726248130400632900) (lf 5239505895649074839560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347153) (lf 1153052362329145452) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 4362330137) (lf 954870335466537012) (lf 4362330137) (lf 4362330137)) (node (lf 106115691307167) (lf 9371702681051725103134) (lf 106115691307167) (lf 106115691307167)) (node (lf 1728715) (lf 6567806579146423091212) (lf 1728715) (lf 1728715)) (lf 8255266875))) (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 7315365931) (lf 98966247473176) (lf 7315365931) (lf 7315365931)) (node (lf 128107668971721) (lf 7527172400960118521908) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 1044925280483246116) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431691) (lf 3391835) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583637521) (lf 98967321215016) (lf 7583637521) (lf 7583637521)) (node (lf 8781650092566125265038) (lf 116008006680590) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324303) (lf 1044932977064640562) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 810731505810817156) (lf 10603749406) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100067639099544) (lf 131954281152576) (lf 100067639099544) (lf 100067639099544)) (node (lf 974919) (lf 8707601867903835865096) (lf 974919) (lf 974919)) (lf 66528306159701)) (node (node (lf 1368227) (lf 83572547584016) (lf 1368227) (lf 1368227)) (node (lf 532541) (lf 7600923336363444011038) (lf 532541) (lf 532541)) (node (lf 16980353229) (lf 1071933684510588940) (lf 16980353229) (lf 16980353229)) (lf 139105067245805)))) (node (node (node (node (lf 1204357) (lf 141304358953199) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 9664462864) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377182341) (lf 810740299956912168) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892515) (lf 936826793187835918) (lf 1892515) (lf 1892515))) (node (node (lf 92919001391241) (lf 3309873) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228243471) (lf 6420223625954293252120) (lf 4228243471) (lf 4228243471)) (node (lf 59928551710789) (lf 8855337980866691924032) (lf 59928551710789) (lf 59928551710789)) (node (lf 1049465172316979368) (lf 1153014974235623462) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9346855575561) (lf 3162479) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 116559910174766) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843385361) (lf 1004407181917274154) (lf 62127843385361) (lf 62127843385361)) (node (lf 131407143362735) (lf 1044949469739221052) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1677910037) (lf 13825761358) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 13825212494) (lf 4362575925) (lf 4362575925)) (node (lf 6510288969) (lf 1153025967338799112) (lf 6510288969) (lf 6510288969)) (lf 9298262528114529304756))) (node (node (node (lf 4630585349) (lf 141304291885248) (lf 4630585349) (lf 4630585349)) (node (lf 11342766245) (lf 9371702673355143708688) (lf 11342766245) (lf 11342766245)) (node (lf 13893165191) (lf 8855364989270316662824) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 765693304540315668) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403045515) (lf 3178821) (lf 10403045515) (lf 10403045515)) (node (lf 131403384971407) (lf 864774697781821464) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 1080973869248675912) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 8707664936990316838954) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 3187075) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098977826827436180) (lf 138550545711156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1080978823360118928) (lf 129757338239036) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7584194665) (lf 8707908152260916215888) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302559) (lf 17047249022) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 139654083887216) (lf 34638576148511) (lf 34638576148511)) (node (lf 679963) (lf 738667308729532428) (lf 679963) (lf 679963)) (lf 1693419988264583272))) (node (node (node (lf 2617319431) (lf 3178765) (lf 2617319431) (lf 2617319431)) (node (lf 128654538793122) (lf 7600977371862391160848) (lf 128654538793122) (lf 128654538793122)) (node (lf 99135754527527676485877768) (lf 7822284274044454305838) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 7010528450110397169700) (lf 6912794663) (lf 6912794663))) (node (node (lf 112159850864772) (lf 3293521) (lf 112159850864772) (lf 112159850864772)) (node (lf 7583686697) (lf 10603675678) (lf 7583686697) (lf 7583686697)) (node (lf 61028331806735) (lf 950340894631034892) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 1153029268155433002) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801122323) (lf 13087408144) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953510069) (lf 13825065018) (lf 12953510069) (lf 12953510069)) (node (lf 121510330671253) (lf 7674476113383164837896) (lf 121510330671253) (lf 121510330671253)) (lf 1153054011731837136)) (node (node (lf 6510092319) (lf 109964249595962) (lf 6510092319) (lf 6510092319)) (node (lf 140200551833775) (lf 7084333437505344225310) (lf 140200551833775) (lf 140200551833775)) (node (lf 1663131) (lf 7674611223571009454092) (lf 1663131) (lf 1663131)) (lf 17114816755))) (node (node (node (lf 40134926082057) (lf 3408159) (lf 40134926082057) (lf 40134926082057)) (node (lf 892965) (lf 109961363914776) (lf 892965) (lf 892965)) (node (lf 8560262142083443769540) (lf 1080962874669400116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 140748494700580) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938927759) (lf 3408225) (lf 96217938927759) (lf 96217938927759)) (node (lf 32439284441139) (lf 109962437656616) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750412365) (lf 950352990869733412) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361578709332567834670) (lf 8707718984583891894322) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087049461892) (lf 11678277678) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638710399019) (lf 112163608428616) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 7010510420318724866056) (lf 1827033) (lf 1827033)) (lf 68727597867061)) (node (node (lf 3557105701) (lf 7084234350616960499728) (lf 3557105701) (lf 3557105701)) (node (lf 581699) (lf 8855337962174994251806) (lf 581699) (lf 581699)) (node (lf 1040479) (lf 8707745985290935238668) (lf 1040479) (lf 1040479)) (lf 139104664527069)))) (node (node (node (node (lf 1204359) (lf 140204310388927) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 139647641436176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 864783491727310888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 140747018305550) (lf 1990851) (lf 1990851))) (node (node (lf 6198790635083801870468) (lf 3359031) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026049810471) (lf 7600815246673852039192) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 8855365002464456196160) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 855775192826740774) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957263) (lf 3342703) (lf 5435957263) (lf 5435957263)) (node (lf 64325524299797) (lf 138550143057966) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858317001) (lf 116010422599730) (lf 114912858317001) (lf 114912858317001)) (node (lf 8855513644349823500462) (lf 1062977062656868412) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893333) (lf 786467) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 139651802185806) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 1153055654153191432) (lf 5973286937) (lf 5973286937)) (lf 8523817079))) (node (node (node (lf 9463472261) (lf 3195139) (lf 9463472261) (lf 9463472261)) (node (lf 15637749927) (lf 6715425569931664982032) (lf 15637749927) (lf 15637749927)) (node (lf 44535120453701) (lf 1080956277599633448) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 7010564470111323176980) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 131404458745999) (lf 9371846792941266337816) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629957) (lf 112158239883340) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662989) (lf 936842186350624810) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 114358941237388) (lf 3416479) (lf 114358941237388) (lf 114358941237388)) (node (lf 11437512784544503578662) (lf 109963377180726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 942163) (lf 17181597756) (lf 942163) (lf 942163)) (node (lf 132507192107241) (lf 1153051260938453072) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014032031887) (lf 1134996726899245086) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705567) (lf 6420223629252828135454) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 8707601870102859120652) (lf 1827037) (lf 1827037)) (lf 1693419988130267224))) (node (node (node (lf 9597689991) (lf 3211535) (lf 9597689991) (lf 9597689991)) (node (lf 352293) (lf 8855364976076177129488) (lf 352293) (lf 352293)) (node (lf 128107132035271) (lf 1080959575597514798) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 8781415881189735350308) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750407) (lf 3424597) (lf 25840603750407) (lf 25840603750407)) (node (lf 532521) (lf 113260301500446) (lf 532521) (lf 532521)) (node (lf 100948774286038799349235726) (lf 1004396184787566604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399416012) (lf 8707908131370195288106) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10182981059645083369476) (lf 107212048367632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953510041) (lf 983098) (lf 12953510041) (lf 12953510041)) (node (lf 9003002018649834406036) (lf 639585917903945736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577896691)) (node (node (lf 6510092305) (lf 927847087293972544) (lf 6510092305) (lf 6510092305)) (node (lf 1144019871287656622) (lf 819741997492781086) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510321749) (lf 9002776796880513089548) (lf 6510321749) (lf 6510321749)) (lf 68727329366077))) (node (node (node (lf 79791760605869320014209028) (lf 3244321) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 4093943821) (lf 10201333784) (lf 4093943821) (lf 4093943821)) (node (lf 8560262142083443769480) (lf 7822284278442500816950) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820840) (lf 9002893903664964468772) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113810124955787) (lf 3514795) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945179827) (lf 11275075624) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843434569) (lf 1004407181514620964) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 882809985133166652) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691192343) (lf 12215148598) (lf 3691192343) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 131954818023496) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728711) (lf 7231889363602151653384) (lf 1728711) (lf 1728711)) (lf 112434676543674628493180980)) (node (node (lf 810740302977712260) (lf 9297843639466133225488) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1613893) (lf 1134993975838244894) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 1153035863212032012) (lf 1826975) (lf 1826975)) (lf 1153060609606910172)))) (node (node (node (node (lf 1335435) (lf 9445881518900173848766) (lf 1335435) (lf 1335435)) (node (lf 2751782949) (lf 8855148803294062952464) (lf 2751782949) (lf 2751782949)) (node (lf 6912811079) (lf 7822284270745919422504) (lf 6912811079) (lf 6912811079)) (node (lf 1876069) (lf 6272631656766815633428) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793767399556) (lf 3522871) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637770711055) (lf 6715398552731947221016) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 1144019866924875840) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 1062940778772791334) (lf 16846266603) (lf 16846266603))) (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (node (lf 12148170901) (lf 105565196386356) (lf 12148170901) (lf 12148170901)) (node (lf 114912858284177) (lf 122608297689148) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974385) (lf 1099008059235991612) (lf 1974385) (lf 1974385))) (node (node (lf 14563877001) (lf 16107462768) (lf 14563877001) (lf 14563877001)) (node (lf 69823350956091) (lf 138552693194836) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564270233) (lf 8781289767206029213708) (lf 14564270233) (lf 14564270233)) (lf 17114783987))) (node (node (node (lf 10000375941) (lf 3326211) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 79171280125968) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 819750793585803310) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1098959680723976212) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797105876965343236) (lf 3457353) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664260750) (lf 1080947480969609240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 1144027563506270286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 1098971775351881770) (lf 8389501029) (lf 8389501029))) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819292339) (lf 12214599734) (lf 12819292339) (lf 12819292339)) (node (lf 1990867) (lf 140750642372676) (lf 1990867) (lf 1990867)) (node (lf 132507192074449) (lf 9003074085033454960744) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 999903581552459918) (lf 819754091852234787) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216607263) (lf 7379454321087469649950) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810587) (lf 8560036924712169029644) (lf 1810587) (lf 1810587)) (lf 8389615675))) (node (node (node (lf 11208351879) (lf 3424531) (lf 11208351879) (lf 11208351879)) (node (lf 4093992997) (lf 9372080975723843518480) (lf 4093992997) (lf 4093992997)) (node (lf 114912455598217) (lf 7527091336166825705524) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1153019372147982372) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723245044590043146) (lf 3408215) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 925761) (lf 10604183582) (lf 925761) (lf 925761)) (node (lf 131405532717199) (lf 950367282910494732) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856929871) (lf 1153052357899960362) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516071190661) (lf 10201096216) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148088985) (lf 112163071557696) (lf 12148088985) (lf 12148088985)) (node (lf 778329) (lf 6272631650169745866760) (lf 778329) (lf 778329)) (lf 16846315699)) (node (node (lf 319523) (lf 116561319755860) (lf 319523) (lf 319523)) (node (lf 1144019320927797406) (lf 9371765731446508404766) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8389369941) (lf 882782497342455820) (lf 8389369941) (lf 8389369941)) (lf 14020088513050138345532))) (node (node (node (lf 92919001325703) (lf 3326245) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 139648178307096) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 954868679756480570) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 8707908128071660404772) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113811198697607) (lf 3309923) (lf 113811198697607) (lf 113811198697607)) (node (lf 8929043885775664726162) (lf 139649252048936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 140748494888996) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058063) (lf 1071961172301299772) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671562903) (lf 12885426211) (lf 10671562903) (lf 10671562903)) (node (lf 94905178115550791936065562) (lf 113263388508236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826967) (lf 1153014972222357512) (lf 1826967) (lf 1826967)) (lf 139104664461525)) (node (node (lf 1026919682161262724) (lf 98965710602256) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 783718698031890472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1153051256375050252) (lf 1892581) (lf 1892581)) (lf 14093884496544902529118))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 141304358985975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 112159850332176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 7379508369780556333096) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 8707610878401625505806) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499205) (lf 3326247) (lf 110510650499205) (lf 110510650499205)) (node (lf 4228243495) (lf 8855148807692109463576) (lf 4228243495) (lf 4228243495)) (node (lf 8634004080183119200394) (lf 7600959383852160712768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461640) (lf 6567806593440074252326) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7600842271574581174406) (lf 3309929) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538661834773) (lf 109962840309806) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843418129) (lf 950357389318963242) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485231) (lf 1062957271447273532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 4094124085) (lf 138552156323916) (lf 4094124085) (lf 4094124085)) (node (lf 6510288981) (lf 1044909887320457224) (lf 6510288981) (lf 6510288981)) (lf 1135041812513980596))) (node (node (node (lf 872488965) (lf 141304224686273) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 7600815242275805528080) (lf 2751766537) (lf 2751766537)) (node (lf 15503794375) (lf 8855337967672552390696) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1153011674492731412) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403029131) (lf 3522875) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 9371765728147973521432) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 927851480844189768) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 1153055656166457382) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 3473785) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443154597) (lf 12080382004) (lf 16443154597) (lf 16443154597)) (node (lf 132505178546321) (lf 129749620514876) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584211049) (lf 1153049060707205182) (lf 7584211049) (lf 7584211049))) (node (node (lf 10671579283) (lf 16912769148) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956079) (lf 17046683744) (lf 69823350956079) (lf 69823350956079)) (node (lf 761883) (lf 1153002877862707212) (lf 761883) (lf 761883)) (lf 1144050111280365750))) (node (node (node (lf 13221798021) (lf 3227913) (lf 13221798021) (lf 13221798021)) (node (lf 7181131819) (lf 8855337954478412857360) (lf 7181131819) (lf 7181131819)) (node (lf 57730333745161) (lf 1080959575597203502) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 8560036937906308562980) (lf 7047274567) (lf 7047274567))) (node (node (lf 918813498284261508) (lf 3457359) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 925743) (lf 95668115193886) (lf 925743) (lf 925743)) (node (lf 8707854109071898083468) (lf 116007604027400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091621) (lf 7674728333653995716650) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 16577388711) (lf 12885426234) (lf 16577388711) (lf 16577388711)) (node (lf 102762089264516544363790356) (lf 6124949611188743929864) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 1153055660864077932) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6509813785) (lf 107214464286772) (lf 6509813785) (lf 6509813785)) (node (lf 140200686117039) (lf 6641611579735509680158) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056403) (lf 765688906493804556) (lf 2056403) (lf 2056403)) (lf 17114833147))) (node (node (node (lf 22541666230281) (lf 3490073) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315218445) (lf 100065759117336) (lf 7315218445) (lf 7315218445)) (node (lf 119311039013001) (lf 8855337974269622157364) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642343) (lf 1062939679261163556) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 87420906365063) (lf 3490139) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583834129) (lf 100066832859176) (lf 7583834129) (lf 7583834129)) (node (lf 8781650092016033906830) (lf 950352989795991572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 1062947375842558002) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954846693886673028) (lf 13087522846) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565331456152) (lf 12885884992) (lf 105565331456152) (lf 105565331456152)) (node (lf 974871) (lf 1153011673687425032) (lf 974871) (lf 974871)) (lf 66528306159669)) (node (node (lf 1400995) (lf 5829855753602429288464) (lf 1400995) (lf 1400995)) (node (lf 17248559295) (lf 864777996316704798) (lf 17248559295) (lf 17248559295)) (node (lf 138553297895628) (lf 1098955282677465100) (lf 138553297895628) (lf 138553297895628)) (lf 141304224719085)))) (node (node (node (node (lf 1335429) (lf 141304358953151) (lf 1335429) (lf 1335429)) (node (lf 127004935774343) (lf 131951059927056) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172896167502018) (lf 819747495050919976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1044913185855340558) (lf 1990891) (lf 1990891))) (node (node (lf 110511187435657) (lf 3195187) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468943) (lf 6641584554839210524696) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162629) (lf 918839883542921280) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110232232) (lf 801731997163995174) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1140973581) (lf 3211631) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412501) (lf 11677728814) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192721) (lf 950367284923760682) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773255855) (lf 1062963868517138492) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1677910025) (lf 13826023502) (lf 1677910025) (lf 1677910025)) (node (lf 68723839311925) (lf 131955220676686) (lf 68723839311925) (lf 68723839311925)) (node (lf 8120967257) (lf 8707745983091911983112) (lf 8120967257) (lf 8120967257)) (lf 1135041811574325428))) (node (node (node (lf 4630618117) (lf 1157564759124345024) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 6715398548333900709904) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 1080956277062631464) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 8707628896098669903892) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 9371810764144247308312) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960662733) (lf 927853679867445324) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722712141) (lf 1153019372550635562) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79724123619464) (lf 3219847) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (node (lf 1080978823360086160) (lf 130856044576828) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7584194641) (lf 8781695128555888640080) (lf 7584194641) (lf 7584194641))) (node (node (lf 2080563215) (lf 878307491057238046) (lf 2080563215) (lf 2080563215)) (node (lf 69823216705591) (lf 16912449656) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007691) (lf 7010501415318493364236) (lf 1007691) (lf 1007691)) (lf 1693419988264583256))) (node (node (node (lf 4764803079) (lf 3195149) (lf 4764803079) (lf 4764803079)) (node (lf 1053937981793255562) (lf 918813495263854608) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99135754527527676485861384) (lf 864786792409727022) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108203214782563847118569510) (lf 7674611236765148987428) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1171471) (lf 3342673) (lf 1171471) (lf 1171471)) (node (lf 4362461201) (lf 105563719991326) (lf 4362461201) (lf 4362461201)) (node (lf 43435743043599) (lf 950349690724188172) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368016167116) (lf 8560226092389193351210) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46730922074117) (lf 878288798419763216) (lf 46730922074117) (lf 46730922074117)) (node (lf 12282405033) (lf 14227767354) (lf 12282405033) (lf 12282405033)) (node (lf 134704470204565) (lf 8559919828922833928200) (lf 134704470204565) (lf 134704470204565)) (lf 1153054011731804368)) (node (node (lf 4362280977) (lf 113260637044794) (lf 4362280977) (lf 4362280977)) (node (lf 140200551833759) (lf 783713203023888414) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056347) (lf 8560054939110678544396) (lf 2056347) (lf 2056347)) (lf 17114816747))) (node (node (node (lf 79790579942186610048679940) (lf 3440927) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 499725) (lf 112160387203096) (lf 499725) (lf 499725)) (node (lf 7969930299079227113608) (lf 864791188308705334) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 8707718976887310499876) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124972175) (lf 3440993) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284424723) (lf 112161460944936) (lf 32439284424723) (lf 32439284424723)) (node (lf 62127843434573) (lf 1004396186398179364) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 8781505960878864318514) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087250813060) (lf 13087653934) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33539064487979) (lf 113263120072776) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 8560036922513145774088) (lf 1777863) (lf 1777863)) (lf 66528306044981)) (node (node (lf 88255274414891845003001860) (lf 684626314640162832) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 900806794946347038) (lf 1614019) (lf 1614019)) (node (lf 778271) (lf 1153029266142167052) (lf 778271) (lf 778271)) (lf 9445872513900345131228)))) (node (node (node (node (lf 1335431) (lf 9445881521099734106334) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 6198817656675055681552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 92365419659304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1153025967741452302) (lf 1990819) (lf 1990819))) (node (node (lf 7379454313395251101828) (lf 3408183) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637770743823) (lf 756688306724732952) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827885064449117683724) (lf 927847084408291392) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 882796790993616934) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140957193) (lf 3375473) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 139649654702126) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595533) (lf 855781791305809970) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762365821102) (lf 1071984262045827132) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893321) (lf 1335392) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244535) (lf 14227865684) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901657) (lf 6124958620587021942796) (lf 8120901657) (lf 8120901657)) (lf 8121147495))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 7527082309176361648144) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 9298239969427482083368) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 9002812830075578630164) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 918817894920978456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 954876377143345230) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 1044928579018129450) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114358941237384) (lf 3441021) (lf 114358941237384) (lf 114358941237384)) (node (lf 11437512784544503578646) (lf 112162400469046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 679955) (lf 17180647484) (lf 679955) (lf 679955)) (node (lf 141303419363565) (lf 1153052360450097232) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 105014031999119) (lf 1135014319085289502) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638307647519) (lf 6641584558137745408030) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810643) (lf 9002749775282748817420) (lf 1810643) (lf 1810643)) (lf 2056315))) (node (node (node (lf 10134560903) (lf 3244303) (lf 10134560903) (lf 10134560903)) (node (lf 499755) (lf 1080943082923098128) (lf 499755) (lf 499755)) (node (lf 114912455614601) (lf 1135002771931267118) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 1153014974101405732) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3490133) (lf 43433863667727) (lf 43433863667727)) (node (lf 335889) (lf 116558836432926) (lf 335889) (lf 335889)) (node (lf 100949364644900102929465358) (lf 76971384471564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598604) (lf 1153049059365027882) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190675) (lf 1135014318145765392) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282306713) (lf 16912449594) (lf 12282306713) (lf 12282306713)) (node (lf 9002984002601856041108) (lf 1152999579059339272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16846332147)) (node (node (lf 1297071879068254224) (lf 1080969474624847936) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1144019871287656606) (lf 7084369466302363254814) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321741) (lf 1153014972490792972) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675347548))) (node (node (node (lf 84122371432583) (lf 3178789) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315365925) (lf 131951596797976) (lf 7315365925) (lf 7315365925)) (node (lf 8560262142083443753096) (lf 864791190456238134) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 8560226089090658467876) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113811198697611) (lf 3162467) (lf 113811198697611) (lf 113811198697611)) (node (lf 133602810945683) (lf 131952670539816) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192783) (lf 1044957720103157796) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 936853181466918972) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691175955) (lf 13087719478) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 13422755912) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023635) (lf 7674611221371986198536) (lf 2023635) (lf 2023635)) (lf 139104664576213)) (node (node (lf 1026919682362613922) (lf 86871082516496) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 46734412161093) (lf 1144001175227203614) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 8707908114877520871436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139548161054703836)))) (node (node (node (node (lf 1597579) (lf 9408965512754617893054) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 9297870661063897497616) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899528711) (lf 864783493874843688) (lf 4899528711) (lf 4899528711)) (node (lf 7315726437) (lf 6567779561946705330196) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 783709901938868248) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 7600977402648716738632) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 1071947978161750054) (lf 15906726091) (lf 15906726091))) (node (node (lf 139273) (lf 3375481) (lf 139273) (lf 139273)) (node (lf 16443154611) (lf 109963242962996) (lf 16443154611) (lf 16443154611)) (node (lf 132505178595473) (lf 116011630624828) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946281) (lf 140753326932028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972861642219094152) (lf 16107724912) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356211759) (lf 139652204838996) (lf 35738356211759) (lf 35738356211759)) (node (lf 778333) (lf 1152999579327774732) (lf 778333) (lf 778333)) (lf 16577880247))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 15637749897) (lf 864770299735310352) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874309) (lf 819750796135940142) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 140747420958740) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 3375437) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664227982) (lf 83570937561112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 116556286394452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 140748897353770) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 12282388647) (lf 131953610063926) (lf 12282388647) (lf 12282388647)) (node (lf 1728659) (lf 140753059438696) (lf 1728659) (lf 1728659)) (node (lf 141303419363537) (lf 1153051262549065832) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 999903581552427150) (lf 819754099167117364) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115691372719) (lf 756691605259616286) (lf 106115691372719) (lf 106115691372719)) (node (lf 1827019) (lf 8707610877302113878028) (lf 1827019) (lf 1827019)) (lf 8523833459))) (node (node (node (lf 11208417415) (lf 3277077) (lf 11208417415) (lf 11208417415)) (node (lf 2885984269) (lf 86871619387416) (lf 2885984269) (lf 2885984269)) (node (lf 128107668906181) (lf 8855256909476329340980) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 855774093315112996) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723245044590043142) (lf 3424599) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 925713) (lf 138549069316126) (lf 925713) (lf 925713)) (node (lf 8781650092566125297862) (lf 1062965519932293132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 855781789896507442) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235077) (lf 13087473688) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953395353) (lf 113262583201856) (lf 12953395353) (lf 12953395353)) (node (lf 729159) (lf 738665109706276872) (lf 729159) (lf 729159)) (lf 9224480056519836713138)) (node (node (lf 352291) (lf 1135023667417153620) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 864777994169171998) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 936825693676208140) (lf 8389369933) (lf 8389369933)) (lf 14020088509751603462204))) (node (node (node (lf 110511187370119) (lf 3162407) (lf 110511187370119) (lf 110511187370119)) (node (lf 3154468903) (lf 6198817661073102192664) (lf 3154468903) (lf 3154468903)) (node (lf 15772262603) (lf 105559559241786) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 8781713118765142343716) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113811198828687) (lf 3342691) (lf 113811198828687) (lf 113811198828687)) (node (lf 1089970077883973778) (lf 98967723868206) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62127843418185) (lf 140752454975524) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 1098982770468175932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893319) (lf 12886237248) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124557991190806554) (lf 116561923440716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023623) (lf 801715504489578504) (lf 2023623) (lf 2023623)) (lf 139104664461493)) (node (node (lf 1368103) (lf 100065222246416) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 7084333443002902364200) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1153052355886694412) (lf 1925349) (lf 1925349)) (lf 14093884496544902398014))))) (node (node (node (node (node (lf 1106053) (lf 141304358985967) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 113259361976336) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 810740298346299432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 765690006005432334) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370117) (lf 3178801) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154436111) (lf 9297870665461944008728) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 7822320312737077985344) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461608) (lf 765703200144965670) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7600842271574514024582) (lf 3342697) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 64325524299827) (lf 112161863598126) (lf 64325524299827) (lf 64325524299827)) (node (lf 62128917192777) (lf 116009885728810) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411798191) (lf 1071964470836232252) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 12282224791) (lf 13691543628) (lf 12282224791) (lf 12282224791)) (node (lf 68723570860085) (lf 139651667968076) (lf 68723570860085) (lf 68723570860085)) (node (lf 8120901717) (lf 1062924286098374664) (lf 8120901717) (lf 8120901717)) (lf 1135041812513849524))) (node (node (node (lf 1409359877) (lf 141304291885296) (lf 1409359877) (lf 1409359877)) (node (lf 7046766629) (lf 756683908678221840) (lf 7046766629) (lf 7046766629)) (node (lf 13490512007) (lf 9371846801737359360040) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 747678906030800916) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3350935) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 864774695634288664) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510062301381) (lf 8855365006862502707272) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846250155) (lf 801734196187250730) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059469) (lf 3506553) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443154581) (lf 131953475846196) (lf 16443154581) (lf 16443154581)) (node (lf 1080978823360118984) (lf 129756532932668) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7584211025) (lf 1153049061109858372) (lf 7584211025) (lf 7584211025))) (node (node (lf 10671579275) (lf 16913031292) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 16107110512) (lf 69823350956063) (lf 69823350956063)) (node (lf 680011) (lf 6272631652368769122316) (lf 680011) (lf 680011)) (lf 66528440393833))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129204361715851) (lf 900799098364952592) (lf 129204361715851) (lf 129204361715851)) (node (lf 99135754527527676485877828) (lf 1144009971319914542) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 8707610890496253411364) (lf 7047274535) (lf 7047274535))) (node (node (lf 112159850864778) (lf 3539279) (lf 112159850864778) (lf 112159850864778)) (node (lf 4362461225) (lf 98966650126366) (lf 4362461225) (lf 4362461225)) (node (lf 1695823) (lf 1044957718224109576) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 8560172049193664806954) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322675) (lf 13422362682) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632852) (lf 6272523563778688778248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153054011731837160)) (node (node (lf 4362330129) (lf 1135014320561684532) (lf 4362330129) (lf 4362330129)) (node (lf 140200686117023) (lf 6715398556030482104350) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 7010528436916257636364) (lf 1728667) (lf 1728667)) (lf 16980599027))) (node (node (node (lf 40133852274697) (lf 3522841) (lf 40133852274697) (lf 40133852274697)) (node (lf 499749) (lf 10201022488) (lf 499749) (lf 499749)) (node (lf 128107132035209) (lf 900818889574252596) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755017) (lf 1071946878650122276) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 96216999387271) (lf 3318163) (lf 96216999387271) (lf 96216999387271)) (node (lf 11216124835161132302352) (lf 11274764328) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1712209) (lf 116008409333780) (lf 1712209) (lf 1712209)) (node (lf 69826438291503) (lf 1098976173398392882) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087250813074) (lf 11275624488) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105565197238424) (lf 138551351017536) (lf 105565197238424) (lf 105565197238424)) (node (lf 103367511432038938879508502) (lf 6272640657369000624136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 68727597867109)) (node (node (lf 1466531) (lf 6198790635077291409424) (lf 1466531) (lf 1466531)) (node (lf 17181450430) (lf 8855301933377975222302) (lf 17181450430) (lf 17181450430)) (node (lf 794719) (lf 140746884087820) (lf 794719) (lf 794719)) (lf 141304224719069)))) (node (node (node (node (lf 1597573) (lf 141304358887615) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 9664659472) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7822338331541218279556) (lf 819747497601056808) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1062927584633257998) (lf 1925315) (lf 1925315))) (node (node (lf 110512261177481) (lf 3424565) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770743847) (lf 756688304174596120) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388872717) (lf 7822347334334842257472) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992018976014504) (lf 7010564480006927826982) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1140973577) (lf 3285391) (lf 1140973577) (lf 1140973577)) (node (lf 33538661720085) (lf 131953073193006) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901283135817486237712) (lf 1062965521945559082) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762366017742) (lf 1071971067906097212) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1677893641) (lf 14228414548) (lf 1677893641) (lf 1677893641)) (node (lf 8389140541) (lf 13825409102) (lf 8389140541) (lf 8389140541)) (node (lf 6510288921) (lf 1153029265873731592) (lf 6510288921) (lf 6510288921)) (lf 2023543))) (node (node (node (lf 4630683653) (lf 141304291786944) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 783705503892357136) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 1134999473396383784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 9002776801278559600660) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 900803494800850968) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301325) (lf 8855365009061525962828) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792478797) (lf 855777391849996330) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 936828446616682632) (lf 3375485) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638307680295) (lf 12214288438) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823225868432) (lf 134154579509308) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584161873) (lf 1153049061915164752) (lf 7584161873) (lf 7584161873))) (node (node (lf 4228112399) (lf 918841536971112478) (lf 4228112399) (lf 4228112399)) (node (lf 34638576082975) (lf 17046683768) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007643) (lf 7674584201973245181964) (lf 1007643) (lf 1007643)) (lf 13872496543863466164312))) (node (node (node (lf 2617368583) (lf 3244301) (lf 2617368583) (lf 2617368583)) (node (lf 128654337392778) (lf 8855355968876922372112) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595147973) (lf 9371810776238875213870) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 8560054952304818077732) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863553039) (lf 3375445) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583834159) (lf 109961766567966) (lf 7583834159) (lf 7583834159)) (node (lf 61028197556239) (lf 1004392886252634124) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063399416036) (lf 8707800044979138199594) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46732801155093) (lf 878307490117713936) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405017) (lf 786490) (lf 12282405017) (lf 12282405017)) (node (lf 9003002018649834406084) (lf 8707493781512778776584) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153054011597586640)) (node (node (lf 6509764625) (lf 116561319460922) (lf 6509764625) (lf 6509764625)) (node (lf 140200551768223) (lf 9371729702649489375262) (lf 140200551768223) (lf 140200551768223)) (node (lf 9224371956932425629850) (lf 8707628891700623392780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1144052860663513322))) (node (node (node (lf 79791760605864921497911300) (lf 3490079) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 892989) (lf 113259898847256) (lf 892989) (lf 892989)) (node (lf 8560226109437932765320) (lf 100062001053750) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 1153025969217847332) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198713999) (lf 3473761) (lf 113811198713999) (lf 113811198713999)) (node (lf 92487031301390908245950482) (lf 113260972589096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523155985) (lf 116009483075620) (lf 44535523155985) (lf 44535523155985)) (node (lf 110621361578709332567638062) (lf 1153049059901898802) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 116561655005256) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023641) (lf 765686707470549000) (lf 2023641) (lf 2023641)) (lf 66528305913909)) (node (node (lf 99517145063557) (lf 8855121781696298680336) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 918821193455861790) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 8560226075896518934540) (lf 1827023) (lf 1827023)) (lf 1153060609606975724)))) (node (node (node (node (lf 1597575) (lf 9445881521099733975230) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 711647909854298128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1144006672785031208) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 1153035863346249742) (lf 1597603) (lf 1597603))) (node (node (lf 7379454317793297612932) (lf 3424567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61027123585067) (lf 9371702677753190219800) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114947084) (lf 954868680561950784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261412394) (lf 936839987327369254) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44531361882121) (lf 3482023) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716799950764785684) (lf 100067638165556) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912858316945) (lf 140749434413106) (lf 114912858316945) (lf 114912858316945)) (node (lf 9372026984762097385646) (lf 140753058463804) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268876937) (lf 786499) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244527) (lf 131955623329876) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564368585) (lf 639588116927201292) (lf 14564368585) (lf 14564368585)) (lf 8121147447))) (node (node (node (lf 11074084997) (lf 3260675) (lf 11074084997) (lf 11074084997)) (node (lf 11342749833) (lf 9297969740255699828752) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 7084360467899201519662) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1153019371074240532) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 954846690329395224) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 8855392031758801862734) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389533805) (lf 1062942977796046890) (lf 8389533805) (lf 8389533805))) (node (node (lf 114358941221000) (lf 3506557) (lf 114358941221000) (lf 114358941221000)) (node (lf 11437512780695877238806) (lf 113261912113206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1745107) (lf 17181696060) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 1153055658985029712) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 999886538786652302) (lf 810740302842593320) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672815) (lf 756691602709479454) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810635) (lf 1153011673955860492) (lf 1810635) (lf 1810635)) (lf 8523849851))) (node (node (node (lf 11208302727) (lf 3293455) (lf 11208302727) (lf 11208302727)) (node (lf 352269) (lf 1134986279256850448) (lf 352269) (lf 352269)) (node (lf 128106595147913) (lf 1144009971320225838) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 801730897652367396) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 3539285) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 925737) (lf 10603986974) (lf 925737) (lf 925737)) (node (lf 100949364644900102929432590) (lf 116007872462860) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399366860) (lf 9003074050948594499626) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 117108257235091) (lf 10200834072) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953493673) (lf 17046683706) (lf 12953493673) (lf 12953493673)) (node (lf 9003002017000365523092) (lf 1153002877594271752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443662515)) (node (node (lf 1297089471254298640) (lf 1135014321366990912) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1144019871287591070) (lf 7600878300367170224158) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 8389402717) (lf 801717703512834060) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675347516))) (node (node (node (lf 92918464454791) (lf 3195173) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315169293) (lf 10201530392) (lf 7315169293) (lf 7315169293)) (node (lf 1663051) (lf 9371810780636921724982) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 8707800041680603316260) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938911367) (lf 3195235) (lf 96217938911367) (lf 96217938911367)) (node (lf 819754100241744018) (lf 11275272232) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53331750412305) (lf 1062965521542905892) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192090799) (lf 1044939574134423612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691241495) (lf 1335354) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558541550665754) (lf 138551887888456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 8560054936911655288840) (lf 1728663) (lf 1728663)) (lf 139104664576181)) (node (node (lf 1026913085091496068) (lf 92368640737296) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 1080950780041494558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1153049057351761932) (lf 876647) (lf 876647)) (lf 1153060609204256988)))) (node (node (node (node (lf 1335443) (lf 141304359002353) (lf 1335443) (lf 1335443)) (node (lf 2751782921) (lf 6420223621556246741008) (lf 2751782921) (lf 2751782921)) (node (lf 5302181895) (lf 8855301938875533361192) (lf 5302181895) (lf 5302181895)) (node (lf 7852597349) (lf 738671706776043540) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885787659) (lf 3391803) (lf 2885787659) (lf 2885787659)) (node (lf 61027123585039) (lf 7084333434206809341976) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912724082829) (lf 918844281589432392) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 140748628918310) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957257) (lf 3408249) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 112162266251316) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 114354779979836) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 140753461166140) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269787) (lf 1335416) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 16107044960) (lf 35738356211743) (lf 35738356211743)) (node (lf 761939) (lf 6272559594774731063308) (lf 761939) (lf 761939)) (lf 17114783975))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 1044928033423917192) (lf 8855301925681393827856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 9371765740242601426990) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1153055654958497812) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3391821) (lf 112709673787525) (lf 112709673787525)) (node (lf 385065) (lf 1134990677303361560) (lf 385065) (lf 385065)) (node (lf 8707800064226900869260) (lf 1144046255204073568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 8560145027595900534826) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 12819292327) (lf 12214796342) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 140753327874156) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1153052362060709992) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140077751713934) (lf 819754092724666420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 8855193846986918133790) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056415) (lf 8781397853597086302220) (lf 2056415) (lf 2056415)) (lf 8523833451))) (node (node (node (lf 13356032135) (lf 3293461) (lf 13356032135) (lf 13356032135)) (node (lf 7315218469) (lf 92369177608216) (lf 7315218469) (lf 7315218469)) (node (lf 119310502109321) (lf 9371765743541136310324) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 882795691481989156) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 3490135) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362412049) (lf 139648580960286) (lf 4362412049) (lf 4362412049)) (node (lf 8191291231262545068174) (lf 1098994316951322636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 882803388063383602) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136316053) (lf 10603487262) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565331554472) (lf 116561118134336) (lf 105565331554472) (lf 105565331554472)) (node (lf 974937) (lf 7674584199774221926408) (lf 974937) (lf 974937)) (lf 2007157)) (node (node (lf 417827) (lf 131954482544752) (lf 417827) (lf 417827)) (node (lf 4362592317) (lf 86867861520414) (lf 4362592317) (lf 4362592317)) (node (lf 14832804045) (lf 1044912086343712780) (lf 14832804045) (lf 14832804045)) (lf 141304224768245))) (node (node (node (lf 110512261111943) (lf 3211559) (lf 110512261111943) (lf 110512261111943)) (node (lf 4228243499) (lf 711652307900809240) (lf 4228243499) (lf 4228243499)) (node (lf 13758980235) (lf 1144019866924613690) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 9003074047650059616292) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7600770206283894702214) (lf 3457383) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089971177395601554) (lf 100067235512366) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535388905489) (lf 116009617293350) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735759) (lf 140750239547452) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282175639) (lf 12885450816) (lf 12282175639) (lf 12282175639)) (node (lf 35738222026805) (lf 13690994764) (lf 35738222026805) (lf 35738222026805)) (node (lf 1630359) (lf 855758700152324104) (lf 1630359) (lf 1630359)) (lf 139104664330421)) (node (node (lf 30239724216359) (lf 9664151568) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 783718700582027304) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1153055654421626892) (lf 1990885) (lf 1990885)) (lf 14093884496544365527102))))))
set_option maxRecDepth 524288 in
private def p38000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d9e2f98f66a16702fc0114f6781fa3d9a2a2c5310a8942c623c84968a9f153c80a84030da142be20c844aa0831dfc82045538a6e17842a950ad811a42ae2928134a15306740bf835ea14f166c0468137026a028c064803f0076429623690a38afe067246ac8f311a9230649e88c0a14300cc060425183ca094284fc3b7212142762f8909ca02b14dc80a4fe18a6e3f8284ec81f0e02206284dc5e30d921fb284cc5e30fd9425e33587b0a12b100c2a7483f8a6e17843bf883ea08314dc2f09040a127178c3f9509183fe0ce2847c5191f014236364908b8bc61fd2844c537208141de3d68931a0ee24c2843d06b0f5942160b081590045420e334844aa10317843fa507f88f6173a83ec5cb098541ee0ab8022a0f31c0441850779266247a83ac7bb0ed641ce1c387d8a0e31e84824c5f110424122837c5310ed2151a836c599203140062dd85b3200141ae468891ea0d3020403a8022a0cf1dbc3d650658342418e19a906186ee417e44a905d9266227a82dc7b71fe9416601980c4912724f444950578e0a413a82ac7ad1f573eac44950539ff62472828c41911b324f446c8566a09f1e6c3cf86188aa716642a9504d9286231648b88c4a0971b2429184c0a0931f1440b50478efe17843f850458ed61eb2821c7971ea141060af8552a07f164481ec6690f6140ee2c585070be940e60768f68a06f3d2401150358f8e1fc2819c51d09c540c62b1844aa05f18cc0fa502d81de3da2438c8a910e140ae2e687f0a0530cd444bc923112d218e4918862a04f17c41e388170b9a06e2812c7cd0f961862811c03b02c6408600c80c8a03f14ec3e5875ca03b03b426f50198a6e406280dc4170b0540662ef8552a02f14dc2a9501587fa153a809c51708f612f2808c62d0d9d403e29b854e91e323cc4784fd38d321ccc7e9500d827e0bda04dc5f1079e1c0440d40998132001c04d4faf8c9e18b47d7500b8e0a1c2430c50098f760e0c3ec500785d63b72802c6f30df21862801c5f3077e40060c381b89fff069c06f81b6913722a444d4ffd91d23fee49e893a9ff3178c36487f29fef17ac3cc83a10ff93fd62f5879907721ff27f9c9331261234e46987d9124624d218bc2eb062d3fc617583769fdf248c4694fed92623fae499893e9fd3193c40a4f6d9eda24c2437c8f310dd3f9e47888f3124d3f963db87d89fc7069c0dc4fe18bbe0ff42a84fdf814e0a9438b487d80de197e43e892b1081197632f865d0b053f7635287109b231e8440b405f83c6197c02f42fd8c1a18440a282fc9abf3e8c6af825304d609a46ba8d911a963f460f28fd09fb700ec064486591e621927ecc0a701813f5e01d8f4901813f563188f7d0d153f4e31686d0910307944404fd18d3e2202065c0b10b9d031e063800901950d1e3288759068e20343d24fcf8c761e127e6c1b307a13f2e2e78f4909460322458c8e7116121d67c888749f9318b43688fc78c0a1a1a7e2c0c91f87129425c85ce9f8310942394fbf958e298c0e28b249f7b04fc7ddc03b02c53ee621380229f6f0fa42a083f89f6b079c17e4fb38b2e160a7d8c62d0d0d3ebe399868880bf017c10a4f7580863dd27d6c6990d9d2136496884c9f5724f448e4fa98546016c1268605042d20ce41980049f4f18e43674fa587ba0d827d1cd8304de364412a8d750d3e078413688811a953e8632187250ce53e3635385ce92333e34173441587da12dc20a486787d2189c2a083fa907f165c2a944b3896612842e74839907e219a3fbc80f07a51dce3b98153107224623f7c7ef0b721fda7cfc6550d0d3e761f684149f37017c2c14f9983c200f40f94f9780b6084a7c5c20f042200447c54f958c7a078419281f49acf07846b34f938bf221fc49688f68daf078436b4f91925621f247ec1e1008a18fc0fc4881814e093a41ac835110120f62fc883d11f93e3e34d869d0b9d3e3643e892b110d3e2e302824c9f130fb4022863f08212236407882e90bf0fb4022863f082520e641c885e898b21fc496888c897f13142db84be9f0f11fc26041698026109c0b4859b08e522be48d88ae9f0b0784022863f03ed3e0e01e80c09ae31aa4059824e9ad71d5c17e4d678c7a1d5c17e800b03f523e641a88f90bf11b5e17b82f9001617fc0fd46d38da617f436b41dd83ba013c148820490d324f44344bf78c9e3d5a082c6310d09040e081801102092fb6025864704092fae5f58d67050a35c25f5c27d04fe35aa5dfc0ad04a31a7c1284bbb977e2eec5f6866b17d52f0649288bb922e22ea5dfcbf7178219a45df4bf78cda19bc5fb468f8e8a1a3634785fb0d193586110821b1ac13e062f78f669eff0a947bd4f7d88ba113c2c14f7b8d4a1c4a7bccf5b037e3dde0d3802288eb1094213821688df11d42b6846e9eeb0fb42a6863b08293dce35186a10b9d3dc647588d1926623427b7c1a701693db649988ea9ed711e42494f698bde108c23d851309bd3d9e21184e29ecb11ec25d4f639ad20a146bf47178d4a094238ac7170c0a1c527b0c7a30c313d7e058824e919322b449688c89ebb190c34a86ec9eb706040d281be9eb30ac410b4f578c5e1a127aac6c30d9618627a9c381169d3d4617583349e9f05cc0a781909e9b16543d64f4b8e461c7c789459d833a022c1af455b8a62156c2ce85469e93029405485ce9e8f18442fe804103f5) (ReplayFast.packedGroup 6 0x13ec1fa9116a2f3104c31b84c0a2ef03c407b80229007016c40151758cde42da8b9c0ed02693d9628a8f64a2e3043c26a510d8f3244328b7c63f1f3923be46288eea2db13ac495516b88da0fcc2a251698d321b428b3c3f30ebe403a8a2c5970bc21b2428f8fe107fa45128b2c3cd0371458e364851f097617243fa5161918a250c400515fa10e151a8aec03f082144ee89d8942a2b7134482687faa2b3028c06251578b0206e28aac519225d454e2ed814f0ee2151a8a8c5c90985453e3d083cd1039451e3c99146a29b433c2e7514b8dbe1ffa8a4c5650f59451e36e87faa28b12ec25f847f228700ec06051419eaa11f425d42f38f3a0bcc3ae513f8b5a1fea044c089080a11b289ec61909021bd426e513b918a07b2890c7930f6e159c45a8941126a249c89051398f6e44de3c987faa26b3fd48298f4c90b714c4239846f082e0fcc42d88d10a85442600c81628307060c88451338f8244c63c987fc89b73dcc26d8484a25f108c26f512d88fe12f2895c41909a544a646e8902a24f18d43675125811e1a0c09b813508de00fc891c0a3019144863fd87a90faa1b6433186ab0e91447e01f80c89ee33dc42a1511d837616042e6881ca237224c82150b58ba61dbc85a511989aa41343ff51178a8a234488ac8eb0be9444e20c9082a2230604011510f8f2644363db87fca2170f4c0de510985e2051a883c63b0821436e8358542a1af11ec26e478d883213523c3c78d0bfe1e1a85cc47909a542d62fa8f710a8d427e0c08146a067196c10b4f8b87923e2a7d4c7a1102d3e2e10382bc9ef3029c0644f598d4a093a7a7c7691e993586022863f03f52fb63e28816927b19a43d949338f8a2052496d0eb102924ae23c84d09247010c208492188f6137a48dc6df076e200248bc42308d5244e01a80390aa1016602c85828923124426888c11179153e29b854e921f175c86b490ba16a42e20b4c00702d124262f98f78920f166c86d48ff8f32427a47dc5891e9d23de2f7903291eb07947c548f383ca3ea2473c21f1ac122a61118bec8407076c101480383c63d62177c1df05dd08160ed820487ef0fa41fb43f987d20fe21fdc3e907f51526298854889a717a426945478a62151a2a1c5310a8517d62f385f48ffb17ac3fe41b18bda06c23ffc5eb0ffd1fee2f587fa89af17ac40144d58bd2135a268c5e909a107b62f484d483b307640f648a591522292448c8a9112116c647985b0916b23cc45a48459236211246ec92d11b920ce4968832915b24b44564877925a21da326c9170c99159e49185668277248c09d48db92462482447c923111d1a5e4998696916f24cc45b48bf926622fa453c93d11b5227649e889c9077229c41d48e5914e244a471c8a7120d233645388cc9167229c45948cb91ce232a42bc8e710ad211e473884690bb243c42e45f9925617e2210c92b08412386495890a90a324ac428469792121a5a326c8ff0c9917e647a85f891bf23ec2fc48dd91ee17e22d8c8e50b61236e47085b0916f238c2d8456791ba159a45ac8df0acd216e46d8566884322d4210483b916e108209dc85b0275001641d8004906f20dc002503b8bce40ea882c0191f6940562cb85df2029440e0bd81b8900317ac4004f4d8f2e3d3284ac5e121293fa62f88fe8a18b166c8624f678a323d9a84ec7c521393f8e2f98fe2a01b079c8064867805e219a7cbc1e31f2d3f7e0f28fde977f07945df4d6b83ce35aa6b3c3211acd11d60f184749eff196c7bf471783ca1c5a0fdc1e103f507e60f081f8881b0fb4206441387da104a3aec53b0eb93d7e0f28f5e828f14f40a341f583c207d20fbc1e103ed07ce0f081f2842b078c10a421783c6085a124c1e50491084e0f182128423078c108420f83c6083a2abc5370aad154629b85508aab14dc2aa448587e21212207c3ed081d10461f6841089bf17bc26f442f87de10ba125c1e50495093e0f2824e849b079412644e18bde138226ec5ef09b9138e2f784e289cb17bc272481d8be2207240ac5f1102920662f8881885ff079c17f42fb83ce0bea17bc1e705ed0be60f382f8837b17cc0de41b78be606da0dcc5f30371205e2f88816903717c440d5071878241c280fc79b203d35c60f28d709eb717cc7ad510182f206720dfc5f3037d43fe2128582a1fb108c28d8472a1f711e424850f99ffe008a0ddc5f3037543de82987aca1eb00cc04950f38a4211b2878c6070d0d43be2eb87b70f26435a876c1730671425629b877b21293fa63cf8fe8a1d71dec3ba9004a1d31afc82750e78ca21a2a872c5ef0846160a871d05d10d53ffe2f98ffe8d1318cc34450e1a0d61eba86fc0df01ca008a86ec46f08da18bc3298686a1b71494046819d0afe11ca86bc58d21ad43663cb87aca1af41dc3ec50d5923e1ea2869c4f1215d40be0f0902ea1a3164433787b0a19f1f243e38618a19b145c25d50cb8b7617343fa48b9924622e2864c6c50d7e1862863c525214d43160bd808d03393d9e3818f66a1871f141e7909ca1831ec448e893b927a17ac49d87fca17f3f9c3d850bd8d921fba7f5c7c10bd60eb43cc87fc913f3fac44f50bb82f617cc0758135036e01d404081a51eed42e62f886ff102a20642be87a107a203bc819501d8be6108c28d901ca16f1e5c3d850418b3241026c8c5f3079a364285ac5f30dfe03b440a857d2065)) (q (ReplayFast.packedGroup 6 0x151c468891f1e9900160268421086a050c1ae8839000a0d443b785d3029e151c468891f10ca3d348fc878f20922d0a21ac143084201341ae883906a2191421b882114ce10d453244378ba610da322c00507cd152653f81c913d110de5338a65086e29e20a8c1c913c500161c98143084201343b7835d10720d442a4800502a2299c21ad1ed0ede1eb448e8ffb1fd629ea0a8d1ed154a2a843e090f6800b0d440a1804d06ba20e421085490ba6179c1e383c50009052e306878881a70e1477040d1811e4842002c76f0a62299c52e895712b629945309221249205dc3cb88951132224c06980d501a2234445a891d0a8e150c8d08151029610d432280048a930e4c2e9876f029e07142a388cf112615241e392371592410c56545498ede053c4328549168521963c991f88a931dbc0a7879723f110861ae804d02860d442108b3914e205cc0e28ad5078e2d348ec8b9c89af05dc8ec442186a20134210814306ba0d5c59c8a71038a073c0b98ad514120cd426b8b9d209216045a682f71fc648cc1758249242a2c2a26bd1d9169910860a18b9b009a0d7441c8351084110de3cb91dc8843175c59c879723ba2d32026cb990286479c1ae835706a2086491e8a770a922eb459f8b53038a2b6c17585d30b0a179c0e78a0f009a0cd417b8e3307520eb45888baf246616048244335834a06040dc404d85d605cc4d0853107260f0c1e38b11175e1e643e08335112a226444b88d110ca22d44a0854511f6135c026802b086e01bc37386e9084221022a4c35d14ee0d4459f923d028616143b8915311ae224418b8b5288c71e6419a414397422e541a8835d107249340a1814f0ede2d3c59d8ad7246e1e5c2f69221249207042a48895019a282c5b888d1011e118c09a852116fd3156292813682870d4459d8b4f249a053c3b791e706ae0d44175924f0f0e38d417c82f70286181c3068013003206940dc83c31c76085c12683871c5238bc13e8c54a49f49343cb814f06ba20e48f3835706a2493c3b785d122bd493e928924ea13f069484f525185f20bdc0a1875b0eae1fc41f281a50371493e17583851c6149361ae8a72a49706841c387bb20c149261d581772442068444c886f0361491e33a806f248b211c48251258a4a4492921c1a50b9d490626c852aa47f11e40f6523d9732053c53b5111830a444291dc0eb0375418617583ab20c248828ebc79723ad48e67a0818f047a364a91bc17302e22b2291ac7970f262d0a919c3c301d606f2918c56f0ae2409a8cbd1970f6148be2dd85b9078e455c916c3c7102d41462f49050a4571c043a352298f761ad43ed522781fa06ea910c1772441489630686d0a44712142e752218756410a50ec1cf1439487e2eb91dca43b1e5c8f24ec38752090c761521b8f9a207290cc2ab0491485e35e87daa42b0ea41218ea8a42711e446081eca4231a0c292846ea3bb1dac8ee520f8ed648361c390eea4134824129826904ce3712904d2091b4e09b4724520b84a609ac1338eb6a413095c12a8daaa40f181c3c45205808246d631e81fa987746645e3cbc707760ec45e94bc7978e0ecc61d5199956e0eb41dc8bc8956f0ed41d483b717c120e62c68ab68a9314c42a488cf11ae234446c8839123e064421d87ae9547010c7ce492981de04d2430c7991545156e82987b08a9314c42ad854923320644430883911b224a48da5199886e11048cc5203900247f67fe85f4956f161c2ca8ab688c717642a3445388c6114c2c146518ca619442c14bf197e2137a65ec5d30a8d2ae655c858f19792fc615984dc95772aec8fe8bf0a40341ac2a351c58c5e47128dbd1b7032147fe3cc893b927617d2554c63903f528ee5ef8aa9038228ea8fec1c114a947ee2f985f107b547e62e9915e9a83161c3b785d922bd34fe69f87d31a8147de3b591f58f6e43de87b87fca3e723c42fa51f18f5a47be7f385f4a3db1e4c3cb8aa4a3d71e4c3cb8c78a3d3002412651e786ba0d5c0b3494787221af478d489b9136251a8f2c5870ed2176c8af4317870e0c5a8f1ce310a823b7a8f0c5710371477e8298feaa3bb41dc83a51db9fd60eb40b982eb20531e6481451d98f2e3fac1d682eb205340a44a051d7a1ee3faa8eac4230a3211ca8e9c77d0fdd4746380881a9ecb1b247b251cf8e02206249dc93b11d105b62f186c90975059e0b6800b02cd473647784d4a3971da43d651c98dbe20028e3c0ad004523ce05688f2a38b18b43f751c381fa13928e0c6a5054a09327d3c69f1f4d46fe3e083b10ff946f6053824ca377145427051b987e2173a8dbc06308dd46d621a87aea3671bfc26e51b18ee2237a8d7c3b1229546b6056824ca0e700f40fd483b8f261eb2340c67b0d021862002c83b0009237e3dd90729163237c45883f6a3571edc3c987d50f521c743fd51a98782409440b51a78caa001c10a51a5a02e403c3f6815d234718dc20851a18f2e1eba8cfc1a701e606da8cec42f0b0543868708542a3371eec45351998f52465e45a8926a32b05dc82d91938f32159c4a049398c0e1e12452c8a51271464611e87468eab1d543c2518f8d921b14208518d814603028c5c42309b9462603d817d0339461e2d68496a30b0aac7bd50e98d8a43a28c1c479114d46062b78581033945fe36485230e9d103e01f840ea2fb172c260517b883224aa88bc5d30b0a) (q (ReplayFast.packedGroup 6 0x38bc060525d8c7207d292dc03b02d547b644a905d06e5200e32d880290c31fe48f6886081130d5c1ae808914c549562f086c50ef61fb2631c68323a9022663181cf011147862ea85f4a2530f1c62e50498baa14042fa4f7b8baa13ec2fa45a78b4e159a7a3c0f901e6008a69dc03f22b1316e3af901481130d5c04489fa97ef44a433a4a3583c6078411f44218082155a205c5bb23c21552044d25506ae2b1c69d800506ba0d5c1a883c7066a10842b8857f0b020614824808908162fdc931800f010628d45e8823f042e49842fd8755202e010c8074bd1808201142a8440b8ae215fc2c08089030a34ec1e3800506ae16e42dd85df245e20740dd882301d603b42058bd112de31725e8c6090c1e1c4a205c35124c2020c92f925d1122149a044cd3b078e001411c840b0b7216ec917881d0376208c32780eb01da3dec38985fd0c22183c3428c5d0112049c904440b9a760f1c8248335000a0d741ab8bf724c62f44317840b201d2f46002800f146a0f1c824835718b6010c01d900f17a21e143aa80ed0c0e1834916881d10461c4a62dc3c72092405c2a88c5b0f0a101441186070d092fde301800d0c2a058c3c29016884334ec1e3925b18c600141ab8f47047a10844b7926288430f1c0de80ed037217342108409007e101409b852710461cec40c4421878e06f407681b90b9a16ec919853717ee00ec09b92650ade1e6c807862f0f0a20842108818a4cb0f1c0dc85cd0be2409c40e84531046193c34285fd0e252fde1e381b90b9a16ec2ab85510ade165c813881d10462fda7a3c3511a760f1c91981b90b9a06f4072926101da172c2dd800506ae25bc931808324be497411f8127008215442b78597204e412441185271e8e130a931c97118b9498610b879f0cb6207292fc00506a2020c0228409007e101411f8137042e149c37c88231031496e1ab8351162d34ee1ab8351162e0d5c594817318c6163c00283570f2e2cb492d8941128a236c44b88f10f5a1ec43af866316320eb419c81fd1a7617d42eb85d516562c7c80a8b1d0cd22c9c412917e9a77198c1ab897112de49545638c6309ce497462e83e51a7604cc09b80ed011e2c842788b1c9a77139c33185e724be023c58e8507087210f427d8b270ace34ec58f84b70e9d497e273823f026a050c076874f164213d4593525d810608fc01e8136a4b70d5c7f58b18a4b30ff40684e298fe638a43f852578a3e1b243a7433783b6077c19b525598c60d741ab81c514c5494e2cb91d490bb169c268415390ba054a928c1bd0b9615fc272524f8eae493631a8784a47b403c80b804302c53d1e31c86cf0da618347a385df09521e142ab52398a4a1a0c239523784161982908c7b723cf1eb482987faa343433c3aa51878e02206c40c856f0f3e16e42a890170c7640928b9c65d042d44562968f4f0a5543de7ad90df037e24242e5842b09bd437e2bf818509be415e2418022a087138c270857f1fc3172c0df4f4f8b2e3f8279bc69d09093a962cb84729c6718143424a35878603ac91981bb1c6628d2741c8231c7f0f1c1f34e338ae216ec717c03b007e154262ec33518b938a63e290e9125931a610482b498c70d5c5924c5da1be2a8262dd22f245a41242a890170f96102c3c24bd1825a020c550c335037a06ec0c28f76946b0cd491980eb030a06ec09681a70106008a519d04f103527a607080e7004526fe04180770045050e01e8aa8800b00141ab8143164926ee3dd87d890f7028c080414386ae00140a18b288f734094357c81720ae20620a1c143000a0d5c3578b2a8f2b358411f47918faa02e48c346af8f22174c35789e9000a0d5c1a8879511da236c7a78b168f2b27a40e781c50b1e00141ab85f52076139c28084f50f2a2c8458e8f69158e03b44fd479597a228d46348aa118c51e46002835716451abe0028357164627a42c7835702861e1c00283510432174c43d88eb11da23447f988db1c521da47a787ad0a86151c3d989bb137e31743c887950f26053462f88230d5e0fd421e8c5b1e6e148c0e78a328d5f188433a8901120617e445687b907ee1abc3ea4e29828600141ab8b2a90f7050c002835710f62caa552c08f026921ee002835710f62c9a550c08f22e521ee3b489e90b1e174c1ab800506a221ec2a188d1123e3d3458b487b8ed20d5c0a1878723ce21ec8f28e3f0aca2a8243dc76913d2163c2e985f506ae050c3c38005043205340c5818f154248e46c98621087a08c411b8ea51d06191c0ec867511c621ea550c76913d2073c2c785d30bea14c42f3800506ae208c1f984e7165a27ec068912108662c724f4c357000a0d745314143800a0d741ab814314c526861fa85d31ed622fc88a48fb8f8224ea0a1c00506ae050c59248d78b9212ea448c5710afe11c2322c52108dd10d625d85c92135050e1ab800516520d5c0a180051645050e002835706a22c5c0b9858f000a0d5c0a18b2d039e10d221bc42b01d2137a21ac7970ba614c42f3800506ae27ec58c83ad1fd61f044a0893b11b6225c2b384e70f620ce4331843903fa2c74047846f026e08fc31f803f03f5050e0a187c51042412440c858108432c640e281cf158e27ec7f192330e2e3b0c57e4143878e01360e28ac6800b0134210843502860d7441c8351000a1dbc2e9814f0a8e3fbc49a8437168241d459744378ba6) (ReplayFast.packedGroup 6 0x440604bc394fa0d2c67e8ccf043232346788cc10caa08545e1800700220312678c21914fa00cc02b83590125323667e8ccf043229f42bc856b191a00cc0958057261608542fd86050cb60d6404b846b096e1b4436a88250e99323610c8cc10caa085402d81350e823ec25e1c6550c5a3ec425b930e882b00fc31b841494fb29f46678bc319e209541378ced1fa233e25e1ca7d199e099c1298bc31fa23422644ca3d191a13fc64449eb839227aa68dc5f10be60f549748cf399e6099c68d46f78dfa1bdc30c4c3b89523e2253ed33314fa17c41928c3b03ee18e49948b67105634fa61dc32314fa00dc2bd856b033a4bf22a4c3890a912ade2f885f318764b4499b8ab7075e31c299cc0070012041a99bc5f10be64b4455b8c3b17b505460e28150a6670d6c99953358492092c004932aa66729f497e532f814e0942454c1db11514ca62df85b30fea0c9467e4d3d8412018269cc057012533f667e8bc29a0704ac0604cfd84de099c67c4cc99a06086c10f822119fa33249938d3c9a170794127860f004529fe1298cf094fb0f742f985f114fa29fa610c00d01912f0e695826b19e129fe53f8bc304323084994932f1a723f44685825b19e64cc601e8a3aa65f098c13a8d0b19e64cb6053824f007a4cae2fe81f6a6530f7c53fc3dd14fe346a5e1c3dd17854bbe1198748a597029c1244ac18c662a2601e81f694ff4ba41a785f1259629fc0e583a7158129fe2f885f314fe0e6c54452cb8be217cc0e881c317be0e6c5fa4a7d87aa0d341a782d314f93086995932925de0f742f885f307c60f8416982571a364b2c6108d0907b208dc153812ca6570f8c66c4ccfa65233641338ccea65309a41368cf0934316444d053278c6608ec992c03703ed4c2e11a930a90f301bc4238878a64718143684cf5864a1fc2663c1c916c133066608cc7044a33d2660c22719814c8632a9318a63f2ce45a683ad17394c764ae8965038a266298dc65b04294c6639f8fb0a62f119c04a531596c24c4e0e28a68a623195410a530f8af215ac32a874108da1a2a986c21505714ba62f885f325d24c3497392e3a5c62fa2986d2e90be217cc5ea8c7718db0ecc636530b8caa4c2602b8214a60f071453a530595b24c0e53a81c5173d4c0653c92ff95ba07145d152fd8be629a456681c516c133061148cc0a5f7196c1084ce980b6083a63fc3bb18fd330e661821b043e3302661ccc3044a33a2968c5f10be630ec5e792d1187d4be658692f794c2071456252f580ae084a979c057041d4bc632a82129a7f34fc69b4d01a5e233a41138d00a5e3088410d8cf497672ecc5ff81c5151521d643a92d2a5df4bac2f992ed95ae074c4fa52eb838e072c5054c218be630845614bc3a5d62f0c1a692e8a5d70f8c68d52e98be64ba45e9c3a707420e6c5e952e98be217cc9748c7107322f6a974c5f10be60e541cf8be09843072c5794bc38be217cc60985f10be62f0c5dc83b318412f0e2f885f307320e6c5e152e787720eb45ee52e580964b32971c3ab18fd4b8632d8212a5bf17c441752dd8bde17cc051812501fd4b6e39292d98c8619d296bc10901854b561ee882ea5a7013c14e92cca5a30eac6234c1398262edc1d38c16a59f193c2f785f10d321ccc38752cd8c92081261dc5f10be630ea961c35725854b2e1a6834f14f94b2602792c78c8e0812444c84511114b1633a92bd91c6221207fc05301fd29f653e92bd15e529f62f98ac293cf279c5de8a7d039e28524f3d2c5038a07244f352c5952a070451352c38be62bcc56181c525830d6452f52bf95e62b0c95ec1c514bd0cce32d8f9686630ccc2b28330a57702b4151824c88b7116c7c452b980de4ade4598848a4770f0c91d52b58dd21ffa959c41909e2134a958c033024a4562653cca7194213c46574c9d8a023272957c4ed09e6327a64ec4f50a0e3272653c4eb09f6329a956c6fb08521372079c0f31edd45362f1914ca557162c27885f4815704f40558022a553162c953c5d70be946be3e091aea54b061c1df81bc8f5f1e5c33787aea547250c4a288c511e213442ae85f4a5431664040815d03394a7e2c5850712754a7601c863108c2104294dc69f253318e43685297807a032294ac99d0cd22612932cba124c3499456d51e78f26479a754c5e10bc63e72742c1e503c6079c9308ea9050a3a12949c00d0036178c064529188621a12947c6370c761fba946cb730cd62baa4d0c4fb1341302657a866915d53016604866918093566113822104523562945c63d064a1e22944ce4f1d6a094c7314e4f84aa099c72751bd8d4a46f26d8cdb11cc609a46ef4db184da099c6d852878bc61b2c3f94035806a025a93ac13f05fd099694382651b8a097c6d5426584ca49d2943cde11cca097475b5285a50a09841398e50a50b373c12d8db2a50718e43f75281801200640b2527f8b1a14048f8527d8e663ec293dc01d001e0322736d27b1cda09bc72e527b84ce09ac77c4ebf806e28ee31c81f6942f285c1b783691d69285e77b836d1d7d152651d8549039e071450b52798c7a07d293bce6104d2377293ac2771c9149ce0028362a4e320841f3526f81120d8a936c00d018149ae7af85cea3df47bc3d852698d4a092a933c9ff03922b2a932c1c514ed498e59f8b5305d62ca28f6c1a124420eac8f6526184fe09f4747525f9e92)))) (q (q (ReplayFast.packedGroup 6 0x4fb60298092a7131e4c3db9388a67b1edc99e4fa987823ea29f5c5fd0c1a1e0a9f4c63b27cf00fc7ce53e58f42206a99ed33d221d15ae2b585cea7c717c46b880a70b9e1f3412753e1840e0ad29efc75727414f7631a86370aad41562f69054a7b7492c60a53d988f213ac37492a310014f5e2138472a7ab1a7c12553d389d647829e8c0e902694e269c487aca79f029c06253cd8d7a0e443eb53cb8c7a07e28fbc79323ed4f2628e84e0a78f18d43c153c59d7a099c72a53c38f8a1fca52bc1c114ad4f0638193bf81de13829dec5ef08463eca9ddc3c110460f9a9dcc0ad057903ee07d8022a36f0fcc2a091b6a76f16342ea876f1ee14ed61c282431d794e6e9cd892e921b243437653b3913a0de29d8c3b11275485e3dd9216a75f1da47b853ad876644ca90bc389242d4eae7888ed104c63cca9b0c51926c14ea6281893aa74f0f1c07681baa74b1edc49d53a3884633ca245cff311a217742c387690a86122c9b14f7189f60fd47b885f4a74318f43c2539f89c21394211852ea73b3c741f28ef8a7373fec887448b89161f523c8cff3117e177435e8790a733140c8f0414b8bfa052a522c4fb14894e5e3318472a72b0f149385393870a4e4612183788a9f1fd42cb854ea71f18f43fa538d876623ea5edc91303390e7e1cf839918e12f4e5e98bdb17c14e2e1c6876b0fb11ace370923e8d5b1acc35688dca71324c43ea4eeb88324d72755c6790cfe40921b5c7970f2631da1b4c3691d823bac1b68ef886d30dac75b83691d550dae1b7836b1dc94e1e12785fd03f54e161f785390b054e0e9be84eb16d94a364a581d313313026946866f18114e062f885370bc21f147a4537f92ca072c4cc51018b32055c880537d89d213ec5c5537b932a072c4b050db8b0e436a976d2eb25d94de611c8459008d4dde2b4857703394dd62fe86050d15051e0bc8146a6e705f40304d3d81ce109c69e53438a3a24a23f6d25d03ea18f43f650a38ada428a987c08d26864c3a5edc39917b54dc6239846d0c623e729b7c053006602529b6c7c50e02207c40a536b8b360674048835ea6d3161c8334a518a0a14042768a50a6cf4d343e0837f05d64d9649f905d06ed4d8e29885d9116d06b64c78991004501ce4ba8973004501c63c988c1035a4d52000c071000201ca3d5c7ab0abe1eca9b0c7032315466e48e8ffb26994136400904d247d436e86d87b2a0ab06848cd49b58f2e415491049b3936626d4011535f82fa01f40ce50878b2217641fa876f210d44be077851b225d4d763c987c10dba456a0d6c1ad09a54d6e1cd839516854d660c383c903794d5e077870d09c52a962928aa4a6ab17ac7fd88d90b5316a489853538b9606da5edc39507362f6a9a8c1cd1507074450549e593ca071c0e589ec93cb2a0c0e989e4a4231e4c90848658b1a21928f6c2eb23d948a62ee9228a0c30684830503d8b1640f2057c5b7015d458e2f19162a16b163485a493d8b1624f2973c3a125cd329e64e8ca6a55f13d4957491b8f32246a8ccc181036d2ae641c8ab8978f2f1c3fc91988a6b165485b413b8a6a04ea678c5d319e10dd631d83749fef1edc7fb527d8c9e49f2079c48301e54a5e0539296a2cb061c8b251538b12454a9a7c7590c1a181c389875b103948161949204a12b165c84a534d8f820e6c898505789c613842159056a6971e7c3cd9025200a20627d9c5371f654d263b49087a10e150a26dc4f108321342057c0af09b541de3c990771fc9124623c8490a68f11e49595345870648a29a0c4e50a4d4cde1f683ef0c1218042cb9336938f3b3c12a8f0c93874d044e18769138d4d0e30486010d16391434353418ede1dac4ee48d38ee2234a8f9d1f3126d4cfe2c285db0ed2234e4698546a67b24fc99dcff30fa93cee35b8f3aa66f11ac236808f0d0d477e29091de9e5b0fb430986010b321544807815f0f093cae79587211e594ca63c988faa5d31c442724e738b9a1fca6b6c99925fa4ba46b6808d1ce62094410899d134626144d587930a0e163481f891d124e3fec47885f50b463fd41a989749ce74ba497e8d6d011618041ac8609011a1a2c99b8e732652184c3008789134625c44c8876f1e8139ce309860125d20d646b692fd01161824046868b12d2003c0fc93370f120fb48bf89a3130a25c44c889890ede07ac1fa8e72a66f0fb42f08599032e15426b6d2e906ba35b2999c79724ff175493f5329a52a268a6b6d2fd25d2003c3048601002e25a46b6835903f2391434588e706a60852722c52523bd35b64b492e9001e182430080170d0e0d4c10a835903f2239e6ac88e71c8a08946b6530f87da0fbc2cd8470a5fb26640e4894aa5d326640e2895ca5bb1d040958d5925114b46007801d01820324967c52302d907a60f4826504ea4a12961c2531cad48662f8853907de33e63d08cf882db0fb41f8816ca3bf0fb41f78ffd811a166c2364d018a3a340269fc3ed07e2178c36484c29a030fc41f791b299f305fc2c14cf381c6120c26f4cf18b0a17d2676c519122d0dd62a6841286e70dd42d783728fbb193c35086188faf1f5c2d187dc999302b490c4cc3904a14b2660c5f51ffa1ffa5e1c59523be42da53fca7f1a12099c6764a7f84aa29fa55bcab7258629f255bca7d1786330c680834b19820f946678cfd19e64b7496782bd156d33065e18cc8991b) (q (ReplayFast.packedGroup 6 0x33407781b1075e2c0a7c0c7bb0bb63fcc1c487d891bf52eca59945f0c8a161c3b485db011a166c7c08b3102fe0d3c0ce8b1b029241bc7f7893511bd3e063b490a48c8b517ca5d8b5f091219147c0945f29662d8c2c685d7284223b446d946916621e5c81e8b588c8b14843225469869e0d5458d8ae90ed65112a10c5f52076139c3228b589f0312242918645298e517ca598b3116b23e0458d924b16893e0659887970bae16341ad94c115d2247449388931ff623c48488f8125562c0c5ae80ef28d919167a7815d02be405432294690c5e5082a63c17f25420d541a784890a46517ca59897d16362ba42eb876b28d22d64a3d94c9123d51a62cc85df0a6e3d3c1fe808d28d2055c23685791f723d2423f94a6a1b7428c86d846ca75f2d8c3358ae89f032cc482d8b68891352cc7c0945f297612245ad8b5f275e2cc43b4808d214b1e5c8524489a9763e04a2f8b5b28be0d3c58d8b5f09122d129d7c5d70b1a2d7c9d78b58a97752eca2f8a689f033e04a5951e580b608527c0d4c728be16342eb91e516b62c6c3b58f8116c614042fa88eb29933fcc46fc8df16893e063b58599130225f42eb858d29922cc43cb90d928c6247427d84eb1ff62d645ae905b011a3e045b454c9930225f42eb858d02fe4a84a64892711e217d427384fb09d62d645ae90ad011a108c67980e92997440401154c98b320d54574817f25421dac4c0897d0a6e1eac3d6947b0cc61e4c5ac8b690a4a023448385f108e611bc88084251f72100c2a590251e923152a63d4c72976517ca598a6916b62d8c2c685d706b60d3c85fc50115d22cc42fa866b0f2e42fa848c177076a4242a63d4bb28be52cc5348b5b12fa26042c685d70b320d3ca608b31123a249c7fd88f120b617d45b484fb09d62d645ae808d1f0344047c054c58c6e18d480754c38ed643628b6d16d16b953061ad834f02be2ba459890b722ea198c4838b58a97f00ec0b254bd8c6e1b3aa5dc1c5296552e62ca8797232d52de2be856f0d06508aa5acf4f064e4052a59d45f16c1248628b8920989f0ebc627531381de137a8f2d45f262532de334866f183d32a63378ae8939b181436749c9939213c44e64ca39946141c2788cb6994732a427a8ca2a14b166c2eb858d23ca4d24a31814907e6139c852448b8a621dac2eb858d0bda122a244c5310ed6175c2c68488a8b3250446d87a8a0ab022c09b448b8f2e05dc86c94632692247421988d8891341d4245892f126e23ac82a88d50bea1224a2c54b18d3e3d7aa57c79728c552b61c886b71e3552ae30886cea90b0e44a4254a987121f6aa1cc5db2871529e29083fd09795296041812ca9471de417954a1a76623a2a4fc133026e0384a4ec0530045517ea2f946ea9370e0c5a7545f8396517c1ad9470a2eb16448ba54998cd229aaa4bc02903b145e68bc84bc881f12ac2074c3585b60b4c61a532b807a029c995824ca92b145c67954938ed24022a48c523097d523e3008022a0f31e841e590788f031e04a46c4070aad522e3bc875ca9130b4c16c82db1451436e1f990daa397161c8e55487802606a2a42c6b70fad520e0478136808f10144898e2f17a2011aa40c2c715e945ee274917aa8ff402ca2053f18bb64fc2a3dc66f0f5519161fe808d0c89517ea2f81cb174651d40e5947aa8fb0ff42cb8fb900f211b2a3dcb4f28f3492c59d54778b2219a420c8531232d51d6a37835528e7072ca38c2d315e551be0e181cb14e5511ea238934a8db11ec9e4546b814604daa33c7870b9216e43aa840728cd51a62e485b9202a0ff43aa94678c6a12eaa32c5d728c716348f854618e0251027e7c5511f9e405aa2fc1cb16493e0629286ff1f02108c07180e908da1014011545d95c20b7c4fc51498ac24522a2dc6690b22236c3d98563207d42e627590b898db0ee463654598b0e17642a150ff8f4643fa616c2df1859515e11387aaa8ab207c485536d8f8a207c9b683d1102d4dc6211851b26e1514e1698a26a8a31774804544f80022114439544d8efa1ddc30c4fe99fd21a12870c58721c1512e41a884ea893081c11f544791b6511633587aaa8871aa4242514991b645228b3c6690a693ee61f78fb8909b213442147b391b622e43d99167088d51063d083cb103950fe3d083cb23a150f63d08814a8771a0c3a45439829e234aa1bc2531cd550d63168684a8671c0415c52178bba485aa18c8a9009621f2a17c7690fb150b61608bfea857082411f54298efa1ddc8055079902e41e440e54278a363e02a12c3cb21391ace27680d50d65508e0478472a7931bfc9e454218c2a1e12a0fc13709b204b2a0ec03d279524e62fd8938a837197410a53858c12184c3d29384a833180c3058684a82f18043048684a82b194434252e98c120fbc30783f125d1504e301860b0d0d50462c3915e891717b40d087bb091531560468c54a2df01148b7540f8cd65032206d28f081950363c987c1076643027e3c5fd1f8d502e1919409808207e2a03c4670d19501628d8928a8070a9c5df540180822aa22adc793226219ac2ad53ff841e084402e865ca7fb3c6c1338e7ea7f7209c1f353f981660932912c5ff24494fde6b885cea7eb099c74044998d3e093a24ac4950b42126263cd3f507660eac63c53f599020ee463753c390424f0a9f9c71b0cd630129f8c58720dd4fbe2fe860d0f09) (ReplayFast.packedGroup 6 0x178421886690cde26e460f881f125a4692551c5990f6505a6266816916c11ace36e9161125505a635984cd18c22d6c2ea81ab121611dc6248c7302d213341b5858d16c614042fa88ed11b630da0b4c59b011a14941af80d1154a1a0c63190550146241c0b484151546041c3a4863f056208fa432cb5f16d22c6c3b78864989313345ad84cd18e611dc6438c49043217541b5858d16c614042fa88e911da224c7fd88db16d22cc458d897f12f605dc1dc891b1fea43649aa833910021efc3de876d00a24b343248f92989311dc6398c49190f242c24485e1008e02348808d4106bd31ce2668b5b12160d542668c730baa16345b493af16c61e4c28091ee98e7242c046859b099a2da46398b44990b17549ec4c738f2617542c6938d1fde5032630c4cd16b11ace2668b61099a242c359808d16b11ace3598c60927b16342e9876f127931862668b5a986f2c6c9b48b5e8d67242c23b8c370d660d542ea858d08ee13345b18b31163614042fa88e9112648845a246b388ee1acc61b8c49899a17542c690bf16c51ace23b8c370baa13343598c4908ee13345b185011216166c8548149099a318485a8b1a98c313345af4c498b1a318460c8c8b190e49d43b785f51fce5112359c90b02fe166423b85f10f4214dc2c18417186e12243e284cd16b243942ea858d16c62d7428085f511d2230468b86b3160530de48584cd091206ac61b835529662d6261bcc37065a0d7a61bc4890b1a13349118c731662122440f858d0f8a242c26687a1284a2054a2a86d91892166c8548149190a17542c684eb216a17d461b88e901aa484a642c4cd16b931262ea8c49247e3212639c81f0baa1f1463987a1284a2054a2a8c4b0db2323c91fc0d509d648fc47785f4a447122448584cd03562cc488085990bc214dc40f87c50be21e8490c8815102e5154379833b24aa006c0d49222a4ab1f1440f925521d6533680f900488ef133423b8b60a9930d3c48553978f8242aa9a1d3630f2e05dc2c884cd0bda19bc8ba891d232e224c20c909119224d0c626447788ee164448584cd06b64e5c5ad84fb23c223b446d94c7a2ea2ba29cbc34f166116a647f88930b52247420b9397216d530633590b6a6c70d6c60e51d582f205540ce51558dba2d7223bc4cd08ee2d8c244890b2976161c5ad8b610a02478447688db22aa0d6c9d75155899a242c1a78b310f2e161c3d844778912133448594bb0b0e53045b4879308ed3fbe33184eb23aa2d7223bd4bb0bda2d641a78b5b16c22d1459885d903421f049c681771fd613ac49f894516ba4d8c4378fef08ee4552a60c489099a242c0d59041298215bc2be8b59011a1494239846d230219f455154c1869e4db2a5dd04116bd15963e28564a96f003400f8162a8ab1f14a2a54759e9203228a0c5e30a42023c80a83fd0eea11bc33d91410d0151ce80b85570b2e3e229c0c3f321f54d2e9a58816a6e310242ab52758a0e1404641516da0ba0de2649c4f119253e7631b8f9c9a2f510436c870d22d9242e266931489af16648c485510812008a266d473099a135ca3781cb173e0d6c592835516761e5c81f891d112648845a7437580860dd22d4c7931132225c45a89410b51135e0e5946f28e651d4485835b169e2c9459d84d71749242ea3a81cb28e651bc0458489099a16442f681ab0f8a207c9b6890b0f1e1e6c8c0927506b62d3c5928b3b171605dc91082eb0832226468b88b4a6af0aac3a4520191ca2212883c551220e405a860c743026901c62c8841900e142ae3c990c09f571e5c85b8fab212141ae1798fb39eaa1fd26a0c08d0d0628d42cd808d154a315491c80a31f71039e0468525215604dc07080e72166429a2a3d37101c63da2023c59b02ba011a266d46f091217b4a36808d0b36072c5a781a10732151c5d287930f824d3449f8941128a236c4378d41167605dc9b381b1164a41045ca85310b0e159c3d884170cc643f42398b8b0a4213349b18b7e9a830d54a384547a8de51b40e58b4f091206ac9bd8547167635045ca89b5164a3ecc5bf85e3169e151c59d8d41172a26d45928489035641ac3e2859b011a06741ad83270fe2207c900506b8b024db41ad92009f67121c1ad90c7240135062a3848903564104a5993568a8f12243e28b4f073206841aa8af30a8e2dfc1708b9f0acb207c7fc4547811a166c0bf819d02920d3c592835515e63ecc5ca85870ede35042ec854705c215944678b9f10d2149483581b09f671e841aa817f0be2023488092a11f663ee49c08c55240126d62c3876f136952ce292936d296e0d7a1cfc3a7073d51b60e58b70a8d3087c972535785b62e7a900cb9f05c22bca870c521252d42962119356a1371dd4a3f50818efe4202837c81f0f8a426a835c0cd02693e06077870311ed24f633592010f551916223848b978240fa244d45f16ce52ec32287690bb6517ca59848916c6122c5ac903b11bf23b446d893c89171da4046848b214a2cc2245c59b0b0e1da42ed817f06aa06745748149288a41ac8374489891252eca59864528be237c5ac90e11636122c5988f810cde0d545744f819f022d12870c7690bb617b41a78b3102ee1e5c870866f28430d6c57450e18b0e14c43d490e1123a249c46c88f1086617d27c0c5870ed2176c7c0886b123e23ac3d492ab16ba11ec2b28fef0f264f245b44fef8342))) (q (ReplayFast.packedGroup 6 0x34f21cfc39f17a51ebe2c887ae815f172c05749b9878a26e265ec585197916a62c285a89f2704949b74f61834a4662354c6a927f136662f591209a8313e48b84d178a6e497a65bc5e1234932a60c090de9927161c8fc4c918bd64652645c7a12351321e2ee934498eb52f425e4c738e9a12a43a34c63884a11aa3c5c63d0f1531861388daa91a7175c2c288d2989318d43c54c37a36a52340fd4c1b87e20fb42614c038f6e1f6a5e0c1151b312a8e1358e6a93ab1c343df49d38852137a4dcc823239d24f61338e78925b146c852490d8a364e8a483c67d120d242e2eb9074920f19dc30c40b588fe02d23bed06b0eee18643be906a920714e48dc44d78dfe135a217c7c5103e205437f86f90be214dc2cc90eb0b06005421747318cd21cc246fcf1b04b23aea46ec5d71fc92196364851f0975216e37f88308f7f03bc3d9c5170edb11ec27045af8ede43622d4c5d30a85151e3dd86b72951135e23d91ba899b17bc83f40fb8812154207ac0f501f512264568902889701a4225447788f6144c8c5444d8f420f0440d444988f614548d944278a3a46ca1ffc42911ed039e2118f80815719dc2374071899a2d841ff84491216039c0458427015610c42448071099a11345b1850716361efc574444d8102178c29186c90a8e12fc2e484130c761fd2224c90b01ce022c213835f1216039c0cb8489099a242c03880ab01ce022c2cc853700c616442f190190aa21d7c1f683f309ae0ffc2a38cb70f56112449284171176113427385070b5e13044ea85ef0d8611da2a3c5e320950ffe48580e70116109c055843100e2133409583ff0d1a32dc2d444d787e6135c65484498b221eac5e0844889af11f423d85bd07da14dc20b841913a611da1ffc90b01ce022c1ff40e7899a2d84073876d0a8e109c05584cd16c6141c5af8b311636174c3b794ae81cf1db40738547084e02ac24480710bc6242c26685ed0b32440426b815d10ca26044be87b30a2e11ec21b8023017a216a3d9c5910bda2cc45b18b5d02ee1e5c33484190f66465c476859f207521962838b6290b7038c09744d7a20216642f190a30b3a40642a8816f0ebe0fb442d897d10ca525426b48658b222cc45b18b5d0f2e19a420c91f10b3e465a42dc5990aa20fb427385070b5e275467984d68edb039c1aa890a81cf109c073835e8b5f141c64940e780e216bc28b84e70a8e109c05584890bc6242c26680e70eda2c6c3dfcb5f0f7b1dbc6788fe728f51db660f8c1b0eda300a073c59915d22d8c5ae945b118623b4165903b1606168426d86d90dba039c5b445af899a02ac2a3842700e232dc2d7476d8ede237c67845af88621a3409b85a9817e2ba45b18b1b03e6141c0f58e748a8f0ffc26680711216148c09a80cd084e0d545988b1b24922d1223bc17f0b32101c2c1879d1ec10ffe244807101561644266856515d20ffc5b44427815616444858071099a12242f69041299211dc045842718ea325c60e81770f2e14c433790b7232e247420b841911263244848851708f64c4c6264477a99212244859041099a109c63a8c970a6211dc64c9363015619a43cb81770b2201c426685ed2982465c48e84191126324484885171252313223bc4cd0912242c2139041192e14c4a648c75268602aa213c427299212244859041015613345af8b630ba640ec47688db06b626e2213c4cd12161224038856516d202ac2c8835b15d20ffe337940d168905b68b6893e81cf1f14a2040ab8156039c0388c610a42242c0468477099a16a2055c4cd16c2242c630808d0b3605fc0ce814906aa039c0558477099a2c6c5b18b5f127a2ba2073c90b18c202342cd834f091201c429080ab08ee13342f694bb16c62cc45b085d302ee039c0a4835b0f2e161c2988b6315d24ebca609197123e105c468916a81cf161c4be8b61011a166c1a78b3123aa14848ef835b26be428c574846d29821004493802311e2151c67884f516b902ae038890b0912148c0b685af18c202342cd80e706be034455286832472415451a840107fe128c48385730af2109421380ab229916a62cd85ed16362cc45af8b610ede05dc3cb85870ba6457c42d81490cc6436a073c90b18c2166c04691d5091201c42d7852302da13342f694bb166225f42c3817701ce2c0c1da856516d216a4a1045af88ee242c03884cd091205fc630808d0b360d3c0ce81490aca21945b04477921601c426684890b3211dc630808d23be148480a83fd21ba25f48a0447792161224820807108ee318492c835e88ef133448580710912178c29186c902fe4a842cc8c61011a0ff4880846d097611fc4be8fb880e301c42668b6086d715dc0be903682d310a42c14071899a2d6c23b807102d213349db8b5e80e313345ad892d1216166424485e102d2133427d85d508ee2a8c1b5858d0bea23b446d88e91ff6224c4348b69166225fc4bd83b91fea05dc86c8801067216bc2d687bf0f7a516c3b68649036201c446e829d12192a8e2c685d502d213ec2fa890b099a122449688ed0f8a236c2cc85e108621634598879721b240f43af8b63103e469223bc4cd08ee2c6a4dcd4c7166124b62668b5b0baa1334485816909120d544968b690f2613ec2c685f511da236c65487b0925b17842cc817f0a6e17c43d092190b06105c4968b5b0b1a13ec2ea85f5154623b2496c7c50b32) (q (ReplayFast.packedGroup 6 0x23fa9f2c79b05f14156015905499170f049f286f91915130629084c0a9e717340dc4e8983fe0ea4744836d1d253a3e0ff8e8ea5f70cfc97d409b878e26e404d85cd22ad48b60de81bb0b02173491654f1842233a41078609000e2a82747c3a91d1d240e00e80210352240aa77c519231553b692e92790fdd401e1ca9006a0cb0bac8324e298bc21f1471441dd8522013c0ee94eb81ae1c8e42b88828ce3188421e872307ee12243384fcb807e3f2aa74c63122b923962c183452835216632484cb01b21bb44728858a9cf166480752c58446191c220802b0c4a36cc45486b925893ede0178fb6a9cb177c210409380aa065404954e38072468aa70c9fb0ed628423b9c60d0da90c362a0802f02721d441868772a9bf45dc484539187024e4288cc419223110860228420a9bb4d3c7da54dba2ca17348a754d981d64d62a6bd1110b0544663749118a9ab1f043ff53d9a7b233c2a69c58d09e2534495988c1118a23a44a185f50b4644c2a68c58d0f2616b42d0893aa3eb1da43c991f485e71f1c179513fa5561ba447488c11ff644fc26d54cf81d631747178913025953262e681b6a98f17842e754bd812208faa53c3a5190951f620085cb0b7614847a794a7008e04f487580bd28fa4212200c5cb0b76148420080bf097946e631e91b8a0ab188482a4673840a4af43394ec58f2620026bacec5088235d2a5dc66f0f2647baa59c5df07fa12ea149cf1f1d7a0a4c74f54af879e03f440e85c90b9a13942bf81bea9531e4c8a45497904650faa44c7d128bd50468bb82a7066949ae02d82a3041d45263b79410a23735c434f926a947f14ec7da48a182f606da2b0c7bb0ed60e341758797114216949c591dd125e158488d48a18f2e0ddc831914911412716a4489c5183e0b7451149c585aa0b5c51f49c39386271267cc5f119f127362fd89cca92b4fac89346298c52525a4e2c9db138a1dc44f0548f83c6079415c436b82f20daa7a5d48f1e963c2c38e8f0ca91f3c3c78a87291e3152369058e6504b23922a3fc0ed254950b60d381b6a3a71b148e946f58dea462aa12c075011a06548ce542184664c42a06c2890dd944ee37480cf22761feaa04c8c11ff624ac2b187faa7f31e4c3d453f387860f9a44fc3b12296227c8df53e78b1613ec90b8f6d9eda47829b2c7c1075a0bac9b28feaa2971eec1c49390918f1edc8a548c39b2221c62e691648b5717b446188c70ace21c42d553d9a17e23a29e8c38523d94f2e8278932a7731b1c30c53af830e06e29cbc3b1272d448627591e1224223a2976d0db0f420ccc1a448b187d222c2942d3dd0aae405c25b859722b9396640782b30e2938ee15186551f2d38d631884128e3f1c7c265850e9c6315c41a18e1c9c4718c49f34e1d80be085402e858290eb118491341d990ea0762663c0c1014a06da189c31325d6331c5004313a5da2b32187c01100120252184c31306120c3c18883031c69369e4fd8315964a07245634313862a0c4c734830d1cad0c4e18283131cb10c5670e8e1f060e388a187c3091c620c2c71d4309862a0c3c1848ee684cb0994942827904c6369a41bc345261511a60cd84690131054e0a9883685df1d4417753a3868a3f529b7c62303b14da60c390db24e317340df52278c621a2a8e7c59b1f72008c03e846c9cb70f0c9134e37878e49c2555c0ed0a3a473a43dc05310f52a060d281b693d705f407281b6808f02342cd85df07fa3d3c290804708da055c7dc80bd225927964f28a8113d62aaa712d3691c6e38941828e5a9c6f0c3c1818e36a6d339ac71e83091dd14d8e6c484411e114d7e31d915c8d6713b4359535585d62cea9a2c13d03514d0e2e985d516f94c4e28084f516f54ade2ea91eea4eb1e5c81b527392f225d41d58964a3df16348f7526f8a364f4292fc76b28c949665929249169d487e169942c9fcf18842208001256e0fda62fc7930f2e317a156cb2906a605ec1e381b90b9a49c45958b25162e175c0448ae31fce2c9c41189b9055a487c57e4fe78b1a530449388f10bea143427a89fb01da2c823d4c58d0cd240ec7f387a8a4ab24dc4788cf09e4b24d4750c8db239539be0f0948f03f1362e7508221043e086c7928d8b1cde48fe01b92238c6607e290fc1ff07523a8290cd05d06e5484e0568248855b0d4c04482ac98cb14f429b816a855b016c10782ad07cd30169f98c050cde3192797c7270e4a3cba5edc59902ba2f6a8fcc75705f147c605f8136a39f05ec7ff81b7026a069483451c9834205dc1d581b0a3771f1440f8d90a3730ca4a0451b380920094085806ea353187432384430e5219d26d9c62111520fdc456887e98c336cc63051a584964ee412750898b32422285ec77f217946661d690aaa32f1a9c12740d385d6034a8cac38505d607ac72b50bf91823fec85f5183864a4f2a8b8c04f050e08128b5c057045a025a6d9c26b04ce09a46f04c619b6609bc6304db39b6609b473251618cba46728afc7990671245e353824a8a27144c48b51218bd217548c150eb827a058a872c3a52391437e1ee8070a1231e5c84850dda4de0d8286dc7a1103942fe26a81ed0ac644fa854c57f036d4296316868aa0ff1c0c3df45ab8b5606c2835c17b0379412e19f904aa0ab11041fb504b855a08ac10750378b1a487a7f7d02528fd3f962eb85469a7b49cc1b04bd3811e) (ReplayFast.packedGroup 6 0x21b44b289ab0be61b748a3935d12861064462898503da205c2cb80cd02f606f41df9384a45f3fec48189ab1a7f38dc6b6896490db17c443649038f82451a04dc09b133121b671b8902902f165c2f083ed001e00842a89539201d026e04d85d50bae26244d385a7a5a234fa04dc09b12ba0dc44c685a7039e252a2d5c7932761169e4ae800f0042007400b85a70f1e1e5c3c9807313560f0441188170b9a459497e45a792ba169c4c2886d12da4c74292858d07da003c01083ef003a005caa194d9246616ac039857113560eb42358663215521b64ae83ed0b4e2614292858d07de4c742d589ab27624e5c1d884eb0cc6262423592cf0b2e269c8fa89908b5714941f683f107de208c1e3922f246248b4236846b024a198c25e91ef09d626222d3c5a7135613c495588eb1fe607144b28e37134e242c8f780890cde25a22d3c4f1083216340078021003a005c3e081c50b5624ec4b2896d075a5364039409b86e2263404d8e45133216344c2841909e2169c4d587930b5625b4436938d12ca456e0bd923290db17542eb953a8b571e4c3e093b10dd216848ad45a79c8a26142c6800f0042007400b835300e61e5c2d3817b1c6e0f1c4d381bd0bae0d648ee82ac8b4f003c010801d002e01cc304896524e6169c06680d512da1c041e282bd06ba08522d3c177083217a48e485ab10da169c95953b18b1a1f049d8409b813609920fcc79328c5026e1b8809b02f617cc00786090c02005c1ae835906a607e49c282150b36066c34595268137007400b88230135551e1e39102aa871f043dd89ab1c6e269aa93c8e712d1026e1e3809b020248b2987ceb304ce393295bc23928154a361c2948c9e4b3c94a49437186e2260495b95431c8a4a3295bc9a306e226044c6800f0042007400b95451332267427a92b700e6549c4ae8355261d549ea938980a56f55043cb83ed07de166c04691df08e2262433192b6aa8b4a344c0495383a6254aaa1c9992a8307444ae437193020dc416d899caa7f4dfc4c0553d8ed206b2a5cc173297154e63bf8162aa5b05ec9c2534781d622821b8c98513320dc44c6898113464dfc2c593d311d23fec9a689ab118245ec36c9347019a23b446d88eb1fe6003c010801d002e4da403990d92a5a269c861953312d954b63af83ed001e008400e801712161da40e88971035a53fc4ae4371931a26044cc8371251925360e581d31299229e75e82591e390dc627883ed0c1e0074a9c8989259e148c12789a70f760e0c2eb88a71e223acca96882b06e20f3c77a553989e254e4a9dc989259e269aa9cc60f003a09341c189890a4625b41218eb2a7230e5c9c85537879e03ac15d48a78bd23c447808d1f1d6620ac12b82590e02377478687db1e1e1cfc4978f0b114e11042678d5f024a382a796c5df1e5954d62cc85e10aa154ce27484d388f210648bd828d09a526c60e589b092071f144815369879a4da286ac7d91fe643526a0c4f90b2219a420c8d40aa630f346c8818724e154be15881009ee316147b852fd838a2592132d2fd12c907a60f48264aa5b06844b25529873654a2a95c1d31411464e0b991931fd554a63e086dd0ffd549e0e88998aa4b16642a854ff8b3253fa91fc23b247d548e2e285bf0b05434e2c590d2aa4302fc739c085026d320634f92ba8de316ec73946ef98ae0e5c64045f78dde17dc3784bd197a2488aa8dc5e1201d495e7c79010a4ab047c2218000a36308dc8c150538bae49548d84f5182be3d3a19cd05324ae0ce41e183c707263d445868b010b1a0d74a8d551f839e2822a8ccf250fa935066a090aeaa2f04446a95399960a2c1c1fa8b0aa4af495c1e18b00a4af545c1e18b0d06720efc1e183c706b2495c41295191629495e1c9835d162a1f04a8c8b1113f22b842c6913121562514331866f11e22c1492b9399160d546657f8feb127e3fcc5888b1312162bf2a8bc33907863d465868a61039e27e23eec77119790ce6a8b87dd0786298419c83c315fa0f1c1e18b15078654641c98f511601547631c86d486730c04a8c87dd07860f1c1c98089162216343cb8a6116022c5457081730f823fac8558941112e088419c5283864a4a0c0fb551b962a2c3c57087c10ab554661df83c315fd1f761ac83c316020efc1e18aff0fba414e1e18b108fbb1f741e18afc8fbb0f0c1e38b150fba161c7f590530b5d1f761e1896b07862c042f9817b078e0efc1c983c32a2e0d645858599270a0d7458a8b1115fa2b843e0858d23ee42ac589866b0cde2c3c58287dd218d545e1e18b0caa2b357410f8e42aa2717cc075923b2466544c2e381a70ae2160470e86050cb6093c15d551381d648ec15a82bd034e3d62a87c66b2a1d544601b80969d1707940f180eb07860ad21b6c1ff1d223a2c1b68e9eaa1f13d48f7550d8bc613329ecc4f50dba4f623eec6c90bc620943f985230d92178c2e487c709761d3c3a586310fb93d463cc8f511fd5542e1db8c84aa1306dc2e5901caa0f250c462917aaa0b19a485542f38eee0bcaa81c5cb097541e61e681870372173483c4f5191363d42a80d16f047d3d460b98f50a9ff057c2aa4c938ede1e5c64954fd879e53ee075906aa6cf0e849b354f98ebe4222a7bc17b037206dc07583d2a04300ec8108164a9eb2f448da51619f364582921c53d24853d962f18f64a76709049d948ff82e6))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c8b283cb0ed60d842e687cb0f9a1f142dc910302f620241e781b71e4246b43c3878527423af42cc94c51cd6097c78e43cb87320f8414987cb0b9a459417c838d24c6553a149c3990526558c565429387c20e641c68efd101255a40e58adb24ea2b241e5829315893bf61f083990f8a1f2c77e95699742515ea448ad69dfb0e341ee81cb262a2b6c3b5927512163bf4564893506aa4e8446d8ac328ae3972ab3cacb03962d3aab2d0690339558ea448b52aac34594565555d8b323f3aaadca171dc5200e4018e9eaaaf173488155559022201c77f4c7598ea1b4a1ccc7c52a921f2c5aa839905f22d041ca82eb2a9f3b744048ee887331f141cc95490f8a2d5458983970f9a0a4c40388091df6553c8d6828d1c11553e589839705063aba149c7cd1dfe0cfc4088e9f1e3e0a4c14e824d015a384a1ccc7c50b9a0f2c1cc8af906aa29e40e1955487330f2caa787c50b9a0e6450881c72aab4ebc56e439996aa5524aab8add07325552aabc18701d606faaaace930436088410f8e5d1dee48fc6bf554f87961f141ee85cd040e0d0caa78add2aaa01c45d655558f8a17341e582070686553c56e81c71421553e57c81bf01d60b7c508554986fe2d5272cc383163128fe29e8a3e9a5b0044aa44d1386b64c52687c2a72425341e151921290cf0d3447942ef9a0e095c63d82ef1a4618e467f42ef9a46219c177825718f615cc2ba853904561982433cd230c66095c63d853910ce19e467fc1f700121262433c86704ae31ec7d385c50b6a33d2433c25718f64a6c2438fa70a7219549938d1305de14dc3f2826d19fe33146738d2d1a5e04540129469009621fc44188ad108e219c6874d1384da09c4693826d1a26087c10c8d071d7e3312689cd1304da33fa689cd0704ae31ec68985391a4709b41388d268a73079429d85390d3e18e430c4d138caa344c114826d1a45344e689826d1989344e2fd821926490bbe13682ee9a230884aa942ef85de09a467742ef84ae31ec68882ee9a1f01bcaaa8d1c85df0c9418c825718f607943528d0f06023324262826d1a2634bc6738d231a32338c1778cfe898b0a9493442ef82720cbc1109553098a0bba688c2a924d1343e29d85390c9e18cc30c4d0d80221c5a683c26904da33ba682c4d90e7a3962675c65b055e085a672c22d25e9334611c902e98f7553c67595570646341c682838f1a0a55746728cd12aae341caa78ceb0a6e09bc1c48d0f082a34341928d110a8231ea682cd072ab6339466895572a9e33ac29b84151a1a0c641928d05061a3442aaec537000a341c668954f19d64cc4aad4cd19a0e09b46685557aaae3344aae8d06aabf08e4911555daa9e33ac0a1955b84de343aaacc037046e07caaabc26d1a0d5556218885eaaa7191c8b855518c4608743238674a8d30a24a344db3888236caaa7c2671a0d5276024810f00dd232601985390a7a028ca4e456b8ad215aa287c3f71192143aaa6c64925a61bb690086ecaa5f220c42b80d8994309546f047118bf617f43884c9f8a1214346504505993e14142808a42993f29042868c9eaa4318bc3c44117804a045c037535196c247f69a88a7303a6278a89cc5d70b1a47f489c43f988820fe29a4c0a3024e136402d952e9c6316047184db3805636ca7f3c02b1fcd4bee2ed93488c4f1484a90430d8c4e0c32916c3c7245949be03c926ea17b209485e4f718baa3dc21fdc62b07f51bd615792fa8903120437a4469847a11a27dbc6271f6d45ae01b916aa5d34ba404d40af8b8602ba8d8c0372361510e05994429a03340404d554b85463e5c30292ba8efb178c3be51b78b1246da2a7c5e10a9d4de611e9378a693161c9a44cb78b3232da61bc5df186d48e62ca90448b5f161c2d748658bc621927cdc08f247131b61d38c6c87f700c41fd405da3f6085c02e8f9aaa93181410b554382f64a8462e553b80664632681c033014e340a752c041064607ca199c03f082a12dc75291a285630ac419955399422073c5d15527973e29d4a57c1cf141951be592945f94c6073c4fd40fb8bbe03eaa04c0eb242503de0f28335271a342c124801701ee2a829d8c4eb14a54e360f28009003a02b4550538583ea07cc2fe8009049d3cce9098249034e06ea751c799253d39e69ba87469c33166c043819c9c0b27dc52f81cf15e536fe6f98f3304ee39e26cdcd9b1d460a347024d9b85120a1c70c4d9584e2365414482871b3536566df828d1b2943ae07582bc83330cd402093850b7643ac0b5819906ba23f48c1900ea70b010419a910302c54c569c2946f26294e165668a5d03a22b5a878c5ff21e1231e1d288c6a6bb1c34a57494f80e2517c4a7531d8ebe1da4a7f8a08a5a30fb43af876b0ed225c4a7f8990a59f01c418952b38ed24842194d00f06521542951c1630aad026e04d8978a4e71ba41d288008ac7174c3b794628abf13ac2ea855f0ac617d4477892aa463018c33190ae8ff7175423c92a328121fec474855f0be948be39b8735021a37ca4c6c66d215d205e0e5898086e3150471c409b934626644c683710136267440b89a709ea16342eb85f511d63fcc485897111da236c0078021003a005c9178073298225a61ab8968a45f26644c683710136267440b89a709ea16342eb85f511d63fcc485834b12e1205e27a858d245e23a42fa8cf10ba2168c2d08d6d1322) (q (ReplayFast.packedGroup 6 0x3002606cc0d07620ea46084c0d981a0edc60b4a15942a3f3c5de500593ee07245794c0f95862bcc57b81ab0fa2072c0e28c0f25822ba2617caf303962ba2607cc0f15c62b9c572927515f1303e6038c0f185e4f6c5de4fcf83922b0a7d5c8230e961d3c37c88748073172c2dd80bf0a2e03b425e8039025d2a760e28a9c9f2f11ec8664f6d8f261634a3185a323cd3d2e1d091fe94330ce488149e596520dfc5a941c193ca28647a581cf03822f927a5c9e5039a286277ed0df15ad3bb69ca824a9dcf3d247ed4a1993ca28040e881c31431385605681008cbf01b432f92e49a2b29cc2808a7499172d6c5bf81d114d92af62fd932295730094a1842f585ea1d7254cc1c515311ee62f184bc8e1f026c38987b90e1d20e611782b08b132ae441c85850b122af25e6c2a3025928ce6bf8d6f06de35f24dac7cb0f9a402c51948a38b1250e21bdc89d06f522561d48bcc90e33d2ca9347298ed649922d8c1e303ca0ada267c7cb0f9a4014519444da2da22521bec5011eda48a218bc00922110a4e0bd89eb21f103561be87b5062e0a4c06a8b1914ce2d3c2eb844d16a22d4c3b5858d0b622cbc3cb90d9099e518c48f8729267516c606a8293062e0d4c53344cf96a616343b585d70f2e0e4486a444d96a611341a98b2e889b16343b588230bae1ed43cb90d928ca247c2738ff30faa1aac1f388110e950356149837d0f9617343da8871089a0be464595471c2a3b9c06a8ac9167e2cf40d0890b125e22744da8aff075e4e4a06ac5d70bce0e1c2e487b505d649d456d8ba703420eac1bb81c91146283c43791c9019a4f245c780d516220f143808eed1a2a133c2d84e158b9a0a4c6459547089a21c41be87b5070e3b9c70a82eb24ea2b6c0d083ab06ee22744978fe49c2b3b9c1ae8e149dcf2e84a3c8ad69c2b2cfc5728d8b8ed6511c4854c8b889a0df4438831714e6223e532927514ed113614983170b9a0f048b2888f12ba256452e8ee714ea208ca4b8c8b089a29842fd86ff075e29bc06a835114be38547cb8d8a9dcf0c5c4478a73052621c41be8a770ed6242c49a88db288a244e1a88a5e911f0d4c149487185260c5c531887105262ca41be888f164e022457185cd062e298caa38ac71dce2bf4848905f12253b9e14989b590460f141f34913958e0eac0d0914a911f0a4c0448b2506fa2ca42c685d7062e298c1498ae3111e2bf44898b1d207623b446d94c110e1244e3358b2506fa175c2e68293062e298caa38353162e1e5c8f78da709ea24b4590488f96522b8c3358b250b1a1734149831714c6551c56383531f562c5a438c353162d0a4e14985cd06fa2d1458d8b6516c249d4598916510d74b3c566463b838a2b222f6c1cf13fd0c5e2f68317164917b618b837d0f9618ec5d08b4f0ed60e1c2f6887105f22cec1758ee68bdb17b418b863b17422d3c1be85cd0f6a21ac8b28b3a90d70e1c2ca817305d61e5c1d491dd0b4a418a2f6c7cb0f8a1e1431a862f06fa0c5c2f6863b174216543b58b0d10e22cec4478b9f10d6530a447c823245518ee2f6831706fa2e8456b8b4f02e2492c59d863b173e0d44579866b0ed61eac435c91f1fe65212339c1c1141518ee5a781a11046525c2268b0d0dfe0ebc5c580d5036221ac82e914a8bdb0c5c1498b60862f06241be82930b9a0c5c5b28b45163649d4598916526290c5e18b804d10e20c5c0c490dc862f17b42c7818906fa1f2c3e285cd0b9216e418b81c5111e26d41e3867303720cd449c8785274218ec31786350ae216040c28fcf02c638bc48984c311223bf441191d1042e08fc1b14efd8ed63bf45978b5126662d2277ed27512162cf459a8b33126a1404a2d49b5959249d4565488f86fa1dac2eb87cd0f8a17342e491651596242c49b893511e2236c2fa87ab09ce4eec56c866920922b3c77e8ad0862f0c5c2e691650312499218bc37d16a60e1c2f685d70f961f142e687b50b722cfc0e28adb078e26d43af81b90ae23f3c0a48317111e24d43ec49b5831219ce2e685b903720cd42b8923c8bdb062469e85cd0bda07148b28ac68bdb0df42e685ed038a55822f6c58f0b9a1ed41c39439038a459456a437d8f8a0df453c86730bd922660e28adc8ce72e8c3e285cd038a459456e45ed8ce61f145aa8b4105d60df453c87cb05f217b41498b670b9a2e8c0e28add1132201c4118ba92a7206ec91d80ed16262e441d486e11dd922663e2867316aa0df453c8b411746071456e82eb0f960be42f6829316ce1f342e69539245a48ec8d69215162517b63e2837d14f20a4c5b383c725fd0df63e28b5505262d9c33985cd0f6a551c56e85ed07260f041e28b4116262eb417581a12492488444a905d05020df22f6c2930f8a2d9c1f387c50b9a0a4c5b3954715ba19cc3e585c50b7217c44028bad174616341a98bad0bda2d5417c8b4102ee0eac17589b50f2e488468a8b9b11321664aae8193203622d27d2c6310c5e403a77ed4b3224e4052339c7c516550a4e3e2829316560a4c3398afd1f4a3bf42e683cf22053e961498c599f4a2c92339c2931cb219cc62c955504f63bf43e685cd164a3e940bd954f10123c7c0db91ad05063af2aa7cefd05262c94aab8fa583962b1a77ec6731f4931661cb839d18b119ce2e6916505262ca4a448ac68797197402e4399809e191c143867285270e641c683dd0b9a) (ReplayFast.packedGroup 6 0x28224c6c4f309162632737c3bf18b939667c48328931b164c035898c860739f478c83031de139464bb89a5070625f2712c36d16351bee17d830887ff1bec1ff49c1807a488a4dec1e703c20c224dbc38d2a910db672c8b2a825f03b428e917f0a3a03b460a8e5111ee04bc0b181e503c246840f38e24825f03b460a851d02f623dc0db81bd0e06172c38b9323025e3944737819328fe0d7409a8197067207840f186150c06079c1f28785061226f44e0836d136d39be28e85cb264604bc21b87030e2e1bfc1e983551cde35148d0c73518f104be04092a1025e496c851517f826a00cc0995107982a26fc09a50e7886e11ec9d050e38dfe23da854c1d112b123de076851d09c223dc2e590a89ca303b40118ca926a610da712c1e11c4a25ba650c79723dd064e6508193048a0d74412835924ba301a6dacdb504ce09a46f24db59cd209b46da4ca1832609141ae882506b249745e2cfd11a8918be53f8fd1199d16ce98785b304b639422d9d0e31cc1064e1228353104a0f9c1ac87ef03261d3c3a3851d013618bc5e285b30b6a17840a58ca121ce1e2409682b3235a2a62873c8130f4b1d4c3d24ca1904a1fbc1228359178a17840a5835d283a2f464408c78978b0914412835907ce0d4c0c9874f0a3a026c31787470fde0d743f993c30b8a16fc3e387c90e321e941598789025a507441281930e8e09141f3874f0a3a1fcc3e4835906a6026c31793c30e320aa463c478983365092317c8250e8e1fbc2fd86070c161bf437c87890bc216643f983db02f646820c9c8250fde10d4122835d07ce2f141ac91c521ce1a2c90386530bc216645e887f32a46064c0ca91070aa200fc3174435848a0d745e288250a4645fc3648ca1086918be0968d0f03d110d62f1868b244e18bc21a4bc5a3a61b242928825048a0d647fc8bc50b9252ca8e9d0c70489371667492f30259091641282451b8a00f4a1891d3286f0d5c0fb5431955246d43f753dba6620d5c0a153c584424ed614389192aa54e8600380110191491e0258647248d4cce1298e2aa3431f8c8d087470cb2195ca9152ad8ada15bc330528d9d720a34703523d86ae3582905d0d5000930561f88c14848b209412291a2a37f095c1368eb4a347468c75e826d1ba9468e12b82551bcd464637b82b6a1c709549874e5184a63aca6e2c245104a35169e28255286d13761f783f109ba026a63cd48d241609541378e5097ff08e4560424597fe209412291d306ae1fbc3bb9333237e35143a587470a4a4dd46e24245848a31e469e4e8187de0fc404d851d1a9931e62f08245104a334c63c83631c824e8468782a917fe46440964e41814e3f446e9d1970fe531e6412877f17fe1fba5facc7917b22f7c1d68bf49b9f0e145a74dc5849e2204008800907ce04cc09682a90a4a464404b4859814e21626a6c4dd19921c0c35484de9a1330e430c4bff8d921afc7e8824f015a02cc09985251a9a00141ab85e117fe1f8c6844dbb815a04ca6a6c24f1fa2004400480ad012e04b26a2c1e50dee49a2684c00901620c5c2b5910699b348545d24cd3a7aa245c3f94ca18e96193c3a74c398bc21f1c3ba87f09863390412a8e429843099c1298e86982b0fbc991809a980f301c133826d1b6d301e6f382691cd52ffe18b80190012178491e90d50b2e468a5e2c8251ff245fc36487c7238a1e243f746f78e06026c37b4bbd803630825dbcbb71bca095c75d4bb784da09546e94bb5976a088410f8d4c976b35141148dba9767172495690ce953b2a74684826d19a52a7612b825519b12a6654c8a9d04ae328254eca991d6e09b46e74a9984de09c412c8dc4951b006400580c890b300cc0644245904a0d449d0833f06962ed41de83bf072641c499993db048a2164546928d18860afc60a4a8d978a2a3242cc85915322a3242cd28d153a0afc42c4245a66620945ff8245176621645de8c15070a090c547c2871d0d216642c81c5276a2a3a42cd3b5176d0916904871b021207ac96e8c07057e310c1c28e611c92390c70080a1048a088402792890e6621647334c07857e07ac54e83851cd52a7654e8bc897ff2a3454c8bc5857e30e25dad3a12862343c1df833b06a22ffa54cc2bf15322f12546ca8d180e07145da4bff904a50e47404bbd982a30c454a8bbd17fe0e140d087c102e2090c1bc90e3036150e63649209204638947df4e81904a3efc9468e80a86320949edc34b06a253b29e4c537298d4e8641283e6a72729c456a81c517294cee01b812ca42b485456f4e8195ce07ac7408e54a37f02b46648499237e093a999d2cb0492484c099812d002200242928096a647147426f52ff801a007c0b552498026001c0b55221814e342a90ac1c514f547fe8bb8aa0a3cf5364a8980eb294947762cc90f8a37f1d2c3a3852526e9331e019953b198d45b63c9816ca21309249099105816206da0b6c7c104860ec40b691bea1f317846b094f52a3543562f08556a19b53d48074e8184a609647404fc5801605147e2506387762c0282fc0190016030280dc5fd0bfe441412750058c7a41ca065c0cb04913f3e1d883b31589305e01b81f298230be417b860d0032093a5e0c121021e2f023d4c7970f511a1e3198686981b536c15881bc8f971f2c3a9881c8cbb197497a4c018b1a436250ad00514292fee28691f297f330345fc8bfb075a))) (q (ReplayFast.packedGroup 6 0x5012a35c17b1ffe559237bc6010c261bdaa2dc3cf0e0203ac93754458e0254daa1dd025103938a640f8e2882b305840ac9176936b05ec2ce46af936a1abaa0ec09b0a3a1372a02c4e922554f2e0ae80fa985b0b9461653c382ae05748bb4405880a1552679ccf3025d4f06374950725694ee6374855f294d4ebe0ab8146a753137c04d53a7880615529cfc1e303ca0ad28e1cf8f0d9d27a604d89e888eb022c7cd80d10d0611d2540ca81025d31c636c88f6987f470c6388397187d470e1ce8395188d1bde37b83f12386026a41ec3a50736310a372c6e30dca20f27b7c12d1ede020c4df91111501404e2f19012a6a703f43b6534b87924eba54dc3a507422a6a198c893113a0cc2991c6ff211d4c7e2f187c5250e1fcc3f886c328524f2a987c3cf251e0cd404d91fea51f0f3c9ae80fd0b0206f2761c7a1079a206e40d8ec3103949c61e782bca4df206c40c858124e147361e782baa33b15dc7a4516580660c3c06151058e2e3324882500b802605e48ce447588ea5402338c6430ce1311630391648e1b1c3404d900a94730e546224a2d94720e5c5164a2785ca0b845134331866209f41b94c45873a31128d0c5c7036d46662dd81b6a2cb183438951338f760de23d9c0ed0f652486076892081f3467c07c8022a2271bfc821c51d01da410a872c79321c93bc607280609d871f144184cf599ea08fa745cf91115121762f487970cd213cc81f8419123a52e4460885c886b16540339112848b09147458ad5169a10d45be8b9922ca3b0c5cd8e3706a6064c5ca8b9d263e48d450485d50b1a1f049d44ec3973209145a6913316723b0c5ca4e8b9d162e548b281931de145965cb8b95086a2df428085d5173216342fa88ed11b644cc9dc8b389d173a2c8b28a089d1709148cc8b95173610d45be8b99218e2dbc27d92a911da236c8998e8aa3332e6c21a8b7d172e09145cc835306b22ce459187970ed649fc5ca516583922e528a3d46b026944ce1a98244a23314749e0503786b20352813c6691fc316448554fa98cd63282775c08d28093a2e59c80051d152c2e6ce81131be5263e3cc950a8b134e7c295455b8b6e17243f8437d81aa3ea2122cb4d172a0df42ad8a7117360914a8f455b972a0df42c4843516fa2e6c5cc8b97209223a47fd898f0ab62e7456a87c10f263fac89991af228e44dc59c839316162e2436c9027030e3f824c7ce3727250df62c4843516fa2e544c78b4d17323bac59183870ed60df48778b9710462e72775cb4d14e22e5421a8b7d0b120d2c59c81c515aa3bac5cc8797086a2df42ee8b970a0247bc335941ca04f10d45be947f29b22e2458583b11909328e076926f121a3d848bf8022931f2e542c48a71169a2e646518b23070e1dac93a903721de4e4c59c878f131e2e72651c43516fa328c5cb834b1672071456a8eeba42e2df449789371ff623c47f593d3039e2e745c490e31411328e21a8b7d209223b446d834b16725304a0e4bb38a2a3d949478bb293231edc855498f830e409a267c4cf2695189e33491988ab72e749d68b98886b121c5ca8b7d169a10d45cb8eeb0c4e328c59c855b131e2b545cc899117364e54585824327a24c3a4c8c627194651124c7ce3728762e6a313ca71272646846518b390ab610d45cb898f132238dc1e38b9b0bae2e643cb81cf141244a431391ef0a0e13d45b78b8908024e9a313c98f132219a43138b6e9947328c5af932322ca44646518b5f0ab610d45cb83cd29f647261678b0aa2cb282465181d316bd4466a2d8ca386a64e4c21a8b970ab641c45cd898f1322061c88c912922ca48cc952947f08022c2c0668b8919462dbc3708419239a4aa288cca09039e44622adc435172e156c775c2db16bd156e21a8b97173a156c59c8feb1282236c5cc858d2771156e7758a71173a1f0421a8b9723922d7c1cd8b990b1a0d542ad8af0a3933bac88cc35314e13baea8f91c923423bac0c38b9d0f8210d45cb898f13220efc91992a528fe31740dc8b0b019a2e2420083b109ea44645b751c98b1e2e7421a8b97167207445af8b9927863faa775cad51dd64e4c1a993529dd72e7456a83b316723fac4a29393039221bc50491c9019a2e6421a8b971fd6250446d858d29822bc4045813509ce148428b94d116de3bac5c4545b96be22960e88a70886b10d45af88a514e2516ca958b5f131e264491382c11615516e21a932316bd22968d08435914a0d4c45284351736511659c943b97323b0e93a930e9d1745d457848a594e222940e28ad5030e3a2c5ce87a11046409a745c8a5086a2e6c53881c515aa175c5cc87932a3e0efc4c7899129b251fc3138b0b171244fc5b748a594e22ce49c98e8b2a3e208c1e388a51e663b0c5854e8b967210d45cd8b99131e26445ce931f221a073c4a08a0911b6225c0028af111fe45d45858e8b16dd10d621a8a09000a0b545785439906236428f8cd0123e1509619a91770379452e2dc85c909793a2e1e18626914b148c83f809b1d163174075917e8a8f151c452914a89af03b426b541d86ae2bc29e1c94111b64ee6a60800515e14d4e0e58b5ea647072c56a530f86b22c8a913c523217547c62918c5d010247c2911c6c12771481e603932f1a891396272809aa3a7147ca1d50bf89ea42fa859c0bd2165189e3138c5ca34307445af4fe181fa3f849cf4ef18392) (q (ReplayFast.packedGroup 6 0x94220862125b6491c4828e9f108e46cc95d8e12948329042808a449483293c2838a4098a718dc8ae4c2d888610fc78b94e91e1130762658b8c947b1a7c6a24a2785023af2033c9f714be019c57547958caa1a22325c2d928a514a6498938a840b10c429440518c960144102441d811e0344341879483af075c6168c9905c630720ebca55144e28f20b8c3cf0e0249ba02ec1712aba01740758b0d01da2e2c0728b4f03ae2d841cb8eff083a0f3419f8ba51d3e1ba462b441d90063af48d68cc918a5075e1f383c7077e2e9440186e922790176709955d02122d3c0eb8171035634c469a805d04f6516c9f994d9174a2cec43c8feb0f3225046518219154a2dc45d08591194a29cc0b9841c994b4d1c1ad819f26ca2c92651c1711c2601749f9947116c101766998b0d05160a0414682871dfe3af478f8e9f220a196c2b88581030e017220ec5670832107262bc27d2279314e3028f1f042e0a2474f4aafa2aa2da243cc87926b62d5c1d08b2e90f32d145b483ad16610e7643c839d16020e5457f4879968a2c0c1d48b308dbf558436f8397074a2d5a36fcb0107362c52314d3631e2d0e761cb839d165d0b461688b0305ca27e2168c2d1059e28021edc8690dba1b7c58441d782e22dfc43c8109169e2e7c0d583db01d653647098b3b27e62d841ca8eff079e2e9417087991fd62bcc4a088db174240fc5b88629011e06240eb8d8887b72e7c58683db059e2d821edc99513322e7c1ed8f1109fa13b45b88ca317150f6e5cf83db1c7e2aba1edcb0d169e03b4a3f922d16762e941d48feb0f823bfc49f83db20ba067c401837890f32e7c505887905ca2d8243cc17127e62e7c50582d116191c8e9578ca509fa32b2314c43102120d9410c808f1b1201240eb818f1c7a0d84180832706463c84735802910f218a20ebd44f03ad10763cc8feb1282225c2b3915f083610748b8872301b9314627e8a4c955f2abc38a8f1f18a61b7c6284c5399761b8462b4aaf997232fc38a8f1f0dd2314a1edc3390dbe3c7c26c8e13036e061467583bd850e3a7a0b8cad7245205c456b8ba1174a2d3c3e081a107664eb477f893f1282417444b837907b60ef459d817720c2457c592808906b22bcc539822117850f6e5d28b4f07663bfc1ed8b0d04fa0cfc74f49ed80d6290a1e0c9ed00d22aba0b8c1710782064caae43c182e22e8c5a78ad7174242441e094971dfe0ebc586509183421eec59d83ab24963bfc59283c506ae2c345799091100611320b8d25902e24c52aabcad1159e0fd456a5499a93229da437c3f5168d21a65d58b150dc22e4a1edc3db1dfe2f1c5ab83ab168506c612e8de682e321a492c8b9f17422d3c56b8ba507663bfc3e08a7302e206849d6893f128a41744378379036255941de9556aacb2b5c5d28b4f275a250446d85951676476ca60808915e5200e13e82810506200a434c869173e4e54586907116762d3c1658af3000a02241ab82eb1871558e17e85ceaac32c0c5a283b116d1553e9678ad6a4b34964aa7555d96fe282c06380b91bcd496656b925917422e945a783b31dfe1f04aae83bd06b22cec8308b24aabb0d4c1ed525990d22b5c5d0907116764e545868b4f06b22c9492c828123d921a656b954f10d22e8c5a78ba106a62cec92583591649553e56b9229a59e2e82497cb650ed22d7a434cad7262a553c5d18b7f169e2e7c53981a10f7648a40b8892f10d222741f38393078a06c41bc955785022c32aaad1f5141d554e53086df14f5553e98a83e717462dfc5a78ba5173e2b5c914892f1ff646bc82d8b0d077a2cea7c6c6a91f1955262fe8880aa7717fc30686ceaa6f1a9c3e75523a71a1262a8fc7f52a27465c63c550b8f6e228a628c6dd18a11dce2ff8772a9eb16646b094f529cd541e1db910ca99f4c6c15a52cf83564b3a89ecebd19923c7a61ccc3905f23ba2826c519227a4ef2067c6e909de033c8265251879205ec8008bdb2849396e1e18e5b01fa494284dc03f09751dee3bd909a90073c7c4018e12a87b0354a304641a68a173a179c7c5103e50f437986f905e65134a6790c903e219fc32052e9813603b460a92e885e30554178909e945f033485c4a2d945e28b2375c20524021baaa65d2a1299549b600d926c9a2f031c2ef8d169d5b43140ab8fb89d233a4413e8eac86630cc448e5501a0323e2285fc6dd217d4dc60b085df26e1517e1059190952f019c0348a96a81b0424a2f47fb89d61fea941d28303e53c962ed8f24a1771924a06505789ba415a7c3c6f7217526de05e8f8686db26dc1b643f98c420fe241ec3c31079524e2ed9492a3eb161c8fa4e318aee38c28d4c223235151560c994548def0fbc37b54f1824a54ea9efc32127bd412e02d904a96bf09145af53cb8b324f2a240c519090102be2de80aea99f1be437986ff013618620ccc323033141961d59064929f1f444a7436b8af60daa41ed4d92a251bbe41e86eea98f078ca7841dd81420772a08c1e5282145260a791488ac30e542b054b39f7211ca89ec57d0f3a44f28c3c4cb053a55326aac10d1aa928be1ca839d145d1abe1e786ae82b30f3c380918702b249baa53c0eb273e533a7d2cfa50d0950960bf83c928495296364851f28f252ca7c3c5231f0d52362cc815f211251ac18e909e82d317bc3d18168a8f311fc7a783fd0a3e055c8e7540588f2) (ReplayFast.packedGroup 6 0x27405d46498c921baa52ccc0f15f1291601e80450985289e0bb906491cb0bbc66b48cba3720c94945953506cd22be6a4811b1f45219e11c86331f3d213e1108d68909b34bc68e854119cd212e08e951685074a3414182811c2120fe1358f1288ab015c019812b08a920e641c8d5d0452398a41cc227044a361241ad515044a086c6b4471382463c32387c28925991bb65c684f1173d1a5615092ca89cb0fbc272441188621042344c4411c791896090810f1c15138e32486ed25c9042e5068b0f059a2d8a05dc025021602ea02ec2372661014602e805107ee12265e28c0681774b4ca2580ba87ef18e411ac03709c5039e11a8e3a80bb3c7424486251e223c741fb8f170c3a1cac8aa805100ba039c74f82210c8e229c6648e131a2222144718675087a3c2411b8f8481cf08b432d92f5054a229a02ec3f70c4a1d3c7888f1d1e2e1cac8aa80511e3e1a4c453805d1d3e0884144909129e2384a02ecf1f1e220174116954b01cd189678e80510912340c453446788c21a321fbc051264e4552101c4670d11045e0918a0c81cf384c3b68c1c806b065c01a405180ba121c6c480e707ee189478881210d2a379c8d1869f00a23c5c1148443022e384c66492bb1e3e3a7c1448ab8822f009404e91b3109a02ea028cd8900ba039c1fb86251e221a546f38025234604842438d311a6a198c3878e9f0096087c3898f1f0e6633247098131013a0a1c05d884f109620d4422885100a2080c08b806d01b252e42798a588e27087c025805d0d2a379ca348883108e045c21f8f0904723e12387c639045e33fa34ac121096e4cc47848219005610fc5ff8f170e5e188492391708c4b18e40f0805d090e12a42588f091bce468c01581150d3e189478f87371992384c024809d0176213c42588af10a2415478b86950c9e3a7c14380d9098e1c3c15487128c4b01742588de7022a12a4784802b148a3c5c3a086251d3e012c10f94691106211c03784310e3f08e434646958e66193c34c863903c220e41178faf1ed21c4c157870e8c4b19541178fb087ef3c741fb848984e2379a1fbcf1d01ce362445384891e220fdc8de8fdf04f63a7c5ff8f1711524af48d443f79b121224788812100ba121c78f83f71f0a358410c8bff1e2e18742218c99120224147c888cb28d21c7c74f88671c2512266c4805d090e12ac78483f71e3e46f47ef827b1d3e36cc47243f79e1218946c4805d090e2ffc78b822926c641542448c9881cf362402e9155180e39ac1128029090e12c425b8f111e120484315843f07ee35144598849293a01bc709804b19023a7a02ec0e700ba00dc900863909c708dc0fb405d980e1a547888e6b01ce017401984e31e2e089c41f80c70192023c4868cba907f3c4478b872f01ce4ac4709920100ba538c784843d16d62dcc9c1874d0e064cbc5138b0489c7480473586951e22039c95880c7107e30b422b84e3011e49f2271ce131e223c7c2718727183930b6073808d011e384c900805d1a6e1ccc33b908f1e3e0a342658b0915de29bc10d81d1038a3a7c5ae8ad31c6248ca41fc0e700ba480434a8f110c5a4ac4019883f194e2ef48b48a8d20ad20fe07392b11c2600cc34a8f11240201743998f1f09962ef4546905727062dea34ac0e72176301a073cd892402039c34a8de7107e3c446168cbf08de0fb48b7859708e61094651869f234532fe6c480e70d2a379c41f9201197e04c48d18fd3815a126265fcf11185a0454900863900ba281424785011e122834022868303ed30b67c48f09091e10fc5b5483f9b12039c34a8de7197e30b478b92010c723c848d18f1f0d3e291436a8f0922de3584191883e9a13072c56c4cbf9b121a546f3920101ce18e47c48f09185a3c5c7908f1f148b1c945224c2da4021d0494d91a28d2b039c6c49201252e00f40a193311d7a49ec8918e13185a32fc788869508de0ccc8b7842519461a6434d874d208e1b4a651c63903c2342436a46959fa608bc78f8e9f0e4e1a542658ca2997f30b40739201007a448c70980c9014a4cc410c80c70c7234cc69b85251e421b4c3688f1f1f1e3aa465f4c2d81ce4a5c75e9201007a448c7098281019202a40638d8900ba41847888c2d16d62c14280938322322dca830cf891c264cc410c86391e423c7c65fd06111cb2ffc78b40e7980e36249168cbf11ca039c237803f1ef23512073c8e51e2239ac112920100ba18b46a28bbd151a4e8493d80a7265e1a7c01186d1007e03440738cbb95da13ac57748e5886248046038e6b044a00a40938e13293a21044248f9111c6239478b86231a224b6c65d8d44997f301c65f8f111b1230b402e8b6b270648b49008d4512524cba65fd22d2402301c62981271c26239465f8f16a45b031c603522983a627da900d2011bce09c478e46898e761a22900d155252e229a8b8c22b1d3d45565518f1ca27b1cbc9da50bb806604ac9e78d44a123132caa650619b123c249b18e3c9e431cdc8b44e3d80561884675d49d248a4b6a65fce6b0c463624112802926c6527442088491a8a3e444718d1125b632ee74f8fdf1e3d23963168741147a1b42232c3450b051156049809508aa11944724ca5806604ac98b4a419482327e2818c9e949f4ec45274ca3a8d2480485d4c998e3a4b6262bc09d1a22013ca9746898c9e08ec3444a458452045412b8ebd0d3e)))) (q (q (ReplayFast.packedGroup 6 0x16647ff95431f0e3ab4a3b8f9b067e4682a84c08d218a166c0bd8fff06b6056c0aa834f234251da3acc75928d552964188050a8f322349d3547780463ee4778543b81da54229b9c3c323fd49e62e685bb24f249743fa4f7782f63dda923cbdb048946862f98ce923424ffa3acc17b0be6069484f81b705f203b4303875918613dde0db93731eed47ee7ad8fb499e735147208c0695031474540857f030233ca540c0ed1ffe2a028d9c5e3124215cc266502b8b7640aa87bc3c3246651dc91d500b84160a94a1d4f9f86ba3e7a7fcc0a523653ebe40f8fae88ab08c422a4c57821a315a654c3f1248d329e2d3900a97672ecc7fc44e9a12232a20d1d09121ed04ee0d1813a892313a424847238e46329a14ac109052937960848de48d1308a434450e7a1ce3232606c3cd1819477615285048dd708b43754e31a08247722bdc57b1c61314e25b8c528def185c37b447586aa11d28f3c3c323cd3f1600c8fc4879747ec1e5419987ca0662923d3cb28f1402e9e594a482b31bdc0ac4bb38b4e2eca618c53d2015088e1119246886b142c21a4c21984230c2913c6f7244d401e1bf9006873308841cc517781fa026c8bb5591a4121264630558fa12245fc62e558d8cd616348554c0d830e3032ac5cb612b130b0458655858bc635c49ea9584ab0f11ec28b8437099a069c0d28039004556161258249259602c426185fd00124f242095583872642741ce55818b0a163c538557f84862c4288cc5ef20fe3e0428e911901de15cc2db85c9026645fca3a557d8e0623da49dc7c1127555ee1608b00aaf30b044fc549f8a4a0bb4a4f557783962b2aabac1d313fd55ce5738301011155c656f81c9142555be53d81cf142539ce15987489c670e6c71942ed8a4a39ca09dc2ed027541f62dd907caadb54e453c493b89ce24eaab5ca6d14c229ac8168a6eaacb55944fc5569a9b251fc584556581fa281aab0c1d114c955760e88a66aa9b074453d553583a62832a97c1cb15bd545e2f68a66a60f4c1c56c486b90d62d925e1c66b178554560e78a00aa07074453a4d159a2a29b2a71c2db05a62bd2a6bc1d3141d52e6a7e942ea94f074453b549795ba0724508548183ca471c48454778b7615c4a53547182a2517652e81cf13e9515e53381c51595514e44c8a78a89f141c33491eea8973794500542f83962b6a641c5090a06320a9e8d45716c147ce2eb8fe509ea47ca9daccf109ea2e3a5fdc5d717f63f929b8c75f0ed24dc412253b196260afc57c53ad858a2c4a9d4c161080b165c20253a781da24842bf81bca7170d5c41e53838b2e4e9a3c0c5df0f01176612193d089230fd42ec8490a6b70b045875351a6a2019c0348a6a9aab35546a853518312019403353178f6e1f045aa44918832124276dcdfd04ae3b6a5eacffb118e2c420d0c1a1168924c63b485db239624c44dd439f873e2f52557caaf16c54b9e3e083788e171c2c91b52e5a1b20d3c59e52e38cd22cca187c237061d420e2c89082a32717ac8c952d9a16612fa7f6c41709a1350e08e81110232350a719c3b307622f2a63bc5fd1c6531b67f68c0297ab2f549718c7697ab31b45ea45e98bd251da8ffc33523fd2f569738bd4a2a701c456c50ed8f2e43b2826c9fb22a62822201c40320994b361dc91f6a5771cd426e45298f6e1e4c2949044a55f044c08d8d429563176ca174a4796222ebc3748b8e93e327c40328069156127c6523806b13e14a3654b8c26a0ef176c3b4858720ed0a5e77a8f0f052e3aca37dc00b00761bea64ec291193949162fd924488cb0d0c232526f837a0c4a92cca4f14a930660e88c18944f1e643e08a26a48b181436a43f980560fe2916c22d02594806290813690f7049443d4ca7994e32ac65884e9197146e601b8136a367417c0d4517d9d6238ac2a08ebaa2e349341844de5a3fa37945344c9d9e16360c2208f008e473274391508f846e04da13ec27d050a3aba832d065211d45463648193018d42ee12b8ddca1230fbc1f893a8a11f423c6cb4e3d8c5a38f2847c1131bb9419608d810d1c154186677826919ad303e830811b181e360a830cc0f1a9137960e793509b4336846ed85411bc938f68278e3ca0ab49b47aa80c69f5f43a4499425d9cba3abc12e8dd89f3f015c0ca83530336506a1e2c3c51031326e1d88c9a9197460c02288ca991b001c6464e07853a1a4c3244c379c1e0964703491985122464a344163807a417c0b18c369ed3029c7c14e3d9d5620526c0c5cf01621c5a02cc7c52125015604b805500b111a623480930ca1354e0a390689a7316eca814d3783ea07cc2fe91e89a6b16e48a84d0d8b7645f2542c3cf062527be218868c8a0b196c686821289cb27bc0e48a848537184c1f8870d09c90a56285850485230a5478184431b010a3e1478290852b10f421f8d84851f0a54701828f1c0d0a5614d82951d0d0a467048e9305223aba12fc25f1e190846108820f0bf6001c0fb42779e1a398413b8ddc84bf3acc12f8e60997f2be458981ff168132ee0e88a7885a32c3ca408b6282170b44085475d86321d72651c0110012025a64ccc9928ba0b3416389f6915f303c4574c9996062ba41648a00925f24bc5b34c2d8be6535a60ed111037d2a3e5478e0704fa380a547c281151d303e09081151bb918963128d830226354a55cc44129391bae01b8d388177) (q (ReplayFast.packedGroup 6 0x1f049838547112a2aec7e783b3123a249c7fd88f1120644dc8248ad30db21efc56848d58bc214dc3f08fd111a919062f08537241231e453f80bd0fca1f84252864125092fee6b880a71fa206a48cb8cfd2791237694492cb1b612356667911a8a8f4c1c95f958d24c90e1e1a99452809b151c02682450fa223541df94d91e6623741a9834b070e4b343c3877120ee565cabf8eba91bb0d2c1df81870372173419a92a529b251fc002920e91ab23549dd8d8a91ab0d4c1a590288a8f151c9dd906306a6061c1df804d048a1614a8b9527037a47cc5fd82c52ac9151e1a5854720c60d4c0c383bf009a09141c392cd0ee2237449b946f2a2e235480081b92a16414c62185a90b96139c281850909ee0fcc5368a6b14de12eca77873500a1151e8318353030e0efc02682450b0a175ca8b956f2a4e06e40de91f317f6067cab283b10a8d1dc63b4877116514836630904da59631e2026c34b0099331e3db87fa809b0d44026416382c6031a601d3df0aa9013602685ff83e60ed692e938506fb00f454c404d86a217fc1be87d106a64b341da804d077e175c1968cc71502536495283e71e66482463c887b0d561cfc6018839126a244c57b8ae3209a2bea663c7d1198e318463c80c7191a417c05385df1a16093c8a1840927de155a663c7d10bfe0df49068353259a0ed40268187077e17cc80183e72a4617343a187350e7e482468b85b3198e031c2b684f71072435c577404d8fa2013493052cd87220e2458c4f8d815a3e32601cc030fae2ebc3b58b2ca547358429194910e9e19fc8395029a4ca4854814928d872256527eccc611fb231e22ffc34b06a2362c0c383bf0fa24a8c3d08c0d066a0d247da85ff2a7607d494652a38fa20efc9fd4d8b8696362a18fc321063d4a3663c8c61014e4b2c12791970e0a51026c5c35306a2362a901c421254543366b090cca0c70d4ca384a2ba51a28aa7e7cfcf20c62b2a8fcd40f16a5289e59d8ad7144e2e928a4cb5516322cbc5ab92cd1595425eacd9521165d2f0e2c68b2d16322c5c4b88b2712de298c3e08bc31fd60eb4a828ae3128a2c748a088f120922c7a81acc3d15950b2e58082cb15cd2ad66498ab521690eaeacf8b4307562b7a6c5d02928ae362c0e28adb288e2b0a6c5ca7514ee362c52f4ea38bbe539a6cec58f254d32ae5a885011691226e2eb8799113623ec57a850715d5314658b8ea3164d27a607789e8956b2cf42838b32870f2d5c53d8387165929560e28ab49483146c99b47a9965e1ea45a34295852a29045218c5114a9327e8fc903505f1316e2e991489577165484b4a1b98b62b3a14acc9f052a32ac27f8cb089cb2aec27281c514350ede1db92029aab355408781151b395376246933ca92f56645aa4f8d9f1a09329ebce1f1cbe1504734407f80fe4f5a95dc74325754e6e9cd890aa8b32d0c5ab95a71659413646d923898df282c4fe89ff2b4a27ea621d04d13c52f7e28492a8876b565c5a743af875e2f7c1d78c43076a31ba831c3b320c5492e15182a526d12afea4b8ba2950f1e4c3b49459221d19662e290cf0cb230b252bc5d528c528761d991f693e727cc50e8a5693e727cc5438abe870f1eec1c34a1b839e286a44cc5d328c518ee925945724ca18ec93a8898a81f2cfc53b91db175d4e5e31d8c3d838a476c56f48a3969e2d4c5978b4716a22d543cb85d7289d0e1e1c388a297b34a94066858d0f2619ac3d89397123a42fcab4489594ba29dc2c6940e875f22545ec83af187922561d588949d1354645794e8583ca25ac7448e84a41f0df4a6e92ec809b514c907804d070e1dac8779214a88f242c3b59447260d355e5d692631aae2eba747c2eb1d1e564aad3d275175d569693a8a0e9227244c57252c186ba0542447c88f06ae4b02447c9132b4629e45398a63111e299aad1c35d15ee2b9c57c8ae315e649d4572491386a6244aad0c58f0b2a2e82aa9d5272aa60b8c50555538cd60334ab7858d0f821e4c9cb87b1123a3fec85f91372aca073caa980fd14dd17b653385ed169d499e9338b4eab3f0ecc1d68ac8ab3b54841d88afeab37548457f83b11685483e53d920f14c548365098a0f13fe538490689faab332ec45a08b2b23b629e2acbcb5316aa2d5c58c95958ed643baac9cb1324ea2c42a90d52107520edc5ab552196020eb458a5519974a2e8c59d8b0d113629ca925cad717462cec5a78b2524962e82a80c5d719410ab61568b18a5671f941f350f1a1e254827eec4df09c210a47ee5029809a298a042c085025a04dc28d93389b2707245cf4d8f8b0e4aca6abcadb20522cfa5f9cd931b1e15046ab4a5794ae2fca50ec1c514392a1e0e48a86a8bb29dc0e78a0ea4731e4c91c510d8f261edc3b49518a05305dc1dc902920b5226e47f83b7113644328d5c8ff076e225c4a0910e98d72e8450781c915b5319e1ac81508ce713d42868a0682a3319c0a8867314e5319ea2e8ad69817319c2c681c51815319e5d28b3b14e62e8c2ca92cc981729ec53292cd14f11ca63949452980b30146058c6b0cda319a18fc31f2a02155214dc09b01de0a6a1bec82306f93ece07081329f371da48d54f518bc63eca14dc601053532de40f906f196d3ab64178f34994f3d446534ca9869e53da653c59b194e147c2ef83fd202a32a425e94671a2d39168628157011a1494722817b2542) (ReplayFast.packedGroup 6 0x252c0e7895d0b3254b200ec00f1ada005a007c01d001e268c04d83ef130225944bc954512420eec4c48999130a31fc4748ffb269a3f3c4d5401d934601c44a581c71301003e00b89a3001e064c96783ef01360fc400784271f024ba44b2400f801e007437b8264803b183c00e824c801f003c00e80170b4e030c06292bb23450316007801d002e169c06180c5129600840f48e311bc9031600b88252345005e14d82e5035a031400b89a285cb0b940d683ef01360fc42138f8125d2268ca44896485cb06b41f7809b07e2109c7c092e9021203144d189d7129e26b20d6c60105360eec0d6860f0d9a03144ce89a713121ad441882e487770084520809a85cb268c30486010d0a4a5479e429b929626640e980c5130106b6062899900423cb479c40c59332269c02689a30b1a183c3008975035a031436a89890536267482488ed11b6530ca60896912e10a6e2eb89a30b1a026c49d84e70a3a17d44a588eb039e1e44968895c818b008404d83ed07e2183c30080c4835b008404d800f07de007493d80c11e5a248497e895c818b177c60d4021818a2604010896d077626740628817106218040d6860f0d9a342c010896d0c261e0c04d83f105363d14172872b0d6a3d044a8912f282d0eee4cc809b07de3e0437b894c8043205c0628999077611247cd8021002f005c60a43bb9f3611240d6899901360eeca4489af03a625440768c1487773e6c4cc844901360fc428a941d29de0eec3b4952a877726641dd858d09ba139c2fa88eb1fe651444e58f71139d185e1d2910e8a2b3e6c04d86ff018a205c42d86d9089226641dd86130c021e0c1f6829b13563ca489c83a529b900860e98954802f026c0078021003a005c0768071136511260d68999102e276c4f089d90b0a11244ef904911d63fcc64389d0889326644a9809b182a03b44d841ad9346026c30b851509ba1b641f78449102e003c010801d002e269c0d68d8f1355185e0628981018a026c1f78f3f18810eee40b85d30bae277214dc817001e008400e8017134e54f44d140c59332342c062829b0d6e267214dc60f003a185c1dd8817018a18043678a87104e0a6c12686130f06270c76b82551e35270e1dd860f003a185c40b80c50c021b3c54388270536093400789c3286e31e2543c60f003a093c65b43bb988e031630088170136003c307802107de007400b83bb150e11240624a8781360fc4543936112da0b0c4a54a87930a013412289ab129640044ba43bb9a16026c1f78d01283a3e0436c896d25d234fc02682451356268c4b292fd12ea14c42c29139077625746488a8723be10e44c24d3f9d02205c7984d0b902e269a49dc09b07e20fbc6a68a98818b031436a8d0a902f24ec4b289991ada205a49dcd3f127609144d59029001e00740608999009a25d44a58f7b07da0fc427385030f722622814c09b001e183c01083ef003a180400b8921032649ec3688d0b9a162a62800c5091ef733c44748ffb1fd625e249dc9991a7e026c0078021003a005c4d589a3035a26043c9858d0ba6074c4a580ed25d253648488879127625e269fcd3f133226047bd8fcf8136074c947894b12da34047cdc2cf13393dee69f953e9e7f24849bf4f39aa822602798c60f0c0249ec36a8a9898ff162c7bd4c4792960b744ce4c1b983612f428a86ce988326044a582e513392f863f28786979311f47c784ba87470e8c5e48c47074e31021d1cbe1074631fa5f0cbe1074a2f72198c2eb06fe0cc42d74f2f93d204b2795c76b121d3b662c693289d431e4c8334e5391da236c4758ff311d23fec7cd45438f26234448f91ca8867139c3b4853127e2150c0c584331b3139063c98ea111d937261c994fb06a6425a6c5c5d72749216e42d882a9acb534489d4cfb852606cc62e45478a8e21a265bc8a704aa09bc76c445f88a2117c2c14c5b97520e345934c43973e1ae45bf442f8f8a10bc65b4bd983a62522491c1cb1635240e5b18b2706fe2d4246ac38507162d123d1cf2f1e7e1cbc79a462f83962d921dfce31077e18bc67e43bf9c62240c6308903077e14dc2cc817f21fe1e8c2c1842d11aa38c42f089230fbe390463c4923920614dc71886050bc23d241278c7892070efc29b859902fe43fc3d18583085a235430586090bc21f8c4818c531e9241ec2a84903877e14dc2cc817f21fe1e8c2c1842d11aa1f8c71885e10a6e446c90448d59c6217ec2f0855329ce055c4918903096e482446a8c069207182c3048c6121663f62434cf2b0e4e1cb479c45478e4a1cbc79843bf8bc205fc5ed41f98baa07e21c3c2551b3e15046e4404d809a0d2c1a983510a8e2cac53c8bad16aa0e141c383bf030e54e480181bd066a51fca6c819f0b9a483c589916d17610e1e02683870a8f41c41a883530696151c1df8187037206f40cf92791206310ca6c886915ea0b14570486986a60d441df8187037a310ca6c8869057e2c02434c35306a20efc0c381bd18865364a3f871528120d2c62d8bd9165a2c5443481eb0486394a5ecd4d9077e061c0dc819f06962f643c98b0f112a05b262dcb11058a2e9a621d5171c0a554ca2e490383262094a8b956f28de1f0470281eb19f60b5415f8a0f13c655942c687932242316c5028245228a0264501806b1ac922565a88385164d151e1a9835120e2485495f926502a2515c3c9858d0326))) (q (ReplayFast.packedGroup 6 0x544be412f8bae16342944015802a26944b7899512ee072c4b0837d025e0ea21b9c19f26c904be17289730ac2267a00ac37b12de0dcc4ca801f0036267c4b081d3129204bc4bb80151352262c2c681e503c24d344a288f127a6261c039c6c918f100560f2801f001a006c0f181e7002a207c86191bb12ee25ac03982eb1d210ea64d4939b133d0df61ca839b13520b944b9437b839626521b9c977133e265485489950b1a0dcc0f081e31352266c3e0839b215654141708663130652f44b34373933626540e9937b132a0744167896b129253f44ac436f84860e0475e42e58f42078c0f383cd030e0d22165c1e503c24822156c1e503c2482463c86030c220b2c36a84b712de185492682ad13790b2e16581e503c20f946a242cb92ee25bc1c281e503c2079c63c82cb1d4e392418592b31d750b2e0f082cb06de094c72e42cb83c2079c96142ada96e3a8c97f429b801e1a6432b90cf0c321d4c3f8429583a2298a132c00f01ca3174011833b213d08462dc88d6841f003c0f291c68027003c0be80130022001c77889eb18ba51dc2b6857d085a428c2dd83d3249210bc1af8fa529ea08fa0f4c00f02c625bc59281e9162e2bf45948b1b039616343cb8ac702f63ffca658b230ba6083c65085f511d223047fd821104ca2c9c54085250a462c8458e9533163d09961678b1a8423198c11f8b1b026e04d40a180ed164249cc5968211059e2c9a108c81f0e9d083e273813501da2c8427a84f1164e107458e41e982c60d7a0e3c923158d05de92e837d03e505b61078dc50422016c9d08c79096204d20b1c16315fa0d7415f8ae282c70d740b681770d3e07949ca8193164a058c92e85e10b32531436880470d1a30147e88db082ef05b49ca8193164a0d740b1925d0a6e17842cc8d4514fe48243f087e51c5e51d425b8ea282db0d749ca8193164a058c0b6859921f231e20b6d39522b62c94026819302c6166487c8c6119fa16642f081e5014e38bca8f80c9008e05b40538599049e2fec30287a5186105b63df8707049d058e5918b2d164e2b8c59485d30f26543ca278b211dd62c72062c1771c621784026816d018a0d5c0b18143200a35848668bc3240643542b8813d151a071481a81b7024e12ec1f2855a82ef38c40c980c7217a058a0b6c16d06ae01345978e310bc22c5c8028d6124060cd49cb416d9c6205cc0b681c506ae058c0c98e310bc201340b190051ac243345e1920321aa15c48ec813d03722b2a0b6c00f007a38c40f08b5706ae2cb40b18c5d187903160268b3d038a2b241628338813700740b9818903a24c1ca938b631c6e2eac7f591d912822c9c44b835715ea20f447f8b0e803b2e9c04d8ad9038a007453a409b801e013459e8ba7175249d4593809b07521eec1c487970b1a266c00b8a751262243c122875f2a4e03149b8901522522eac044889a818b2ea43698b810d7a4e7204dcb0f01362b6400b8a7506ae20f4a57409b838a0d6453a401d802e2b641ac804d167a05dc593889523b247b493a8bab04862ea49ca8b0e802f01341ac801716a22cf45d38b2724ea00745d48e371755005e00b835d05ae2b9a00bc09b06b201341ae801715ee2ca49318385003a2ebc71b83c7175a0cd435b82f71dca49748ca401786ba026c1ac817b009a163400b859b018a4314919900d234205b46e481c70f8242ac00e866b15c5071e1628b1482db05ec0268e37078e568c0de8e8f0559031604d8359009a0b744fd8c6f003a284471b8a12813706241ae82d7122500767f5893f20ba0eb41c282eb01f20dcc0cf82431431005e007804d0136005c1ac801d13362d4459e8b27112a4dcc1d68feb05d607a4587401d801e005c04d8793009a03140e38973165e00749b983850b4a05b457f41c7801e1e4c2c6804d038e513c4c18b4726e60eb47f5838505d62c140f4c93f048648620e3c00f0ff216942d180f9168e25dca829373212d03e61c29364818b0d6404d858d009a2c5c0d68b19163a168c313401781361fe40bd81ab009a0d6407c82450ba606b4062876f16a22cf400b9275175106b658b8b19163a1f041d68c5081f316640ae8bdb27964a840ce835d0bc21b4c14a91650a5e00dc4138dbe818b16342e9876f27f21ea48eb8b32813705ec026809b018a48d45d58b79289e17442e99246818b0d640bd95470b762f6c12283c7037a38dc005804d05ee0ab43c38ab502920c241ae83b48137003c0268359013648d45a18b57175626a45bc8b2d070a0bac9b9903f289e2c5448e85a50b46090c1bd409b82f6062471b83c72a8e06f419a85bb055a0bdc04d94f506ba223c4518c090d1a07ac1c28e62813705ac3c3830906ba07ca010cb3f16a63fac5d7401d801e01343fc8973165e2cf459993730f82567494f4017802e163486c891d1ff63fac49388f1048a33c4010801d13fe143427b8b5116963d942818b48803b05ec0c9835d24660b2c5a840178b1a436448f88d107e616a4122801d0aa61dd42f0832d004205ec17c8bdb213e005a010c58d21b224747fd8feb1595007600e858d21b2247c4688149197a091200ec58d21b224747fd8feb02ae05745658017801e163486c891d1ff63fac3fc8797065a05ec4bb93731602425c40091310db21ba42d18b4b28c603e42739056801f026c2f78021002e1784007886d1332013400e89652052) (q (ReplayFast.packedGroup 6 0x228e0078c1c8ef7003c3bd42f3801e0bca44fc00f2995226e00792508d5f003c3574873801e51aa436c00f284920fe007948c902f003c9e147fd801e537a3f6c00f1edd1f5e007931e8f53003c8594791801e53323bec00f2445133e00784ce8ecf003caa14761801e2aaa3a9c00f21911c1e00789be8def003c71446e7801e51f235dc00f28991ad600791108d63003ca08436b801e0daa342c00f22511a0600791ce8ccf003c483464d801e1df230cc00f2851185600791408c27003c7554603801e45322ecc00f18b9150e0078aa08a6b003c34044c9801e43a221cc00f219d10ce00790688837003c84243eb801e413a19cc00f20490cde00789088403003c7aa41d5801e1862011c00f004505360a682ed00be29cc59291db169d053602f8a73164a003c1768ba3002a1dac91c83911676247c7f987d7290a1aac5cf8523029a2b5c7379003017e34320a6c595143a2d3a00ec18b003a017c026949705da017c026928d21b90076007804d029a16340c582ed271600749d381d5168225cc57f8b3718ba1ba49b8921083ab003c0a6818b05da0074026938b06ae531c9d3858d0f264ec40ea8d8b221e47d44a0824511b652d441d937118ba259c74289c883ab0534026938b212d00760ea938b009a1e4c1c993170ffa250444b801d168243b41ab8cbe803b003c3c98393262e1ff449f8ff30672075402685d7040225cc5978389113e3f9400e8ab113761f6c0cf82450ebe4dc435585df202a26dc5999111227e06dc0768b3684030e4c3c9858d1b16175c3fe8941112e236c49f8ff30bd605cc19b8f4d0a6a43b447f87670ec2191c10083892ae508063ed86b10d6e08042b383eb08722fda100c3e51a6107569c5805f009a06ac3c983dd021229944ab8a7912b61edc2eb81d510e62984a83893f12863fcc5338389156226ec3ed82450ebe1d9c3b086b1202a23e453586e708360804333864c829b017c0c582ed029a01342198a6314ca29e452e905b1282236c264875f0ed2091480a8a6b22ea0d5c52f44c980be01345328a5d20b6250446d87930b1a1eb2219cc0b14b906c60d88ebd1baa09cc72a414d831610cc02f8fbf031613242eb805f05da1e4c0e2814d260e1adca27910d159e52d4122414d83160bb426481c50a86017c38d814d048a0d5c95f91ab25ee41fc56985d911b63d348ba8a1a8bb3175c47692ab296a2b3a2a1c04d1591132602f945288670bb402f928d28a50bb65d88ba500be29ec0e2800f086601342eb89a915be48d41768b570f760e24498890f048a1d7c9b885370bbe40545bc944f1756148c26484f11726561c07684e9299113261f28f1085db003c02692351352175c1ab8c5d274e2bec9b880bf1726518ca8784f117560bb45bc4433809a51620c5cb87170a2dfc30185d9038a2e04568814d048a003c02687930f6e184c87b8b35160e46ac0448aec829b1da429885d70b2a042472085431b3a32f42d4843309ce05340c58d991b1e443426486bb0a1d184e1c88f2a8c07017c53645d98e36209c2ec86b7170917665c2871b0da63c741c48b4882c71a24782405f86ba180c02f818906b21854342816315ea244c57b801715861e5c2ec8afb0772184c48d8ff510022b842d186dd289e2bbc7758aea8c27017c342835902c606244898af70c2a180c2c68af50f2e00544a0894511b623c42d7903d209209143098aea8bb34e5457385d915c11a160c4805f111d185602f8af28c27011c576460380be064c0c4888e8753180ca55427784ee0ea413a82791b5d0be669a87ec80bf0be410c805f0d1a023430a861324023f2230ac61506b2086402f902f18c2029c17c86579f8e093a02fc61506b208649c282f90d6a195c02f808d0d0a1b36366883f1cc5017e35a86571072017c366c26704de39ea02fc6b50c2a239c1a982192a9604d402f80a705f21a142cd8521223e11c235ac61505f208646d886b511ce552c09646b5811a1a1610c8c09174e19b45ba46579fa218561ac82f9043205dc53f920918f2184c30a8657001e0d6400a835305f2086403a8f9f261214f48598abc8caf4a2411482271072189e12a8d5a8c2b08641ac817705f2482463c86130a524a22309cfb11f921a3421284b709623ff2307c00f25b11826150821282db4bcc0b642f986a60d6417c4601a48a42922f7c13526124c2c92287488b4f39a41378e7e8ab7003c0cb8d528a2b17ec2fe824f0022085217cc2190bfe086417c83e71a8a145468790ac8a2b351460380a725963f4412782a91cf10be60c9821910460f9428a883d05f239b45fa83ab1aae16348a442f98e860be47e88dbb09310be600787350e7e0f9428a8823002a064c10c8a7f24120adc15d812523ca016c41c86050c0e24e492282f90f9e42cc25c84a50a7a173c09e8309259a2caa28ac2190a2a483439f93d511ba14a61108c208a2b33a497988f5026a1d0c63c44dd8afe15c4879444987220e2c5b3442f95ba1af4568442d9c66313c5f44427a3fa512a20ec1d114bd0fc66178ac287df37fc6f685411b490fb62ef924d0aad0eee51f9562876b0e24ab641b1876a096c0d843b59cd609846db43a99cee09cc6f8437d9e66479c07b437b800a4972156c37b055a0df427784f719610df692c837b94a20dec27a84f914990dee5288a4b0a1a32b2156ccb9149e140c6574015855a) (ReplayFast.packedGroup 6 0x141c27a8b6c93b313d45c449d7974a1b745c549d18d6a06da4e7c18307a521a6307882e8a8f151c39588689397181423e86029377178c7c281f704224e3a05ac0bd034e02d2307c5230c1e26ec05e81329377148c0f0860f13761ad409986a3036e4cc47c28d388d47148c09980bd0d4526f6415874a937700f401b8130935b18cc3a446a39ec2441a307c60f0d4612e4291908f135926d633081d4935b1a8c30784b90c72148c99281368c1f1a8c2ef85230c1e12d47c2948310bd183e4d6852301ca07844c4860e935b1a8c2dd85231ac212fc8398f990bfa18cc4de87489333262447e46a38d4626640058a3b034a14f407680eb0a4607842f98f8503ee2f242fd86330e921d3c4dd85d89333148c0f080e50f52037c8dc80228d4726b4351852304721d22351c0df01ca07844cc85230d4626b44da85cb13792726aa68ba49387074453549bf83a229ba4dec0ed01d6039429181e11ac24a8c25f860f20e606042fd81b91377203c38c49b58a4626ce6b084ba8d47037c07286a30d42268a4d8ca6103a22c324d7c985168a0e245b349ad8a4626b40a191b9155126b606f80e503c226660f789989357376412b8eae934f20ac8d149a38be6490c4cec1e100461ea402284bc93332624011441b83c2106c18f909e93130c8c18c909e930b0e3c1c08b549303188422082229157184c3a3488f95a22dfc2d7c1cb16b5118e4a0889708c50b460d588aa81370b4404d88ab15b1026e1688b9f002e29d40268b3d174e026c5a842d185a22d8a1b9c3c911fd0b465a8882f05a22ea41c1805085a32eac36b8b9f141a0b445a88ba7105e074453a934d1282236c2c681cb15b20dcc3af92e486e740ac65442d1973e074453a86d7173e28340e58ad906e653641aa82d086e71b5c5cf81cb15b22e9c5938bab141a266c59e8373111e250446d85af172e25e61e9876692eb241c00248aba60a017c4554973a34a0ada481ce13101e3822231c3a108c512162e78f8f090922ae6c98a0c8aab15542ca401380262d8c56c8017173d004e4558bab15b2004c1ee88308027004c59386d7141a53f41ee835b05a1004e5cf87c50602004ca9a83cba29e0f340bd94d9066a06f40768c451f6a0d54976401386022e9c0bd899b07ba2cf436b8a0d1ffe53f45878a3916a20cc45cb85370b321d9c4da880d032e0f2c009889e91571fe496a488f9fd62d421b9c3dd268e2d44481837290e350b401146d783a62e7a31dcb97173219a45b7453f98f609541298cee87f3547c0538c78870b1f9463c814b11010df636684b11b610cbe7498d7f1de63bdc9628ef8865345f412c83711e090c1682f85211519066619490cc818b08e411b822b04320d5c1ae800501120d440628d610dae14fc18283e5070a0df40cc9355169d06661f2888f0c76066474c88711ded06661f2853f03323a4c6bf8ef300960fe40158441039e4ae20ccc3e5065e14fc0cc88aa865f3d8c6b481cf065d22ae74a8871839e0a14197c32f12b6241c57f419987f222ac7c88199050a22a20ccc199031e389a1c2cedd1dbe35f47468ee307f20a1474588aa86fb1b5c18283e506fa499436b830507ca0df487c8597104220944b9838486fb43e42cb85710bc220946b081bd03720cd42e59203200a1f9454c84c306fa3324297887092e7289c1d593971dee526453a43858dae0c141c29457169d0e1687c85970bc2208441283e51ac20cd45ab8b4f16a22d1c90182910cd21d7c3f28f6d0e423c4a062c23906ae0d74002808906a21b5c18283e51ac20e141c88b531b9e299c5aa88251042178487c8b5128ae03142cb8335168e480c33487e504da25be1378df4860b01441c8838516aa095413694310bc2002401e804112c225bc1828d9e92e34994335930492df09b412a8dc292db09b412a8d4692d335446f68dc11b6637da4b0c4991ba517fe12a826f1da5165612283878b2a09b41378deb1bf215046d1430d976e0e1c6d082571c56150475840f79f2a2584186938506b217fc94180f7104a25a22ffc30d270a0d6499a8ea51f0a435412285ff000e002401e80370932093c3f78605104a1a1c10a859504da2ed44ae91e71c090c364b0830d001207cc0fb928306b218e441290cb1532028c0dd8968861b25840f0830d0fde20940bb8a9906b200f47c185d912d325744b2c2d726090c367528f8521aa09143e8925d26620c6418649619d4a3e143e883e529da4a0c1928319001200f486a87ef048a1264186cbb7061a0e1e1368386861b2edc6d091e304ae38ac1868eb092bb285402f92be8bff17fc1a5925c8bff3e548659003069617fc1a98fbe8bff0c042ff495b93fa0bac4ff42f99f0a49747cc82f892af02fc2ec4955aa46254e1e193d48b2b36841388e391e0a150478d42ed907a483469b8176829b3c341358e60803b062c00e895305da2e8c3db814d00be29cc56b859506ae2bcc4aa8b3b077244d48fa90ab0ebe0914337901516e125561a5814c92a7053402f938b06960d5c744400f801e33ea07ac00f01e9196600786588527003c1494951801e3d424a7c00f1e8d253600793729297003c7f7493b801e3dda498c00f2a111d6600787589247003ca4f4913801e5202487c00f2b0d2426007900a920f003c87b48ff801e47fa201c00f080523e6007905491eb003c71e48dd801e3eba46bc00f1859)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229602d9172838327a40e047e3867a0cec15b42bb8fc60aea2c4c12d0b110d263d083489147193c32a82b690d3140c27d8a0289db4c4c5bf84ed17151ffe5f28be309ea2f9a3f1c33f05711f767c786370da91c460ab80228e0b072c382470d81163cba382d2eb21be2e821edc52119450f2e6b084c2853717541d68feb11f624fc2818ff3242e28da0f4d5290dba250c46284da837f46ec1e540b580be3efa02cc0f30c1e02d402c8807101e49a40df841b28720e7438441bf81e60164407860f016a0a6c9348705101607840df8c450e2203941ed8aa902860804005865b1f6a1c341a4839d06c226ac46a81e88e2303cc02c880f053606f4386c17b030e0d8214dc0b524d203cc02c880f03c20a6c0f785d88e131c2413782551d811c2677c82591d5d0a6e0798059101e02d414d8f850c1e18e420d87e5266207dc2f1842100820c345af91c9172d1c160f080370bb10166079860f00b2106c2f187c50fe20c9430c46598e0e4c92326c6b51de2008a30cc0510803235458d8381163101660798059080202d407983db135e54c41ce8efe880302d4079881124d2424c4d788a6816b02d407987050e120f3c075860f03c217cc200863908364974386833903ee178c326853b000e446ca67440181e61c141e780eb03c2186405e80bf0801186607983cf15324e3412740b583c203ac07983cf0e0a3d6c30780b508361864440933b01e6078407583cf0a85186654c8c690f5102d607987c50bc61c240f080b50fea18f430c81fb200a291430acd71153102d607987c50bc60f3c0758f5b03c217cc31c82010d5e14ec3f2901f016a0bdc25dd11b27c102d607987c50bc60f3c0758f5b03c217cc0f7911b016a31a40114401914616ec2e580f3079e03ac0f08a450a850f6e664829a876f3d4c5b042f99746526c5b0429b83c2255c54c41bf88f6145c21b80f30bc61f148d981a7134505ae7b0843281e70a6c307809b076e03cc36c87b307b62abc4eb85d702d614844ee903b11d223ac7fd8ff3037e1b747f28b56837f03ac5c98ff726b22cda0b5c29b0c1e026c43480f30db21ecc4eb83b7155e05ac4ed82f882d7183c04d80f30db21ecc4eb83db04f60edc5578487086205ac4ef81d12ad505ae07581e1268e011c8628f6108020c8c0b540f38c1e026c1db81bf01e62d8425d850709ea2d648168b5c89770edc0798b6116d20a6c89c8b6481e70a6c307809b10d203cc25d44c187362d3a25dc6b7071e3c7c78e841b8c723eb217cc38f1e2106fe307809b076e06fc58a82cf16d106fe14d860f013621a41db80f3037e2d8420d871516ba13d417c8f350b1614845ac441b96c2026c28b80ed0eda11ec7ee901d0e222d642838fad27550be62eb87b709ea17d44748ffb0dbe1ffa0dfc29b0f6e183c04d8869076e03cc0f082f9037e15fc0bd8187124213042eb82cf14c22c2457f858f09ea3d2a17cc7b7033e1b7c3ff893f20ba0be45869391169d0be63db86df0ffe251447885cb0136175c81d81d105f212ec3738a6a85f301441c1836d12622d1a0dfc09b0c2a175c0df88cf11d240ec20d89eb036e3ffc06680ed0e2a0be432c89db16de3cd4094889e8cb3148402389d91e69106e04d81bf11d207442eb903b14d61484a1d8715083629ba0dfc7b71ff61ffc4638393037e033407690bf161118565b084c181360b3c58644bbab02229425d81d120764a9c53584f5203a29ba25dc8e91ca62f5220dc4f51e690be69ec8b6d218a24c40a487dd16410a6e079860f076e2d9c16d809a81e7183c04d82db076e2d841db8b69053603cc2f183b710d2183c0f08d6105f2106c05f94308837404c30a8b6481e70edc5b480f305371f045a240f3876e2d9425d85e310d2183c0f084c103de07c430a851701da1db423d8921086e15b42be829b01e6196214dc9210ada11ec80e8517086e078405e829b0f52106c42f46158b1a2da404d8aaf16ba44dc27a8943128a23144788cf10bea2d7c2d0861509b62d6214dc5e303c2145c076876d08f6248421b8f97053615b432cc6591345130657482d7013512ee25d827b0bc621a40f08487133a27843e387c91102258400484c10fde18e410081f704161f8c11b823900a225a613689688fc7278443485e3097603ac4ce87c9110213043f784a9026513062e485e30fc61dfc26184c110bd278643485e30be61fcc3618881223634cc1368ce0933b50c400489608977178c4348cd2876f21a40f08a1d09760edc66984bb144e078450e88690c1e3e9c38a809b07b63d0c35b93ac876f12ec30781e1143a289c38a88690b7617442f185df2006026c4f08fa7048a16141ed8f430d6e2c4c5d88b91168213d43cc83b6897712ec07281e1133a1ea406289891f31286e06280f6933b183c51381e1143a21a438a809b07b63b6a25dc1e11ec202d425d81850d6a1ea499d44bb897600f499d44bb9ec202d40db84bb0b9a07844ce8707025a12c450d8a3986ae07ea50dc05f10d2121c31e81f12132007450d89e0933b21a40fb8639196d12ee2e585bb133a04d403b8f85264a18e425d4a2783c22874307851701da11ec49084371fba3d8405a899d0afe466250ec3c3129a255c8f3486990d2287430780f7104d28760628868943701348fc8b2893c3121c00e8ba093bf1b74aa649dd96f21b745b644f393b62e2c2798b7093b7) (q (ReplayFast.packedGroup 6 0x3d5c37394948a93482463c84a50fca139402f86d3096216cc944872f260913969048c79094a1f9436984b10b66449c34d89cd165a14fc53f8fd70a9252547a78f5725121cbc2724549a4121f9436984b7165a5494a4a4529965a3e3c8e186d10fc23f0a252c0b518ce02d40a880b50a5231e490480c7094a12dc82f8b2d0a7e29fc751925b0c822c7c3f08ff90b9d14a605a8c79104a1cfc2a48151163e0d74294895c8a9302d46334529a51214fc53f883904423e7c610416784324a2490485491072088487a8057184102d602f8c7902ce0f9404480b5257e27cc9448fb111460afc97c40b580be208c41285ef18f2209405a852906960cac9048773151a0bfa294d209007602d402f853f14fe31e41ab8529165a2ed405e93451f861f8492b89f3251114a61a5835700be31e441187350e86209439f8a59251214a42f7c48713b914a690491230bde14a25dacb2d0da61f84a3a40b582ce02d2596c7e909721b4a595d209250a19069048245082a45f412993d682cf482402f830114fe31e45958a8d090e059c5e187e11659059e63c920916562a34243801900be0c0429f8a7f06124d140b38fc30c822cb606a89dc96570c0402f92091f760c24904805f06023eec63c8b2b250a001495f82d7057e34f498292f90e6a1f8a595c7e909721dcc7da4b29890e2c8e02f89dc93e725c495f45498a9227ca590c335129e150a58ec917103913e658e867309f22e2a205c40b0aad0f2e354825107952c7e6d38391157d2c763398a0a963703dc7d342d1a32e173a13ac2d12a4d097e12f8b1b04c609d47264b1b9d9e096c73b42d185a2004a58bcc6b142a19ac04d4afd818e030425c80a51e921f848e14a818c72502a531c773278d27ee34f951c8ff748241ee8b5f22de0014752830c81971aa448b80ca8f3b2734a1a4403880635123bac2671c951d6605390a086c712c4063429b85360c5618a836284a309440048aa886df4f54906429b86de2c9458b85f309220d8c0848015281a2c643ac8823104a2ca45968b2b262e163462f83ad1fd64b346c5829b127e142458f8ff3163a2ac465382448eb312449f98afd05860d8a333c17724110dbe1b78491801e2c6a1b1c00f06c62c6a240c4eb21f5100e65b814323450d8e4fd805f01120d8c1b7c04d16490a566a29073234506b63f88bb50fdd055e08480c680731aac248400f98b2100c531800f165a1dd458b8b191fd625144788c1d181200e42e68b2116522514478894111b6003c0d68b27052a2c943ba8b1707ba163486c882b27a61d7c8468b1e801f06b45938295164a30743ba8b170be600541ee881f16562ca42eb8797163238941ca81d10f763c945318b2302f61664a7e8a810a6e1d9c72292a10b3a2bf4590880d163a055c8b092ab001e0a4c54788e9033e4eca14acb25165216342408c1d0eea2c5c58c836f165a3fac4a088db21b21d7c8158c0905290dbe58c877516522c5c3cb8481164a30740d68b27002a5154a2d85650dee2c8457e8b1f268613aca31875f0fde4f541b744818eea2ca458b8797165612043338b231e4a2c62333cc1d035a2c9c5408b2102f62c94594858d16561dd400a83dd0b323914950875906be2c6471281570f7634c400782930d46067c8908b1e83d31404286850709ea2c7c0f489fa835b1dd40d690dc83d32c7481c8b20835b199c3ba8b17163230b45968feb128a23c40d68b21183a00e60bd943b164a00e458e41ad8eea30b4596879d13f62c9436e8b19162e3fac4a288f10f821c6c00a84f50ff633c458f8b23008e06b458e85a103d130b6a7e8c1d93f61e760e98b248ccf0b3c57e448194c6100e0e88b2482d3120429b8597277a05a43ce84030cce33b23bacb2503a2298c1aa82d315c511f61fe901510ca42543ba847d03a9306e37492b51286251446288f109b616849554039a33e00540e98c7f13f62c7c076851708f606dc7b084370072008a60acfff1ec21c1a605c0830bb1272e2fe89ca837f1f140df4c0980be53da5fdc22122791bee01e86fa919703dc4654aab849631e2305c60b1555260601589808bb7176c8864bf7850e315a513c05f00e11d6e3ad953682eb078c513413b82ea04ea223c4eb0cde0fd42c68419088e174c45c88ed0be92fa601e84b70191167602f859c97ab560c43c46fb86021bea5e7c2a91b0111a611e846888eb166c23a4bc38a7a3f123bdc7c50ef521be4378b4c978343644fe4bb58f8e1d4a5d5c05b02692e5e01f80c0966b31ec12a82591a4d2b1e0b2832a956b04249a84a3b9f0a28ec25f4aaf95323e0c63c4aab8c0e17eca2f4aa1953250049044a8791fa3e6492e84be94bb297467b826f19dd2976133826b1a4d2946029820e949f522457b4991940627dc5078a1314221644337899093b32f044ec8d5e949b51241b04a4b949609ac1378d5c9497358c1338d8694834f2c3c34a3f85fe0caa51bc26f1be126b631c89ac944f028c02d802290fb012c43e9468943b27645e08fa293c322a444288e31106211c323804b0c42110433a82dd00dd277e7b6921493bb007493249db85b60b7450049d997824aba4ebccc902651f3e3ad87ce933b0d5498a44ef96fa282428184ef196923d64c78b5c918f2da45b38b5b16c2331c5ae47338e6a453c415442d8e661cfc47a43a3874610b471983970e0a2f3a453c0d51b21) (ReplayFast.packedGroup 6 0x1144509475196a62b9c3378b468dc700f44dd46d59906322234cc793113119ee7898db31e0919c601e8860816b02d413690608c872aac30dc6a50d3231e22e1c38913fd0f7e8fa876907be43ba2dac053004511460e583dd084e27d42e185b513fa3fdc4a088db074205ec4a485d70f6e1f441ee87f90c3628240af859906b606745078991010e163486c8f4f1e961d7c98e8a0509ce405c22884eb0b6e16ec50381b722062fc44e7894e8c3727f41d095548b870d3c2dac00f025e283a2b4d19b1d4109ce10f8ae084c30984022863f10c214dc8b78d611f0a0d6c139450f8a6e31ec59a84150a1d0bbe2b985690a42508a130c26106460bba252cd2319ae09bc66e42ef84c20c9417744718e824a6a177c2ef08e231ec25282551a5d1296177847118f6129412a8d1c894b0bbc21885c70a6e15dc2e18ce7109a3edc01788b3109216d4252812b024e4ddc0db93928b6b078429b85730ad228242da846d1a4223240898ce28b6b14dc5048471007a09842da8431166a456416c82c305aa18e401693311e42338c625949d06b60ae43758cc48b870bbc49c84718b6a4a5a177c2610b8611c41778cde8b87239429b8b5f07022d32238c2ef1996150466d4261aab215a42b984710c6611b413085c303f64de481745c3807a15cc2b485c32abe11c22e1c5730ad248fc235812b018e16d62e185730b6a15a430d84c30c72190c11a84708c8718e42878c7b0a7219ec67f461b894a12c42908f691669180663d850f84ae095466b44a58ae615a4236848fa64e11aa139c5c70b8a170c2bb85b5084e4c542908fff036e03944d14261808231920c5c2611c9609cc0c540b5816a4182210c20b23490c2e21c911a84c30974130818a860f14042868a048523373412a8dde84d309a412a8ddf0e4a378a134cdd10e4a37320efc4a51355062e12e8dc704b636b20b8d3d5093202b40b840b584ce3332016c2910d3e180436a8639016a108436988230e861dcc01685e5199e07949ea95370932446c00480ad20c225340998928805b180436980b505221a7c36a871b0c7218dc21088230e6a1d0c31a862d1b6a36c4016829b03ca53fc9ea8499001202b44a6813302a100b630d8301203600b4188830b04d2375a016c02d1cae09b46d4402d83be0c1c3a88e671cc2397c6d58643024610f4016848f1162143c338876b03161b8c52d442185221a7c30086d50c721082391cabf00be4c02300c2910c021c8c148869f0c021b44316929b1dda02d46d887fb12aa27cc02f8b168ff7333c3f087e9000a14dc88d4723a5361082300c2910d3e093c00486c510c22094210c0b5180d0a4621080b50e4618e4062886124ba3e5414893a90ff50a4640a80b505221d0c8d142918e46031492e83590c724c9405a813705220ed44348a3885231c8c062925d0c020d6431c93251f0a02d41da8a39181e0a445214a39a1763aca434c86916d614245024929957e0e2493343b5876a17b2430d43703f51ca639492650ed62e8a40ac6d3084302d490491a30c7203dc3f487e514724824210804500820c341224723a41202d605a8033018e21645de872327b60f942ec81668e4702d442c857da7b6351217dc5dd174502d69d080c727b602d48a892450ee60bec39186350daa1a7c34d8699249a0d2c10a88611d06208c494881514b203242b7857d11ce4b7401f846d0c01218605a9151248a4e8417d87730e46031c5de93db0c6a1b5434f8699249a0d2c10a832700be35141f2931902ce094c8c888e711ee29ec5498a95152221845458bf919091c8e05a80c727b61c8c01d91231ef243046a24929a2a24f6c7418a5925ba451a391c0b522a21dcc9ed8a8d14c50bee3b993db018e017c546835701120d4481182fb22e102d69ed80c700be1b4c05a8357000a408c2f093dd250a1b443f28a3c816b3f449ed853f14fe3f2406380b5024e2af4369805f27421c8c810803b0bc22ed46794723a512017c1298723254a27ca391c21511ce297a05acabd1f621b4c0638b290e460f9c9ed87e5026a24a4076932f01692ca69ed83e517891c8e9ed80c7026a448c01f846f0e463f442d94b1f86123efa531ca63069628fa531c29b14ab3ed4184462784ce189a4f3c32b06120a6a4d9c3e50669094e12982671366063c313425393ba094c0c7933284a7094c6b749dd9c3e063c6ae49b384aa386a49cc25518f5152614e90ec89cb2aa44d944a584da09546e3416798f2482425287e509ca208c0b38549248a24e424384b9096e1904373c9dd02a119060af952482cf31e4272873f104612943f2878714c62ca41ac835702cd152663c84e5104612943f2853f241229fc2a486410ef21b9c4f384870efa00744cf49e798f229fc904853f094a1f9427285490c821b9c02f88230c6a1d7c35586d51f1e17444f38a55174a2e8c99e926494ab0d2c5fa49e798f212943f284e514fe482429f85490c821b9c31a86d51f1e174402f875f0d5649942c689e72712514a4f3c4e51147208c90a45ef80be062c2f746e7818e1de4936877c8c8318d492687551f861dca2a4cc790a7e482453f85bb0b9a15247eb8641096e54940a84641818e48220b3c16713cd15262a49209014a2a340d445ef996629545f7454980be13944118c79094a1f942f744e598f2129431a87e50a7e482453f83a90da6273429484e50a92))) (q (ReplayFast.packedGroup 6 0x551c7e187e10f9d05160a2835306b20bda1ddc5bb22350ee6053912c827f079c09f831b06ae0d641a583e518c2169c4f083b90776176401f840a8777292c1f2834b06b20d5c2d38c7918c2029c95f8a1901924e8401f93a921aa1c8c1dd868d2842208c2f786bd044a087c7234a1986b20d5c95f926518f2318405384870bbe52d4a8f801d0776208c34643b986ae0d6463c8c61014e00cc68188590bb2121c2ef94b524ca547c2ab801d1f5627cc1dc49e1848a27841769265257e1da450c930085db0bb49fe4a19904a25924f0d38b2419169e63c8c61014e3f6485081511c0a00fc525840b048a169ca8f956d023a278c4fe8a0f031e48722d3cc6118f2029c8508a4b1fb200fc0a880c70b7612bc0dc814d0ae215fc08f846d13c601ac50143bb949608a436643519ae20eec44042ed84d6169a09fcc7918c2029c176813f22850bb663082ed1fb2031c1a88da702a20d749e58c6b12ba09143b781eb0b4d0ee634686cc86a33184176905f06a251bc1a982f686a331841768fd9007e0f942058005048a31e41a88e0506a630421a8c1eb0b4e0b543b78a0e85db0f9463c8c61014e017c4f08a192a3e0ee419a82ed06a20bda1dcca9b07721c8c90a928d24c928664f0805f0b76286454d83b9242a013469e92650bc24a3439143b995360f947368ba515ae0ee45138b3a9537208441187230e5252b49824a2786a225740f585a705ae1ca44129302943348ec90649e180be02241768fbe93ab275c3a449b5807a17648c6498f806e2aa24bac24d0e2e486a1d8c3b1153630fa4b1c5730a7626d247ac95f16622c0c47a8b6892bf07444e48a6114de263c532492d8db23fb248dc4830045214e2c7858d14ed05ae0bd80eb1ffe05ac0964765aaba2d3a38ed5611675016602c90db01e51c1666487488ddf1bbc6268c9b18f91a660458c168cef2b3c3828b588ac701c4567447d805627821bbc04b088200ac4c0806f058a3a2c420419383a62d1200bcb4f06ee27fc00b819306ee27fc5a781c91d062b2a1bbc193169e0ddc23e8b5086ef017c1bb447d832611f49ca8b5516a601342eb8b2f0f2e513c5a3892d169613d4a87925f01122b9a23ec193160211f441182c516a111f60c98b4f00be38fca2b43779d06515a0e2c6c90059064e5a7804d165e2d4c2c6847d06ee00b45a4819313fe140c8f088ed11b617b41ac8b19298630045aa875f104a1fba0c9c47d06ee2d245a78b530b1a2d5c0268b2f0f32064c02f8b5514ce1a640e282451596241ca908b011b1646ac27d8ae7224a2d1a23ecb4f16a62d5c0268b2f0f3225dc5a8847d13fe017c53394570ac610dc5a586dd09ea21747b68b470ebe405412285d32a1e0014573456396a216340268b2f0f322d2465585d5209247bc474866b1ff62b9c48d8975160111f65a781090ac50dde5a98487169e167c4ff92670cee0ddc23e4677890e2d4c2cf8b4f0bda013493389ff16ae2cbc3cc89770d922094378909317664fcc50c87b51696548427b8d648b3f064c00e443788f6145c07684371ec21ea4099456393fe005e0e485ed002e2b2a23ecb53048a2d543b48487003a27fc2c38b570f262d3c0268b2f24ce51948fa921109ce13dca9086d926a62d2a1bbc977039e299c9e5894d05862c02193c59708fa0ff433b8c6283db0dfc7f8416f8f2e0cb41808377103e3bf42c681cb15b207b45678507207a513c48e859f0baa174c5688ad50b320b3c56289d515a61064828864502de0fcc2ce83272a3507b61bb881f1dfa072c56c81ed059e2b120f6c96312be1e5c13d892d15a613d40f6856315a907b627a859b0b1a04243cb8301002a011c56885d5209249fc23c8ca111d223ac3af87650cca230445f951b07e61204249871d0d5a13440f68853083e169604e80d686ef0ddc5138adc86ef1584a448aca821706ac00981d3141e27f43cb8ab30216280c81e944f123a16942d1889d13fe256c1bf8376821720c441781d313fa283c180801502f64dac0a48c93141217845ed930f02152ace1ca89fe8c8b19a42c8864494c7298c57441a183422b32388c15d0e212ab601e955e86930f341a44aa78baa328254fcb4f174a2e845b887c11fc12a5e1f5881c952b2b5c2808ad09527207486d93e495234d345a74349830e0d22545ca77174207445b24a63966207fc5814a5b83a22e7a52ccb13059e2ea2524c29b164d290e521827104da3c72521cdfb04de379a51ecbbb147a01c45d34a3d977601c45ba866d15ed112622484909037206c135826f1ccd28ae15491bc90373c641338e7c827f04fc02f8fba87632a7c55383b115591dee53a8b9f260607445f34619a00a2a621c2c88118c10c9e193861885570a9c155881a864f1f9c3f28327002a481463c8c61014e00ec8a18c65070a1dec1b094fd268a4f8a1c2c7e5240a318419383848c330c9c30c49cf8d623d824ddc1d313f926ae0298057056a3d6415e425d83ce003400f8ac68317062c12e49a383c2079463c499189621b4a4a7c22d261124a66308fd92136031a0a6c14d04de099c73b48e58fea1fc43a9882e8d331e643b485db25f6123434c47fb83a61fea033cab513c6280c0358066916328ac4588a4900ca2aca07ac0f520ad22ce01e9158916328ac54b806b13c5226650080b916b503c60d380f1036d20562c0926e88a3074c22847fb9422) (q (ReplayFast.packedGroup 6 0x121c9d08fdb07721d7c9f780f7069624d410a88db1ab21eaa122c02d008603141c240f78faa1edc66c40c581ee03141f28043005a268c7c28f951d4a102c2ca929712ae3da207bc3e5008600b41be80c501ee3e147ca8ea5023e16542aa85570ade16640a893010b7204b409b80ad19921a3c07d954b103a09249c2827b0696005c1d5832e823f3e5407b8bff1f324a5c08f8359090e0914373895d24ca4c0441189710ed23cec982401da4ca05443949301128e00721bec043005a03141d48f851f2a3a94237837d270616548708f6886fb3a947ca8f850ce20df443043a984722ffc3198f851f2a3a940fb837d870e1014122437b84da353a125c2491a5a092a190c2551af10c7619290048637028c8c680e500450bf612a8e2c856b20941a986bd0e450a46396872b1e1505f678987251e31010e0168a9918f22ffc0be8357008609a62ff8f1304b23ad20bec0c502ed047e33883230f0103ee1c48016808700b454c8c79007a07cc1f2870906960d6454485fb1346010c00880a3042a150c15a89f3075e2f1c4514043953231e401e81f306b2268c55780c9063a121c932835313e500b608f80fb048a001401692090c72502c7c28f95061900b601680fb000a0f94021811f07b503ee0be802d0bbe010c08f80fb0d3e35c41348291224e31d48088db506fa255439489f306ae3efa148c11f04d2333c01680fb0bbe14dc3f0911a84d300b407d817d0bbe14dc021811f06423e9c0a887e10be6446a07dc17d023e00b4904863901f62aa4a7287e527de1b3a07dc11f241218e402180fb02a209a409b803710c109a6016811f2412010c07d815102fa1484134835701ed09a6982920908361e740b381e881f7047c9048a1b023e482431c8a9d02fa00b42ef85372386106c2e68827078e20742b7832301f621820bec043023e00b441188250d8e05f4904826910c20c94a724269a4120314333417d805a121c4aa86e68087047c0168359052214dc2ef94f50b3253149048ccf02fa209402187552235010e01682910bbe047c1ac94f5241235c40be8743097a166480c804307ca548a0bec2910b3200b42ef94c5023e0d64a7a92090d3e333c9e5853700be0b2c13486cf0b9a02c441087e527aa154c2a7894d0e2205f41ae9415162e36c2148c35905221fa43c3811f06b20dec14885bb0bdd0a4608f835906f6333c05a92090522173488d4291805a047c1ac837b241235c466780b504d2173c412874328ce17ba134c11f06b2482405a8ccf1ae2173c06a87e1104d07a68df829082cf09a412b872504da3ae208fcfd102ce047c02f8fd1005a12e417e817b24da0f949ed835d06b2102401d93cb1c322f844f38b2b061230143468e4e823f128408f81e90135047e2a684a11fa200b425882fd10420f1c1d493db023e16ca0f4c54d0be612847e8802d096212e441387e10fca07a418d8537250a40542ed85a686371f943f0854d1fa2091421b831b136652fa18dc5f3005a12c425c84b705fa0c6c7a4859f01e60cac1848b248b3f3e0c27c85b2886f09143f287e10a9a17cc7e8802d097212dc17e85ed063610dc7a48f832142094c53941e98942209c3f287e10a9a17cc7e8802d096212e425b82fd0b3e176c12285ed06363d2421b8f830b660cac18481e8886f03cc21b8673865600522f6c03b297e4a0406081a52365176e2f984b9096e14dc942900f1fae15b4490459f8a9a128441387e50fc217cc7e8802d096212e42cf8537250a40542d3cfd709e603cc2d9459f809a34f42a68fd1005a12c49ed85b304ba19cc1f289568a9b3f440b3d3db02cd1286016848710462094373882510463f4401684b1090e0bf41f293db0b66047c936859f133d047e4ab85ed076a102401d803304a6047c5194409a31a150a1e0c03d0c722bf21dcc32b163d0d4e411859e862f02c400485cf062e098429683b8864300b46b883211f4e2c6c3f2835309520d5ca00920a86a700b491e87b8864318e43a18137006e4c941ab8aa880872094411848700860c8425b8b23157e31ac0a883530a9a057c6da876b05350d4e2438043104a208c12283f3000a3e1419086ab16462afc63581510bb64bec1a9957123d50c865918fd8863b1a14079431b98f609544264317894212a425993c904c245e217ec13f063204fc01682fd24ba2aa4a72800485fb48143ab83210fca1e2c6b083ec827f04fc17e831718c10bf609f82fd062f1f9418e924e85fb04fc3ab81e718f233f452e80a7063a0c5c6b88881232e0bf40a24317827e0c743ab8a8d1f6901961e0806513d905162fe85cf1396177c3c1413f827e00b42d385df0a6e05142048167062e52c425b84a10952333c2e781511b76465a18bc5df0aae0c6c18b8498881300b42ef875b2962254c0dd81b91e661ac42b88409201d1d6e01685df24124a1418d8fbc8b4f04fc2d3875b1fa2059a3adc5a7028a0f94002813f005a079c4ab8c8d21ea38143ad82d704ea1cfc1da88388eb7169c0a2813f005a079c4ab882505ae549a08fc11f13c5169e0a2813f005a48241f2800507b71264056938d02a204cc1ed812c828b04fc01681450b4e12e42ef85ef9b6a0f9488185ee8b4f04fc2d392090ede1f8481b875a8edf04fc2d39209199e02d488d45ef848a017c1ac8c6b0ede369a2d3c13f1fa200b425884b7028a29fc0b3853f1792) (ReplayFast.packedGroup 6 0x5422b5c3e11df1155e3a28f1c80cf019c25ec2371b0d019e2ab82390e36042425e8f13278a019a25ec4bd1c1d1536140854c8aaf08e40b7871b02120b0403385559e260864323898111523c144428f891ac2238c21883250cea187c78d403180623c4c63c8c61014e05bc42c80c9097a361c11f803f1c1e3f7c782854f8d123c62018cc7918c2399410c816f0e36042433f868322ba3c1401888591b0e12f47078f1d0e721d1478c8f0d051a10fc2a6c2e71112527225ec16f097a2a6463c803d224512f610c816f0e3604246648f191a0e3a6c48c8d8710b204a4630823b13a90f666838e9a82df04246938d2b0a463c7478684bd1cca15346c385550a9e10dc63c85570e7215ac341816f16ca01c456b8acf087e13c47828be3096a1efc065416f8a9e04242918f0d097a15346c38e650052155425c818918f2089478e85570e7215ac2ca843705820f8477c835b06aa0a9c14d8aff162205bc1ec45959e321c6c707804909960a340368841108e3e4442888e111164b4c00185f705ce3a6c1d386951df115ae25e8e650a9a361c112843707e2155625e854d0aa9155e0148f0d0e363c4c3a484430c46088c7ef8e9a8aab148c63c94090269153625e8e650a463c3438d854d0a9e02f4a7889a318f2383cac78f5911024b2c1508f190d223a6c10d91868a9f12f4630454d8a9a12f4732843709720fc4113821b03d63c4c74d829b069e4c2a2a6c4bd011601dc4d18c610f5253c47b084b8897b183c24381090a9a361c25e8f851e0a524456084b91e2606241148fe6897b183c25c835b09791536307854d011612e22a6d3271e2600dc78e80050c1e148c7868f8514763c14a78843d097242b433b453b843e08a474d8e3b1e2512f60c48523090e04246b08699150e3c14a488d8704323f9c12244b9886e4c52250c037129e08b42fd81f6886f001478e440b869e003a202c40524ed10265df8132880b099c1368dae87cf29fc29f8fd687cb029c0528a7f0a7e3f0a1edc00510610f1e29d853f03ca1a7c0ea43b98bc24f242b58a7d219a29fa1dac57512c50716364803d019202940e2814314fa031c99881e10d8a098434180d1011e149475483331f96109421c43b38e861cdc3a0812b1e12384c78b8f1f0d1236221d7c2550ee90eae6648134875320ac6a24351905a351219dc8311a89091601e8aad02863c4c12c82451d69019e1158e9a80cb01941f3400b98f23184063905f0016029c8a180c113ce00fc19d80671a720c4c9a5839080cf318405390a11496297467e914313ce417c06384af0a3e0ea42e6839106a20d341a78066875312bc053802c86774b2c630400b98c23f6463c80a7000a002c01d89e707ce0cec1c8c2ff0c1a093a1bec5991c5e0daa1b7c5d908110d767a490a086b3325c64784eb16f90d5e275855f28c50d4e4778c7e8327064c5a7432f8066028c2da4303866a03fa168cbf3022a0fba15accc9037a0aa48824275851606bc1f08bca849335c46b08a45098609160539386812f08f404b418ba7aa062a0b1c4ab007e4f3a0a2c635027f1a7c367411f95aa2e540e58b5e81ef2d4c1c08b6481b74b8c59e4089903e1fba021c1af17cd00b66b882d0800b010c00280890eb201940028043005a318460b8359018902260328005008600b402f8089018b3184992863d0bfa3e1475285952706328c127408987ca00140198065008600b44d185d90111000e06d800301b9022608f8859090e2574053805f24ca0d4c4b886570d990196002802d046e08f463086cd00ca0224095872f02990226002802d046e31840198fd880cb0014016823718c200cc7ec8005005a08dc630803306ba0f9402189a30bb221649829265090e0d4a00ecd951b3500160a2805f01ee019401680c5000a022400e82ed0e5203e663085e107f1007602180c51ae200740328089000a198c0a280f7005a31840538cfd01f220948cb93c9110206a49a28c771e9e2a3207cc75f00be499498087ab123e3fcca4293cd06a64c1200ec245028a017c07b8065008600b40628c61014e292c09f86cd2892022411f83e5000a0d5c8e0820b11e604d493284e701f2208c4128aa50a460ad4980801d26be0c0c1c881631c1d03e609f8d711cda017c63080a719fa268c98291971102183407c82ed07721ca44a88fda81f3017c932875f27de20849e48bf5033e06a490a89df28ae2a3407c83b30dba1efc5eb4245808603141b7414581ee4b0403240f780ca010c01680c518c2029c4d1836f078625346b8800506ae00ec01f840b120e031c7ac88810bbe3d3c72d93ef198624a2032c043005a03146308a4b027e268c07b836f129a20f401d806506120cac52482d7023a2882032c043018a00b463080a7232e03dc02180c5005a3184053836f1346253401f803b1ae220f452e8cfd14963d644408e5b0c1a031c0a285bb125201941ac95250295019667e8c611c0a019441282d704e901969f591150ebe208c41293eb1a2e38141da956d0b2e27c403290ef11610546382813481ef031407b8043005a31841ac815100be029c09f824522860c246d3424586b2010c0168c61014e017c6308a1504ea03040638c6b0cd64f2c87886cc82a3017c053813f104a450c06080c71482279a07bc95d12ca0544122802d0086031463080a7104a208c302813f24ca0ad498086e70bba)))) (q (q (ReplayFast.packedGroup 6 0x5ac61287951e2606546c3916b00be0f8460f419588823e14782416b812e009491640a1812e031406c8a99054208ac0128027284e2a647078f19000230ac2658f0d0a420284a21858881b3009c00080d8818b009c00080c501b3219c0be40c58432025c4d18001018a1e5478982291b0e45ac02f816b1479031610c809715320a8400080a11b0e08a44338f1281432a644d18025000200dc0468543018a1dea04bc0271e320094707800101423c4c0be80d9043208a46c3812b1e1a3c74265809722d6509c5c6409780ae009470780011a4e34ac009819b032a06bc04b941a81b3009c050817d1e2600947078f1901b209d46c386891e0a08ac7c24275800204ac1168f0d184a3e1421e8f0481b3009c050817d1e263c640128e0f0002509c1158f8518563c1426586891e1a04ac6c340a18002219a013c001004e3a6c1b488671e260da40138e9b0cb600947078001054a2a64050812b129e33947868f1d29b20abc39780051df2010e1f0804281430da400080271d360a9454c803d004a383c4d18d87045202841578ef90a860f840d78f1d000a08ac5dc40a186d200040138e9b054a3adc6c38025026a028454c803d1346383c38a8f1d000a203c77c854304e9028611480251c1e012405082810212131c28d851701b23e2442a8f05108a00ac55c42a58cb60a947bf91bd19ca507a1b4c0271d36131463c4027804e0da46c39327066d0da6013802500c604b45ff833798f2035e30d8384804f00947078f130212009c75b82210c8e07740d58a9918f2035c0958d871e26088408483771e0a3e146b0835b09710c0678989811e0a12ac2aa8f8481af0094707800102120c02013c0251c1e3c4c0008109004e361c06b812b06033c3478e8bfb0e5e088e0188b9e81af00947078d111106215c143804f000204246f0809d17ee035c26381af1df20aa438a880f1e39009e0318025025a04d4053822102120ddc78284ab223d009601381271532332401381291b0e049c6f0802518c200040848f1902a605f431988671d3605040c792b71c71050610f804b0512197a013c2231e3a0014786800100ce1c9c3978f191e26193c08282231e1a000478e800500ce1cbc78986310e4e3c6432789a31a4e34ac2309147026e00fc01384a3105e20c4446836f1016180c7be81410351009e1118f0d00023c7400280670e5e3c4c23081370e4e3c6441788071062000400280670e5e3c4c318803f1d521fd40928d87007e00144d180011a4e1f9c7ba93e91c72165c840818f105e009c25c90a319f20df42ce42239e1a054c3978f130e4e3c643278f1d000a268c0008d27105e20c444688071df20f845b28071044603b48c28a99136a31e2111c7ff152a34e4a8641539e3a000406ec00500cf2e7c5b18031839607440098a74804f039406f86b5113e3452000c0671b0e054c78280011e1a10fc111802b004e00c408483011c1e04c419b80dd1e390cde6c380491e0a3c3421f802b0e363c4c237874904524b84a4e827b055e0a9438088411df23adc6138851014215341d380d681bb012438d873925e23c6413d84cb06e252744208849108e2144466888b01ba14440e582e686030004033802700620ac43a483011c762b0463c400182a63c140338d870062042429285571e3a3c4c39e84410c423c641148c2325b62414423800518320002111c1531e0a019c6c3802700b6383c1cc85571e3a3c4c39e854e82df08a41128f13158239920a9c2231e26054c01f80671b0e009c0f1803104520f740b7874f0e92001415892e10cb64c6c37a82a50e0215ec19e8ef9066e0da4609416f87ba019c6c382231e2608a40a9803f004e078c018816f0a4a049c78e8f8922ba001463c85fb07e218242bd833687bb054c0b793a08447009c0188d271a56088c22e844f07ba119498843dd8aae0e660338bab004d0dc61128bff1cc90c0654c8e3b0261019e01380570062019c292812b18c200dca8881f3069e128204bc33f1df1019e0338749012e4c9c630409780ce1d240b793270b3d019e013805703c600c415892e12636383c15782a51df22a6463c803d02560dcc1f081af264e07cc3a7800517ba0c641b44027806205bc38d81091d36009c6c380671e0a4a7478980970e920c040928e0f278a3e141f08c7914563be2180c0671e0a054e01881399f0a318204bc12b08b63182033ce9b00ce3c4c0138d87012e383c092812913aa2a6204bc2210c42191c0138d870e36042402782871a224f141cc8883110a0f7442b88e30cea10f4786812b1bc201c42d240679d36009c6c3816f0b4e3a6c01393271b0d00be18083e906320c8c0338ee51c7204e4017815280cf46c419183711e35009e10f803102de009c0338431012e3c147c48c7918c255248ae422382de3e24a748c60812f1c6c0848981087e3c4c2ab8f0c804f00ac01480271e0a399471c863f2815019e02580310e360424037884911c6019c78989812aa2088c7828e650c3e23f41928f1a80cf042478e873910fa3c62018c5951e26155c04b813502de019c63086830cfe45747828f0d1b0e10fc63c803107c23be415385b585822c1204bc5951e261a0c041808b00ee025a2cac06702de16542d3cc610b3f216463c45958cc61654707806718c231e4053816f1b0e08fc7ef8f190d12447c782459580ce318463c8125024e) (q (ReplayFast.packedGroup 6 0x345c9f58972808717c4630920d0e0231e4053804305460a9c84e800b232e1f2c40e856f009e19fc68b8782809f53c411f4043a41a31e438087f90002010c150881b009e09ac700404f84321c6c027826b1c85013e0278e068093268c40488aa808748344d18701008622ac40c4043904648343808043103a17340dd83128087208c40a402f86b6109a013caf115ee2b9c7928af8804b001441440019e3a001478e8027004a3c64000802f07c23be402182b3055e0aa47078e9b1d6e31e4446873d0e723c347898d110442191c44181dd108e072c0e19255097a192a021c001004e282c021802f0002009c0e889e306aa009478c8f1d07c21fdc77c404380023262017c02700022802014c09d009e0a1ca758d10804f009c0128f190052332463c4029804a3c6466487130002009478c8f1d0e7a490454c84ab26923a6c0518d051df23adc13f84d9090e268c014867b1b0e0c0c19740298e26009478c8203023a361a013c1111c1d00960148d87004e000408e89f7004e00a46c3811d004a1b64000823904563c4c0be8e9b130224647828d6106b647f2014c025046e00a408c81111bc253c47074029804e00044fb4027843200a4013816f1b0d009e01280290432000401386eb1d3608840174027804a00a40008f69033608640008025005200f404980270db2349c69580431e26088474d80570cba0aeca0d4043843200945608029804a00a46c380271c1e378408691b11bc2086400093251d4a3e141698c17070e28243c08437113100a60138e0f1bc2043410c8025000208a410f8f131d3618cc0fb81f505a6001c988834b1401009e10c8025004e361c014853b153100a601e80a3043200046938d2b0452087c7898e9b0c66270402d931102ea195495b83450686060c34584531efa34e40614027804a086401380a303c20cbc014802f95823c4a014c001043200dc9f6817900a602542cd8d271a56088474d904b28360cd4232842301fd009e0128001043200dc9f68053012a166c6938d2b1532083c0bc80271d3608849938f12804f0a8c32e40259cca009c014802f044a361c0298c610432349c6958ca51e260874012402f804e318463c8001005e0a8c1538e9b1df20f84a788d87023a246478e800513b500be013921318f100a60138f0d0052361c36c802f0e4e31e402187490002045a021cf0d000208f40738e9b0512048c78e8a1f000a0a9c2b58a22805f399463c822704363c4c0738e9a8053009c63c83d9004e318473282251e1a0484014800110fa10fc782803f2319009e7328c6118f2009c6c38225005e3c343938e0f014e010c74d91870d22093a021cf0d0e4e383c265810f0db20004021876d018d010e52992ef144900be70780271b0e043c7328029008606240a0802f1d35010e70780271b0e043c7328225005201246308c79014e00044f181631e0a18ac3448f13005e3a6c387887d03b221fc21888ad22863c140008e39029e0fec2438f1d0e8a14ba017ce0f004e361c630800118f2058c78286891e26043c7328225046600bc2ab8a28805f000438d84371389009e630803300023f62012c4551d3500060008109004e3c6401780250432010c74d8065012e399463c806d1b0e08fc014887d0862029c63b824c80db025c0328025004e3c64036812b0e4e3c3204bc0250432010c04b8e9a80cb010c74d8025043202ea021c153004a009c119817c804b00bc0128e0f004e3c641468001008605f45874043805e009470780271e320a3400080431d3601946c380a1161d02ee04b8c6080cb0094707802f004e3c641468272808700bc0128e0f004e3c6414680010caa4bd44338d871cca0894570402f804e3c644d180251c1e00bc7328c7918c2010c393817d1e1a3c7409580051b0e089403280bb1d360a8477c83e1035e2ee4a6c91a70a8502ee032802f1cca31840138f1900861c9c786812b1b0e00a4112817d000204244f7887c80cb00bc7328027008605f46308f190e4e3c340958d870052089463c8001021208cc74d887d0862017e63b8880808700bc02f80431cca01b46c380290432009c78c8001021208cc74d891914b60502021c02f00be01b46c38c7918c2029c0138f191346009470780011e2608fca15868905423c1477c803f00463d84032804280db31e463080a713460094000808b0e0e3c747b080050ef5017e0178e65004e3c640128e0f0002017c789822700da3c342658c2b284e1db46128c2909f62e7a036ce650c46089c0138f1918c202dc0128e0f051a00040848d251a52139c0958d87009200a43448f05095630a424a88bd19d610c4222843b081e4d7c78d80bb00da063446c87a7186502ee311822710862124423887711c6222c9b78fa105ce1dac07c8c3480bf017c0008af480bf00bc63c8e65004a383c000821b044a3a6c6c382a126163be4a6c8f1d000a010a017c0251c1e000402f8e9b03b6013c04b8219043e08846c38f13247e2b046f0809d005e119c78240a18e4e501c7864097804e3c6400080970e4e05f478682391582501c012812c812f025c0508de1018a12f40128e0f004e3c64084828d0176121c2aa40c5804a4c9c09640a1846e2ffc6c380251c1e009c78c828d02120c0409a4097804a383c0138f1925a63e444438109051a0b9c00094e280bf000404b8a9905423be406280d90142) (ReplayFast.packedGroup 6 0x14fc68d8fdb02ea02943ee854b1f3905d60029209007605d43699245135e031c9d0821504620ecc09a42a9800a1b4c9229209249a031c9d083a9042e0854a228d12854b2f44630428b800a3792142c26f1c410a067848d89087e3c4213fc005084d09e66308279153109f60028b5a84f304dc99389d484eb00141c5886a84e7072c5d0425d800a112212dc5010a0e2daa124c00518860edc000422989e61bb45b94225800a00ba10fc00509220bdc803420f8b0e15a2101c0052a9e03fe107820301fe2d3a10ec00509822d82101c20f043e03ac4ca821f0a4a080c7c39359041b00141b2420381d62a9207fc00516c2087c07584c10ff2265407f82030d462dfa101c0050ff22d8410f80eb098203fc5b88203041a1e4c9a6894111b61eb430f8943118a225c13d821d1716265c4c9917b280a1b647c58b3b044a29cc9a3835b033e4d9c2484225883219bc8769193259214cc3728884843f0014ac5421d800a2d84ac4957d041f1fe4002882f076e0142106c0050f262d843d8891d1ff62a42101cba10f2626542ae95a10b0e16445398b9516e21d9c0bd8e45008e50ec1c98b9f16fe1acc5c541db800a4b3a0a2c14503b63e520a2cc07241231843f2814483b70c940ed41f5800a0c4a0eec0050efe20c48d18fa71485076e00292051ac246d400481db03ea177c10181dd1061080e24c8a4283eb48146b081db236a00dc24387870bc60f2c13d81f500a208e4115896883eb48146b081db0f0e178c0eec7e50491076e2018a990fca54ec1f68c4883b300140f081e5003d070e00283b6837700145b241b1800a2d8a0cac0052629064e90380fa831b122407d418980e6031a07dc0fb22a9060e7c28ea51f2a0e1a0b2c49d0c29045e2958116814309b4050414f829e000412c8e2a82a709bc190414f84de0bf208bc2ad002d02ee000872b0099005e00b80bb04f228da00bc00104da37c2002c005002d01361388dde802f053c4d18a43196e22042fe86050c1a005c08b9297009a03ee13793f4802f053c0a9804d01f6005a026caa3086d005e0a9814f196e290c96588810d4e1a941e2801717462ec40268b41075a39b41e1872282a7053c65b8a43110217f4338414f800a053c7e88499180e002431c8860829f00142be91a28283178c21c81170eee1fc208bc4390402424a039c153003d019e00f80050361007e63c86cb00e605040a78d450fca1f8400f9209096212dc05f80bd022e019c80a846f011a01e412e802280cf05040398c790d9635143f287e12412045c0a784b1003e019c0c18165262a0d6c51e418383061ea487384f322a62e9a08bcab70a7a045c29441839336267c4ca80710a0e2b3a033c4b10b66019ca3c87b282fb14f40d2852882cb3c2c766825b1ce9019e2798066803f31e46a287e10fca053c0398141156e482429f816b07ca02fc7e1801f022e1ea40b2868d286a1c1c10686530c9a344a0b2c7e5017e007c3f081170f52439c25b86c3202a0594a5f807906561374417817d24fa0d9476181a882fb01e47dc853504660d345e9864d07a24d3a08bcab7027a045a0b2cab70d02055408bcbc30655007e00f94132832045ca5a835b02c9053e039814f1a8905be23d89d28283351463c86c9028105ae90484b118f105060a98141105d058e214870a82a700146a24141828220846a241418f8a482463c83e50a7e05046a287e5092217c47e181a9178604f41844141a41231e429f85f10f8a3f0c2588565002a06940a083cd229e364424887e5029e06fc05f8fbb06ce0c6c0d1830927c231148fd414f93b6019a0a0c53f18f217c43e292091f8610040d285e305ee05041f3849100a21f9418441418a7e31e42f887c524123f0c0d2801509620f9405f831b002a04d4219836082430cd40f181750a85045e0f386728227064c4ff4103932a2f644be40ff95e62e845b8866f153d03e61da85ce81cf24f478840d9812e0316061843f04aa35ea061c2551d95025e12a8ed0812710e419c882a80cb1c043798093235a1c0402d80650e721cf404991bd0002025c05dc2711bb9025e3808043237a000404b80a11b72365c6ef8d11046e22146a488e3235102861388000812f08ac021409380ca203c39e88230e02000404b8259186e1c240498eb2812f2a640518aae80cb1c0452191bd196d016e380804300b6208c521932b196d016e37f870100b60194158809d012e08a44274097812e087c74f87391d31025e6c487391b09019602d86f90e02010c03287390e7a203c04b80a113f20b1c50040a1844218940888ce51c05025e7068f0b1dee024e089828b07c228c2032c05b0df21c040218e13012e019478b873b1e22044c4fc4065845208846c48ce51d3d016e380806500b6384c04980978e020a1c1408e9f0a0a3af202dc6ff0e020ac4081809d1d3e362402d83cd19923af408e8803143d016e380805b1dfd019637f86f90e02010c39e880f012e0ac404e80a126562b845f589f704fa0192050c09d115e27da04ec05310f6385454c409793ee4194312932b19ca2a3c16c8bfc8127044450f406d8442086c731406582423a5a021cc610086413202dc28515c1010e6308c79014e010c52e91971372016c5428701014e465ca2085f1057a20742b78581191a506a02dc70118f2318405391972882002c02185f124d60a9c84e881d0ade))) (q (ReplayFast.packedGroup 6 0x6dc3d780cd15d250145ae9455005d097e002801f0226159440f89950dee10345b089950dee15945bf881f172a0fd41c08f08822700140898297070a007c12f8b55169e25dc16494fd16020e845a582cf16a2159437b8b49169a4edc2238377001d0e860df8b2f0f2e1f144bb945501da2d44450944f0b76171c2ea890f16910b263b28296853f00145ae4299800a29a214bc0051689097e12f8b4e84ef0b24013425f800a1f4400f858b0bae097c5a28b51070a40ec33488ed11b642dc5979079059e2c0212fc00504be55d45a240658e6a019212fc005168a09dc1c2838f07420f3412f8b2f052e23dc5a54297800a2d143cb85d7074e007a13bc38f0742097c00f9043169613c41c2801f0b224a9c47488c1071e0e8412f8b01052e134c5a485230c1e4f549658276852f106414b852316925014495829f05323aba12fc5d7003e1b6437f8b4b09e2106495588e911d623047f9892b09b62d242d685230c1e1f6c93486ab04bd0e861d08701079e0e3c2eb8385003e1eec1da92ab11d63fcc3ed86ab076e4da415e91cd20d647f41e181d114ca0e5473643c38c1e4a5c8b58bcc876f00143e89079000a0ed42eb92ab01d623ac7f99075092223b446d89bb03a2074c8ba837713c50ed694783cf04f60ed407581d32ac90ed60e8906b14dd0e869478b4b000a0e1400f838f0e020e843d08b2f0f1e175c1d3c4f124be3284248875106b655721d0c3cf0bae4d7440e8b4b0b721ed406a92ab11d63fcc3ec8ab10ebe2d34844955c873308dca8843859742535c5d0838529fa529a1c2c2c116210df61c18b5286d32e8400f81d103a6267c5d68a77141e53f45a98b11059e2e9c40f85650dee2e0c5cc833187020da217bc913001225d200fc38505ee2dd41cc8b770662007c1be8b71070a2b3c17b81d321c6280a1ccc2f706fa007c1c28acf218616d21bec37d16e5007e00f8b78870b51b417b437d86fa280c17b81d316e10df65ba80050ac60bdc00f8b7916e20df458294fd13850df616782f686ef0d6c013401f85ee007c5ba412f8712000200fcb7103a6280c0028b7103960ddc3fc8acf025e05ec38d8fff105e2d1c00f8b7707060c0a00fc0050b1a1fe49a6894511e241245b585e301e6258400f437793862dc2097c005025e1e4c5b8858d13062dcc5a38b77159e4d344a088db06ee12442b481d116de1eb40e98a6b0bc21d7c501817b17b6154ca738fff231e1c4486589ea86ef2d1c9a6894511e2260c5b8837714d641045b781d319e2280c2738f870b6904be00287f916e21f44198882b16e62d1c567839b070607443fd8eff14d655f409783d286ef07445b843719fee05cc23141ff83fe3a7a1abc0051b22453c418873300c90cc65b88acf13862dc41988357166604be5bc812f08150d5e002833116f21edc5b8858d0bae260c3e8832d07423d2c8fa84e704521fec5b78f8712f10cc65b8833116de0d5c59981d314062d1ca7e9275160a003c1ad8361858e009a1abc983079a1d9c0e98a0286632d1c3b48b710b1a260c5b69493126e24d40e988f111b6280c9e992a721b22dac1148b33079a47c20f6c8e903da2e9c2928ba1119e267c0e881cb14ee2b6c8628f87287639140a48931171e2e6465e93d30ba61d7c3b88b830a8a2eb41f9916283db2e844cf9049170607440e58a7715b6011ca1d93b51731016e336850b0895009e00283f106e22bcc0e88a5f03a627dc013805b15f6259c57b858d0f2607b44a0894511b623c41b08af506620d5c5778af90bae4114955800f12622baa1b0c371004e0b3c5704357800a0dc457981d114be05ec0e989f700b62bec0138ae106622bbc9dc8aed0c1e442400f433186e22bcc0e989f703a2297c4b3876083db0dc402d8afb0f262bcc0e989f7004e2b841d290e524e6200457a8c7115dd009e002802715ca0dc457983f103a653644fb402786e22bcc20e800506e22bcc573805b15f63fac4a281cb158623c44a088db127e41743cc839b0f82259c0e989f7268e16ec0cf85cd15ee07b42c690d9001e1d7c41f8af1004e33c43f884e71f0e20ba02dc37115e61074579837100b62b840e58ac329fa48a202dc37100b60b3c57a41bf869e06fa02dc37115e61074002837115e6259c57b805b0dee159440f8af115da0d5c57283f103a6430c4fb8ae717aa2b84871833115de003c1b78aeb134209b41b44357800a46ec1f8405b80b60d3c1b88af912ce2bdc57283570ed22bc42cc875f00b6057c80c8aed15e6072c5618ae703a627dc1b793e715d50d5e1b88af30bae163486c891f1fe64024573405b95f22bdc5798ae300b62b9493a8ae680b700141b8896715c60d845618af915ee1dac1c680d515e6175c45383cd229e1ccc36c885b00b62bbc8f8835715d90d861b08371800a2ba21b7d4fd12610da6218848707ea10347844361949e2be21a5c0eb02690d1639f874105010d0e2208dde86430a0c0938a98861300145814303800a5292180c033006e318217ec00516cd0bde0028b5885cf31b47fb4171800a31849048ccf016a0abc1dd817122361fa441542b380da089c721417182e21cd49ea83cf22ae2072157c0052412318434f80b5199e0b2c2dc80cb049e002460387e1261e20aa156c74313210aa62d992890886189c64e417582ea2a3490441758ee60aa400292090da61dcc17f89e70076) (q (ReplayFast.packedGroup 6 0xe6c0c28adb03262cfc9b2819f03a64d1c5074193879239741aa81eb004d062e0028b6503a652e45074185800a18ba0b8c0051515044e0028b6517421494a6b40dba316007a021c6bb035900be1aa8026802b00bc00a803585a6009a017c005002a009c01a805b005e007c17e8b31003a175c06d866f1942142427884fb14020a7c26b827c803b00145b04015800a00d40178113003a124406d801505fa2cc493a8b60802b001400e8491006a016c06d801f005e044c00a8059008605c40e98a1129fa0b0458941718ac2175c485893703a623c44fe92ab0ec22cda02ccba30ac22cea021ccbb0ac2026200ec005005e26bc02c83cf072600d41ad806b003a06140da804302e2062c40790330779062e0218283049606061438e9c82e3240c70840438db20a0c125828d0512380a00ec0db06b601641e78393006a016c00f801d03fa08ac11882330086013c629824b2411013e31487431939010e002803500b600bc089801f0c8631e40218c610e9209040938523036e067c04c804f05fa05c4534404f800a322c0278ba314e605c63dd844d21d9013e63f81d111d229e444e9132803b044c02c83cf06b601ac02d804f03c207bc0f88319064a08e41218791003a4f5475c82891d0d00763a4801d151e0c848c68a98803b4b2c687801c809f01641e7804f24190266002871d1661013e02c83cf06b601ac02d819327aa1cfc547804f2411016601a805b005e17c41ad805901321c0419a81b90b62171c2e6881d0f360bfc0b882bd21d60adc8bb81ef0776010a0b8c7010372173440e879b0ade20642dd85b1066a08ac10487fd02e238bc01d89e7278e4fac1524099800a00d402d85f1073a3bfc68c81811df653cc40e856f00d60a341448e09114a3a4a035c9b106110166002803500b6044c2bf858100b20e7477f8181103a02643e681e703c207944d18edd00d61cfc50b4181803e1bcc39e87350e72019477a8aab1dee183c21e8f891de5026640e87cd0c263bdc03581f10456198419c406b803e2aac3a18ef5087a3bcc629818a80b316042bf805b005e007c38085b123a220743e68613246e0ce40f88059001225cc0b8824f054a08c462982ad055101663808181030a45dc01191cd014e05c201ac059069a00140138059003e044c017805b01b601ac3d083cd030e08a401a8835069e41e404c8ca312ea482409281bc806b08a401a93750caa429463c924b155500d60028229004e088c00f8113005e016c06d806b0f420f340c3883900ae00d419e909f20f20bdcaad422980b2303418c834880b30014111801f022600bc02d80db00d60f3406a943d114e453c1ab87330e7a1ce400086431e163bdc02c8f891e0612341f0827c8447001400f8113005e016c17280db00d60f34331866f004e0d3406a943d114e453c1ab87330e7a302c3218c9d00b23e220b0c77d018d01ae002844900d619bc11140db800a0e145b2406b800a0be42c58449079a036c17e8161254e23b445c8207053e42bc1a6802700d60d3c53442078dfe536a0b0c0050a1213c45009113053d036e1e6838301b614242788a1122262e4206dc3cd29b6230c380873d0e722c4c1cb8f2280b700140178113003e016c1c2883101b60e0c17c836d1ca22ea40b088c316810586334850703a6328450885d10ba607445cd883f14f1016e02d80db805e0c0a069ce01053a390a02dc02f05fa0e24089402f81b6016c184802f058a06c202dc00501b62d941038b310f2e007c2c8802f036219a4947829f0832034c01390b7131a249453488bb29fa016c50040d3800a036c947829f16ca081c5988797005e06c400f81611402034c36c903f123a249446088bb1a81034e00280db16ca081c5988797003e00bc0d8848b000a1f141e7881d0f3600bc94781610a5a036c500801f053e08a41038b650362044c21a8a69066a001459882ff06b6034c2484161800a007c06d928f053e10640178229079e2d941038b310f2e06c43e294fd01d629a419a939f22ce05cc42e8645124a17a436c83f311762d7c40e90eb210617842b785810f3e082403185511f4a1ff40b080411499081e00280db16ca007c01781b10f8a17c41e68ec30db20b249478229053e10641758ae9069a081c19a934b069216ec2e38d6b21961aac39889151182135406684ba85d70014a6c82e314010b2601780db0362097e162830884470d3401340db85b6036c017822281b7001401787c50226007c6c8825f0bc2411c1648491193e0bac1c2837f1e2e036c61c42eb800a2cc40d88b6505d619a4777425f800a1f4412f802f0226007c1bb83a10cd218ec1d3833117010e9e4cd87c5250e1abc9ad43a185920e0478b4377800a00bc16487c5022617c400f81b10cd23c5c1bb81d908021f5c184958504863b521bbc01f081a09f4793836987ea2d7a164c7c5238a3fa206dc2eb01b500be00287d1005e097e1b48b64805f430c8dd881f0aca00e4206801f04be00bc9a18f0927320b2459c8b7d0f2e13ec52b8ca10ebe19bc9b187ef004e08dc24442c98aca0fd4160827c8073207c3e29047002a1bda017c25f0226007c01c802f07022d7a01cc56502260e0413e402f87020014200800512fa207c01786d90df21bcc37f86bb053e00e43f7402f800a207c4be91bb16620fd446e893301121bc42c0875f0b52233c46888c1123e) (ReplayFast.packedGroup 6 0xd949889227290d064603780611f0a012425b86c11ebe4822037c9a3096e0b2a030c0050aca01842fe860d0d821bcc8e98191002a01ba0c8c0610de61b0402491d30322001411841918a4634345ff87488277344c6b0406f804201bc689878480df001418982ed00e22b7456b93150ed60d6c0e3406180c21b1c0fe406180923d7c03091a3096e32da030c0491ebe01bc25b8c791ac20184380880f0e120d34049c0050739018600280491ebe01bc25b8c791ac20294255803f07d617342dd874923a6207411d822f0cf2217c0ea87792916528c17a9089063e008c2b6857100c206cc0e08fcc80df2a64904842d0e6a358425480490b760c8c11a822b06320c9480f877d255a082480b885e80930014037813b009218dc36086c903221cd416581ef1ac208cc049882b1012088c0ef860b069a0e72111c809100a4f5448491a483df0014037804903220b2c39a86c90d8218dc09d81ef2412024c415822327a9090e07581948447082c40491a4832301240c88223046700146b0809f14fa12ca111c19100de07ba0c8c0490912001402486c90c6e12a409d806f03c2088c0c88c730476184c4d38131045302b48cb4191800a07840c889d7134d08269568fc08093001409d806f0412358404f8a7d0452147c253849b0b9e012452141919022133a024c85f0c7e35843a2873d153200140f080930092064448b820b255a0c8c80b40498d4e01244028421163908a60378279045108c600a831284530824111cd61044a04ea104c06f18c104ee0378f85027612a4630413b9f0a01bc09d81ef999e318405a84b2827704ec0378f85000a0abc189413b82763e1403792090b7e17142dc8f8d026504ee0378fb31f0a5644037c4b5096e01bc09d89b703de3e14a8941ef896e07bc2fe81fd8c7e0a920f7c13b096a12dc4db806f2a26001425b813b134612d44db806f0956183c0f7874f0e92024c40386fd232e0f5c1d1870883df268c8cb81ee832300143ef882a827704ec7b4813b1f0a18fc0f0806f096e06440f7c0050cf2024c65b4191800a04ec7c2863f1ac2078403784b709561d3c3a48093100e1bf41a6835b07a61c2437783b12a2a0734516413b896e00fc7ec406f896e01bc52e809f8a6e098442f406f800a12dc25184b50b9e29f46b08cfc80cf09f41b4801e805700144748ffb00560054033402b800a23a47fd802b00cf06fc7f58b448057001453487970b1a23b446d87b10cc63d343af886311d622fc0b98427005606c4871852500720224837829f16be1aac13e91b7090100ae0028a690f2e163447688db0f62198c7a6861f11d6109c55d8665004e023c015829f287615c487e402b800a109c013808f0f8a1d7c45f8a6902e61e5c6f2858d0bce17cc27a81ef16be14c43b18567082e107c015818f0a8201bc64585e30a420bbc3fa911b08de0ccc7d1806680df1ae4240402b800a10c443188d1117e05cc4bd897f032215148db802b0a4201bc13e884110862d1423c85f90d5a04ec3e186db0d2e125c04f883283df17842cb90150fea546c13e86ab270107b6002897c83d7001468941e7800a2b320dfc00516d106ee002910a836b42d40104193811a007a0c5c00509210616154817188de007a089c0051062468c5218fa7180d0356048801e804303545c7802103762c444cf8ba103a6072c0e88a0f15b629dc076817b114250ec0de8b530b76171c2e6801f002a0e4c4878baf170631fc4748ffb235e53546388ba681ef4c8c00a40d5837609cc0108b1101aa1b845d38adb098e291c00a86d9174203dc0028015037600844cf81d303a2536c5078a771262391423a835e81ab2b6c0b880d5030a2e9a06ac11301a906160dd8021059e2c420b8c005174206ec56d84c7004205c45d384f5031606145d6883106fa3c420c5c0050e2a3ab20c2cba109ea03540dd94d70376529c0dd8021133e431449881bf201a27949318ee082e32b6c06a8ba102e203dc5c184eb030a2d4c40f81bb07023c420c2cba101aa03dc5c184eb004206ec5888bad16a60e5c1c18ef51e22203c78740f7974217cc0dd899f01ee011ca5340f797322e840c280050aca2eb40dd8021133e074c0e88a0f14ee4314498814901ee234c24841858aca2eb43dd8b5282e306ec56d80d5174200845888baf074a4ee45c1818502e253545a94185933e175c2e98bad064e2e620b8c94511e23fec0dd8ba100422c445d793b9170617cc0b884f7141e529c5d085f30376267c023817b173216140f64171933e33c42fa8b9910a6011e0238ca681ab2e8401081bb1622007c00a84f10b162ebc1d280d509b616b42d08cc081ab230446288e912864aac2d192b480432d4c5d08185175a175c0b881bb0706062c56d8193167e0e5406a8baf00420b9c49f905d036a4d1c0cf825925cd06d63fd8ba081ab03540dd818b15b605c4a7e835b141e0b7c01340d5800a06ec5a98193167e0e540c58adb030a2eb41c18171174212440da8baf079e53f406a90071dfe2a4c0328830836b0e0c9b28451033e4d1a0c9c1bb1742062c0c98ada831709cc0dd4185800a2e845b294a7000a2d945d0942f000a2e840c28b990b0a174c5b2818b03275364a6b418b800a05ec5b28b53133e2cfc0e98a0f29fa30247ff80eb175e069421987c11e96139c09a4185800a2d9407b8b53208238c4248818b175e))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc01040578246015a002c027001e01540098005007608540bd81f4842b386400f8069004219bc6c28745035d001602a81f5000a05ec06081ff8022028c032405580aa09fa0e6c43f1cbd0156013815f00a905de032819482d320d471d813482bf004c0018301007a20e441a8c790e8a38ec8bf4055800605a40e693a11346009c00980c92246029c63c8177166a2b040fb823b0bf6065403285710afe16040c38e1d00aa04ac292873d003e0ae40af82d305fd01568a3846b00a907367c2803f03833de463c41698026000c13f80bd017e148c0ca80451a72183c01389a318f21ad40db94f12a9620d2088c1111c19004e0ff800f0026009c171800e802705a453a8d93002505a60e681b0800705a40e0827f000607fe01382d7006101b603682b31d3107267bc80c9165a1b4c53f853f0fc23d220e0c00301ba0724095808d03fe009c00f866d0d1a0084785807105c2141c0e041ff811a075e00a81fc8393009c001800f03ae0b8c0e48012835f048c08e8d8282d34cc40b48027264220d20b4d3311072009a02bc1111c15000e013873f02d21cfc998883900da1d0c39a8e611cce390c0918057001e0494700828d05a61cd49988e670e86398470084cb0e7e398c0018fd11c91000e700800f0e363d744888857000601c40d78e5d067e08541ff823082d34cc401382271fa24a22027c345009d057e6b48e9508823a620acc46f193a007a0a8c525003d042e33c81d4812301c40f340659ec221c2023c441003d00e6211801e805f0ab40a88e6c801f00bc1758a0b0ff600bc1758a13141625244ff839b0072003c03289e3008e28142ea81cb13ea05ec010858d0ad23b64504830710d213ac2f08bdb03b6281c5908f6702d2071a023c0470041019654182ea808f00bc1758039001e284c4ff87c10736282c4a4858d0ad24d34504894104fe07d446d883b0ebe41b47519015080e007c81381db0d9242348658439220622841df8817038d00e6175827f06b600d2017c1f513fe00e41758065008e076c170802e808f0194023803903b60bac505801513fa024417589fd02f6076c505802102b2003c125837f12b6042c8068ee882b341041ad8a09004e174c7d44091802a166c0bd87c50be213e418384770846178c15a807304c2160c26688130f36202c81581a5043e0d6c4654065a3fa0baa023ca110b860c0c01cc2eb1416252400a85f113fe02445048039142200848fe85c30b1a011c502815900ca057ca28893529b60cf20afc17b0042165c29b85f10ebe538484494ff02be16ec0ce9103101a117a0acc9490be2011c5028021007228442cb8537068253840ac834f06b627e44fe802727fe07fa1a0c58d05d6514449a88c3067b236c5e0409185d602448619578812327fc1758a0b002a28442e191fd0f760bac4a4817b0b36008499f8149033a3864048930f004e0b1c4fc40db89ce13f406d41db8062283204dceb11d6610fc21e8d6f1d6a4c9c39f8c788017005404d800b046607b41b7820c8017002c018409b806200d4005d12500160342018c09b13360d2c5cf81b1067a2e9c5a8803103b607445f68ad914ea1e8400a8335167a0dbc10f433d83622e7c04d833d079e342219ec1b1173e0cf444a81d114ea072c1a0433d83622e7c4cd809b067a2b6400a89312a050cf619e81b086972e7c0d8950306922b640d8809b002a266c1b78c5b06810d260ed80208683004c028433d83962e7a08dcb0b023648bc70b433b847a083219cc123002d040e33785fe800b00140814333800a0d62198c0050da90c9e0028350864300141d4431f800a267218cc00506750c4e00283b8834300140d042ff800a298a17cc00511e9042e002810a85ef001444742f5800a16ba155c00505550bbe00288e485d7001450042e7800a231a172c00508010b7e002892e859f00144d742c9800a0be2160c00507450ade00288d4855f00149e842ad800a0e7a0ebc00503ad0aa60028878853b001436f4287800a322a13cc00525bd01c6002807084e700149b6424b800a4daa11dc00514f908ce002835e8463001464a4223800a2cc2104c00506cd07f6002882e83df00141eb41c7800a0f4a0e0c00517c9054600283d48277078c0f0806f91ce08fc0134049846a4822022c005008a1b2425b800b009217342e085c70776269a022c005001601242e6806f1a1a318428f8d610c7e011420990811056290a037c0490b82171c2dd84ab00c231e409d815100de07bc3a4819501960a943028875069501be024806103de0184024800b095604ec0a8806f0b76173401f836b18f207f40e08e6d004e1c6c0e381252a9620d413a8a49000a0d3c1cf41fda44e44220f7cc79014a3d620e3c0610092002c255815100de16ec2e6803f06d607043a480051cda31e42e085c70b76032c152839f057a18149d141c1800a31e42e685cb0b82171c2dd8bcf07aa1d24152860506823f520a8c005009204ec03080a5095600fc037800b0b9a16ec0a893150d4606cc2ec4151800a31e401f836b0116054409a8683199238d44de889f0b320fe41ba9188827701240528b9680c3012401f80610c1e001409d8f84832300144154061814a0302005c565009217042e385bb00de01847c2819118c231e425580a51ebe1814379874910ea4dd41fe93eb0016032c00280270b9a1594a3089af106a) (q (ReplayFast.packedGroup 6 0xd6c37d8314821f0cfc0de4107809a01fc7e8804d009e014405587e100fe2cb405d80310a7e29fc0398abd1dce094ca1a802100e20b6c14c90c503cd02ae027830280af00f48a380c8809f02ec026807f009e007c29280ab00ae03440ac9319031902ee00781af009a0d8c03f409b8e86043a026c04d001e212c03f809b007a01348c6409b809a003c08e8a4a80ab16f411d84e4809b0004002804d00620a4402a83ab013601fa057c001029a096494b8eb2809b001403f804d008a02bc140818d00ae007a057c005009a01140ac807f00060344057404d800a01fc02680bb0e961d243418002817702ec63c8005075502ee026800500fe015c8928f8480af05640688ac0800b00142918525009b01fc026805700bf063494b8cb6809b00fc7c481c0800b013401880bb00fe0144001821904560012026c07f009a000401886b900be041c026852100a2075c0ca41078192029c04dcbff18f1017e000807f007a02fc01d8a6d04d62772026c07f024e00044d1804d0a42166c9d08a8d0062008435c807115a205a401d8872809b01fc00080510006086402f8005006201347ef812c80bf01fc04d805f18f102ee000872b0d9902be02b8001015e360c3968030815f000400f826b013607340a6409b97fe01fa02bc71b00fe000c00080570a46056439c826b0042026c5ff8d5c81370004135801f0176007c10c8f011e0e397c349822f1d2a012c14484e30c9213c41014057803e01fc00080570e8a09ac12c809b015e041c5ff8e5e820f01fc05dc43f17fe0532057c26b252e357202bc01f00fe000413580af00ad01fe0b38001020e05b405d801f0436290c03f82710e8a0d0c6ed407f82ce290c0b6800100fe00c435b81831a6a051484580251746059c00086b70176005456e81cb05f9060e0b3800100fe00c435c821b0176149c621812301da07720bcccc9231603bc35440bb80fe04dc03f85250062059c6308179030640bc05d418382ce318411c80ba82f3059c00086b900fe14846308a9902f22df40918cc9009a08e40c141dd85ea2b420c1c167030631820bcc16700021ae435b807f0a4a14840b68c610b2e0774a8d8b8482db059c0008a9900fe05b410d852508b200c40268cc9024505b60b38c611f12217c2ef80451ac201fc0a29089032a0054079416782da482410d81671876059c00f816d02f207a40f9844103f5059e0b6821b00fe149490486390a423c840bc81e902ce00c20bcc21b02da482403f8741043e05e430282390d0d089e07581b329b6024c0ef421f84361d040b6871f2411086e09b807e83f7352412b8d6e83e7376c12b8eb0830318e434f824f2236002411d81fa82f318b43a085210da105b67e981228173178c8cb87f480ff003c08e8c0f1a92041c16c82dd0172000413e81b109521d043a1807e82bf147c00f410f801e36240c6810f1166384a03fc51f0c52007a002c005000608fc018807f064607c4192815f095e12c41ed81fd0f8a1fd20afc07f04760b6c01e9297019202940968001165a14a4942850f109a2d7a096c2590e563ad203fc03d155209143958000809b1c843958f14800b01fc02680050a4a148c001823f1f12007c3a180afa52e000412c812d1add001602680af047e0012057c04d001e02bc08e8f691add04b675a84411d6102be03f874304b20002026c07f0e863184000804d015e007c0838441022a148c1388f891bb5045608e800e815f0004026861d0e3610c4292800f015e191c33a89011f22041c16188a8820f09c46a440af9ad204546dc407f825a01fc09b409f999e173a03fc159008a000c11f815900fe451c5f4407f826a1d2436c8003047e05647c4916f0b2e11cc2bc857f00fe3f04929809f146a00fc05180af2966227c12181070bb206cc40787190d423dcc9e4854b05ce099484f82e901322724143895f17460dc4539412d82b2003c3128c0f1a7601140ac412598c2500c9044123825a0272069cbcd054602766a1800e80ab1cb402a406d960e13ec58640558e423c3a001c00500aa004c00189a3004e057c04e8123024a04ac03a81690336034c0b6873925c201b49958a8e82db1d2470892f10301034e36c874925e22b04069821b051a380a0b4c17b00c9048e00280270006004c091816902f205b20cdcb0d158a072c18441799f0a2a34291815882db0014013815f0006004c09181692306027499589a300aa07cc7c288df1d4a0d3ca7f815921460ca40b68021024e24ec0388ad482d3000c0098005004e2b04091cc7910721d140b4411199422b2204ec005000601540098001013a3e14088812b011a007c12c932d01350446002802702be02740fb85fb1f0a07cc560805500260564093873d0a460d3c9d0929726190276002802702be004c0018c79014e0324291809d02d2004c0018027000a057c63c80a70192148c04e8739008a34e402a89a314ba33f488c812502220af421981790336156c32883470f11044632a88370f11027663c806d23ba1d2202bca4b0d9a110472f400580aa07d40bd85f3000a00cc013800f0026000c4d181ff20b2015c19788c91f260cd42cd851f0222048c39c865108ae118486b88d7013a203443681910f4a458a091c1231e1504467c9851f13460cbc33187491ce60ac443d82b31332144a02bc17b004e003c032807d003e015c3a28111042b) (ReplayFast.packedGroup 6 0x3fc3f48fd1082a01340618d4500ce2ffc44840ff809a178c02f87e701fe4a5c0a9818f029d03fe0268a4b05da00b40c7818b06220a12073d29701cd02be057814d252e09bc4e340898096178c063800b01220082025c04b011217842f18c6122de07cc07f8031002e002c2e881fb16be09f400e81ef19e2007c475851b117e42c414f41fb8d7209f20f9cdeb04de376a07fc5e10096022400b85250016178c0334089809617842f187e91be6468c603847122de4a6c31c8df71bda149400f8441046a3542025c5e10bc6003c0448df31486468c60382d505861fac238916f2536009c6ff8df71bda1cdc30f8dfd046e08ac6a88dc10882012c96392bd25b50226007800b0fd2005c04482dd036102262f085e30fd231848b78745011237ac6fa82d50586009c11b822b1a9e11f46de408998c20b541378027046e0132005c00b05b2003a023cde91a9637bc2378046801702240f985e301fe063400592970fd632da07fc5e30fd203fc42c9297009a00b41c5818a81ff026c4e3826f015d026e095805187c60132005c09b004217842f1818d0fde45bc01e92972662050c0e2912301fe030c04b851d0e6e01c4aab835b069a08ac00582b900a103fe1d98f1081374a4c2f085e3103e06348b7803d252e50c465b9331038a1324179801504e502260f982cb0136207c04487eb1485026e2e885e103e6008404d80ff0bea23a47fd81fb07c637720fdc0210bc2178c292801f03f607bc5ce934d169907ee5c3934d169107be88b8f7102921d7c0f740ff83e60084005807115ad022640f80891be61cdc46e400b80421c6c07f8ba52376002a0f9c2db006107be2f085e303de1fa4630916f070d07be603916f07dd00960128ba283d316ac010402583d20bf40e58add03a6003c0e88a7903de53f44c2802483df07a452c82fc83d30bf40e9800f03962b740e88a79134a1d845c881ef0a46183c91381f309e2007c046893103d107ce2d9817d029907be17e81cb15ba26940e88a7903a6003c3b08b91170a175427581ef003e00542c58bb127722c4ca6c8b41262e3d2a0f7c2fd03962b744d281d114f2074c007876117222e1427585251c8a31547c3816108ea000c498825c83d3097402641d7a6ae2a62002c38b0009073616081ef075d072608481f48383166c00f41a9846e08320b7d22b0c861d1a0b0c3e31e21035e8c081948133482463c809929e2013406b86bf059d035e63c9209013253c406b81270b660134077860d0c22181401881c9059d026663c85fd0c0a0f1c0b785f10d36186c30686112412473404c8d45165a14a47a481a902c20c6204cc61b05721834308860518f21df435f809882df035c63c869d0c361834308860502de070401893bf18f20c9c2d981c9840213b20e0c1c118f105be63c816f03831afc190416f98f21a6c30686110c0a05bc6a28175a41231e43f28b2d05dd05be904899118f105861008a8c813302640ba8c78827b07246a240d798f2482406b860d0c0a23e418c40d78c1a184430281608133186c904809929e20aea04cc61b0fc60aec06b8098820b0b940264099a412028c63c869b009a0b9411d832b013214f409e8fc31fb5035e63c804d059e1f946a240998076184405189e9228501a67b08194805f00c40388a94805b31e463080a7134600b4525830110b2340ca7890a1005e011469c83370e9227440ca808d01164dd4152402f98c200b45258c79014e42846818031005e035c2a3402f98c200b45258c79014e4284681814d29e221640348c6118f200b45258d0310b234e46308c79005a292c42c8a5d005e02642f193e280d300c423084f302de0412016c063009a00b4167402f87b603ea016c063009a31e463080a713464b2c7ac802d00d2070406380c9007e05b40e6814d0e921d2c21f881f003e00bc3418f8704190736031804d18c231e405381c1019200fc0b680c7005a149400f84410d9a1d1407d41c180c631e401682a50c0a17f46b8804d14ba268c11d80450282272c69c816d10ca1d1400f84410d9901a60318c79005a35c41528a5d134608ec1a68027038201144e58d3910ca148c00f8069001d07061a78c61018e31e496594d9032900b6016809983fa03ea016c2a50c1a18142fe8c6118f24b2c05391971346252c016908b1fb62a341c8832a805b03ec15285fd0c1a18146308c792596268c4a58021014e3d648cb908114ba08ec3f3802d0382198c7e38c77039a089402681c3026a139c182852103524d0c1b78ca10131073615182a706b60654875827e83830a942fe860d0c0a318463c92cb1346252c0538f5900de23cc150881d0b0231e463080a7037a06549a2918082db09bc0b641838ae609849a0417da65e10220b6c2671ce1059e220825504de3b220acc215004d04b6221843d1b1a098c6b940bb808a452a04dc58d0b0e2e5203fc215003d014617c8286809f15fc2b88f85091d00960128050809b01fc026804f007e12dc31b8415018e2ef40648f79014a02a4055809b228d02ae3698abd08720c4a04dc07f009a013c62984b70a4a026a027c07f009a02ec02780510156078401e8639028608ec08381eb0005041e596817d063604d42588991274203243f0919d00c902ae03f804d009e014400180ab0fca041c0ac84b1151a48940e4803b025a0d3451f412d94aa062a08ec195063e))) (q (ReplayFast.packedGroup 6 0x1400c805b18f200f400980c9014a448c9d08a8d1346451c057806700620084038804f003e01a414982f709f62b5a034cc79007a032411b8ca2809f4494853804f02ed019e04b890d09d90176009801900be001202dc019000a004c42c9297005f013401682e48027006400280bd002600b402e800500b6148c0188521003e0064009802d005e0134010866917fe17fa02dc02f0032004c0168005017e268c09a86e300b60c6c0f5405b8032004c01680050dc60d6c02d405d864a02e202dc019002600b44c48194805f0064009802d000a02f44d1812b29e21b8c383808b00d1004e00280bd0032268c005802f232e004c3f981050e0e0b94001402f800a00640058c790c3235843fa821105ca04ac0264013800a02fc005853d003202f405c91b519fa032c4e79197020a0064002800b0fe6004c14d819504ea022c0014013801600643f981950116004a00cc005005e02f424c802f000a006402ac05d00e500be0028019006603247bc805d001629fc29f8f490fc2351200cc005005e3f4400c402f83b22ef200cc0050032314c01780550d92032401e818d0e7e1d0c0c24055800a0064629801f009a016c25880d90062016c0398005017e002c25880550d96041c010807105b6079a02dc031005e0064026800501922af401e801f004250d43348e4e805f001400480bd005e04f400280bd005e451c05280a30152002c0a1863904764a6479081831f1d00be8a38005014602f400480110032314c00f804d00161b143a18021052a35140618071005e016c56a83f505ed016e00280a5014602f44508067070221bc143402f9cb219042b881768033001400c84b7082a00fc31b8bbd01923de405480a5228e14940554019800a3f4400c8005005e1f243e387e11a8a078429a9330805f00640028bff001601340028a7f0a7e351403994751dce1f9439f8253005e431414c838114cd00be9128005023a3f2200cc00b009a001409d846f1122049c25885252742489455e8019265e016c017806f14fe14fc6a28213042e51d43f2810f0239016e2e687c5087206dc31c81cc8033001423784b10a4a2af4448813b1fa200643f084390c72351200cc0050962149455e922500160064017c261014100660028525024e04ec0058a7f0a7e3514a3a8ee71c3206540de83cf02e9001602d8a99094a031400580050be600643fa863d27ee0b2c05881a5281219640914019800a016c5218a99018a0b2c00585cd0f8a245c8cb87df268e03cca04801100323ffc09981230ae2116c0cc9281070e29c40178923073100be12481d116bd001602d8a99018a0b2c0058195010a00143fa919700120064797870d264e0234013807f005d00160ca863d1f2a0d6c0738315004204dc0028090810b38c400589170fea3e541ad91b5029647a202dc0c501a2036c04286c90a42145c02d8639032a039c09193390205021606d80d1018a18e40058f2101fe149413086d125361f2434e8a9d0b9e021408d808f2649046e09181b3044e0a740ef40858c7202140ca810395520d6c0fb40ff81b6034407f80fb0e8600c4162819a81ff031431c82cb01f61d0c368929b0a4e1a7407687ed264a048a07dd3d52345036e06880c50c720b2c0058137026605f401b9325011e039c54e91a30c0206543f080ed01be176400a81b301e61212068c0d1018a036c8d181950fca38c407f8a811f0a03ea07fc19506b62a846b080fb861a047a073c08b2649036e0628639059612640048019046a3cba068c0c50c720b2c00585f301d65364099812309424c9c01b9325261e305407985770afe1604790866106160ae2062c0b5199e3184904800b22361f84679405b80b603ca050c03d028608eca3a405780161fd421c81f105c9012e1c0804c808309f4281801c805f02844b78dde8017178c00580c5005e039c2db80411532139c4ea8133009600c2020c0c50bc6002c06d85e122de00bc020830101ce078427380c900ae007c047808d009e07fc0ca40578bc6031402f80db252e002c2f0916f005e01040108237004e040c001404189ce0134237801f00ae4a5c09685fe805f039c06285e10bc6036c8b7800b264e00bc00f804100af013402b843f04de0dea02bc0a103e5010699384e700ad00be06d80e70bc2178c8b7800b0b6e01040688031004213b480e802e8083036c993863301ce03142f085e322de002c2738027158207dc5218a99026201043f38179070e0b4c19940e7818a178c00584e7001e031c19c40c58bc2178c06d800b0b6e1fa43f580c5001e031c073801f001e45bc27391a3253603ec3a694ef264e1a0c54082d109dd03ee8d18cc90235039e28484ff16fd031606d87e90016031407382372346139c7e9813081cf036c3f480c50c72037667f91a2818b036c31c87e90bc2178c8b7800b0b6e00f494b9331224603740e2801f046e031402640dd89ce00c48b484e109d9036e00584e70bc616dc06d8c6101f6268c0168c79018e2a349d08859014e008c0268135149600fc0b6804b087e037400f90c701a2082206dc7e90911025e00f825b09fa2dfa025c4ed199203b406d82f68017002c050800b016e1fa4025808987ee301a025c00b04da0132005c5e30016012c04480ff015e002c025808901fe178c3f48f1101ce025a07fc5e3018e17842dd812b024e22840db90210532) (q (ReplayFast.packedGroup 6 0x6c00692d70595046e0bd80f10382046c8ea819d02b64b5c8bb8122823705ec078806100ce4b5c47f806500462624092411786922b5a08ac003031903d638180f4822702e406e410f80f2039a068c0d101cd04362a3874901cd0426762802081032d3c0848080821703149ac40858e9a24b404240e9818a03a41e7911c81032d3c533810b010100c610380308217074c14b410983a20a5a040c08101f1036e06d8170820f036c07341038f261754a549087029203ca080c70301cd03e6046804c81df05ec0744081852e040407c8b190032009c06c80750102018c5a780ef165e05fc0cb80210cde040c5a584f121a61ef445d8b4d124a41b43af947a820725dc0818acb291203b2081c0b900c904065a78b4901b201d404089770b16175427d85f511d2230414b80ef165e05fc0e58acb00ca033405c9405169503e607c829681ff01d4040817b018a019207cc977169e03bc597957702fe01d404082f100ca02d401140f3838203640ce40ef811a00845a781d30f2e559c077876512ee16640bd832d169e001401280f301d22c041b08019033a0d6c880815d1632497c27380dd016a030c01140f3804a2d3c2c682a916ae03cc87791f70b7653e40c540ef969e55dc5a68b4f004203bc5ab83df01d903ce0bd9103036e03140e340ef969e074c0e88a6702f603a4abd40ed800a0092074c3cf01d103ae06c80dc81d303140de40e783b61b5c0d840e58072137a043c109010d038e08482048183042406040e182120402007c137001d037e099800e81bb04d400740db82a2003a039c073001d01a6034800e81b3064c00740bf817e003a06bc523001d034628e800e819704a400740c98256003a041c083001d031e077800e818b03ac007407780ee003a061c0e5001d02f6074800e817303b400740b581be003a059c0bd001d01d603a800e8103020400740b181c6003a057c0e1001d02b605780168157001408940a9802226aa052c49f02c902860a9804c80530434014409f800a10ba04ec0052929026e002813e812f175417d4095800a106a048c005224d023e00286ce811b0014167408b800a1b4a044c0051399021e2188094803f11cc00f408588d6007a03fc46d003d01f628c801e80f31a0c00f4073811e007a038c67d003d01a603c801e80cf01f400f4061810e007a02bc597003d01561c7804c808f1c6c1ed403187b6230a00cc08b001d00560e381a280270a44000400b943a04c40074005802600540058c61046a00540058c61000a003c00c81f100e1006600a800b00265564630400b8016029c00980052141002e00980150602001463c800b018e0304030847f10ca0c3a005c015166a00640098005001609e401887c506b900c60fe8019802a004c3f7800b0fe61f248d882a4802b004c00a8089008e1a7c12780b100124f546b88019002a0b2c009800500161f8402a898f0c7207dc0c0823b006215d429c86c902c60c5a02ac0b5013d00c60588009131e07dc116823b0061011e00a92090c7208d40094043947209b412a8dca805f1cfc0c64019802a004c9939209199e02d431682cb000a002cac8911b001211a421c4015802600143ac801300aa01ca009c013005e005400980051fa2062200ac0132412001400780692b21004e00c80470086004c002800b0f8a05143fa86c303ea005413081e10c720fac2f8804d05ca09fc0bd859b0b0610943ae81d4808f015c021801325360134023896c80af015c00cc019002607f202bc00b00862a6402b80ad232e1fd49028013000a045c03f80fd01ae0aaa02bc043000a0272021c019002601340028085008608ec02b89390781015e042804d02a6011e002811480870784026814320e63e6480285fb00ad006600280191ed200640098005001e002c021929b0fe6465c0568d54808700640098005001e002c0a28d5504521fc200cd1a3196e4cc401e943103c200140f88cb7018e12c425b86c30282019c303801f003211ba009c047000a02340638f69011a011c021804d0016054c009831d0fe90236021804d005a0adc14d401393461f1c3e480130bfe1724030886502ce007a042c0051ed101fe630800b1532245c3fa8005049a183413f8e312515011e00580431532001400780470fea465c034c0ad1a85011e0218c61009a0c941724043800a003c3648043031a1cfc3a1807324122764640806e80871b14364804d000a003c00581e1008601a40a1829b155235841c58009008e139c3a18f2111ba100c6aa82511902465c13d89690fe2008400e81bf0ebe07e2023cd61000a011a034c0430d920014034874300fe011c8b78e3104fd011e026800f08de0b641368331008d01fe3648073800a031a034c6c9000a031c0f0800b00d21d4c0218073000a003c00580fb2346355410580ad232e33d2039c005001e01c616a802680870784362800b0e7e3344021933101b901a630387770359019e06c804c80871afc39f8679008501766ba843d088635ca02dcecd1d8e10fc6bb40318c721a7c94d80b30e6a03e200cc6330a6a07da009c63302162b02002c0050032016c63c80310256013417283230025013e45082988027001400c805b006204ac026805d18f200f40098b350016070c172823b28ea1f7ca39804f0f8a07f2027c0130062001405b85250a3a026c00f802104fa0a7c4d08b5e8063) (ReplayFast.packedGroup 6 0x162c63f807b083223a447588ed113a23047fd88bf11b6134401784970d56019c02b817b114206f4040819f072601a401290cb00421d7c9a690d916860f241468b1480d31eec1c1825906f1019e0e5801080af000404f402f802a31fc47688b90b1613ac05b812300c600640ac90ae8057162c06f80b700ad005608380ea8023000400e802b00220a7c00a827d0baa021c05b80210b1a4f4c47488eb118222fc7b583f3005e015c06c807f01ba105c517402f810e032407c402b805e00540f6806702f602e4022804301fe06ea00ac1950002007414c858f00ce088c13e801509ce034408391e1053e23a423c807b0832224c4608ffb09a21b6404581bf01d20084049854906110056000801d0532163c04380b703da09f4033802b00ae0a7c05c804500863d8401980910029015e63f88ed117223ac45f88e9118213ec2ea847900f645ec24b80cd0db21aac06e9231021900ae000801d0532163c13e85d500ce088c034829f27a623b446d8021005602147a6805705bd0216000801d00d209f414c858f053e4f4c2ea806704460214015802480d3021c0f680b9008a03947b0803300d2246a042c00100ce088c3cb827d003a175404380b7053e004423c93d323de518c47488eb0cc6230445f8493092e0fcc3e98171023a0212045cfeb0101021e000827d000a009400e8087020e4f9c04040878002007413e800f01be002400884fb017203640ca407b86a65012033c021005e02040c3805d037e042c184801d000209f42ea85ab002213ec05c81b70b96139c072405d800200bc46194db01160074024803d002202b2022c0d1022500460008010808702e403d401794c24ee453d401184fa13ac14f400980020014021840513f6005a003c0070011000602e8011013201140438171012a03540338001005a04b40e4816929e212fc51d92090d622efa02ec0ed00020b6400e850917be23ac7f9808101da026400082d9003a175c022801107121eec07c87db01361aac12c84bf00ba3aca04dc0370066101204cc2dd0001021e043802705aa0002043c001051608f400280250cc60044000835b06aa062c010876b0f56249c4788087021e2f7c00e838d035d021e0108005004a198c043838d04460074a80811f000102561458000812303d40734085810a039a047c0db01cd02360b780e68117081c0734045808a039a044c71b0155021e38d830280f703dc0734079935a039a038c71b011501be8dd80e680c350fc0734055903e039a026c74301cd012639e80e6807b1cd4073402d80c20a2a00dc1191bcd004e1ad82988013002407040118002004425484ad0026006c320828a8037004400d806f005a00f40478048807b0014012802d00aa004400d863905be00f43a1809b013a2eda01ec04d002212a400d806f04f600042438d55234604ec640874112d100b600883f70022006c60387430155004e0088005004a006c082898f031605ac603869f0e8602446da876b0041004600d8c6101f2556407c801b000a290c012806f09ce000404080a500f2039c0af80450e7a41f426185df05163184180808d000a009454c8241059600b4528803d0022091c043822d12e60e4c16c88a1002500f612780230bfa01ec992402d98c205540a38d67070e2e540e98b5e80370004258801b014e340c0608105007a00b200dc4b10036013403880a0803712c4180801a80f31adc0974071953212ac00082dd04aa09bc0738ec902be110465b874504d101be07c8071006e01ba038c16b1a064f54630406f803602ac00081c9051605ec03780fb148501be3a191091531006e00080c129e2006a000c00500010126069806e8003000406b808d0605004e04087bb003a0684a5092a8801700dc01140018026000402284bf0d8e002c00793d50091016e02980b5066a008a017c34903cd000602d8001002601e40388a89005e0452009c00b0129000602d800b0002025407c9327005e0532000c05b016602fc000804501120374993802f134634e408a89d100250226a7880f88003039c00280250d6e016c04c838f000218b40449290813304a4073405b8016016c04ac0e705b6097a02dc0b30016011404c805b29e2011400580b30132016c05f8095011a01dc0098f610046078c547896a80b7013412a805a81334cbc38b8748812b00140128027012a015415f8308812b04f4041c08d0005002e04180af0016026407c94f1015656440eb80131d7d020e005808d01f2020c09c8013004d020e04c80df0026000c09e401380320652005c0130016031407c80770106037c00280c501663d84910802303c60784a1983208027001404c80e701560f6c0598135011a3d6400980951a89002e01380c50132001409c80bb03221d3c0c6813d2662002a05dc701239a0f3c9b49271021a523c34f8515110202ec54b413d8e9e3afc0c6413985ae039a03fc1c101b201fa04cc139011e4c9c07c408f8c5a00bc047809b013104e609c813d005a08f4082413d847204e609c8ac1022b00b41728114827304e425f413b8136468a09bc42b017a137a09ac7a30e9a039a099d101004504c60bd828a825b07b40e9899481a7034c904401b80360024008828b02d20722095c05301c104a6283801c80fb01f4073405d814e030202dc17100ba016a093d4431e6e2a6208fc50d003904760398002801b)))) (q (q (ReplayFast.packedGroup 5 0x3c5d28001001e17ac5bf8995002e007c5c5847900564d640408b3b1fd61e644a08943128a22e444b88c5002a139c0838029225500be02880108053041c040801126b2265400f8b8b043a012c20c84e716761e640d589950bd6018c06480ff14e605cc2c9915f116a42bc01483e319a9005600093591676265400f8b8b16fe004406e80ff14e605cc00a937d0832164c45a83e31a3d00560088015006900ae0008011132a007c5c5821d16fe2c3400280250f6e4f0400a921e803f034402280df006613a401581b70b9604da00bc117001f000400b82f70002005c0078286802b041c03980dc801f00040078017003e2dec5c3817b002a06f404083930f8200bc0858c1b160d00be0008017001e05ec0408987002206ec07f804a801f000400b801f16f62e1c4c38011019a00bc05a80c501862c1c1d286e9021224fc4a1894511a22314478828702f600e4007871101e613c43c6400f800205ec9a18b7d2556161408380d901e6003c0a4803b0a8a008c1f98155011e043c1194039800205ec4c38011010200e43888b7d069e00841078a48807303cca698020805f000400b81dc803f000400b801f01720bda00fc0d1002e037c06e8033003d00ae2748064803f00044c3828705ee01d40b4401780221754015801701a2007c06e81cb032a2b7c00a801909f6009ca5d8020803f00ac008952f002200ac00b80c701a206540cd937b003e31fc4748ffb005d007e00080bd016200e406c81c100fe003c00f803f0266388a017c0210022185c07640178056005c00881cb15a500ae00b85d5002200ac0629359010200bc5c98057166e1f0427d858b1e9500be0628f6101a2011408080df0066523c82b402b802200bc01580d1017201147b0803300ce31fc47481d11ff601ec0bd88a100ea06f42e581690726138403489a880f727244ac8a6120ae0e94034c6d90211019e05c80d10022039400a85cb090642a44e8402b805e005c4c58b930056015c05180c300ce29bc0bd80f300761c440118b8902aa2924081802080cf07440084057802200544df402b802e2c245c984fb005500be00b85d5005e02e45848b930102015c27d81e880af0044083800f01b226fa017c01701be03445c980df01a22c24273802b8baa07a40404017802e033401580df020e31fc4748ffb005e00440408021269a2722015c011002e033401580c900a100ae275802b01ba05840398082802f00bc275801100f6041c0e88195002e03141f18e0a805f13ac2ea802f019a01ec08380d9001e02dc02b85f50b1a008202bc07b09d6175447488eb118222fc85c8f6b082e0fcc03f402f89d611e42ea8011002a) (q (ReplayFast.packedGroup 4 0x236ca618a49061209dc0e780128017000c0e48003001604c4008400b879e000c0d381a5000200340ab80f92b2202a40054011879e06e2007c1c900070004008800f005e000c00a80550042009415794890bae2b440ca858d00c6036400c8c7f09f6009c476866f117240c48f740158002000c017800f00220014012819505ee036400c8097004e0084163866f055e522456284fb00c20442001c0110102000c1c180ec8007005c00a800f0006230c017833b0912023200bc015001e000c46181a9005d0056000800f0006230c017801101b20064077802725e60b1c74f802100da2c1c5868aff04422a9a001c0010102003c021802f0be2004402a80250706005440483cf101e000c1658017024a032c02980b5036600dc03c8127004614f42e785e5003e03649d787110b321044601401f805e005c040800f00aa00440128383002a0f341e7880f000606a40924017805e02040078055002200941c18015079a0f3c40780030596037c026830118c2005c0b481a8802f01d40d4400380024ac401980031ec2006403b806b24420a0a00ac001010200440078055004a0e0c0178015256200cc2a1812103ca4e7c147896a802b00bc00782cb002a00dc02d8542802b3184904869f007a4e34074824c801f003c08b800f002a00440629588802b) (ReplayFast.packedGroup 3 0x6fc3c98101001a002403e827d003a31fc47688db0baa162c007808101fa23ec1548f8b21a2009a006c001000a0104001400b8f820202004c0030002055c004400580060b340028015161900160018015000e0014164800b0322006c001400b80020724145817b01e24b5c019803b035e212c0ce80fd01c60702003c0210002002c0078081002605ec006800300220f34037803129b6230c0de8fe3004a0124003812b25ae0e0c607401583a6000a008c00d000600140e9800b0102004c006800300b22c340088a4880270a2c001401186b609da006c005004a000402e8223004200742c6827d0006002c02091e111da))) (q (ReplayFast.packedGroup 2 0x22dc85c819f019a013a004c005000e0024184829d0002001c00281bf00220a7c374827d0006033c2af801c8013000400281ed001e0dcc0c38011001a0024001801d01c600b4009889b023607040ce8b5f149205240da40118102000400280110612003413e801d0baa001c0f481be802300840008007000a) (q (ReplayFast.packedGroup 1 0x1602380038002001413e8007037e000c008829f0012088c3cc8479001a17ac00e83490baa079c00580811fd60eb449f8943039e23ec46285590aba) (ReplayFast.packedGroup 0 0xed0fa2001c00280030002017a001c0890005001e00080710005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38000 : (runProg 6 (evenMask 217) (s38000,get4 s38000 0) p38000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h64 h78 h88 h92 h93 h94 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3236 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z954,(R (R Z4758 u14 14) u78 78),Z954,Z954⟩,⟨Z1770,Z5339,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z7073 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z178,Z3501,Z178,Z178⟩,⟨(R u24 Z1151 24),Z4927,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z1930 109),(R (R Z5746 u93 93) u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,(R Z7485 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z349,Z3793,Z349,Z349⟩,⟨Z1307,(R (R (R Z5104 u14 14) u78 78) u93 93),Z1307,Z1307⟩,⟨Z2063,Z6384,Z2063,Z2063⟩,⟨Z2822,(R Z7776 u94 94),Z2822,Z2822⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4152 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u22 Z1521 22),(R (R Z5168 u14 14) u78 78),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2240 107),(R Z6849 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3294,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z996 24),Z4786,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1807,Z5381,Z1807,Z1807⟩,⟨(R u49 Z2525 49),Z7198,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3593,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1185,(R Z4991 u93 93),Z1185,Z1185⟩,⟨Z1975,Z5792,Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z7545 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3860,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1342,(R (R Z5120 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2088,(R Z6578 u94 94),Z2088,Z2088⟩,⟨(R u24 Z2844 24),(R (R Z7796 u64 64) u94 94),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4179 u14 14) u78 78) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1579,(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),Z1579,Z1579⟩,⟨(R u45 Z2299 45),(R Z6908 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,Z4868,Z1042,Z1042⟩,⟨Z1853,(R Z5532 u93 93),Z1853,Z1853⟩,⟨Z2574,Z7398,Z2574,Z2574⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3680,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u24 (R u22 Z1203 22) 24),(R Z5050 u112 112),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z1993,Z5972,Z1993,Z1993⟩,⟨Z2763,Z7608,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z443 65),Z3883,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u92 Z1393 92),(R (R Z5136 u14 14) u78 78),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2175,(R Z6712 u64 64),Z2175,Z2175⟩,⟨Z2878,(R Z7848 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z782 16),(R Z4426 u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1605,(R Z5205 u124 124),Z1605,Z1605⟩,⟨(R u109 Z2321 109),(R Z6958 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨Z139,Z3432,Z139,Z139⟩,⟨(R u22 Z1103 22),(R (R Z4907 u14 14) u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1879,Z5608,Z1879,Z1879⟩,⟨Z2626,(R Z7455 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z329,Z3733,Z329,Z329⟩,⟨(R u24 Z1219 24),(R (R Z5074 u14 14) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2046,(R Z6098 u64 64),Z2046,Z2046⟩,⟨Z2797,(R Z7699 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z505,(R (R Z4122 u14 14) u78 78),Z505,Z505⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R (R Z5152 u14 14) u78 78) u112 112),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u43 Z2214 43),Z6788,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2947⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4724 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z5267 u93 93),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u109 Z2361 109),(R Z7005 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3241,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z968,(R (R Z4762 u14 14) u78 78),Z968,Z968⟩,⟨Z1775,Z5348,Z1775,Z1775⟩,⟨(R u113 Z2513 113),(R Z7137 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z183,Z3547,Z183,Z183⟩,⟨(R u24 Z1155 24),Z4936,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1944,(R Z5756 u112 112),Z1944,Z1944⟩,⟨Z2677,Z7493,Z2677,Z2677⟩⟩,⟨⟨Z353,Z3803,Z353,Z353⟩,⟨Z1315,(R (R Z5108 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2067,(R Z6416 u94 94),Z2067,Z2067⟩,⟨Z2831,(R (R Z7781 u64 64) u94 94),Z2831,Z2831⟩⟩,⟨⟨Z565,(R (R Z4160 u14 14) u78 78),Z565,Z565⟩,⟨(R u22 Z1528 22),(R (R Z5172 u14 14) u78 78),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 Z2246 43),(R (R Z6855 u64 64) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3312 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1008 24),Z4795,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u107 Z1827 107),Z5393,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),Z7213,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1189,(R (R Z5007 u93 93) u112 112),Z1189,Z1189⟩,⟨Z1981,Z5803,Z1981,Z1981⟩,⟨(R u113 Z2726 113),Z7580,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z386,Z3864,Z386,Z386⟩,⟨Z1353,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1353,Z1353⟩,⟨(R Z2097 u112 112),(R Z6587 u94 94),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2852,(R Z7832 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4186 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1583,(R (R Z5188 u14 14) u78 78),Z1583,Z1583⟩,⟨(R u45 Z2307 45),Z6935,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1089 u86 86) u93 93),Z4875,(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z1861,Z5542,Z1861,Z1861⟩,⟨(R u49 Z2588 49),(R Z7414 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3690,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u24 Z1207 24),(R (R Z5061 u14 14) u78 78),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2002,(R Z6028 u64 64),Z2002,Z2002⟩,⟨Z2774,Z7614,Z2774,Z2774⟩⟩,⟨⟨Z459,(R (R Z3978 u14 14) u78 78),Z459,Z459⟩,⟨Z1412,(R (R (R Z5140 u14 14) u78 78) u93 93),Z1412,Z1412⟩,⟨Z2179,(R Z6722 u94 94),Z2179,Z2179⟩,(R Z2889 u88 88)⟩,⟨⟨(R u16 Z786 16),(R Z4518 u93 93),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1615,(R Z5224 u93 93),Z1615,Z1615⟩,⟨(R u109 Z2325 109),Z6964,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨Z160,Z3460,Z160,Z160⟩,⟨(R u24 (R u22 Z1107 22) 24),(R (R Z4911 u14 14) u78 78),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z1883,Z5625,Z1883,Z1883⟩,⟨Z2645,(R Z7459 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,⟨Z1254,(R (R Z5078 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2050,Z6296,Z2050,Z2050⟩,⟨Z2807,(R (R Z7704 u64 64) u94 94),Z2807,Z2807⟩⟩,⟨⟨Z509,(R (R Z4128 u14 14) u78 78),Z509,Z509⟩,⟨Z1467,(R (R Z5156 u14 14) u78 78),Z1467,Z1467⟩,⟨(R u107 Z2226 107),(R Z6797 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2958⟩,⟨⟨Z883,(R Z4740 u93 93),Z883,Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5276,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7016,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3252,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,(R (R Z4766 u14 14) u78 78),Z984,Z984⟩,⟨Z1780,Z5362,Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R Z7142 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z187,Z3570,Z187,Z187⟩,⟨Z1160,Z4944,Z1160,Z1160⟩,⟨Z1964,(R Z5769 u112 112),Z1964,Z1964⟩,⟨Z2681,(R Z7521 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3824,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1325,(R (R (R Z5112 u14 14) u78 78) u124 124),Z1325,Z1325⟩,⟨Z2074,Z6442,Z2074,Z2074⟩,⟨Z2835,(R (R Z7786 u64 64) u94 94),Z2835,Z2835⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4168 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u22 Z1537 22),(R (R Z5176 u14 14) u78 78),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u43 Z2250 43),Z6870,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3002 43)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3316 u112 112) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1023 92),Z4816,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1837,(R Z5411 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R Z7239 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1193,(R Z5026 u124 124),Z1193,Z1193⟩,⟨Z1985,(R Z5828 u112 112),Z1985,Z1985⟩,⟨(R u22 Z2743 22),(R Z7598 u94 94),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R Z402 u88 88),Z3874,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1381 u28 28),(R (R Z5128 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6597 u64 64) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),Z7837,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z750,(R Z4244 u124 124),Z750,Z750⟩,⟨Z1587,(R (R Z5192 u14 14) u78 78),Z1587,Z1587⟩,⟨(R u45 Z2312 45),Z6941,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3382,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1094 u93 93),(R Z4884 u112 112),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1867,(R Z5567 u112 112),Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z7419,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z3708,Z314,Z314⟩,⟨(R u24 Z1211 24),(R (R Z5065 u14 14) u78 78),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2017,Z6050,Z2017,Z2017⟩,⟨(R Z2783 u86 86),(R Z7622 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z479,Z4020,Z479,Z479⟩,⟨(R u92 Z1444 92),(R (R (R Z5144 u14 14) u78 78) u93 93),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2203,(R Z6730 u64 64),Z2203,Z2203⟩,(R u49 Z2902 49)⟩,⟨⟨(R u16 Z796 16),(R (R Z4544 u93 93) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1619 u93 93),Z5239,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨Z2329,Z6968,Z2329,Z2329⟩,Z3158⟩⟩,⟨⟨⟨Z166,Z3467,Z166,Z166⟩,⟨(R u24 (R u22 Z1111 22) 24),(R (R Z4915 u14 14) u78 78),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z1887,(R Z5662 u93 93),Z1887,Z1887⟩,⟨Z2649,Z7470,Z2649,Z2649⟩⟩,⟨⟨Z340,Z3762,Z340,Z340⟩,⟨Z1283,(R (R Z5082 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2054,(R Z6316 u94 94),Z2054,Z2054⟩,⟨Z2812,Z7727,Z2812,Z2812⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4140 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1480,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1480,Z1480⟩,⟨(R u107 Z2230 107),Z6810,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2965⟩,⟨⟨Z924,(R Z4748 u124 124),Z924,Z924⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5303 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7023,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3261,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R Z4779 u112 112),Z989,Z989⟩,⟨(R u43 Z1789 43),Z5373,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),Z7167,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z192,Z3578,Z192,Z192⟩,⟨Z1164,Z4966,Z1164,Z1164⟩,⟨Z1969,(R Z5779 u112 112),Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R Z7534 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z3848,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u92 Z1335 92),(R (R (R Z5116 u14 14) u78 78) u93 93),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2081,(R Z6570 u94 94),Z2081,Z2081⟩,⟨Z2839,(R Z7791 u94 94),Z2839,Z2839⟩⟩,⟨⟨(R u92 Z607 92),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1575,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1575,Z1575⟩,⟨(R u107 Z2272 107),Z6895,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1030 92),(R Z4838 u93 93),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1843,(R Z5516 u112 112),Z1843,Z1843⟩,⟨(R u113 Z2555 113),(R Z7261 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3654,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1197 u88 88),(R Z5044 u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1989,(R Z5843 u112 112),Z1989,Z1989⟩,⟨(R u22 Z2750 22),(R Z7602 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1385 u28 28),(R (R Z5132 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6616,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2871,Z7843,Z2871,Z2871⟩⟩,⟨⟨(R Z773 u80 80),Z4274,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,Z5198,Z1591,Z1591⟩,⟨(R u109 Z2316 109),(R Z6950 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3390,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u22 Z1099 22) 24),(R Z4898 u124 124),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z1875,(R Z5587 u93 93),Z1875,Z1875⟩,⟨(R u113 Z2613 113),Z7442,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z323,Z3716,Z323,Z323⟩,⟨(R u24 (R u22 Z1215 22) 24),(R (R Z5069 u14 14) u78 78),(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨Z2032,(R Z6068 u94 94),Z2032,Z2032⟩,⟨Z2787,(R Z7629 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z495,(R (R Z4050 u14 14) u78 78),Z495,Z495⟩,⟨(R u92 Z1451 92),(R (R Z5148 u14 14) u78 78),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u43 Z2210 43),Z6779,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4640 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1623,(R Z5253 u112 112),Z1623,Z1623⟩,⟨(R u45 Z2334 45),(R Z7001 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z174,Z3495,Z174,Z174⟩,⟨(R u22 Z1115 22),(R (R Z4919 u14 14) u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u45 Z1892 45),(R Z5701 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2661,(R Z7478 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z344,Z3769,Z344,Z344⟩,⟨(R Z1302 u93 93),(R (R Z5086 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2059,Z6336,Z2059,Z2059⟩,⟨Z2818,(R Z7772 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4148 u14 14) u78 78) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1490,(R (R Z5164 u14 14) u78 78),Z1490,Z1490⟩,⟨(R u107 Z2235 107),Z6814,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2982⟩,⟨⟨Z933,(R (R Z4754 u14 14) u78 78),Z933,Z933⟩,⟨Z1755,Z5328,Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z7032,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3237,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z957,(R (R Z4759 u14 14) u78 78),Z957,Z957⟩,⟨Z1771,Z5342,Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R Z7086 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z179,Z3505,Z179,Z179⟩,⟨(R u24 Z1152 24),(R Z4932 u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z1931 109),Z5753,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2673,(R Z7488 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z350,Z3794,Z350,Z350⟩,⟨Z1312,(R (R Z5105 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2064,(R Z6400 u64 64),Z2064,Z2064⟩,⟨Z2823,(R Z7777 u94 94),Z2823,Z2823⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4154 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1523,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1523,Z1523⟩,⟨(R u107 Z2241 107),(R Z6850 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3299,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z4789,Z999,Z999⟩,⟨(R u107 Z1815 107),(R Z5385 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),Z7200,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,(R Z4999 u124 124),Z1186,Z1186⟩,⟨Z1976,Z5796,Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z7561,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3861,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u92 Z1347 92),(R (R Z5121 u14 14) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2091,(R Z6582 u94 94),Z2091,Z2091⟩,⟨Z2846,Z7803,Z2846,Z2846⟩⟩,⟨⟨(R u45 Z637 45),(R (R (R Z4180 u14 14) u78 78) u124 124),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1580,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1580,Z1580⟩,⟨(R u45 Z2300 45),Z6913,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1044 22),(R Z4871 u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1856,(R (R Z5537 u93 93) u112 112),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z7402 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3683,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 (R u22 Z1204 22) 24),(R (R Z5057 u14 14) u78 78),(R u24 (R u22 Z1204 22) 24),(R u24 (R u22 Z1204 22) 24)⟩,⟨Z1994,Z5976,Z1994,Z1994⟩,⟨Z2768,(R Z7611 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1394 92),(R (R Z5137 u14 14) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2176,Z6713,Z2176,Z2176⟩,⟨Z2880,(R Z7850 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z783 16),Z4448,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1606,Z5207,Z1606,Z1606⟩,⟨(R u109 Z2322 109),Z6960,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨Z141,Z3434,Z141,Z141⟩,⟨(R u22 Z1104 22),(R (R Z4908 u14 14) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1880,Z5617,Z1880,Z1880⟩,⟨Z2628,(R Z7456 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z330,Z3735,Z330,Z330⟩,⟨(R u24 Z1220 24),(R (R Z5075 u14 14) u78 78),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2047,(R Z6134 u94 94),Z2047,Z2047⟩,⟨Z2801,(R Z7700 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4123 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u92 Z1463 92) u124 124),(R (R Z5153 u14 14) u78 78),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u43 Z2222 43),Z6789,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2949⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4733 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u24 (R u16 Z1639 16) 24),Z5270,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u109 Z2363 109),(R Z7006 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3242,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R (R (R Z4763 u14 14) u78 78) u112 112),Z969,Z969⟩,⟨Z1777,(R Z5349 u124 124),Z1777,Z1777⟩,⟨(R u113 Z2514 113),(R Z7139 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z184,Z3550,Z184,Z184⟩,⟨(R u24 Z1156 24),Z4938,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1949,Z5757,Z1949,Z1949⟩,⟨(R Z2678 u124 124),(R Z7500 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z354,Z3818,Z354,Z354⟩,⟨Z1316,(R (R Z5109 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2068,Z6420,Z2068,Z2068⟩,⟨Z2832,(R Z7782 u94 94),Z2832,Z2832⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4162 u14 14) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u22 Z1530 22),(R (R (R Z5173 u14 14) u78 78) u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u43 Z2247 43),(R Z6862 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3313 u112 112) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1017 92),Z4798,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u107 Z1828 107),Z5399,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R Z7218 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1190,(R Z5016 u112 112),Z1190,Z1190⟩,⟨Z1982,(R Z5807 u112 112),Z1982,Z1982⟩,⟨Z2734,Z7584,Z2734,Z2734⟩⟩,⟨⟨Z392,Z3866,Z392,Z392⟩,⟨(R Z1358 u94 94),(R (R Z5125 u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2099 u112 112),(R Z6588 u94 94),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u24 Z2853 24),Z7833,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z724,(R (R Z4188 u14 14) u78 78),Z724,Z724⟩,⟨Z1584,(R (R Z5189 u14 14) u78 78),Z1584,Z1584⟩,⟨(R u45 Z2308 45),(R Z6937 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3372,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1090 u86 86) u93 93),Z4876,(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z1862,Z5545,Z1862,Z1862⟩,⟨(R u49 Z2591 49),Z7415,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3694,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u24 Z1208 24),(R (R (R Z5062 u14 14) u78 78) u93 93),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2006,Z6034,Z2006,Z2006⟩,⟨Z2777,(R Z7617 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z469,(R (R Z3980 u14 14) u78 78),Z469,Z469⟩,⟨(R u92 Z1440 92),(R (R (R Z5141 u14 14) u78 78) u93 93),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2199,Z6725,Z2199,Z2199⟩,(R Z2890 u88 88)⟩,⟨⟨(R u16 Z787 16),(R Z4520 u93 93),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1616,Z5225,Z1616,Z1616⟩,⟨(R u109 Z2326 109),Z6965,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z161,Z3462,Z161,Z161⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (R Z4912 u14 14) u78 78),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1884,(R Z5647 u124 124),Z1884,Z1884⟩,⟨Z2646,(R (R Z7460 u64 64) u94 94),Z2646,Z2646⟩⟩,⟨⟨Z334,Z3759,Z334,Z334⟩,⟨Z1255,(R (R Z5079 u14 14) u78 78),Z1255,Z1255⟩,⟨Z2051,Z6298,Z2051,Z2051⟩,⟨Z2809,Z7708,Z2809,Z2809⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4134 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1468,(R (R Z5157 u14 14) u78 78),Z1468,Z1468⟩,⟨(R u107 Z2227 107),Z6798,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2959⟩,⟨⟨(R u22 Z894 22),Z4741,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5281,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7018,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3255,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R (R Z4767 u14 14) u78 78),Z985,Z985⟩,⟨Z1781,(R Z5363 u93 93),Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z188,Z3572,Z188,Z188⟩,⟨Z1161,Z4945,Z1161,Z1161⟩,⟨Z1965,Z5770,Z1965,Z1965⟩,⟨(R u49 Z2682 49),(R Z7531 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3825,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1326,(R (R Z5113 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2076,(R Z6498 u94 94),Z2076,Z2076⟩,⟨Z2836,(R Z7787 u94 94),Z2836,Z2836⟩⟩,⟨⟨(R u92 Z594 92),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1572,(R (R Z5177 u14 14) u78 78),Z1572,Z1572⟩,⟨(R u43 Z2251 43),(R Z6883 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1024 92),Z4826,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1838,(R Z5412 u124 124),Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z7240,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1194,Z5028,Z1194,Z1194⟩,⟨Z1986,(R (R Z5829 u112 112) u124 124),Z1986,Z1986⟩,⟨Z2746,(R Z7599 u94 94),Z2746,Z2746⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3875,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1382 u28 28),(R (R Z5129 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6598 u64 64) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2867,(R Z7839 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z764,Z4246,Z764,Z764⟩,⟨Z1588,Z5194,Z1588,Z1588⟩,⟨(R u109 Z2313 109),Z6942,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3384,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u22 Z1096 22) 24),Z4885,(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z1869,(R Z5577 u112 112),Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z7420,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z317,Z3710,Z317,Z317⟩,⟨(R u24 (R u22 Z1212 22) 24),(R (R Z5066 u14 14) u78 78),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z2018,Z6052,Z2018,Z2018⟩,⟨(R Z2784 u86 86),Z7623,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4040 u124 124),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u92 Z1445 92),(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2204,(R Z6739 u94 94),Z2204,Z2204⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z797 16),Z4562,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1620 u93 93),(R Z5247 u93 93),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 Z2330 45),Z6969,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3176⟩⟩,⟨⟨⟨Z167,Z3471,Z167,Z167⟩,⟨(R u22 Z1112 22),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1888,Z5666,Z1888,Z1888⟩,⟨Z2650,Z7472,Z2650,Z2650⟩⟩,⟨⟨Z341,Z3763,Z341,Z341⟩,⟨Z1284,(R (R (R Z5083 u14 14) u78 78) u112 112),Z1284,Z1284⟩,⟨Z2055,Z6320,Z2055,Z2055⟩,⟨Z2815,(R Z7769 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4142 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1487,(R (R Z5161 u14 14) u78 78),Z1487,Z1487⟩,⟨(R u107 Z2232 107),Z6811,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2971⟩,⟨⟨(R Z930 u86 86),Z4749,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1731,(R Z5305 u112 112),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7026 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3262,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z990 24),Z4780,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u43 Z1792 43),Z5376,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2522,Z7189,Z2522,Z2522⟩⟩,⟨⟨Z193,Z3579,Z193,Z193⟩,⟨Z1165,Z4967,Z1165,Z1165⟩,⟨Z1970,(R Z5782 u112 112),Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R Z7535 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3854,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u92 Z1336 92),(R (R Z5117 u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2082,(R Z6572 u94 94),Z2082,Z2082⟩,⟨Z2840,(R Z7792 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4174 u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1576,(R (R Z5181 u14 14) u78 78),Z1576,Z1576⟩,⟨(R u107 Z2277 107),Z6898,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,(R (R Z4854 u93 93) u112 112),Z1031,Z1031⟩,⟨Z1847,(R Z5521 u93 93),Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z7263 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3656,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1198 u88 88),(R Z5047 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1990,(R Z5846 u112 112),Z1990,Z1990⟩,⟨(R u22 Z2752 22),(R Z7603 u94 94),(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨Z429,Z3880,Z429,Z429⟩,⟨(R u92 Z1387 92),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6649 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2872,Z7844,Z2872,Z2872⟩⟩,⟨⟨(R Z774 u80 80),Z4421,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1592,Z5199,Z1592,Z1592⟩,⟨(R u109 Z2317 109),Z6954,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3405,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1100 22),Z4903,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1876,Z5590,Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z7443 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z324,Z3718,Z324,Z324⟩,⟨(R u24 (R u22 Z1216 22) 24),(R (R (R Z5070 u14 14) u78 78) u124 124),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨Z2038,Z6074,Z2038,Z2038⟩,⟨Z2790,(R Z7631 u64 64),Z2790,Z2790⟩⟩,⟨⟨Z499,(R (R Z4051 u14 14) u78 78),Z499,Z499⟩,⟨(R u92 Z1453 92),(R (R Z5149 u14 14) u78 78),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2211 43),Z6780,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4684 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1624 u93 93),Z5257,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 Z2335 45),(R Z7002 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z175,Z3496,Z175,Z175⟩,⟨Z1148,(R (R Z4920 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u109 Z1918 109),(R Z5711 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,Z7479,Z2664,Z2664⟩⟩,⟨⟨Z345,Z3773,Z345,Z345⟩,⟨Z1304,(R (R Z5087 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2060,(R Z6345 u64 64),Z2060,Z2060⟩,⟨Z2819,(R Z7773 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4149 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1491,(R (R Z5165 u14 14) u78 78),Z1491,Z1491⟩,⟨(R u107 Z2237 107),(R Z6817 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2989⟩,⟨⟨(R Z934 u86 86),(R (R Z4755 u14 14) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1756,(R Z5329 u93 93),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7033 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3238,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,(R (R Z4760 u14 14) u78 78),Z959,Z959⟩,⟨Z1772,Z5343,Z1772,Z1772⟩,⟨(R u113 Z2511 113),Z7091,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z180,Z3506,Z180,Z180⟩,⟨(R u24 Z1153 24),Z4933,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1939,Z5754,Z1939,Z1939⟩,⟨(R Z2675 u124 124),Z7490,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z351,Z3799,Z351,Z351⟩,⟨Z1313,(R (R Z5106 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2065,Z6406,Z2065,Z2065⟩,⟨Z2828,(R Z7778 u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4156 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u22 Z1524 22),(R (R Z5170 u14 14) u78 78),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u43 Z2243 43),(R Z6851 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3305,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1001 24),Z4792,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u107 Z1818 107),Z5386,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),(R Z7201 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3596,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1187,Z5001,Z1187,Z1187⟩,⟨Z1979,(R Z5797 u112 112),Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R Z7566 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z3862,Z380,Z380⟩,⟨(R u92 Z1348 92),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2094,(R Z6585 u94 94),Z2094,Z2094⟩,⟨(R u24 Z2847 24),(R Z7811 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4182 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1581,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1581,Z1581⟩,⟨(R u45 Z2301 45),(R Z6916 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3353,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1051 22),Z4872,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1857,(R Z5538 u93 93),Z1857,Z1857⟩,⟨(R u49 Z2578 49),Z7406,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3684,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R Z5059 u14 14) u78 78),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z1995,(R Z5994 u94 94),Z1995,Z1995⟩,⟨Z2771,Z7612,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1395 92),(R (R (R Z5138 u14 14) u78 78) u93 93),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2177,Z6717,Z2177,Z2177⟩,⟨Z2883,(R Z7851 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z784 16),(R Z4460 u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1607,Z5222,Z1607,Z1607⟩,⟨(R u109 Z2323 109),(R Z6962 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z158,Z3437,Z158,Z158⟩,⟨(R u22 Z1105 22),(R (R Z4909 u14 14) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1881,Z5621,Z1881,Z1881⟩,⟨Z2633,(R Z7457 u94 94),Z2633,Z2633⟩⟩,⟨⟨Z331,Z3739,Z331,Z331⟩,⟨(R u24 Z1221 24),(R (R Z5076 u14 14) u78 78),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2048,Z6182,Z2048,Z2048⟩,⟨Z2804,(R Z7701 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4124 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u92 Z1464 92) u124 124),(R (R (R Z5154 u14 14) u78 78) u124 124),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u43 Z2224 43),(R Z6792 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2950⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4734,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1658 92),(R Z5272 u112 112),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7007 u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3244,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R (R Z4764 u14 14) u78 78),Z972,Z972⟩,⟨Z1778,(R Z5352 u93 93),Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R Z7140 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z185,Z3555,Z185,Z185⟩,⟨(R u24 Z1158 24),Z4939,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1955,(R Z5763 u112 112),Z1955,Z1955⟩,⟨(R Z2679 u124 124),(R Z7513 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u24 Z356 24),Z3820,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1317,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1317,Z1317⟩,⟨Z2069,Z6422,Z2069,Z2069⟩,⟨Z2833,(R Z7783 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4164 u14 14) u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1532,(R (R Z5174 u14 14) u78 78),Z1532,Z1532⟩,⟨(R u43 Z2248 43),Z6865,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3314 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,Z4814,Z1018,Z1018⟩,⟨(R u107 Z1830 107),(R Z5408 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),Z7223,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,Z5020,Z1191,Z1191⟩,⟨Z1983,(R Z5818 u112 112),Z1983,Z1983⟩,⟨Z2737,(R Z7587 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3868,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1360,(R (R Z5126 u14 14) u78 78),Z1360,Z1360⟩,⟨(R Z2100 u112 112),(R Z6590 u94 94),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u24 Z2856 24),Z7834,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u16 Z729 16),Z4216,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1585,(R (R (R Z5190 u14 14) u78 78) u124 124),Z1585,Z1585⟩,⟨(R u45 Z2309 45),Z6938,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3373,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1091 u86 86),(R Z4878 u112 112),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1863,(R Z5546 u112 112),Z1863,Z1863⟩,⟨Z2600,Z7417,Z2600,Z2600⟩⟩,⟨⟨Z300,Z3696,Z300,Z300⟩,⟨(R u24 Z1209 24),(R (R Z5063 u14 14) u78 78),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2009,Z6042,Z2009,Z2009⟩,⟨Z2781,Z7618,Z2781,Z2781⟩⟩,⟨⟨Z474,Z3984,Z474,Z474⟩,⟨(R u92 Z1441 92),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2201,Z6726,Z2201,Z2201⟩,(R Z2891 u88 88)⟩,⟨⟨(R u16 Z794 16),(R Z4526 u93 93),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1617,(R Z5230 u112 112),Z1617,Z1617⟩,⟨(R u109 Z2327 109),Z6966,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z162,Z3463,Z162,Z162⟩,⟨(R u24 (R u22 Z1109 22) 24),(R (R Z4913 u14 14) u78 78),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z1885,(R Z5653 u93 93),Z1885,Z1885⟩,⟨Z2647,Z7464,Z2647,Z2647⟩⟩,⟨⟨Z335,Z3760,Z335,Z335⟩,⟨Z1266,(R (R Z5080 u14 14) u78 78),Z1266,Z1266⟩,⟨Z2052,Z6300,Z2052,Z2052⟩,⟨Z2810,Z7709,Z2810,Z2810⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4136 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1471,(R (R Z5158 u14 14) u78 78),Z1471,Z1471⟩,⟨(R u107 Z2228 107),Z6801,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2961⟩,⟨⟨Z907,(R Z4746 u112 112),Z907,Z907⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5282 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7021 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3258,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z4768,Z986,Z986⟩,⟨Z1782,(R (R Z5368 u93 93) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z7151 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z190,Z3574,Z190,Z190⟩,⟨Z1162,(R Z4947 u112 112),Z1162,Z1162⟩,⟨Z1966,(R Z5771 u124 124),Z1966,Z1966⟩,⟨(R u49 Z2694 49),(R Z7532 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3826,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1327,(R (R Z5114 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2078,Z6501,Z2078,Z2078⟩,⟨Z2837,(R Z7788 u94 94),Z2837,Z2837⟩⟩,⟨⟨(R u92 Z599 92),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1573,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1573,Z1573⟩,⟨(R u43 Z2252 43),Z6887,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3007 43)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,Z4830,Z1025,Z1025⟩,⟨Z1840,Z5413,Z1840,Z1840⟩,⟨(R u113 Z2553 113),Z7246,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z3642,Z244,Z244⟩,⟨(R Z1195 u88 88),(R Z5033 u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1987,(R Z5838 u112 112),Z1987,Z1987⟩,⟨Z2748,(R Z7600 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3876,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1383 u28 28),(R (R Z5130 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6599 u64 64) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2868,(R Z7841 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z767,Z4248,Z767,Z767⟩,⟨Z1589,Z5195,Z1589,Z1589⟩,⟨(R u109 Z2314 109),Z6944,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u22 Z1097 22) 24),(R Z4894 u112 112),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨Z1870,(R Z5579 u112 112),Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R Z7422 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3713,Z320,Z320⟩,⟨(R u24 (R u22 Z1213 22) 24),(R (R Z5067 u14 14) u78 78),(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z2020,(R Z6065 u94 94),Z2020,Z2020⟩,⟨(R Z2785 u86 86),(R Z7626 u64 64),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z488,Z4044,Z488,Z488⟩,⟨(R u92 Z1447 92),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2205,(R Z6747 u64 64),Z2205,Z2205⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4574,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R Z1621 u93 93),Z5248,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 Z2331 45),(R Z6970 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z172,Z3488,Z172,Z172⟩,⟨(R u22 Z1113 22),(R (R Z4917 u14 14) u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1889,(R Z5667 u112 112),Z1889,Z1889⟩,⟨Z2651,Z7474,Z2651,Z2651⟩⟩,⟨⟨Z342,Z3765,Z342,Z342⟩,⟨Z1290,(R (R Z5084 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2057,Z6332,Z2057,Z2057⟩,⟨Z2816,(R Z7770 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4144 u14 14) u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1488,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1488,Z1488⟩,⟨(R u107 Z2233 107),Z6812,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2978⟩,⟨⟨(R Z931 u86 86),(R (R Z4751 u14 14) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1742,(R Z5306 u112 112),Z1742,Z1742⟩,⟨(R Z2456 u64 64),Z7027,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3263,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z4782,Z993,Z993⟩,⟨(R u43 Z1793 43),(R Z5377 u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2523 49),Z7191,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R Z4968 u93 93),Z1167,Z1167⟩,⟨Z1972,Z5789,Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R Z7536 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3858,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u92 Z1337 92),(R (R Z5118 u14 14) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2085,(R Z6574 u94 94),Z2085,Z2085⟩,⟨Z2841,(R (R Z7793 u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4176 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1577,(R (R Z5182 u14 14) u78 78),Z1577,Z1577⟩,⟨(R u45 Z2297 45),(R Z6900 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1035 92),(R Z4863 u112 112),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1849,(R Z5527 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,Z3671,Z277,Z277⟩,⟨(R Z1199 u88 88),(R (R Z5048 u112 112) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1991,(R (R Z5854 u112 112) u124 124),Z1991,Z1991⟩,⟨(R u22 Z2754 22),(R (R Z7604 u64 64) u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1388 92),(R (R Z5134 u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6688 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2874,(R Z7845 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z775 u80 80),Z4422,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1603,(R Z5203 u112 112),Z1603,Z1603⟩,⟨(R u109 Z2319 109),Z6955,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1101 22),(R (R Z4904 u14 14) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1877,Z5594,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R Z7453 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z325,Z3719,Z325,Z325⟩,⟨(R u24 (R u22 Z1217 22) 24),(R (R Z5071 u14 14) u78 78),(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨Z2043,Z6086,Z2043,Z2043⟩,⟨Z2795,(R Z7697 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z500,(R (R Z4052 u14 14) u78 78),Z500,Z500⟩,⟨(R u92 Z1456 92),(R (R Z5150 u14 14) u78 78),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2212 43),(R Z6784 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2942⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4688,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,(R Z5258 u93 93),Z1625,Z1625⟩,⟨(R u45 Z2337 45),(R Z7003 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z176,Z3498,Z176,Z176⟩,⟨(R u24 Z1149 24),Z4921,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z1924 109),(R (R Z5712 u93 93) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2666,Z7483,Z2666,Z2666⟩⟩,⟨⟨Z346,Z3774,Z346,Z346⟩,⟨(R Z1305 u93 93),(R (R Z5102 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2061,(R Z6348 u64 64),Z2061,Z2061⟩,⟨Z2820,(R Z7774 u94 94),Z2820,Z2820⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4150 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1492,(R (R Z5166 u14 14) u78 78),Z1492,Z1492⟩,⟨(R u107 Z2238 107),(R Z6830 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2990⟩,⟨⟨Z936,(R (R Z4756 u14 14) u78 78),Z936,Z936⟩,⟨Z1768,Z5330,Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R Z7035 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3239,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,(R (R Z4761 u14 14) u78 78),Z967,Z967⟩,⟨Z1774,(R Z5347 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R Z7098 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z182,Z3545,Z182,Z182⟩,⟨(R u24 Z1154 24),Z4935,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1943,Z5755,Z1943,Z1943⟩,⟨(R Z2676 u124 124),(R Z7492 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z352,Z3800,Z352,Z352⟩,⟨Z1314,(R (R Z5107 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2066,(R Z6414 u94 94),Z2066,Z2066⟩,⟨Z2829,(R Z7779 u94 94),Z2829,Z2829⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4158 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1526,(R (R Z5171 u14 14) u78 78),Z1526,Z1526⟩,⟨(R u43 Z2245 43),(R Z6852 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3311 u112 112) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1002 24),(R Z4794 u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u107 Z1819 107),Z5389,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R Z7206 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1188,(R Z5002 u93 93),Z1188,Z1188⟩,⟨Z1980,Z5798,Z1980,Z1980⟩,⟨(R u113 Z2725 113),(R Z7579 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z383,Z3863,Z383,Z383⟩,⟨(R u92 Z1349 92),(R (R Z5123 u14 14) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2096 u112 112),(R Z6586 u94 94),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u24 Z2850 24),(R Z7826 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4184 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R (R (R Z5187 u14 14) u78 78) u124 124),Z1582,Z1582⟩,⟨(R u45 Z2306 45),Z6933,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3054⟩⟩,⟨⟨⟨Z87,Z3357,Z87,Z87⟩,⟨Z1084,(R Z4873 u124 124),Z1084,Z1084⟩,⟨Z1858,(R Z5541 u93 93),Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z7407,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3688,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u24 Z1206 24),(R (R Z5060 u14 14) u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1996,Z6012,Z1996,Z1996⟩,⟨Z2772,Z7613,Z2772,Z2772⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨Z1399,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1399,Z1399⟩,⟨Z2178,Z6718,Z2178,Z2178⟩,(R Z2888 u88 88)⟩,⟨⟨(R u16 Z785 16),Z4464,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1608,Z5223,Z1608,Z1608⟩,⟨(R u109 Z2324 109),Z6963,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨Z159,Z3439,Z159,Z159⟩,⟨(R u24 (R u22 Z1106 22) 24),(R (R (R Z4910 u14 14) u78 78) u93 93),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1882,(R Z5622 u124 124),Z1882,Z1882⟩,⟨Z2636,(R Z7458 u94 94),Z2636,Z2636⟩⟩,⟨⟨Z332,Z3756,Z332,Z332⟩,⟨(R u24 Z1226 24),(R (R (R Z5077 u14 14) u78 78) u93 93),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2049,(R Z6198 u94 94),Z2049,Z2049⟩,⟨Z2805,(R Z7703 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4126 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u92 Z1465 92) u124 124),(R (R Z5155 u14 14) u78 78),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u43 Z2225 43),Z6793,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2957⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4735,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),Z5273,(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7008 u64 64) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R (R (R Z4765 u14 14) u78 78) u124 124),Z983,Z983⟩,⟨Z1779,(R Z5358 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R Z7141 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z186,Z3566,Z186,Z186⟩,⟨Z1159,(R Z4941 u93 93),Z1159,Z1159⟩,⟨Z1956,Z5768,Z1956,Z1956⟩,⟨(R Z2680 u124 124),Z7514,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u24 Z359 24),Z3823,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1324,(R (R Z5111 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2072,Z6434,Z2072,Z2072⟩,⟨Z2834,(R Z7784 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4166 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u22 Z1534 22),(R (R (R Z5175 u14 14) u78 78) u124 124),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u43 Z2249 43),(R Z6868 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3315 u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,(R Z4815 u93 93),Z1019,Z1019⟩,⟨Z1833,(R Z5410 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z7225,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,(R Z5024 u112 112),Z1192,Z1192⟩,⟨Z1984,Z5819,Z1984,Z1984⟩,⟨Z2742,(R Z7597 u94 94),Z2742,Z2742⟩⟩,⟨⟨(R Z401 u80 80),Z3873,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1371,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1371,Z1371⟩,⟨(R Z2101 u112 112),(R Z6594 u94 94),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u24 Z2859 24),(R Z7836 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u16 Z732 16),Z4224,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1586,(R (R (R Z5191 u14 14) u78 78) u124 124),Z1586,Z1586⟩,⟨(R u45 Z2311 45),Z6940,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1093 u86 86) u93 93),Z4879,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1866,Z5550,Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z7418,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z310,Z3707,Z310,Z310⟩,⟨(R u24 Z1210 24),(R (R Z5064 u14 14) u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2012,Z6044,Z2012,Z2012⟩,⟨(R Z2782 u86 86),Z7619,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z475,Z4012,Z475,Z475⟩,⟨(R u92 Z1442 92),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2202,Z6727,Z2202,Z2202⟩,(R Z2892 u88 88)⟩,⟨⟨(R u16 Z795 16),(R Z4532 u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1618,Z5234,Z1618,Z1618⟩,⟨(R u109 Z2328 109),Z6967,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨Z164,Z3465,Z164,Z164⟩,⟨(R u24 (R u22 Z1110 22) 24),(R (R Z4914 u14 14) u78 78),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1886,(R (R Z5658 u93 93) u112 112),Z1886,Z1886⟩,⟨Z2648,(R Z7467 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z336,Z3761,Z336,Z336⟩,⟨Z1278,(R (R Z5081 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2053,(R Z6314 u94 94),Z2053,Z2053⟩,⟨Z2811,(R Z7726 u64 64),Z2811,Z2811⟩⟩,⟨⟨Z512,(R (R Z4138 u14 14) u78 78),Z512,Z512⟩,⟨Z1477,(R (R Z5159 u14 14) u78 78),Z1477,Z1477⟩,⟨(R u107 Z2229 107),(R Z6809 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2962⟩,⟨⟨Z923,Z4747,Z923,Z923⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5289 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7022,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3260,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,(R Z4773 u93 93),Z988,Z988⟩,⟨Z1784,(R Z5372 u93 93),Z1784,Z1784⟩,⟨(R u113 Z2520 113),(R Z7162 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z191,Z3575,Z191,Z191⟩,⟨Z1163,Z4951,Z1163,Z1163⟩,⟨Z1967,(R Z5774 u112 112),Z1967,Z1967⟩,⟨Z2705,(R Z7533 u94 94),Z2705,Z2705⟩⟩,⟨⟨Z366,Z3830,Z366,Z366⟩,⟨(R Z1330 u28 28),(R (R Z5115 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2079,(R Z6529 u64 64),Z2079,Z2079⟩,⟨Z2838,(R (R Z7790 u64 64) u94 94),Z2838,Z2838⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1574,(R (R Z5179 u14 14) u78 78),Z1574,Z1574⟩,⟨(R u107 Z2270 107),(R Z6892 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3323,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1029 92),Z4836,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1841,Z5511,Z1841,Z1841⟩,⟨(R u113 Z2554 113),(R Z7247 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3651,Z247,Z247⟩,⟨(R Z1196 u88 88),(R Z5042 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1988,Z5839,Z1988,Z1988⟩,⟨(R u22 Z2749 22),(R Z7601 u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3878,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1384 u28 28),(R (R Z5131 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6600 u64 64) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,(R Z7842 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z772 u80 80),Z4262,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1590,(R Z5197 u93 93),Z1590,Z1590⟩,⟨(R u109 Z2315 109),(R Z6945 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3388,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u22 Z1098 22) 24),(R Z4896 u112 112),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z1873,(R Z5580 u112 112),Z1873,Z1873⟩,⟨(R u113 Z2612 113),(R Z7435 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,Z3715,Z321,Z321⟩,⟨(R u24 (R u22 Z1214 22) 24),(R (R (R Z5068 u14 14) u78 78) u112 112),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z2021,(R Z6066 u94 94),Z2021,Z2021⟩,⟨(R Z2786 u86 86),Z7628,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z489,(R (R Z4049 u14 14) u78 78),Z489,Z489⟩,⟨(R u92 Z1450 92),(R (R (R Z5147 u14 14) u78 78) u93 93),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2206,(R Z6763 u64 64),Z2206,Z2206⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4584,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R Z1622 u93 93),Z5251,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 Z2332 45),(R Z6983 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z173,Z3489,Z173,Z173⟩,⟨(R u22 Z1114 22),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1890,Z5671,Z1890,Z1890⟩,⟨Z2660,Z7475,Z2660,Z2660⟩⟩,⟨⟨Z343,Z3767,Z343,Z343⟩,⟨(R Z1301 u93 93),(R (R (R Z5085 u14 14) u78 78) u124 124),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2058,Z6334,Z2058,Z2058⟩,⟨Z2817,(R Z7771 u94 94),Z2817,Z2817⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4146 u14 14) u78 78) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1489,(R (R Z5163 u14 14) u78 78),Z1489,Z1489⟩,⟨(R u107 Z2234 107),Z6813,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2979⟩,⟨⟨(R Z932 u86 86),(R (R Z4752 u14 14) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1754,(R Z5307 u124 124),Z1754,Z1754⟩,⟨(R u49 Z2495 49),(R Z7030 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z995 24),Z4785,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u43 Z1802 43),Z5378,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2524 49),(R Z7193 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,Z4969,Z1168,Z1168⟩,⟨Z1973,(R Z5791 u112 112),Z1973,Z1973⟩,⟨(R u113 Z2714 113),(R (R Z7538 u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3859,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1341,(R (R Z5119 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2087,(R Z6577 u94 94),Z2087,Z2087⟩,⟨Z2843,(R (R Z7795 u64 64) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z618,(R (R (R Z4178 u14 14) u78 78) u124 124),Z618,Z618⟩,⟨Z1578,(R (R (R Z5183 u14 14) u78 78) u112 112),Z1578,Z1578⟩,⟨(R u45 Z2298 45),Z6904,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1038 u88 88),Z4864,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1850,Z5531,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z7292 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3672,Z286,Z286⟩,⟨(R u24 (R u22 Z1202 22) 24),(R Z5049 u112 112),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z1992,(R Z5865 u112 112),Z1992,Z1992⟩,⟨Z2762,Z7607,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1391 92),(R (R (R Z5135 u14 14) u78 78) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2155,(R Z6700 u64 64),Z2155,Z2155⟩,⟨Z2877,(R Z7847 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z776,Z4423,Z776,Z776⟩,⟨Z1604,Z5204,Z1604,Z1604⟩,⟨(R u109 Z2320 109),Z6956,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3418,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1102 22),(R (R Z4905 u14 14) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1878,Z5597,Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R Z7454 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,Z3722,Z328,Z328⟩,⟨(R u24 Z1218 24),(R (R Z5072 u14 14) u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2044,Z6094,Z2044,Z2044⟩,⟨Z2796,(R Z7698 u94 94),Z2796,Z2796⟩⟩,⟨⟨Z501,(R (R Z4121 u14 14) u78 78),Z501,Z501⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R Z5151 u14 14) u78 78),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u43 Z2213 43),Z6787,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2946⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4712 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1628 16),(R (R Z5263 u93 93) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 Z2360 109),(R Z7004 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3185⟩⟩,⟨⟨⟨Z177,Z3500,Z177,Z177⟩,⟨(R u24 Z1150 24),(R Z4926 u93 93),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u109 Z1925 109),(R Z5716 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2667,Z7484,Z2667,Z2667⟩⟩,⟨⟨Z348,Z3789,Z348,Z348⟩,⟨(R Z1306 u93 93),(R (R Z5103 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2062,(R Z6366 u94 94),Z2062,Z2062⟩,⟨Z2821,(R (R Z7775 u64 64) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4151 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1520,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1520,Z1520⟩,⟨(R u107 Z2239 107),(R Z6848 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2991⟩,⟨⟨Z941,(R (R (R Z4757 u14 14) u78 78) u93 93),Z941,Z941⟩,⟨Z1769,(R Z5335 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R Z7036 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3235 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38000 ok38000)
