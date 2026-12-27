import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s17414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008922871206674460) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 936856485370658884) (lf 1482805) (lf 1482805)) (lf 974937) (lf 3178761)) (node (node (lf 7453250302387237781643) (lf 113257214492736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416622745) (lf 7674701319752812838968) (lf 12416622745) (lf 12416622745)) (lf 6241820701) (lf 3506497)) (node (node (lf 31337759285257) (lf 1062965522885083192) (lf 31337759285257) (lf 31337759285257)) (lf 1613893) (lf 15369543845) (lf 3539321)) (node (node (lf 12282290311) (lf 8707601870102859120652) (lf 12282290311) (lf 12282290311)) (lf 130306155323589) (lf 8121131061) (lf 7527091320773662916632))) (node (node (node (lf 872488965) (lf 837769590141796396) (lf 872488965) (lf 872488965)) (node (lf 101716973740181) (lf 6789167521225479897124) (lf 101716973740181) (lf 101716973740181)) (lf 2023575) (lf 3424537)) (node (node (lf 13892706443) (lf 950352989259120652) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 8781713136357328388164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1585320401457348696) (lf 3539277)) (node (node (lf 3959676955) (lf 7674476113383164837896) (lf 3959676955) (lf 3959676955)) (lf 8412670170696942895236) (lf 7315742763) (lf 10939105308)) (node (node (lf 1400875) (lf 8707908114877520871436) (lf 1400875) (lf 1400875)) (lf 100949364644900102929465358) (lf 17114783975) (lf 102258474057756))) (node (node (node (lf 11074183301) (lf 98963563216948) (lf 11074183301) (lf 11074183301)) (node (lf 34638441930791) (lf 8560226089090658467876) (lf 34638441930791) (lf 34638441930791)) (lf 15101272265) (lf 3326245)) (node (node (lf 46730922074131) (lf 950373880517230612) (lf 46730922074131) (lf 46730922074131)) (lf 368669) (lf 876647) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 7674611221371986198536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 99135164195684672269221896) (lf 7315497005) (lf 1143997876691730448)) (node (node (lf 7315234829) (lf 140748226986004) (lf 7315234829) (lf 7315234829)) (lf 62127843418185) (lf 17114816755) (lf 918834384642424860))) (node (node (node (lf 13490004103) (lf 1144016568389730362) (lf 13490004103) (lf 13490004103)) (node (lf 9076653868811560468630) (lf 8707745999584586399782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2056415) (lf 3227955)) (node (node (lf 954846693886673028) (lf 1062940778772979750) (lf 954846693886673028) (lf 954846693886673028)) (lf 105015911309471) (lf 7852597349) (lf 3342697)) (node (node (lf 10773132750418740527108) (lf 1153055654153191432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 13893214411) (lf 62129856913489) (lf 109955995140112)) (node (node (lf 1466419) (lf 828755800662409258) (lf 1466419) (lf 1466419)) (lf 1745107) (lf 9445881518900173848766) (lf 113254932676636)))) (node (node (node (node (lf 155655) (lf 123152819290140) (lf 155655) (lf 155655)) (node (lf 3557187605) (lf 1062963872007028816) (lf 3557187605) (lf 3557187605)) (lf 974871) (lf 3178765)) (node (node (lf 42334217805837) (lf 1144030862041284692) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341803) (lf 9002947957855609290808) (lf 4228341803) (lf 4228341803)) (lf 15101305037) (lf 3195205)) (node (node (lf 88520954912905) (lf 1004417079266902084) (lf 88520954912905) (lf 88520954912905)) (lf 46734412128261) (lf 16040927463) (lf 3416479)) (node (node (lf 1368229) (lf 7674611223571009454092) (lf 1368229) (lf 1368229)) (lf 130306155323533) (lf 134706416615636) (lf 9371783742546483036184))) (node (node (node (lf 2483134469) (lf 102262098051116) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573461) (lf 8707628904894762926116) (lf 134702322573461) (lf 134702322573461)) (lf 5973385289) (lf 3522845)) (node (node (lf 9346855575561) (lf 1004407179904008204) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959857197) (lf 1153049061915164752) (lf 3959857197) (lf 3959857197)) (lf 141302345474209) (lf 3457359)) (node (node (lf 12550627475) (lf 7674512142180183867400) (lf 12550627475) (lf 12550627475)) (lf 13893181639) (lf 16846266603) (lf 4295254044)) (node (node (lf 10994736881380117200906) (lf 1062937482520002574) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 8781650092566125297806) (lf 66528306077753) (lf 113254932512796))) (node (node (node (lf 1105927) (lf 7600896327959819272246) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855638) (lf 1153035864822644772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1007709) (lf 3260711)) (node (node (lf 46732801187861) (lf 116010826072120) (lf 46732801187861) (lf 46732801187861)) (lf 35738356244511) (lf 1892581) (lf 3473761)) (node (node (lf 123705863954585) (lf 8707691939896383438856) (lf 123705863954585) (lf 123705863954585)) (lf 128107132035269) (lf 130307833233612) (lf 4295196688)) (node (node (lf 1400975) (lf 9002839851673342902292) (lf 1400975) (lf 1400975)) (lf 62128917192777) (lf 16846250171) (lf 100063074762780))) (node (node (node (lf 900803497552822404) (lf 9371846811632964010042) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737953558553) (lf 8707718980185845383210) (lf 35737953558553) (lf 35737953558553)) (lf 1728667) (lf 3424567)) (node (node (lf 1237015) (lf 950360687853895722) (lf 1237015) (lf 1237015)) (lf 140200551866527) (lf 7315693637) (lf 3441009)) (node (node (lf 88255274414894044026257412) (lf 738678309214519308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1679437) (lf 1657386792662138960) (lf 819738698689249304)) (node (node (lf 92487031319405306755432466) (lf 1062942981286101034) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1744981) (lf 17249059040) (lf 8053587996)))) (node (node (node (node (lf 1106053) (lf 6863008537417445982238) (lf 1106053) (lf 1106053)) (node (lf 3825639445) (lf 140753058922600) (lf 3825639445) (lf 3825639445)) (lf 2023641) (lf 3522833)) (node (node (lf 13691363466) (lf 950352988990685192) (lf 13691363466) (lf 13691363466)) (node (lf 105015911276699) (lf 8707746012778725933118) (lf 105015911276699) (lf 105015911276699)) (lf 1040479) (lf 3375433)) (node (node (lf 7969822190145161576596) (lf 1098994321514725456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 117111747322053) (lf 66528037642341) (lf 3383707)) (node (node (lf 1515685) (lf 1153014972490792972) (lf 1515685) (lf 1515685)) (lf 8707854109071898132676) (lf 134705476960436) (lf 9371846792941266337816))) (node (node (node (lf 4630814725) (lf 116553870213164) (lf 4630814725) (lf 4630814725)) (node (lf 134702322458773) (lf 7674674287159932289060) (lf 134702322458773) (lf 134702322458773)) (lf 8120967257) (lf 3473695)) (node (node (lf 1225023080250851340) (lf 1098994316951322636) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362510381) (lf 8781713156148537688168) (lf 4362510381) (lf 4362510381)) (lf 9445746397716005191888) (lf 3391829)) (node (node (lf 1302559) (lf 1062937482117349384) (lf 1302559) (lf 1302559)) (lf 57729259987013) (lf 16846250155) (lf 109955994902556)) (node (node (lf 1053944578863022218) (lf 8707610878401625505806) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 53331750412365) (lf 13872496543862660726840) (lf 8053424156))) (node (node (node (lf 4764852231) (lf 1144014369366474806) (lf 4764852231) (lf 4764852231)) (node (lf 101717107957927) (lf 9003074047650059616292) (lf 101717107957927) (lf 101717107957927)) (lf 679963) (lf 3195179)) (node (node (lf 83418980840616371454885892) (lf 127557510103144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 69823350956063) (lf 1876131) (lf 3162467)) (node (node (lf 303139) (lf 9002893888271801679880) (lf 303139) (lf 303139)) (lf 8560262142083443769540) (lf 69826572574823) (lf 7516422160)) (node (node (lf 1958055) (lf 765702107344224292) (lf 1958055) (lf 1958055)) (lf 114912858317001) (lf 14093884496544902529118) (lf 918836583665713180))) (node (node (node (lf 9597722763) (lf 927843785336537146) (lf 9597722763) (lf 9597722763)) (node (lf 66524279119897) (lf 8707800044979138199594) (lf 66524279119897) (lf 66524279119897)) (lf 9224371956932425629850) (lf 3178813)) (node (node (lf 10671562903) (lf 1062965521945559082) (lf 10671562903) (lf 10671562903)) (lf 1144019321196298398) (lf 15906709733) (lf 3539313)) (node (node (lf 1368103) (lf 882793497290637324) (lf 1368103) (lf 1368103)) (lf 59928551661581) (lf 16846332147) (lf 918817891967795224)) (node (node (lf 102816619585683) (lf 1062947379332612146) (lf 102816619585683) (lf 102816619585683)) (lf 102762974726248130400632852) (lf 3219847) (lf 927853678659469340)))) (node (node (node (node (lf 1204363) (lf 9371783745845017919518) (lf 1204363) (lf 1204363)) (node (lf 3557072917) (lf 140753864228980) (lf 3557072917) (lf 3557072917)) (lf 1728663) (lf 3277077)) (node (node (lf 43432789811215) (lf 1062965519663857672) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126004372998078634) (lf 8707800059272789360708) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2089183) (lf 3391821)) (node (node (lf 1269787) (lf 140753327775852) (lf 1269787) (lf 1269787)) (lf 117111747289221) (lf 13282196222757368004680) (lf 3506559)) (node (node (lf 1515657) (lf 8560226075896518934540) (lf 1515657) (lf 1515657)) (lf 8707854107422429315212) (lf 8121147495) (lf 86864371630108))) (node (node (node (lf 13221568645) (lf 139646432968748) (lf 13221568645) (lf 13221568645)) (node (lf 1098979476296204436) (lf 8707718976887310499876) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 8120901657) (lf 3195173)) (node (node (lf 10403094675) (lf 1062965520066510862) (lf 10403094675) (lf 10403094675)) (node (lf 532509) (lf 1153055660864077932) (lf 532509) (lf 532509)) (lf 9445746397715736690848) (lf 3539285)) (node (node (lf 10551960982613777399830) (lf 8707601867903835865096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 48933166948361) (lf 62129722712141) (lf 1008908577555300387)) (node (node (lf 7315234859) (lf 8707908115977032499214) (lf 7315234859) (lf 7315234859)) (lf 44535523123217) (lf 1007731) (lf 98963563118620))) (node (node (node (lf 1122313) (lf 918836583665762362) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 8707628905994274553894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810643) (lf 3391789)) (node (node (lf 117108257235077) (lf 950352990869733412) (lf 117108257235077) (lf 117108257235077)) (lf 69823216672799) (lf 1990851) (lf 3178857)) (node (node (lf 1351843) (lf 9002947931467330224136) (lf 1351843) (lf 1351843)) (lf 8560262142083443769480) (lf 17114718415) (lf 927843783054671888)) (node (node (lf 16040419495) (lf 765703206855852070) (lf 16040419495) (lf 16040419495)) (lf 114912791199944) (lf 141304358985975) (lf 102262098051100))) (node (node (node (lf 10403045515) (lf 927853678659469376) (lf 10403045515) (lf 10403045515)) (node (lf 94300641436780481776877592) (lf 1153051258388316202) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 794717) (lf 3277119)) (node (node (lf 10671546503) (lf 1062965522482430002) (lf 10671546503) (lf 10671546503)) (lf 581699) (lf 15906676933) (lf 3424633)) (node (node (lf 10847144912192639614982) (lf 140748226920460) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 114912724082885) (lf 2007157) (lf 83570400133144)) (node (node (lf 8929061901273753084066) (lf 1062950677867495480) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 9003002018649834406036) (lf 3293443) (lf 1144026463994478620))))) (node (node (node (node (node (lf 155653) (lf 116555749425180) (lf 155653) (lf 155653)) (node (lf 31339638579237) (lf 1062957274937262148) (lf 31339638579237) (lf 31339638579237)) (lf 729111) (lf 3211529)) (node (node (lf 1155085) (lf 954873079682203720) (lf 1155085) (lf 1155085)) (node (lf 101717040857240) (lf 7674728341350577111096) (lf 101717040857240) (lf 101717040857240)) (lf 761933) (lf 3522881)) (node (node (lf 10330573011789929414664) (lf 1098994319904112696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 46734412161093) (lf 7449944167) (lf 3187075)) (node (node (lf 15503646887) (lf 8781388846397831544844) (lf 15503646887) (lf 15503646887)) (lf 114912724033677) (lf 66528305913909) (lf 9371765728147973521432))) (node (node (node (lf 1409359877) (lf 100059853537324) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025331) (lf 7010528450110397169700) (lf 134702591025331) (lf 134702591025331)) (lf 9076798002143725928598) (lf 3473689)) (node (node (lf 10671480967) (lf 950357387305697292) (lf 10671480967) (lf 10671480967)) (node (lf 4362559533) (lf 9003074065242245660740) (lf 4362559533) (lf 4362559533)) (lf 1585320401457348688) (lf 3359055)) (node (node (lf 10671579283) (lf 8707493781512778776584) (lf 10671579283) (lf 10671579283)) (lf 8412670172895966150788) (lf 7449960491) (lf 13086588956)) (node (node (lf 10994520700901422022666) (lf 8781713105571002810380) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 100949364644900102929432590) (lf 17114783927) (lf 4295327772))) (node (node (node (lf 13221666949) (lf 900818889574252596) (lf 13221666949) (lf 13221666949)) (node (lf 34638441930775) (lf 8707800041680603316260) (lf 34638441930775) (lf 34638441930775)) (lf 15101272217) (lf 3162407)) (node (node (lf 46731190542357) (lf 1062965520469164052) (lf 46731190542357) (lf 46731190542357)) (lf 11658630516849915559964) (lf 942183) (lf 3375457)) (node (node (lf 8191210140627843104910) (lf 8707628889501600137224) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 99135754527527676485877768) (lf 130307833233612) (lf 2953019408)) (node (node (lf 11068532857727317475340) (lf 6789140490831622602772) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 62128917192781) (lf 17114816747) (lf 927841584031383580))) (node (node (node (lf 10268778629) (lf 7527172404258653405242) (lf 10268778629) (lf 10268778629)) (node (lf 1515577) (lf 1153051258119880742) (lf 1515577) (lf 1515577)) (lf 1826971) (lf 3277107)) (node (node (lf 954862087250813074) (lf 1062965521677123622) (lf 954862087250813074) (lf 954862087250813074)) (lf 140200551866551) (lf 7047258181) (lf 3285391)) (node (node (lf 10773348927599370608674) (lf 6051171644292049518604) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 15772262603) (lf 62129722695761) (lf 116553870213136)) (node (node (lf 92484965266054652776169490) (lf 882798996190953514) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1728707) (lf 9408965512754617893054) (lf 116553870213148)))) (node (node (node (node (lf 548871) (lf 1144037459110920220) (lf 548871) (lf 548871)) (node (lf 7852171315) (lf 1071971071261786192) (lf 7852171315) (lf 7852171315)) (lf 103367511432038938879508502) (lf 3244301)) (node (node (lf 81000834017453136196747268) (lf 950336496316022792) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3959840811) (lf 8781713129760258621496) (lf 3959840811) (lf 3959840811)) (lf 14832804045) (lf 3227973)) (node (node (lf 101715631349909) (lf 1062965523690389572) (lf 101715631349909) (lf 101715631349909)) (lf 97926681079912863791333380) (lf 9076870068535266164902) (lf 3441021)) (node (node (lf 1515687) (lf 8560054939110678544396) (lf 1515687) (lf 1515687)) (lf 130306960629957) (lf 134706416615604) (lf 954846689523925016))) (node (node (node (lf 4630618117) (lf 109955995140140) (lf 4630618117) (lf 4630618117)) (node (lf 101716973625493) (lf 8781415881189735350308) (lf 101716973625493) (lf 101716973625493)) (lf 8120901717) (lf 3359007)) (node (node (lf 44531361898509) (lf 950367282910494732) (lf 44531361898509) (lf 44531361898509)) (node (lf 3959791645) (lf 8781713142954398154832) (lf 3959791645) (lf 3959791645)) (lf 141302345441489) (lf 3490127)) (node (node (lf 12550627467) (lf 8707529810309797806088) (lf 12550627467) (lf 12550627467)) (lf 15503794375) (lf 15906726091) (lf 10939269148)) (node (node (lf 12550758539) (lf 6272631653468280750094) (lf 12550758539) (lf 12550758539)) (lf 8781650092566125265038) (lf 13872496543863466164312) (lf 116553870049308))) (node (node (node (lf 1006706695) (lf 7822257256844736544822) (lf 1006706695) (lf 1006706695)) (node (lf 93696104703966975552176150) (lf 8707908128071660404772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 761883) (lf 3309863)) (node (node (lf 83417800140907063963435012) (lf 116011631378500) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 69823350956091) (lf 1925349) (lf 3490145)) (node (node (lf 10805821592) (lf 7674701293364533772296) (lf 10805821592) (lf 10805821592)) (lf 114912455598217) (lf 15906668748) (lf 109955994845200)) (node (node (lf 1958059) (lf 8707745989688981749780) (lf 1958059) (lf 1958059)) (lf 53331750363153) (lf 958573) (lf 1144014369366392860))) (node (node (node (lf 1006739467) (lf 7600977394952135344186) (lf 1006739467) (lf 1006739467)) (node (lf 66524816023607) (lf 7674728333653995716650) (lf 66524816023607) (lf 66524816023607)) (lf 2056395) (lf 3506487)) (node (node (lf 2080579607) (lf 950363986388828202) (lf 2080579607) (lf 2080579607)) (lf 17114325175) (lf 7315693605) (lf 3457393)) (node (node (lf 12148056197) (lf 747685508469276684) (lf 12148056197) (lf 12148056197)) (lf 59928820162629) (lf 1657386792527921232) (lf 837753097467166744)) (node (node (lf 102816619602099) (lf 1098971778305130538) (lf 102816619602099) (lf 102816619602099)) (lf 64327135043605) (lf 2105568) (lf 139646432968732)))) (node (node (node (node (lf 1138821) (lf 819741997895434270) (lf 1138821) (lf 1138821)) (node (lf 7852204085) (lf 1099008062188847212) (lf 7852204085) (lf 7852204085)) (lf 1777815) (lf 3358995)) (node (node (lf 112159649513604) (lf 950360685572194312) (lf 112159649513604) (lf 112159649513604)) (node (lf 102816351084699) (lf 1153035866567475262) (lf 102816351084699) (lf 102816351084699)) (lf 778271) (lf 3408201)) (node (node (lf 7969822186296669536392) (lf 1062977069569114216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 125907840344261) (lf 66528037642313) (lf 3408255)) (node (node (lf 1351817) (lf 7674674273965792755724) (lf 1351817) (lf 1351817)) (lf 8117504253868195217548) (lf 2023543) (lf 9371864807339775852568))) (node (node (node (lf 9463472261) (lf 123151745286188) (lf 9463472261) (lf 9463472261)) (node (lf 828761849185206420) (lf 8707691955289546227748) (lf 828761849185206420) (lf 828761849185206420)) (lf 6510288921) (lf 3490079)) (node (node (lf 1204243) (lf 140751649472524) (lf 1204243) (lf 1204243)) (node (lf 532533) (lf 1153051262549065832) (lf 532533) (lf 532533)) (lf 8302034753247350751392) (lf 3424597)) (node (node (lf 34636696870927) (lf 140748226887688) (lf 34636696870927) (lf 34636696870927)) (lf 40136939708425) (lf 15772246187) (lf 10939269164)) (node (node (lf 3020251173) (lf 8707628892800135020558) (lf 3020251173) (lf 3020251173)) (lf 62127843434573) (lf 13872496542763149099064) (lf 139646432804892))) (node (node (node (lf 9597689991) (lf 9371900852629469298742) (lf 9597689991) (lf 9597689991)) (node (lf 101717107957911) (lf 1153051257985663012) (lf 101717107957911) (lf 101717107957911)) (lf 1007691) (lf 3244331)) (node (node (lf 99516071190675) (lf 129756533358700) (lf 99516071190675) (lf 99516071190675)) (lf 34638576148511) (lf 1925351) (lf 3228003)) (node (node (lf 319523) (lf 8560226073697495678984) (lf 319523) (lf 319523)) (lf 7969930299079227113608) (lf 69826572574799) (lf 102258474057744)) (node (node (lf 1564815) (lf 936838893184614436) (lf 1564815) (lf 1564815)) (lf 123709085573325) (lf 14093884496544902398014) (lf 927843783054671900))) (node (node (node (lf 10403029131) (lf 9371873833230728282170) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023577) (lf 1153035865225297962) (lf 66524816023577) (lf 66524816023577)) (lf 1810525) (lf 3244349)) (node (node (lf 10268893319) (lf 1071972721200316458) (lf 10268893319) (lf 10268893319)) (lf 4362592313) (lf 16443580645) (lf 3252619)) (node (node (lf 1324087979878400006) (lf 936836692819181580) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 100344827939109294114947140) (lf 16443662515) (lf 927825091356753944)) (node (node (lf 133603213631667) (lf 140749435043890) (lf 133603213631667) (lf 133603213631667)) (lf 134704470204565) (lf 3252619) (lf 954875276826345500)))) (node (node (node (node (lf 1597587) (lf 1144001175226941470) (lf 1597587) (lf 1597587)) (node (lf 7852171301) (lf 7674593222366639472676) (lf 7852171301) (lf 7852171301)) (lf 1826967) (lf 3293461)) (node (node (lf 43432789794827) (lf 950340894631034892) (lf 43432789794827) (lf 43432789794827)) (node (lf 1126004372998078618) (lf 9002947964452679057476) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1826975) (lf 3440973)) (node (node (lf 2080612379) (lf 140753327874156) (lf 2080612379) (lf 2080612379)) (lf 125907840311429) (lf 15638241481) (lf 3539327)) (node (node (lf 1908921) (lf 8707800028486463782924) (lf 1908921) (lf 1908921)) (lf 8707854109071898083468) (lf 8121147447) (lf 86865713807388))) (node (node (node (lf 10000375941) (lf 954875276826345516) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 7674728330355460833316) (lf 1499191) (lf 1499191)) (lf 15101272277) (lf 3227941)) (node (node (lf 12013707411) (lf 116009215361044) (lf 12013707411) (lf 12013707411)) (lf 3557138461) (lf 843877) (lf 3359063)) (node (node (lf 10551960982613777399822) (lf 1153011673687425032) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 57729259970569) (lf 7584194637) (lf 83564762955792)) (node (node (lf 59926403964941) (lf 1153051256509267982) (lf 59926403964941) (lf 59926403964941)) (lf 62128917192783) (lf 1007723) (lf 837769590141796380))) (node (node (node (lf 40133852274697) (lf 954865381221597242) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651925142) (lf 8707691956389057855526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810635) (lf 3506477)) (node (node (lf 117110136316053) (lf 140751649669156) (lf 117110136316053) (lf 117110136316053)) (lf 11732417495893935570974) (lf 8929278100447367282850) (lf 3211625)) (node (node (lf 1400995) (lf 1153035862943596552) (lf 1400995) (lf 1400995)) (lf 8560262142083443753096) (lf 1144045712696983758) (lf 954865381221548048)) (node (node (lf 16040419471) (lf 936839992696242214) (lf 16040419471) (lf 16040419471)) (lf 123159329734856) (lf 9445881521099734106334) (lf 1144016568389681180))) (node (node (node (lf 11476787339) (lf 1008918473160097856) (lf 11476787339) (lf 11476787339)) (node (lf 12416639157) (lf 1153055656434892842) (lf 12416639157) (lf 12416639157)) (lf 6510321693) (lf 3350935)) (node (node (lf 12282224791) (lf 950367285863284792) (lf 12282224791) (lf 12282224791)) (lf 1614019) (lf 15906676901) (lf 3449251)) (node (node (lf 10847144912192639614982) (lf 6272631652368769122316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 130306155323595) (lf 8121131123) (lf 1143997876691763224)) (node (node (lf 8929043885775664726162) (lf 140749837697080) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 9002984002601856041108) (lf 3318163) (lf 954876376337989660))))) (node (node (node (node (node (lf 548869) (lf 116556286296092) (lf 548869) (lf 548869)) (node (lf 64325255864371) (lf 140750643003460) (lf 64325255864371) (lf 64325255864371)) (lf 974919) (lf 3293449)) (node (node (lf 42333143965709) (lf 9371900862525073948744) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 8707746009480191049784) (lf 1531963) (lf 1531963)) (lf 761885) (lf 3547567)) (node (node (lf 10330573028832560988180) (lf 1062965523287736382) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 55531042054213) (lf 7047274535) (lf 3219847)) (node (node (lf 12282290311) (lf 1153011673955860492) (lf 12282290311) (lf 12282290311)) (lf 130306960662733) (lf 134706483601589) (lf 7379535382582227583000))) (node (node (node (lf 2483101701) (lf 102258876825644) (lf 2483101701) (lf 2483101701)) (node (lf 99517816152213) (lf 7674611236765148987428) (lf 99517816152213) (lf 99517816152213)) (lf 1777753) (lf 3490073)) (node (node (lf 13892706439) (lf 950360685840629772) (lf 13892706439) (lf 13892706439)) (node (lf 4362559517) (lf 1153051260133146692) (lf 4362559517) (lf 4362559517)) (lf 1585320401457315920) (lf 3408207)) (node (node (lf 10671579275) (lf 7674485120582419595272) (lf 10671579275) (lf 10671579275)) (lf 1630279) (lf 8255266859) (lf 100059182293020)) (node (node (lf 10994736881380184383522) (lf 1153051256375050252) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 8781650092566125297862) (lf 16577781943) (lf 109955994976284))) (node (node (node (lf 13221798021) (lf 837769590544482358) (lf 13221798021) (lf 13221798021)) (node (lf 65425170178103) (lf 8781587017975575740452) (lf 65425170178103) (lf 65425170178103)) (lf 14564270233) (lf 3211559)) (node (node (lf 46730922074117) (lf 1098994317488193556) (lf 46730922074117) (lf 46730922074117)) (lf 1564735) (lf 942187) (lf 3408225)) (node (node (lf 8191210140627843072142) (lf 7674647250169005228040) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 99135754527527676485861384) (lf 15906717924) (lf 100059182235664)) (node (node (lf 1400999) (lf 9002749779680795328532) (lf 1400999) (lf 1400999)) (lf 53331750395921) (lf 17114816699) (lf 954863182198259740))) (node (node (node (lf 13490004101) (lf 7822320309438543102010) (lf 13490004101) (lf 13490004101)) (node (lf 31339772813337) (lf 8707691958588081111082) (lf 31339772813337) (lf 31339772813337)) (lf 1728715) (lf 3309875)) (node (node (lf 954862087049461892) (lf 1062940778773078054) (lf 954862087049461892) (lf 954862087049461892)) (lf 12819325087) (lf 7047258149) (lf 3375473)) (node (node (lf 10773348923200854310916) (lf 8707502790911056789516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13758980235) (lf 13577312605488510992464) (lf 1144030862041055248)) (node (node (lf 92487031319406406334308386) (lf 936842191719497770) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1990867) (lf 2105598) (lf 123151745286172)))) (node (node (node (node (lf 548883) (lf 139646433361948) (lf 548883) (lf 548883)) (node (lf 64324987412517) (lf 1098992669026058320) (lf 64324987412517) (lf 64324987412517)) (lf 1777875) (lf 3375377)) (node (node (lf 9463480452) (lf 1004379691844468744) (lf 9463480452) (lf 9463480452)) (node (lf 34638576115755) (lf 1153051259327840312) (lf 34638576115755) (lf 34638576115755)) (lf 794719) (lf 3293509)) (node (node (lf 6789122479188201341064) (lf 140751649931332) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 97926681115941660810297348) (lf 1908841) (lf 3506557)) (node (node (lf 1368201) (lf 8707628891700623392780) (lf 1368201) (lf 1368201)) (lf 130305886822541) (lf 134706416484532) (lf 7600959361861928157208))) (node (node (node (lf 2483200005) (lf 112155286831148) (lf 2483200005) (lf 2483200005)) (node (lf 134702591025317) (lf 1153014974101405732) (lf 134702591025317) (lf 134702591025317)) (lf 5973385241) (lf 3408159)) (node (node (lf 44531361898505) (lf 950373879980359692) (lf 44531361898505) (lf 44531361898505)) (node (lf 483373) (lf 1153051260938453072) (lf 483373) (lf 483373)) (lf 141302345441441) (lf 3539279)) (node (node (lf 1946329101) (lf 765699906710355976) (lf 1946329101) (lf 1946329101)) (lf 13490512007) (lf 15906726059) (lf 4496818204)) (node (node (lf 15772115115) (lf 7674584203072756809742) (lf 15772115115) (lf 15772115115)) (lf 8781650092016033906830) (lf 13872496543863466164280) (lf 123151745122332))) (node (node (node (lf 2617319431) (lf 837769593765707830) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407757334) (lf 1153049058962374692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 680011) (lf 3326247)) (node (node (lf 83418980840616371656237074) (lf 116012436684880) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 35738356211743) (lf 1990885) (lf 3514795)) (node (node (lf 15033704606) (lf 7674728314962298044424) (lf 15033704606) (lf 15033704606)) (lf 128107668906181) (lf 1957999) (lf 113254932381712)) (node (node (lf 1564839) (lf 9003074038853966594068) (lf 1564839) (lf 1564839)) (lf 62127843385361) (lf 1711434936395595868) (lf 102258876825628))) (node (node (node (lf 2885787659) (lf 918836586081779770) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136281) (lf 8707746001783609655338) (lf 66524279136281) (lf 66524279136281)) (lf 1663131) (lf 3178809)) (node (node (lf 3691192343) (lf 950367284923760682) (lf 3691192343) (lf 3691192343)) (lf 140200551833759) (lf 7852564517) (lf 3482023)) (node (node (lf 15369412773) (lf 765699906978791436) (lf 15369412773) (lf 15369412773)) (lf 44535388872717) (lf 1990771) (lf 83567178907672)) (node (node (lf 102816485367955) (lf 140748898172970) (lf 102816485367955) (lf 102816485367955)) (lf 102762974726248130400632900) (lf 3162371) (lf 954873077803057180)))) (node (node (node (node (lf 1204357) (lf 9371765731446508404766) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 140753327358060) (lf 31339638464533) (lf 31339638464533)) (lf 1728711) (lf 3178773)) (node (node (lf 13691363460) (lf 950373879711924232) (lf 13691363460) (lf 13691363460)) (node (lf 138001260109995) (lf 8781713133058793504830) (lf 138001260109995) (lf 138001260109995)) (lf 1843423) (lf 3424585)) (node (node (lf 7969822190145161576584) (lf 1071986467847127148) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 112713432342661) (lf 13282196226605860044900) (lf 3441023)) (node (node (lf 1908901) (lf 7674701295563557027852) (lf 1908901) (lf 1908901)) (lf 8707800064226900869260) (lf 8121147507) (lf 9371873814539030609944))) (node (node (node (lf 10000343173) (lf 7516717100) (lf 10000343173) (lf 10000343173)) (node (lf 1098979476296319140) (lf 9002839860469435924516) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 8120901705) (lf 3522847)) (node (node (lf 3422724115) (lf 116009215311886) (lf 3422724115) (lf 3422724115)) (node (lf 4362444829) (lf 1153055660595642472) (lf 4362444829) (lf 4362444829)) (lf 9445746397716005191840) (lf 3473749)) (node (node (lf 34636696838159) (lf 6272631650169745866760) (lf 34636696838159) (lf 34636696838159)) (lf 57729796874309) (lf 1941613) (lf 13086752812)) (node (node (lf 59926403964965) (lf 7674728318260832927758) (lf 59926403964965) (lf 59926403964965)) (lf 44535523155985) (lf 2056315) (lf 837768490630152220))) (node (node (node (lf 13355786375) (lf 1144014369366868022) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669491) (lf 1153052357497307172) (lf 135802102669491) (lf 135802102669491)) (lf 614427) (lf 3260715)) (node (node (lf 117110136283283) (lf 134154579869812) (lf 117110136283283) (lf 117110136283283)) (lf 69823216705591) (lf 1990891) (lf 3309923)) (node (node (lf 352291) (lf 8707800026287440527368) (lf 352291) (lf 352291)) (lf 8560226109437932765320) (lf 17114718443) (lf 4295327760)) (node (node (lf 1958079) (lf 1062939682751217700) (lf 1958079) (lf 1958079)) (lf 123709085573321) (lf 14093884496544365527102) (lf 954865381221548060))) (node (node (node (lf 11476770955) (lf 954865383100809274) (lf 11476770955) (lf 11476770955)) (node (lf 11511056563710617616408) (lf 1153049059365027882) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 6510321749) (lf 3277117)) (node (node (lf 12282175639) (lf 1098994318964588586) (lf 12282175639) (lf 12282175639)) (lf 175926223028280) (lf 15638241477) (lf 3375481)) (node (node (lf 1324114369164140578) (lf 1044923083876270092) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 100344827939109294114947084) (lf 16846315699) (lf 954846689523630104)) (node (node (lf 133603213598867) (lf 855785095008075832) (lf 133603213598867) (lf 133603213598867)) (lf 9003002018649834406084) (lf 3260675) (lf 1008918473160097820)))) (node (node (node (node (lf 7158066364012550996100) (lf 98960341893164) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852171285) (lf 8707610890496253411364) (lf 7852171285) (lf 7852171285)) (lf 2023623) (lf 3375385)) (node (node (lf 43432789794823) (lf 116009215295500) (lf 43432789794823) (lf 43432789794823)) (node (lf 1126004372998013082) (lf 1153035866970128452) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 12986944728738600517712) (lf 3457357)) (node (node (lf 2080595987) (lf 720652915320127496) (lf 2080595987) (lf 2080595987)) (lf 7822338331541218279556) (lf 128108541542600) (lf 102258473984016)) (node (node (lf 1908873) (lf 9002947933666353479692) (lf 1908873) (lf 1908873)) (lf 100949364644900102929465414) (lf 8523800631) (lf 98959536521244))) (node (node (node (lf 11074117765) (lf 837768491032854580) (lf 11074117765) (lf 11074117765)) (node (lf 34638441930803) (lf 8707745998485074772004) (lf 34638441930803) (lf 34638441930803)) (lf 14564368585) (lf 3260709)) (node (node (lf 12013756563) (lf 950352989795991572) (lf 12013756563) (lf 12013756563)) (lf 434221) (lf 876645) (lf 3424599)) (node (node (lf 10551960982613777367054) (lf 7674593206973476683784) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 57729796874249) (lf 7584194605) (lf 900803493189845008)) (node (node (lf 3020201997) (lf 765699907515662356) (lf 3020201997) (lf 3020201997)) (lf 53331750412305) (lf 1007675) (lf 100059853537308))) (node (node (node (lf 9740205143286557491204) (lf 1008908577555349562) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076626847213796245654) (lf 8707718977986822127654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056413) (lf 3162419)) (node (node (lf 117110136283269) (lf 950352991003951142) (lf 117110136283269) (lf 117110136283269)) (lf 11732696719620923932726) (lf 1876069) (lf 3260777)) (node (node (lf 1466531) (lf 8781713103371979554824) (lf 1466531) (lf 1466531)) (lf 1663051) (lf 62129856946281) (lf 102262098051088)) (node (node (lf 16040583311) (lf 1062940782262845478) (lf 16040583311) (lf 16040583311)) (lf 696403) (lf 9445881521099733975230) (lf 109955995140124))) (node (node (node (lf 11476885643) (lf 954876376337989696) (lf 11476885643) (lf 11476885643)) (node (lf 101717107974297) (lf 7674728338052042227762) (lf 101717107974297) (lf 101717107974297)) (lf 6241820749) (lf 3375425)) (node (node (lf 12282159239) (lf 950373882933149752) (lf 12282159239) (lf 12282159239)) (lf 1630403) (lf 16443547845) (lf 3473785)) (node (node (lf 1499303) (lf 7674584201973245181964) (lf 1499303) (lf 1499303)) (lf 130305886871749) (lf 66528306159701) (lf 83567179038744)) (node (node (lf 8929061900174174208146) (lf 936853186835775550) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 9003002017000365523092) (lf 3514795) (lf 1008919572671741980))))) (node (node (node (node (node (lf 90119) (lf 1144030862041055260) (lf 90119) (lf 90119)) (node (lf 3557187621) (lf 1044949473497514064) (lf 3557187621) (lf 3557187621)) (lf 581655) (lf 3326217)) (node (node (lf 42334217707533) (lf 9371900864724097204300) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228341811) (lf 8707800052675719594040) (lf 4228341811) (lf 4228341811)) (lf 15101305045) (lf 3178821)) (node (node (lf 10330573028832560988168) (lf 950373883738456132) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 55531042086981) (lf 7449927719) (lf 3391869)) (node (node (lf 15503646887) (lf 7674593209172499939340) (lf 15503646887) (lf 15503646887)) (lf 121510062301325) (lf 134705544077493) (lf 8264979098121896673304))) (node (node (node (lf 4630585349) (lf 1008908577555300396) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573477) (lf 8560054952304818077732) (lf 134702322573477) (lf 134702322573477)) (lf 6510288981) (lf 3522841)) (node (node (lf 13892837519) (lf 950363984375562252) (lf 13892837519) (lf 13892837519)) (node (lf 532539) (lf 8707908152260916215888) (lf 532539) (lf 532539)) (lf 123709890896033) (lf 3440975)) (node (node (lf 12550660251) (lf 8707502788712033533960) (lf 12550660251) (lf 12550660251)) (lf 5302198343) (lf 16040960235) (lf 102258473984028)) (node (node (lf 10994736873683535806474) (lf 936836692953399310) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 8191291231262545068174) (lf 66528440295481) (lf 112155286667292))) (node (node (node (lf 7231862348606289805445) (lf 7379535399074901999670) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34638307680295) (lf 9002947946860493013028) (lf 34638307680295) (lf 34638307680295)) (lf 761931) (lf 3227943)) (node (node (lf 46732801155093) (lf 116009886548010) (lf 46732801155093) (lf 46732801155093)) (lf 35738356244535) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 8191210140077751713934) (lf 7674674271766769500168) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 128106595147973) (lf 15906717900) (lf 102258473926672)) (node (node (lf 1564843) (lf 8707610881700160389140) (lf 1564843) (lf 1564843)) (lf 62127843418129) (lf 16846315707) (lf 1008906378532012060))) (node (node (node (lf 13490135177) (lf 900822187572265018) (lf 13490135177) (lf 13490135177)) (node (lf 66524279136309) (lf 1153022671085568042) (lf 66524279136309) (lf 66524279136309)) (lf 2056403) (lf 3359031)) (node (node (lf 954862087250813060) (lf 950357389318963242) (lf 954862087250813060) (lf 954862087250813060)) (lf 17114325179) (lf 7852630117) (lf 3408241)) (node (node (lf 10773348927598900822020) (lf 720657313635139596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8634004080183119200394) (lf 1657386792662171728) (lf 83565836730392)) (node (node (lf 92487031301390908245950482) (lf 1044928582776586282) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1728659) (lf 17249059040) (lf 7516717084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 86865713922078) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825639461) (lf 1062977066146562152) (lf 3825639461) (lf 3825639461)) (lf 1777863) (lf 3408145)) (node (node (lf 112159649513604) (lf 116009215262728) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015911276715) (lf 7674728344649111994430) (lf 105015911276715) (lf 105015911276715)) (lf 778319) (lf 3342661)) (node (node (lf 7969714099905612644488) (lf 1062965524495695952) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 97926681115943859833552900) (lf 66528037642343) (lf 3359103)) (node (node (lf 1908903) (lf 8781415867995595816972) (lf 1908903) (lf 1908903)) (lf 130306960629901) (lf 1103514964915290292) (lf 7822320290746845429784))) (node (node (node (lf 4630683653) (lf 113254932676652) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025301) (lf 1153019372147982372) (lf 134702591025301) (lf 134702591025301)) (lf 6510288969) (lf 3440927)) (node (node (lf 44531361882121) (lf 1062965519932293132) (lf 44531361882121) (lf 44531361882121)) (node (lf 483357) (lf 1153052360450097232) (lf 483357) (lf 483357)) (lf 141302345375905) (lf 3375445)) (node (node (lf 10478164980977407000588) (lf 936836692550746120) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1646665) (lf 16040943787) (lf 13086752796)) (node (node (lf 15771984011) (lf 8707601871202370748430) (lf 15771984011) (lf 15771984011)) (lf 1712209) (lf 13872496543863466033208) (lf 7516553244))) (node (node (node (lf 2617368583) (lf 9371783759039157452854) (lf 2617368583) (lf 2617368583)) (node (lf 105015777091763) (lf 8781713118765142343716) (lf 105015777091763) (lf 105015777091763)) (lf 1007699) (lf 3162411)) (node (node (lf 83418980840614172431630340) (lf 122609506451536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 69823350956087) (lf 1876163) (lf 3539297)) (node (node (lf 15033704600) (lf 8707745983091911983112) (lf 15033704600) (lf 15033704600)) (lf 128106595131529) (lf 69826572574827) (lf 116553869918224)) (node (node (lf 1368207) (lf 1153051256911921172) (lf 1368207) (lf 1368207)) (lf 62128917192721) (lf 2089087) (lf 900822184887795740))) (node (node (node (lf 2885804043) (lf 7822347331036307374138) (lf 2885804043) (lf 2885804043)) (node (lf 66524816023605) (lf 8560226092389193351210) (lf 66524816023605) (lf 66524816023605)) (lf 2056347) (lf 3277113)) (node (node (lf 3691241495) (lf 1044951123436044330) (lf 3691241495) (lf 3691241495)) (lf 17114325151) (lf 6778560549) (lf 3506545)) (node (node (lf 1026919682161262724) (lf 828750301762093068) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 59928820162573) (lf 7852679219) (lf 900803493189877784)) (node (node (lf 133603213615283) (lf 936846589766008882) (lf 133603213615283) (lf 133603213615283)) (lf 102762089264516544363790356) (lf 3187075) (lf 109958679560220)))) (node (node (node (node (lf 1138823) (lf 837756396404949022) (lf 1138823) (lf 1138823)) (node (lf 64325255864357) (lf 140753461575790) (lf 64325255864357) (lf 64325255864357)) (lf 2023635) (lf 3195157)) (node (node (lf 1171471) (lf 1004417075240370184) (lf 1171471) (lf 1171471)) (node (lf 855786745484361882) (lf 1153051259730493502) (lf 855786745484361882) (lf 855786745484361882)) (lf 1827023) (lf 3457353)) (node (node (lf 7969822190145161560200) (lf 1099008065611399276) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 125908377247941) (lf 13282160193960349040712) (lf 3473791)) (node (node (lf 12416491657) (lf 7674728317161321299980) (lf 12416491657) (lf 12416491657)) (lf 8707854109071898132620) (lf 8523817079) (lf 1143997876692451352))) (node (node (node (lf 11074084997) (lf 8053588012) (lf 11074084997) (lf 11074084997)) (node (lf 1098979476296319124) (lf 7674701308757696561188) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 5973286937) (lf 3178789)) (node (node (lf 82814444134824463330082835) (lf 950352989393338382) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 532525) (lf 1153052362329145452) (lf 532525) (lf 532525)) (lf 9445746397716005126304) (lf 3490133)) (node (node (lf 10551960965571011592206) (lf 7674584199774221926408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 44535120437257) (lf 7584194667) (lf 1008906378532012067)) (node (node (lf 3020251149) (lf 8707745986390446866446) (lf 3020251149) (lf 3020251149)) (lf 62127843434569) (lf 1040507) (lf 98960341893148))) (node (node (node (lf 7305658333200028598407) (lf 900822184887844922) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010591510958326464662) (lf 1153055656032239652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1007643) (lf 3326251)) (node (node (lf 99516071190661) (lf 17181696160) (lf 99516071190661) (lf 99516071190661)) (lf 69823216705567) (lf 1925283) (lf 3342691)) (node (node (lf 417827) (lf 8781587002582412951560) (lf 417827) (lf 417827)) (lf 8560262138234951729288) (lf 17114718439) (lf 837769590141796368)) (node (node (lf 1958031) (lf 140748495519780) (lf 1958031) (lf 1958031)) (lf 123709085556937) (lf 14093884494345342271550) (lf 1008908577555300380))) (node (node (node (lf 13624254603) (lf 954873077803057216) (lf 13624254603) (lf 13624254603)) (node (lf 11511308769138242404404) (lf 8781713122063677227050) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 6510321741) (lf 3244351)) (node (node (lf 10671546515) (lf 140752455024682) (lf 10671546515) (lf 10671546515)) (lf 565315) (lf 16443613413) (lf 3408249)) (node (node (lf 1324114368157466630) (lf 1062937482385784844) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 100344827939109294114897932) (lf 9224480056519836713138) (lf 1008889885857382424)) (node (node (lf 6863008549520194945170) (lf 936849888300892216) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8117540287063797563540) (lf 3285391) (lf 112157702848540)))) (node (node (node (node (lf 1089541) (lf 918833285130780716) (lf 1089541) (lf 1089541)) (node (lf 64324987297813) (lf 1153012775078117412) (lf 64324987297813) (lf 64324987297813)) (lf 1630359) (lf 3408153)) (node (node (lf 10671480971) (lf 950350790235832332) (lf 10671480971) (lf 10671480971)) (node (lf 1126002723126591642) (lf 8707908145663846449220) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 12986944728738600517712) (lf 3490125)) (node (node (lf 2080595979) (lf 6051162634893771505672) (lf 2080595979) (lf 2080595979)) (lf 8412634141899923931268) (lf 1925227) (lf 102259078152208)) (node (node (lf 1044936279761125512) (lf 1153035863212032012) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 100948774286038799349235726) (lf 17114783987) (lf 100059182366748))) (node (node (node (lf 13221601413) (lf 918833285130879028) (lf 13221601413) (lf 13221601413)) (node (lf 31339772796967) (lf 1153029267752779812) (lf 31339772796967) (lf 31339772796967)) (lf 14564368537) (lf 3309861)) (node (node (lf 1220629) (lf 950360686377500692) (lf 1220629) (lf 1220629)) (lf 434205) (lf 942181) (lf 3490135)) (node (node (lf 8191075032088930599054) (lf 8707610875103090622472) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 99135754527527676485877828) (lf 62129722466349) (lf 927825091356721168)) (node (node (lf 7315234853) (lf 1062937482922655764) (lf 7315234853) (lf 7315234853)) (lf 62127843434513) (lf 8523833403) (lf 900819985864507420))) (node (node (node (lf 10268778631) (lf 102262634971194) (lf 10268778631) (lf 10268778631)) (node (lf 9076653869361651826838) (lf 7674728331454972461094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810587) (lf 3195187)) (node (node (lf 810731505810817156) (lf 950360687585460262) (lf 810731505810817156) (lf 810731505810817156)) (lf 12819325111) (lf 7315726437) (lf 3309929)) (node (node (lf 1351717) (lf 1153051256106614792) (lf 1351717) (lf 1351717)) (lf 5302231115) (lf 62129856946257) (lf 1144016568389681168)) (node (node (lf 1071961176328683662) (lf 801734202898137130) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 679955) (lf 9445881521099197104318) (lf 112155286831132))) (node (node (node (lf 13624500363) (lf 1008919572671742016) (lf 13624500363) (lf 13624500363)) (node (lf 12416639129) (lf 1153055656971763762) (lf 12416639129) (lf 12416639129)) (lf 761941) (lf 3440961)) (node (node (lf 1253401) (lf 1044951124375568440) (lf 1253401) (lf 1253401)) (lf 1663171) (lf 16443547813) (lf 3506553)) (node (node (lf 1368199) (lf 8560027917512914272268) (lf 1368199) (lf 1368199)) (lf 130305886871693) (lf 8121131093) (lf 7379517368183718068248)) (node (node (lf 8929061901273685835922) (lf 140750240350270) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 729159) (lf 3547567) (lf 113257214492700))))))
set_option maxRecDepth 524288 in
private def p17414 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c360b4863d0dc618645864b138a0a1462583c009126e0574368400b82ba002449b800b0da306f40d981bf124225044aa832380ea14b40d8400b801224dc111895909da0884494802d040205740a881690c6e1c0c321864f0da2002c19181ff0476093c128894b127a14e44a08075036214bc0e48957124a141c2bec04f02f514e614481a503461304003817a8647006400a808c80370fac4a6801b09f22c4a00dc015160e2c4a005c921044224a409686d1001224dc0a8822312b213b4100802d02d218f4371861902ba066c0c5827b12a624f40ff8015003602cc06883eb129a0fa4282812d001224dc0a884ed005a05a431d86f30c1618e438286db0c6e1c0c321853901160da4191831d09f20cbc4aa85190a2e15f400546d18446256426684d50b9615144aa4539801224dc0a88b248017002449b8151005a05a431d86f30a0a182c31b87030da2190c0968b2f0016001c263853901152cbe2828009126e05440bb4b2d865a007255fc523157d2cae0048937003e00c4016894d12520fcc05d80e4871713dc0048937003e00c40168029129a24a449082fb07e60e2a594c15109da086c0b14b1d92ae141c2918b1c964f193c32181a503461304592c00702ed2c8e0a881609643139455d4abd8ae62af258fc5270a8904a6095812900392c760aa86430c9e05dc00381a696371c4437a483f8a7620fa58cc52312ad17b62f6800e962f04a414d4b1582a608fc0f24b138b962552588c57312b12c3e27d8544961b032c585c0ff05052c260a9824102ea05cc283804f12ae076c4924b0787d20fac4a68af785f60e2e1c6832286fb0e2c1be84708cbb1854313c7030cb917fe2ff862695e70bec191468b8e06190a2f9c5f30c8d19c6085892e8a4314840d246178a5214ac23845f182b213fc2b9816f002a07ea004c191128e1a2c4948211001117be322851f8e0a1942004c189001100ae05a81e2801300ac4a5800912b213fc0ac851f050a0a1c4a2822715ed147e49e802b1296147c4a08191128e0bcc120800912b213fc0a9868b125217c4490812d039607244ab89250a0e013c0bd86430bde19c416181c112aa182629685448be324f40c889470056252c120800912b213fc0a9868b125205642f8451f8322251c015894b05e624f4120800912b213fc0a9868b12520564144851f124217c601e816f032a089c4a989450a0a02d42f8451f825a01b40db82c303462c0c338402b927a054c34589290322251c28f8955038e25040dc8617003e00f40228921129a0e54096806d09d20dc440f802b0116251430480b5047e0a2c2f7865d03c5185e0048959038e250427f893d02a61a2c4948191128e05640b78195044e254c4a28505016a08fc14585f183c6197c2f8864502e9147e28f81c7128200244ac815909fe06dc490803d02de089c4a2828b127a054c0c88947047e1a2c49480b503c6197c2f88645032a254c28286168a3f24f4004895909fe054c2a2851f0a4e14b44ab89410a0e074c492806f034e1b7632885f10c8a2bca004c93d00121b740ca89528dbb06444a382411296054c28285cb12aa13ec2a2851f0a5a25040e9892500de2bcc32285f10ca206a415681a68d0f0bec0228501063d185e57981d3124917de26a85448a2b0bec02285010641002649e81530d1624a40c88947032a254c27085a90a0a00241f483eb129a0bec022850106420cbc28c8b070db1002649e819512a614140c889470b5213842bc868b1252225428a894d05f6011428080090a320cbc190831f09160fe421d85eb12b500262d481530db21b6c36e85ef0be217dc32186170cde0d6c13b800100120ae406845158d1624a4017819512a614140c889470b52054c58382f709c21a1c36c830f0a2a0da429d854712a9186e0a981748bf717ec30d4b078bde2c16321817496071c0c3274b0192a614140ba468b8322251c0ac80410d16255427d816f031206541008225046224f44a9894512b2054c282823f0ade15142968941051605d40f28aff8c8a2bf6382865e8d171a2c118839a8d1701040ac816f09fe0e6e2e58958872b0e6c22d8394805700ac17b8225044e24a44ac812d07d6022c187860b0de61a2a57dc57303f92be6275802d02d101fe299807f03612bde2b981fd002a05ba57ac5f30da6131a2a5c487087612ca2a3c5470996152a579c155009e05da578c7110c552bbe113858e95db24dc10c892895d70134282817692a30bdc018830f0616254419a83eb125125464ac833512a12ba603f847095cf15cc279858895cb0bd437c86fb0cfd1a5e3768696915312541e98361074d0d3603a808c868f0d341a38422914f229c454842295c717242e384da904f209c0a38ae1824a00721adc50502f10d561ad840f06a92b7e222811295bb111408a4adb8d8a1aae38486b08bfb17f43554ad98502036c0894ad7892e0ca41b083d1074d2b5624a83d506520eaa569c329092a0f541d34ad18b8a177a567c49507ae12242584acd8932168c2e285e303b60a72565c5d3053318cc3668718822f14cc238410d822e104c0864297853211bc14b482781ee048c0a342a5854a0ad63eb82a30f590a9615282b5104d2b260938140958f10e413685ae958b0b345604ac3891a109c23a84a0958303bc09c407780e601dc2384abf82aa0a240d24abd817607ea55dc15102c9) (ReplayFast.packedGroup 6 0x18e4328865f009225041438009126e06fc00589450116252c0e2893d048e002449b820702a2078c00181688093054414681b50a410016322808b1296002449b800512a6066c4a3806b031e24f2002c64502c22554004893702a201244a38095000a00c401684c7129a24a42b684fd045e0fcc2c740498116252c0058945001224dc0a882030092250414681b50126148204ac08b1296002c4a28009126e05441038095036625040e481c5124a24f4027824702160d6a0b0c38b0116252c0058945001224dc0a88207012a06cc4a081c9038a249449e804f048e068a04ac00b128a002449b82070116252c143815102d218dc38186430c9e06940b18941127a0724123857d124902460bd80070351022e04581cd1279022e0e38941001625140048937040e06cc0e38941001224dc114808b0c6e249438181dd163901ae120850700d501f603e84708017057400582510122002c0e3894103e2002449b81cd03a624f40458924801702440058947001224dc142828f1282083c0d982830451024612781610c1624840048937112a225c0df81b312aa2504149829503ea058430589210016251c004893702a201d4047820f003e00fc4a684ef02160122009c0910026025210ac6790dc619520b1c1c5003625020b0c24f050a252c0058947001224dc0a882531282085449e8241164e1c0c31b825503d6083c004893702a2058c0b084ed1656256212ac00b128e0bcc411421584a6250412782850016251c0ae8009126e05440c7895309ca05f40e889570a46069432986f30c76058c1008215042e24a455e895884a7002c4a38009126e083c02486430e0618dc114424f82ba0944005894712960bcc0f888250512250411486370e06190c127425180121b4449b400182a219b433787030dc6190c31e817502e612ec0008166849f002c024894683e3002c4a38009126e085410b892912b205740f84229801224dc0a882288117013c0a8824f02ee12ec26081630116069a127c1510c86191438187050c6e19440b184bd034d08a60b18b2902c213ac4ac838b12a907e6371867483e302ec1148afa834f01bc0d340b3890e0fe2035c15102e901260e281c7127a2c244a5400b80d6094449e824f129608ec004893702a2002c4948aed005a01244a080b3039607244ab89250a0e013c0d1c17b0217190c381863702cd02ce004893709ca2cba024c009126e24a40168151036607c4381863703f1002e024800b001224dc44a8897021625340d189410366225c44a800b0092042c4a681a3128201ac128893d049e252c11d8009126e05440f887030c6e07e40048937005224841c680b2834713e414982950a5a0df42a4410b80d6094449e824f129608ec004893702a213bc018810b128206cc0d186370e0607c6321864f0a71068e0048abb126d006e00489370366054400d410b80d6094449e8049001608ec44a889705260a54085860b124207d4059410b801224dc01884ef02a2072c0e48957124a141c027817b0c861c0c31b8164809301ac128893d049e252c00581f104aa094c0f5823b02ba002449b815112aa06fc0d186370e06190c327810b0a7224844a08049129a0e541b8882d0566207a024c23b05f60a440d58048852325541f9839a844313040bd4049801224dc0a88043003a01241a3817b09ea14144a941a3801224dc035800b03e207ac0d18029021624820d1c009126e06fc2758aba821700ec33880de816700ec04a40938ca61bcc31d816280d701ac4aa80b302160e6a045cb030c6d01ae00489370166042c4ac84ed00160a140a8808b00d604ac14982911282252c1c781b3012605a431b87030c9e006e55f801b0345024e0048937003e00c4014894d12420e34049410b82ba088c2b981fa811702cc005815d001224dc0a885290aea0a540fd89410402088411181b31252256401684ed02d218fc360868d001224dc4ac84ed0a8a151c27c84f106d225344a8895280d702cc0048937112a225c2a3836906fa07d44a6892109de00c4035860b0116182c0048937006213bc17b80b302a20e3c085816907d218fc1878af98d821a32305c009037a24da045c009126e0544045860b0de618ec1c7816880d701b4035894103922492085c12d125224bc110810b01c50e3e0ae8009126e080410d8b1103f50dfe3458636850718dc381864f001224dc0a881d5163206920fccb2f00122c8449b40b38032005405e80b30016002449b8895112e06f40d981bf124225044aa8295012607d61bf838f08e102ce00480bb1252002c0fa81ed0166005400c8aed03f225541418af912b213dc2c54af9801224dc016815109da2c32141c12d011a24820fcc39b017600245768929001607d40f680b31616002449b815115f218f43718619005a033c1f4858c803701bc4ab81d71249002e00489370016057458081f90ae625640fb80bb1252087c583815109da00b40b4863d0dc618640598b25050604b407f89210036033a580c251127a08ec583800b02ba002449b8b0512b22bec05d892915da00b45978009126e05442728505160205a2582cb05165f066c4a94b05801224dc128893d04762c1c2828b29160318dc3818009126e05445824347801224dc0a88895112e0c841a38b00964b2c1c005815d001224dc0a881f903ee15cc05980bb12b224a4276802d043e)) (q (ReplayFast.packedGroup 6 0xf841fe43f787c20fda1b3c3e107f50bfe17f8366863b0bec18e431f85f60c7a1d3c497074d12e624a84b88363056c0d843a9892e0ea21d2c49707490eae24b83aa875b125c1d645e38932178a2edc4990bb5177e24c85de83fb05740fe41ff82ba07fa0fdc15d03f507de0ae81f6828b126c0a2413f893604fa0a0c49b0281050e24d81428bbb12642ee45e189321782334c4410e19167e170866887eb167c1fa432382b60c8a03fc15b00fd225e2208ace828f126c0a348958656108a40fc13708aa0e7a31ac6350b5d1c3e0f588248e1b125424483d709651a4e349861f0206101c1a183cd0ea91a7e366869e8e0f0afc40e4169893217140b446558872121432a44a1891a1282379c09310451ac62cb85b709220f74215857f0b561bd437b87110e121c3c35887070ba20fb42e68553060214d429d882f105a0d8424483d307211bae15788248cc309f406d86608daf124c0758138812b025417a4695817e0e2a342c6fb0d2918a634286288da71c44248870f0ba51b462df849105aa16742e946cf8b4612642a682eb0bc51b2e2cd85b087df0f741f7410b8926042a35dc32706851ade41788a910591ace2b586f90df61ba22fcc00f0d8217e2049c2e301251aa623d811b0407124c10146a389260b64560468d8b2e166c41c8823001b126400646838b26166c21180f51045188e34b86228c231a1430844818e221a8a064c3dd085603242c1848107e10df61f0837c80930f8402446818dda1baa049c1eb04fa024a1fcc3e107f1096612c87068ceb0b8c0938acd0cd1198e24886628ccf10e433346718ca216ba336c1eb052e076412b465587ba030c32a40dd81aa08dc2c2858709b5035606e80d5003919a624d80fb024e051a2bac48d08f216dc2ba4667820a002c2d742598e121bda12bc25708420962329c5b70b2e0f74215857f0ca5152e2a585aa8cc72b2c09c466181ea10fc088465f88ba117c14d465787ba19562bf83f08453126c114400d85c60032085c13902160bd2129c2e304a5194e1f886b10d6e1c2436686f70e261c342d585d10aba1732328c6ab0ded18ee31d82488c9f1c4433346478dee16ba321c5550c5518ee58d86668c6b095437a46338e221aec205462b8b3e168426d428d851a0bd2312c457049d188634286828c171c5c2f7c6ed0d511706061857f02f515f602d81068533124c16c82988aef12342cd85bf05aa15d62e98283094115b624d82e915910fe606d83f8893b10d428985b083e72b8c0f9422f885e0f2424e41f385be0a6c14e81f3045d152e2028342853316dc14c8ac081670f840594203840603ac36781390a931a1431a4539843628ba290c6fb0cd1140e37d862089bb14ec55c42998532093a262c1e1053512f633e86810e221b3431586cb0272112c2504095812a1c3a048c49b05ca024225dc5c30b82136a1fac3e50b8215da1cdc4990b8a0ba42f1438f87c2122c1fc438b87c20fe21bec31107e90d6e2788544868f0f841fa430f8d9a1b2a148c5550aae136a147c1d9052d05ee21683dd02f50a3636586cd0d010a0e36182558e221c3a129c1eb04b50946248859d059e174a127c4910b3a0b642e9422f835a136a114c2e101f62b22110c18704c1080e21984a083e30ca41ac41d18e121c1a0e7c547010a14ec4bb41b5868a069635887090d25068e37d86b282f70fc408281758d621c2430f416985ce17720b2c0f50221058e366863282c31b2c36686fe821718ac04ac7110cf9024e07a85a304b502460788ac8811712542a5406b80620592024c48b06220fda00dc2730872041a006c5c50b461772005c6ff000b1b3431240038116252c0058945050e002c4a2800312b215bc004893709da08340a8801b128201ac49e81d1039e01244ab892500de06a432986f30cc21b4c0f4800d098e140c002406b803625040058945000625642b78009126e0834045894b02a2091c0f286630dc6192432a806b124a075c4ab85230a0e0242035c06f009e08840d4401b8016251400189590ade002449b820d0116252c0a881c9038a072c492893d12ae091c027850703ca2bfc0bd4003801224dc035800309ba13ac4aa860900d6000c045894b0016251400489371282024c49281cf127a006c12386530de6025200dc08b1296002c4a2828d0035025625d81510c8e05d2049c08b0126002449b806b000613944a98097031e077a049c06b000612ec045894b00162514004893702a2072c0e881d7128224f4492828d048e013c037817b0bde06a2035c08b1296002c4a28009126e05442608049127a091c03589570396075c4a08925051a013c0bd86450e0a194400d406b80162514045894b050e002449b8151009224f4260800b128a022c4a582470a4625040e48925009e05ec32287050cbe131410381e4809307140e88b191281000e045894b001625140018049048e08f449e818b128d0126045894b00162514004893702a201244ab81cb03a2075c4a0893d124a0a34027806f0352194c379864702e501262838503127a00160c789528007022c4a5800b128a002449b815102c22554002895700061b5c33d864d0cae01244a081c9038a249449e804f048e05ea002c08b1296002c4a28009126e05440e581d103ae250449e89250092091c02786530be605ea001c16112aa022c4a5800b128a002449b80050e0a) (ReplayFast.packedGroup 6 0x11ec08980e908321a0c2054423880e0c9c09b882f012e108a25ec0190b2e166c379883888f7103c20f8112819320cc41a87a3019220ac1e48831084e11d424f86c70d3220dc2f585130afe0abc2d5868d104910ce34286990a95106e2808af287df101c1cf434187621b8a064c8310f4600640338445106611d421384a10d8a1b1c3558699106e03242bf8827103a0fc41808281017e2b7c20c841b083e1a0c1ab850d0b550bb61768839074612f436780ef10450bb62a983a30742101c081c455026d030e12a84810b6e154c2e884050745006606180190eaa20d408183cd078e20ac334882c839f0c042bc8346820720d4061877d0eaa00640e784890cd220ac02d8437020620c4045843b07a612c44178327106e179428986930686208c3488af109022b1c40782ed01f605040a2846f012e1b3c1d141038efa00640618669105610dc3aa805b0f4620dc32a851302061ad4203893c81bb10741d640c38efa1e8c3aa8833106a0f3c23d86c70a061a1434c80c3106210cc00c81cf09160fbc415805b106e144c1a18407080a0d0406e43ef8efa1e8c419847b0d8e1a640618831003210f41be857900920abc41b80bf104a037438680eb1582208a0e7c8350eaa1e8c00c882d0026073a061c7a30efa030c41984330eaa20d41e784c7106d06d6181847d036a0fba564c67107e10d062d580bf0681124624880ed0b3a17d438c85d08c170e7430585d0958308a440749598a06252a4a2c42102811bae193809912961a141a143fb88a617321a0c4370af20fec1808345128a0d0200cc019029e12bc41a87550efa2b04415805b106e144c375882f07a620b42a3853b156606744af46eb8efa1d54560882b00b610dc41b88350a261a4c4118019029e12bc1d7832706861a44578848104aa2b1c40789591072168c37549598b6e165c4ac46eb8dd61e8a563c0eb158b026425e4abf905a151c009853b157d2b0e38387a28dd70bbc2ee85c50dd52b0600c814f07ae20b441a853b0a8e12bc3aa87a300262afe04289a4957b17bc3184a2f8712023a4acc5530ba1255e180850d06ad00e601c80330729255628d8af292a700ec046495188ae174a351c1ab0539189657882550c4a1a8a49ec69706851b3621d86cc8e1f165c2e84365812e254202ac29508e100660a784950eaa1df441a87a3029601a424480191056016c21b83cd000620dc289836510620f8421d86cd0bca0154349c93d00161b2a1b2c513086e030c32a86ab0d25037e093814680d320d43aa882d078e01a200cc4410f4612543be8489112e20dc2f2870f10620f84360804906fa0c4401d808d00320d9403b80df0722170c2c385448e1f030c0bd826304da09c4411881d01f60bb42d182af0e1e096a034c7a3106a1d5441680130a8e021429d899a80ab208c2d1805500d1254604c882f06c215641d4494d868a06941f6494b8c5e1a9c25e48a9927a002c386424f85b222a41274945880e16a408349418b2e174a34ac5790d291b2e13686ca927b03b4136810680d303f4034454b8afe144c2a5493789ee1512494c36308e122a638c81630279209e23a857f15862b6c1f6481f95e204da354c283094117f618183ef06e61a7435a41758bfa1bba06ec77d08661b1c281810504e22074136882304c6131c1578831104a08a440780dd0d5205d441c471181ee0072384c5970b6e174a37dc46d0759191e27e831e8b2319441f6458d86c20e92216c591099a16320bdc42d0afe11fc1f8817b0d56102432346f98b3610b41ee857f08fe1c3437a86f70c661aac19983ec8dc311541cf44c788ea15fc24f8adb07e10b162fc84c682eb0b1416b81748a5f13d418f41838a1a144c1aa882a82eb1b8441241038872030c32a8175020506060be825e82731bec2d540dd8b46046c39987350d862bc409c82af058a20940f585c504ae0a5c14d85e303060604095852f01b91bb634c86ed0df20c042bc83fa8e0b17b430a4703808a14040b746fb880a0cfa37cc5130b651bb634286990a260cfc20285b08dc70d7c1ce447b88f622a2370c17d0dab07ac12b442386c20e9a07ec03500720fda02ac0fd00aa108a366c48707f91b06245831106fa0e541c984f706c6151225ec48f103d123624684bc8d7f126c4134577886215da035c4ef00d5069e0a981a68057055c01546bd887e2b6209dc493027505ce0a98172894b123425241e782ae079a0f2c15703c907a60ab81e883c7055c0f1417782a605da0d4c15503510c2e17b830a861b0bdc186439f891e0e7a1f8c3dd07e10fb61ee83ec8947123425145d38922174a09bc493026d04f6249813c8bab12442ea45d1892217421d1c48f07450e76247839c8743123c1d0416782a2059a2fac6cd0be91a2638286888c731c1431c469d8dda1a72205c6fb08151a6637d86f88d1f1c2434c46598e12196205bc711016d19ee33d86e08cf319ec34746058d821812337c6e30cf11866371866e8c271b8c30c45ed8e0617b2263c6d5098d102e35e840a8beb1afc20540b78c2602da007c5f5001d2496282817982a605e2117c48d045d24860778139892604e2454c433093f123424f437d887a122c1be45d78922175a386c59b158d17c62498ac4896f089c2f844b589322b420b7c15902dd0c8617d83208967125425b44b1892a12d224bc49509650ff624a84b087f7))) (q (q (ReplayFast.packedGroup 6 0x12d2321c4390209190621c81a28c6b10e431a870c873b114c1ce46358d2a0412073c59b01cd0eae1d583a9083e11b40a3462d887a01220a1c03b007e0fda07cc0f7028a050c07c8ae08c5300f421646258bba190c2ef45fd8b9a021c49e45d188d60e42091c127028503de09180f7028101a6034830a8ae3181436f454b88d6177a29cc0f90e21146e21584350f1d0a6614c85b0898f15fc26344dd891e0c9c14c44c78ce20fb225ec59b07e112ee020847b89fe05ba103c207041614e2103c20714ad10b627d816e884716dc31a85d282c316bc0b0849e87f7112c2248662840f081c53f43f1885615fc23f8ac881cf03b433340e380ce09fc07a8adc802b039c00a80e287df00f404643658a5a2c3a18ec6250d850bb6124864f0c390afe2bf88a8855f10840a341a380b6144c349412185a604843618af1124104fe01e816e8207171414d40e98132040c1d040c9835a0a7204fc099026d021629d87a680d319e43204019810a00643678ac3013e021406484870032110c1fb838b09fa01a4140810d01fa019c18f409f958600640648069010a121c221838b01160fdc334882b07a620bc19388350af20c041d783e1092a20dc21a851305020cfc0888697083e1bf441940858f461c1c418809f010a02fc064801901ae0a04074882f027e20ac18e882d00d220d4181853b0a8e280a09fc44307aa019c194812586a625541ac40e9905a0d7c09280e9085620da092c82d076620d2074c47d01d220ac2fe853b106903a623e806900320324221849500ce2b7420c841f106a14ec41b857f0d060fc435a86ab0d3a1bdc1b989570b550216561809f00d20212069c3ed0ca216aa042c82d106200643d18281021a019c0318755002620ac18e8085060625c204fc069003203a40d1880f01e2027c56180190192110c399873501a6035c00e805f0502045204fc01901e201a4092809f027d068e07480bf106211fc03480c90cd220ac00c84430912125c1e9882f064e20d421483af0eaa026441b857f0a260fc435581a30dee252c20485aa81d320c403480190192110c3d180e9101e03c4566811081d301a40648669105600642218489092e0f4c4178327106a10a41d78755013220dc15f881d05020434088805901d210cc4a542998bea1bfa10bc3ef026d060e4c9821712f904be57a867280d304bc00c80c90f460524407811b0eaa20d403488390b6e060c36683fb075e0f4c44b882f1056154c04c832707461ab42f785490e2e04dc20485d083071794034c835019204bc24380190f46110c03486cd07f60ebc1e98897105e20ac0c18299106e10d42898579064e00640648149101e1d5404c830109fa1b8c31786a7055e15c417641838192060c0974069819204bc24380190f46110c034829995820fda034c0c9106e1cd43998019092a110c0978487095e01a43d18423105610d441a85130eaa0f3414c85790292203c1b283010dc60abc383442387c2019c02483110d8203641a98355011a0cac28d84bb00ed0a660648183890e00643d1844315820e2a097c837106203243d18485106a04bc41c85e50d620fec2898897105504be41a8831106e10ac14c842d003203240a4880f0eaa060c1d784af07f6225c1e9882b105e0264157812f00b210ca097c299085a00640648149101e1d540c184af07f60f4c4178099055e225c4158327106220dc2158acf07ba124c2218495025e02fc26343fb906a1e8c55f8754830720d4418883708560a642168579003203243d184850292203c3aa806906ca0abc0d183f1017e060c02c806710560f3421942af803203243d18149101e046c3178137055e03bc3798824830720dc5678831003203242218495022611ec07484190d06060a14cc01910620a6405f8109106e04be06480190eaa1e8c2428149101e046c215857f07e21ae4314812f010a20b435586f7057e20741578825097a16ac24988350ca6144c41c882b01260f5c41180ef03050a6641b801901921e8c0a4880f023620c421582bf103a15fc1ee848509261d5441a829900b2019c41583cd0a2610cc358894d0c5e1a9c41c8303055e20b441284bd012616ac41186f501de18cc2a5832508460f4c4174299906a20c42bf842b159e0f7400c80c90f460524407811b09261d542218495022611ec074841901ea1a0c41182991072060c1d784af12c20fec26e83d707a620ac41783330132131c4a544dd906a20b42a384dc87f715fc215801901921e8c2428149101e046c3aa83ed0d5e1ad40d18af10d3a1c2c09b83fb012e026435b4183906a15fc215801901921e8c2428149101e046c3aa806906ca04dc316862f0d561a641f685ab0602060a567c0190f462b3614087068ae315c42c54acb80e20232133c2670b5d2b0606d8706939f17142f148338d0616aa3bec3290749032600c80c90d9e17ac419883508f20064064843f106e10c425086c70d321a143be882b0792144c4e7882d0a8e14ec1ed8aac939f122c1c783f70af20c0409c477d8f4620cc41a8479106e10c425086c503a21a3c00c85eb019210fc024882d0a8e0f0c29d89cf0efa15e42e6812d127b114c1ba477d803210fc024882d06ce0c041bb80850ea91b8e34c868502710fee29d83fb06e51b3e06d8ac28d231084088468d88da0e5a32ac1470147027c051801c8a970c9c56244c78032) (ReplayFast.packedGroup 6 0x19ae2cd80ef049219ac18781630ea11d4e2e986f50dfe2bc418787518be2128622584a082c311e4218816082eb15a40ba83a28e7f026421a859b059a03bc2f7813c8c1f03ac30740c7818e05ea39ec73d077e0f343c6473d8e7a0edc39f45db81d60ebc3fb87ef0ea20f4c02d85db0ffd1c262f286228de30b3417389fe8ddf0ae415982b70f39073e28984350d32073c202849c88fb0f0423e46118ad6184437842d785b20b5a23ec47d0606144c09c46b58a9a0b9c2f142ff85fe11c2350c5a511291a162d182e3139d04e621a813881a710ac06945af878e021c342837482730fb435a86ab0d2e1bdc09c453395ca16ba17fc5c50bfa0a7429982fe8d3f0b44384420984e608241da468f8df20afa059c43b01650bf617e8b2c8ccf07ac3334685816218443504125824a00fc1a9466784f608da19fc27b02fa1a7a0e7c6990d0a16cc0e7833e876b09cc0758666823f09cc1538369076a14ec34786ef0daa047c35288488ddf0a9c15b87528d4b09ec2a386d28d1f0f1c1d98758876b09cc153875d10e20ed408f8541105119fe13d89f68ccf166c16682ed0cfe0bd21aec3d5054e1b542ac877d08d6184c425884d06ba2082309c5a305d6178a307c05b0bb702641938959003510b613984390b2e0b4421644d9854e1d7c38e810486eb0f1c043853f06e90d761e38483010e1a3c1ae860f012e02c21a2c345001609661808579099d047e24180eb0872026408f840504b216bc22b881f0de9047e04c835f090620cc1cf845709b21a92005c43900b6144c083800b080101462d182eb0bc1003e028811d023e003c30980ca8ba7166c13585ae87bf13c428e42ed84e61a64281852107be1c342ed801b049209342b780b503d22bfc40d420b8afe1b52104c2cd0b3603ac104821d04160bb432142098b3603ac38682090ccd041613980eb0872124c2cb82d10b6e174c37787150e321bd430e81630b5e006c082857f01a11bbe57882550ddd18ee10c8a348413082431d46b182b21ac220dc045083510b62d786f515e209544a886d686970104216431f869603f418f452f8a262aa21a4c3490a5d195e2158656910300c4277830d15f218fc03582bd02cd21862e58ab28ccf03ac333484f81320e7a26ac84f13f1132e26584d50b11213e4df8101126106160c2825e9073213c41c45c3893201fc03a84710b8606c2427c4cd09aa150a12cc2590b5d023e03a808e907313dc2c440a5814a0072347c57f093d0ec61d8888084cf166c13345fd89321714574829c893f074434784830a8217f21e2c3c5093d20de20884131059206607e810e902b15fc40a47a3859a0b2442746958f461a5440c471785a216dc38487130e2e1c6c0e886810c4217342b585a905e907c622083d503e120d64fa84af150120ce1af8099026e2af41cf46b38d6616c2417caf104aa20ba36ac2cd04e62b94386467d81d609cc33e46d38daa27e233ec59705a20bd4085867d08ae1b4a417c2d10ddf250422b86d68dab2a342578a868d3f0b7c36a435d8a7e2b4c56a835d0a9a0dd434f882e86ef0f1c043853f06ee15ac34fc69f0ddd096612c85cc906326bc0d989b2905f14fc2b3459188561642348c4110d21209e07980568d2b0b2434a46f38bd605a22d6c0f50de510062d684010b6506d61e085130369205623e842b0a260c0c2c8c5910b65060617585a301ea09fc0c04735847208cc2b981fe821b0a0408646cb85ca048a353c40f092d1a5616382cb1029093e077824e836b10a40da4671859e1cd2102c2050d4d109e213882687bf10e436540b787be02da1f9c4fd07e517062db82508a37122433841518872146a035c15100d512ee21d882e846308c425d45bf8b7e0b2c4a043f583de0fd2242c4850b8117562a9839d0ba908be11783c90d921a042b542538b46094a2c5c0f500ce1af226cc1d10b99133e21d8487068d0bee17d84d9099e10fc1fb834701b6162a349c6950d25057e0af81bf0ce5176e13986428a5302e42a185290bb520be24383f6905b05f416f825e87e70fcc19044498a7a159a101c44908ae080a415c23909ee08cc2b98588904b00fc27c8af69047089414d481d838a142a40dc15315d5205e408829a8eab23dc0dc891a8d831b043aa4811838e0a7a3aac75511ad0b4e169881a85af0b5c422480f86fe1c123d1c2d1059e0b2c4084755893212542f3473585b20b5440b4733809a1b8a169c2d310c11c462b781e48e0f01340bc4705809e1b8a379c27d02291b8e28381768d9f013c366c50502ed1b0624a849b02991ae628b864d8cf61932014c02916451ade22184b08d6308d41f982328d5f00a455d459f814e167a05cc5270a8501e605c8079003910be21784a48d4f15bc58a469d8d3a28b40de89908d3b06dc0d989848d2b06dc0d9897c8d2726240de8a248d0725e40de89d68ce719cc0db81bd145119ce4c681b3130119c61e983fc8ca725b40d989688c6b01dc4a9463180be00720a1c07702860232311c487087612c224fc477093d0fee23c84a0863b010402283f685f303bc2cd843105b20fec18e84a081a3008c36b813d08a2046c08f811d0096102c06882f90e09039e34c85030c69012621e837d009215e405f80e68497054c0ab824a8bdf18c42f7862f0926194a1a2c4390a26016c08386230689194e04c8327081611341cf46518ab2)) (q (ReplayFast.packedGroup 6 0x20042cd82cd02720fea07ec43901d609cc1008493091603f41fd86c30d8e2bc42818643020e02fc316810f0f7e1cc4068410f87921bb207ec80b0de21f1a04ec43901d609cc3e48809059a027204dc2b9021d003600785eb0dde0ae40064047801e17ac02383e90afe286441c8a1502360ae404d853b02a1011e15c811b008e026c00785eb01f903462cd82cd01a1011e08d82b9008e026e15387d0808f046c15c811f001e17ac37782b90236054429d8a150136168c294858709e2286450885a9008d054615387d882370ae400785eb0dde0804142800d02361fd43b887c108620fec075859b059a04e617686c68237003c2f586ef0572003407ec0fd0a76151c50a410f8ef61bc43b440fd90121f24218826b059a03bc04ec48d05e90036006809b8ef60166139804784f627ea007c00f0d3e1c5434c87130d56173c04d84430dde179431186b7097211cc24483af008e10ac2bf86570ba60ae405f82b701aa1e7a023c2b910061fcc29d8716801f0ae4023809b01fe1bbc100809d001e046c22185ad01ea035405f82a70fb201643e8866909121f3c24b87470a260f341e9810f0fa501661538059036a038c3e7409d854e027404d84430912125c1e983af0cd21bbc02382b901fa1eec3e987470e7e1f3a04ec047057204e415382b9008e1f54377809b0886121c06d809c8273022c08fc2a70fa9046e15387ba81fb19840c08806808f1bbc100809b01fe011c15c800f088603f433484890d6e125c2f283af07a6024c2e287c30f921efc3a28513021e0c9c04c84210d6a05d207ec6ef0402026c07f80470572003c1f4811b01f9003e2bf847f08560f74249859b04d60b3407785d3098e0fc437a82f7005e2bc432786330be204f4125800e8237026c377809308a9043605a81e30cba032a07ec5e504b21fe206ac27d02c9011e377809b0886011c15c880701261f1406a866909121fb424b874f075e0f4c39f87fa81ab1bbc04d80930f8a0b343f9880301aa0f1c3a740d581261f14135828113f60b9c41a40478dde026c22186c107c2022c311848701b603542f282fb097617141c1837908e20a0408880f3008e057435840d581361bbc06d808b090e110c04ec4bb071613f418f810c8137026c33e828f01361a7c38c81630e2a148428182d10b2e1bbc100809d04e603ac21681050c861b5c2bc824b017e046c3338724813b026c34f87150d320b442e785e50c4627fc04e842b0afe0ae42e982df0ed1027615c87748137047c24486690dde080404d87090bca12c425983af07a6027422b82a709b221a43078872813b054404e827301d627ec13d80d501fa121414c40fd90a622140d1876481ab22241058854813b1e5c3c887410f2a144c39f8a110f06066c41b409b8cd21bbc24980d502a20ae407e825304e603ac15381d904c215fc04d809d00161a3c3ab409d8412211a04dc6ef054e076413084890b46026c24b841304f605f4175409b84e605ec06080c50afe11fc1ee82a701d6124c1d783d305c6144c00581390b661c7438f8759060a1bdc37f8699064e07442fa894b0b32165404e809b058a16ec29b85cc85c719a43e7426184e619a4432875b03460f34130884a83b309cc15380eb0cd2219c43a875d00b611fc2bf801b0c3a187c2ff8af109021aac38083ed0b660cc419a8ac703b221c2147c2b90cc5094e15c866301fb0ae433480d502a21bbc12980fd067e0a3c14cc57f01d6124c14c87450d1e1d2a14cc0eb04e6002c36a87be851f1fb43a781a30f8903f618e84890cd20da42ed80fd092d094e3bc825303b219a439e876f0ed21cec39f877284a719a40a884890b460b8c3ba876f0e76273c23f857f0a260f342a681390ad21b943748af109021a6421985b30b560ccc1318409158a094c3b984130ea10986307867f07a621ba0ecc5590d4d03f6209841105c607ac4e7828f04c1035633483690116035415382b901fa03ac13983af0bb61f3c1a2874681fb03ac139808b07a60ebc21d84890cd20da437782010bb6076407e8345076a1efa07ec43901d609cc24987450e961d342cd80e70a260c9c317829908a217c206ac08b07a60ebc33482b90cc61dcc3bc876f0e76026419385130e7e05d43b4854d0d09011e095812901aa0c6407e8046823f047c1ae879304e603ac2f28623110e12143fc4457854e1e221aec11f0bca188c15c8259901a201c29d857f142a20e450c425785921d7a08fc11f05720adc3d3411f89420a9c15c82570fb214ec08f87bb04b2082c3ea425981160ebc12c411f84e60a9c3ec853b0dde115c3ea857f102a1f3c3a3835d023d115e13986ef01160ebc352425789420a9c15c82570412115615b879e863b200c10587c884af1bbc2d182e303d6273c18e853b056e095c14b431d856e1eba12cc487087603ac139848301ce18bc34d870b0be2115422b837304b217320ecc6ef0b460b8c0f589cf03b20a5a023c31d008d095e2ac81db0e861ea42a38099135107660f581d904f6095a331c2a70ed5128615c82b70ecd0bae175825e840710c4168859701d620bc10186c30942198a200c43107f5069623f8656821f15fc23f8327086a043c20082630222045405f80590cae06941a1410f88fe10d437b86fd0d561a5c32b86bb017e0164087475f85d627fa353c48907a61a9c2c6475187a6125a18bc317099d) (ReplayFast.packedGroup 6 0x14a036c4e7006e2744022850102de010c197822513be08fc0ca89e70b52141418c8924808700dc4e8806d125a06240c889d913c204fc4f18501008a05bc02180cf8b9627aa021c201008a140419083e90086089c4de89df0046040405a80cf00a6185209fc03713a206544f3818913b201b4496804d03222784013833b027e08042e589eb0462089c0ddc9bd13be040405a815580ba014c300413f8a6a00dc4e8806d032206544f3892d0676278401089eb042616a4421406d806e064c4e840378a6a0d0a010c23109fe11ec09f801f008a00dc1858331032a06240c8802113d226fc501824d141e13544ee815500da0bdc282804d00ba180434585ed0e0e02d411d84b713e100860dd89bd13c6279c4f089d906760084080804d0cf2181c02e430b92ce25dc4b8891d032a06240c884e912ea25ac4b7833b0a0a0134080805d0c06181c344867b061614fc28b434593a206e44ea4343837e06cc4f44331926206ec496431f836e06f44e8431d8a3215c402e43198c9a1462186c68b10350936507833b1405055e126811081eb028c35f40ed81ea055a073c0ed01cd0c160a7814d01e2037a17fc42b0afe165c2114055852601520d1c54b0345077607882e501bd018e03181128237046c0ee8ad6806b03c401a42fb824e1714174829c85eb13c42a142f185de029c2f1846b08de0eb420f814680fb01fc296807d03610bb60ae815b054107f61f281fc808f132402342eb899624da171c8611569085e10b821d0c75047e01184e106760fac186811f0a310afe15f8762858b0f0c25142219252136a0a8c3d302a100d60a48443044200d40a042bf85721d3a15ac4310d5216fa157c2af0bc50a6620c83e708ca051c1c88397007e028a147c14f0281069e36e81a68507203c0b34267875a0f62130c673038206e44bd425980660d32067c0b5019d014e11f805283cf0bbc2ac80a70755058622083fc822310dc2be40798b020582029c68b0c4e1c1c26181e6806b04540888053006a01e206cc43f01b2206212bc4e310360c2c344864484a70ba409385c509320bfa126c403080e0d0a125c43f07f108de29881b0845f078c14185be8127024c0a541e388621292086c48115e20432074c06703e102761de80e90d86078c04e422181e205240a240218042137c1b8833b0615085e4e4821b138503a62408af101d1027625184a5088e0272105c479094504f6168813b877a04f4361813a8197032c34a40e784da039a0a1c3e102850126136804884130ee42f741e981360e4a0d1c0dd0bc104ee04c83bd03461294225844707fe04ec55e884e813b100c04e41e38896128a04ec099013a0e820ecc17f053506d62ac8180834b0f2c21741a3877a128c09e86c283030b9c4e7417f87ce0f940fd417b8bae10142ea413d89022bc404c813d0276101c370417582da16220b2c26b059a0bd20b1c3cf0949055e13f882c82a30d841d441398b06099a09bc17f104d029654681b914cd028605080a4823f1a2436d40e9813203a420383a2823b15fc2d5411b86c20f443be410f85ce1892086c099042d042e289822e820f0f0c1d8400f8252003a082c5530fc103fe16f822081fb0aac42e404380860fca06ac26b04e61da2068c3030f8103361fb86470715032e16887a2818b05740ad829681830b9c25a40bf89f213dc1a3403b8076038204ec6ad0a9204da04dc4f90a8901661608018808f134c2a2402f89ae1512015c57f08f9006e16680ef0215003e351801c801b1bbc1008131001e00342e782d10d3e179c4ff8719061e100415c801b05e20a1401587770f8e09ac14089fa80571a7c38c830f08021c54168859701d604141768736803708ec34f8719061e100438986ab040200ac07f8661008e03544e0802f084a0a140f5880113e611fc2bf801b07d9011e05f81a5100100be34f8719061e100415a402b8d3e1c641878401040200ac0f589f302ae04143bb402b8d3e1c64187840104020a9c39c81050f0d003615c800f001a0adc3d6400d801a1bbc100802b008e00bc15c87ca805f0ae43778201008e10c41fd86c50d5611e401780bf01b6195c3e24047854e10c41fd86c70d321b0c3278af10b3609ac023402f805e003c02c82630d221bca02cc6ef04020a9c21883fb0d8e1a64361864f15e211542cd8047859a03bc33587530be209342d8813d0af60474027850503d22bfc0bb402f854e0ae421883fb0d8a1aac23c86ef005e02fc06d86570fa900be377802f04d61eea017c4310f760b34335875303c215e414082368057003400786ef047619841538047012607ac2f389f3057210c41fd86c50d5611e407f82010056195c403402b805602d433285fb019a032c0178426808f0ae4153800d03021f6a00dc02f0219003600786ef0402124c2f5804706d2003402c828f04e603ac21c82a7057227ec00d847f0afe05ec0608a1880371bbc100800f054e10e43eb83fb0d861b1c57880eb0a06006c13986430872124c3dd872701a1016600785eb0dde0164006800f0bd60ae43b582570ef500360238369001e17ac377820109260a14006809d085611fc2bf8a19013609cc075817b13f6030606280c1044608b44f989d7056e2c8c31b863f0c4e2be40f181e90b360afc25f84c70df20c2a04dc00f0bd6003404d409d85720a14100809b013a03f421c80eb0f8a)))) (q (q (q (ReplayFast.packedGroup 6 0x146a082c1050fd50ea622f845d05de25142ee430d88820c321d1c7e90afe1f8a042c0850f5e15043fb40858a7a02121d0c4cd0bed0e462e883950722119431a439d90b615fc42f400b8a822692002c0050812002a11dc3b7086e16742a9832704750e4e073871480b70f3402d41878b4a061a0e7c3cd039d0e2e3bf83030f01016e289805a806b0c1401a43818b3609ac299437f89de059a0f4c4890bca07a202dc5530ad21b94240825500b5047e279811e80db00fc036429988b20a62007c0c5001d045e1dc811685db14e417643178b0e0c5a07fc5a305e102d607f8ae3016a136a148c3f50522060204ac2cf01290bb609382e505da1952110cae30441087e30b854482f70efc2a9817b043d0dbe1e9858c8637029c0ee428f824e0b9414740d786360e42031c0d700c503e609382e90b8a072c14e40f785de03dc18280f8828b0bbc17880a7084205120a0c4110826050206fc39b05d2108406f41418bba11bc0a04291860a0a421b6c1db02450d1e1dc887c863b0ba4130411588820f5c1ac8355083a0c4c148818081e703cc08a430d87aa12e2146c46b08da0a6a12dc6e50ad5058e218825a824304840b1426988ba11ac1c940dd86c2156406e818084cb0eb420f80de84bf1dd415c878a84b70a340b1425790760b043f9409584a209a404a423d847a06fc0e0897e847b26840de8a4a8477182c226849083db07b458b41b180ea06c207cc0a301f1088e2ab85a10301087e372856683ff179425940638502018a081c2e9020507f60c983810a2a06541ac41e982921ada0f2c0f1029205020c5c1e90a8d060e1f381fc82ff0acc3ce402d805a0dfc487411f87ca0f842c440e19186245c1f5890a80bb056c1f283e30a5a13ec26d405384ee1864324402d86da0dba014c3e107ce106420680e50225008e1f08415081a0d5c1ac83830835007e0168891003e23640148231117a008c0c48191032a237447488ef009a141402988ed06760d1c300868b02f208ec11f84b711cd014e026801f11b208c445e802307c21454381832f0402089c1a3805311cd00a6016801f11b20f8420a840d11ea03840c48191032a237447488ef09c216a402e841b0a2a0d641c0802880bb23bc2828891009a007c46c8415081a23b41ab80270676146436c86df0d1618140bc805d04ca08fc421822511cd038600f88d901c2064447440e1805a224445e8023003e23641f081010312065446e88ef009a141427085a9023e23b428a832f063900b600f819311b1007e00f88e9031623740cd88ef02fe224407084ed004a00b40c1816682ff007c0cc88e882fb0cec12b40e191ea03840b8c3e105d503861c588f5003e23a4234846700320384111829f02130a9c15c87a081c323c427583e507c2163c27984fd11da00c4477801f11d22aec0cc818b0c6e224418688dc805b007c47483e10402083410f88e7117a05fc13f8014803f007c46e81cd08d2119c14e83e507ce00b40be81fe805b23ac1798263082e1064473825b050e08f4422401f841e007c31b868b0c4e0422014c5cb11e1007e00f83e109de13ac47688f1104a22840de8028803f059c00f8025005a224445e80e1118d04260b8826308d2119c1f283e7082e1064084829d04be23ac0ff824111ce186c14384c303c904260e981d5116e1c1447940e187c20f9c08480e0871706fc0d988f080770f841f3803a80a7014c300437f86e2241a1b7c36f1215085e10b8211041e084c4e243798c8a2bf40f24103824e040a087c5c5021d095e0138256869311fc1a4406b806201aa09bc05f026d0d76293835a869310ac263412b825617f209cc42b027103fe2d280fe85af0b4416b4187830e097a019c03315950d1e080805c80d713bc034806a868b000413a43438ada10841cd42f18ab20bc2157c2ef0ab2029c0d182f10bb20aba198c55901e20bbc05382f1028e0c2e20e86fa80b30ae402c4305860a0ae4185431995522ab42ae8aae86171cbc15b8722860b016439741db83b60bea130c3050d95057e0af8260837710fc0dd42fd86860d12126c48907f9045e0758116842b0b7410a81a8823b10a4289811c82af0d641aa831505f9016e19383b70aa60e74387400580b6144c1e6849d0dfa1bfc34b800502ad092626282488377036c1b3417b84aa12042a983bf02f502460dd813f0122093400c4091803204fc048820885430ae43d9424d801a1ec2048c0910f31082615387a0837706ec00c82b90f49069e2a8854f034d06ee00c81bb05721d9a0ddc1550cd2006415c85470032004c3d3853b12ee1ec413989f9033606440c58199141e27544ee89310a221abc0c1c37f103505563d7813f8572006204fc2090816114404f411181320ee419380eb12b2044208bc43700b61baa067c183133902d608b82a080db0e0c1a440438202008c02e40218372008201bc5050676009c2748257103614fc35c4021806e2744010819113c1008603689e300860cbc01b89d10a6a064c0c4892d13b2009c02680cf004208c41138201037501b601b89d100da064c496406d827e278401b89d1008a14040b7820100860cbc03689eb0462089c4de89df0046040405a818913b201340aa413f806e06444e8406d806e2744036818913b101b6273803713a2010c197804d00da26f4011810100ba181c33d819513ce16a45894053816a) (ReplayFast.packedGroup 6 0x26140e08a52812306fc048409393ae06cc4f64091837a2692042ca43037a266a03dc1c112e500860108a0880f3210415c87b880a306f45134049856e001201cc3890499006e42d88570606216200cc15f0009003616f818703e5001609f87b1001a1eb4002801b00721e7c00c814d00f60fcc23a80ff0b3e1ecc15a87a08073003401c814d003500e600d800d0f5a01ec1f9847500721ecc2bb87a1000a0c6c0a74039801a006c0028331029d006e00d80390f660014024810d0f31012601c87b30036001402481170f4101263a1800d0f5a01243cf843102421eba024c0390f66006c02880048073006c00687ad0e8600e43cc82f90f3e0064101876701c609fc3d289fb079609bc11781648073165c00687ad086200e43cf822900321e8416585748073006c00687ad086200143a180a70d961e8436882d50e320c3c1e289ff034a1e9c08d87a4803717ac006c019000a00343cc801b0f66079c0a284af0219006e10485b7001a1e64002831b0b3e1d9c04a879e801b04c400687b30f62044c00d842b0afe00e416682c90f3e0fd43d0403982620acc1c082a70f3a1e7c04987a0801b00342e785e4801b00343d982d1001a1ecc3a187af00720f1c1e687a7112e1e9201cc00500720f4c1b781d5152500e63d78547010a2a5c0e681d5038e074c5318ab714f2069c4dd400d800a045c104400580321d0c00287990f52026415382b30f4200343d985b7049e0fb2006c01900f20a9c3d080050f321ec400d857f08560fd43cf82cd0701001603c80050f6602440a4876700320a9c3d082b30f62006c13982ff059e0fb2002c2ef00f202440a4876700321ea43a187230e421ec4006801b0afe09cc063879d000a1e9422087af077e027425784a9016a032406680d904120bbc2e282fb020604ac0f6804915ce00e40ab40d980321ebc3d48743077e01e4391872115120a9c3d0819b03320f62066c0190f5e1ea43a183bf00f21ec400d857f001a1c8c39082eb07422a2415387a10336066408a40c988d205040b88910816b027425484af0a8e02144878154813b225c2a3808512322ab42538154800b09cc00d857f000a1eba048c0190122179417781a30411024603c81110f661ebc03c80910f521d0c02d87b080f300643d487430f5a0ef404e8799016a1ecc06486c30c9e120412a807904a2167436882cf08a616d43d0812705ca098404b839f080e1ec4135824880f31d0c3d687a9077a03243618255016a1ecc03c87a10b7e1ec203cc7a90e861eb404e87990f3e03ec1de828f07da03b43d8859304de01e2064c1e30f6102d63a187a90f5a02743cc80c9016a1e7a064c0c90f5a1d0c3d780cd04d61ec2066c1630f6103263a187a90f5a02743cc83bd01921e7c16387a1063a076c2e282ef0f5a1c8c390839b0686053c3d881e300f61b1c1f9869902721e740f680f481931ea43a187ad013a1e6405ac6750411027604e813d027615343d982cd05921e7c34287a080f7126c1f0813f0e461c840648019029e03c403d80cd0b0e161415387a1024e0b840f5865f0169033613e80db087e06ec1c782390b161a1a03dc13f0f5a03240a784010d86095407880190e421c8c3cf85c1054e1ecc3d082e905f6171418e81ed00f607f2064c13f0f3a0acc00c404983560bb200dc01907e6003415c8742801b003400d813f0f31006e00d848701e2052406c804900320ae439080f68093006c00c814901220cbc24380f101b210ec15c81e9019a036c0bf401b8876121c1f0810900320ae408c87670f4a09cc02481550192006a0b2c3ed0f41055600c82b90f4e1ebc2a38085078e1b4c0cd82a703321e840f882528093006415c810902321d9c3d2843b090e12541f083d7062201241be862d0f3e0e4407d84f70d420ae43918721054e1e8409381f2823304240a580908213006415c8767003210ec243827302aa144c1e68005039e172c1da40c9854e1e8406482b307d903261c985c080370a8400c400d803204c424382b9001a0594084872102961ecc39183f50f3e0acc135879d04960a6411182e70b0e136c064811900350fd600681310572024c0bf41658572082434f871b0c420acc15c816507db0fb43ce43f380320ae43d543f187e2294c0dc8a2c87e306cc0df8a7887c721ec15c87f485770ae43f842b180b21caa154c2bb05520ac43e643a98aba157c5544371895e0f6a1b6c1b913550c7e18f8963038226ba18fc1bf037a2592079c31f0ca5017e02f80f2864f1714094829c85a7120c2e642998b0a0fd2138c5270ab504762cd811c83fb10fc35e80630c6103e607c818083470db41a140878766021a063c271018d05061f18298826f07f420d40a3860a028a064c5c9019103d60788411083a018c051813701e904361778559014e068a043c08701320d7c05885af0c1a112c08640518ab2014208bc2e70ca1044617783a9028212c2075c90d12320dc4459400b810e002a065c0cb05a5027e19383b9091e10e407580990222045c4a585a7013d041608287e680d301a40b343ed867e1e7a16bc76105721d2a061c0c30dc90b4e16b82d310a10b5e16b867110250f661fa81148793154c1df8448876b1ba42b543b180b21f8a089c2b90f6200343cc407180e228ba00bc41902250046008801701190eb603a83ee8757117c346414781e2051a1b7c36f081e)) (q (ReplayFast.packedGroup 6 0x654004801b03220f84011851512162404489889911860cec080878e801b002400d83e10046145423284590732095c006802d032a00e425783e10212234201cc3e108ca11641cc80eb04ad00b6004801b07c2119422c80230a2a0e6412b83db001b00b445588af06d622b2004c00901ca105c20c8191000a00240c4834b044a0974020819302b2119c03c8089003e02040e981d7019500260688009001a06440c9889307c2008c28a88fb003606540c4807111fe237c47e811b057e220c1e3817c8013064c0ac846507ce1054006803d00e2002401c80a1074d00e600d83e1057e008c0a082b900ad002646081010011003600681910326005c0b5800503c606240c9815907ce028c01c400d8322064c00b800509f605642348467083205bc0d581150296003417281d881a306440c9801700360f8412f407189f6008c2328415071201c405c82668037006c02ec111000900e604480808037001401c81a70072006c0c980d107c2008c28a815908d2119c01e862903122b2c00e8075053e089c0d2403982b2119c01c805d007a0754008405d8072072c07040398036105420b8039007a038402e819510390386068801b000a13ec1f080230a2a11a423383e5003e0a7c57781b71156038444d40398322006c0c980d1002e05642348467082a105c20681950312142c02e829d03a602040a78013029600e417d85e481a3006c06880e5800a0d2c112804108d2119c1a6829f0221034600d81890082064c0ac80890102075c0ac801b032601040c480890102074c20b801b000a062420c8159008201e4044801f03220d2c112825d08ce032e2f180d108d20f9c20c80f70195034620a8417083210340db88a6810311a42328080811306240ca8415082e01740e5850a80f30d2c112846908ce2044411401b87c20f9c00d808900f10206040801c80f3006c1f080230a2a01e4113810301a200140dc81af003d01e600d819108ce0f941f384170832060c0fd8079007a043203cc3e707ca006c0fd818301a206441f080230a2a0564234841900f213fc006407988b211941cc81cd009220fc03c40e187d622c2068c01b07c2008c28a83e501a2038427f8aee81a30f841f3808980820894072401b811223e40c8890107c2008c28a890b08ca11640dd8399082e106400d801f038a0974471823f026204b406887be8263071447181911202001411881e7047e072c0e489151172141c02781790c8a2bf410281c7050e241200dc8f90322240445783e100461454485846508b20e642348467082a0684145829f00360bcc48c890511a60dc40e9802d074e243c431886b076e21b2044c189000a02240dd82310382073a044c1930376119422c83e1004614541cc80050322005c20b841904ba11a4233846508b2076c0f481eb047e02240e0889b020204c2044c3e1004614543b487810716022445541eb838222920f4c1c11145076e0e0889e837704dc00281af003e06ec11881b9035e007c00283e111f2245c14582b7073906ee0d7801f032a06441f080230a2a064c00b81bb1216240446188f91226226419d810105161e120ddc1b9000906be01e8159038a01d40e48193003904de2348467102d008e0dd804507c214040ac8415081a062409b81950326008c00283e5082a105c0ed801f0392072c00e850b035e03320f3c8b10382245a0f1c14b034d076e0dc81b7115d04b6457812d1185073e2e588b082070014160810301c2073c0e088b082070f8408141cf81c2070444d83eb115507360e688c50422240a0e6c213043a22fa0ddc195082a10340c98356835705ac020803d0322227446488bb025a08440ae41a787c21054206889d038206dc469801f026e064c0e4888f116a02a40ca888f1196105420688d106ae0cec16b4095812a06dc0d9898282cb158c2b0816482370cf408d8a82834b232c45d83eb11a9068e4f281b313a5061e4e981bf1411007620c841507ce0072000c241000209da0b1c831037e058a0c2c185037206fc512418594e206cc521417f926a06e449c416386da20c2028c051036e058a0b8ca770366293a0b2c9a3037a293a0b1c1b312fd057e0dc89a482bb01243db405180a2262a0abc157037206cc51c4157944606fc534415588ee0b120a4c2df0cd901c601e8070828b05742b980cc82830d1c43b40578ff60ee43f6401d80ae007209fc2c10fd101de03b83ee827b04f451081bf14c904f60d981b91465035615c80d48277148c03781a8827303b414f4131911622342384017881a005a08ac2a9022a0aac15187b6825701643de412980b21d22090c973037a274a08dc33b066a251a08cc9ef041a2832071c0e30301041e1e183bb0576041c1dd887881870efc06183c8822f0c3428e41158f6a0ae441e40fd854a03f2089c4fb163d03f607e87e482230b0415b82ad0f99043e02480590fcd043616f800f05be0612008c011011a03b403a829c8213016440188050a261fb2081c2b70fc503fe115822d06cd02f605e82930e6a07da006c3050019028618280a081f70c1411040f7860a195207ac305021d003e182800e81db0c1409440e3860a18aa06dc30515c5036618286be819b0c1426d401d860a0072017c4d1005d03260e08998818f0c141934085810a06fc0e0897c816b083c1098a46813b17ac25a4095945606f44c740918122) (ReplayFast.packedGroup 6 0x52c0a8803f05820adc06f8017023617940c54007804a12bc013819b04b20eb40e280570046001c0df801e804f01c40e283ad04b2067c012807512a6072c11c823309e6009c08f84a90bca02043098029017a170a013c1c5075a09640cf807512a608e427980ab004a07240e580130222054416082b7034a032a012c1c90222053c0ee814c800f008c03a81cb000e07140e481c712a600e40128939129e249c4958031009e08640214025804e28f454f8aa1136e272c01284e502fd009e08781a10106009c0e18a4b0cb605f41878a5302aa12bc2f4809d01f9009e013804d057a0dfc0218637007626e2021c4ef06fe0a0c31b8ab100771a2c366403994c612bc2f54007875e14340cd818f00da043c01c800711c2296c50e88e514c206cc012820f14b20dfc0e48075038e18f431f89b112a6297430c86050096271c1798101008609d41998339048a090c319825a800f066c0c7806d00720ebc04980e303360ebc036818f0072024c09e804d004e001c0ea81d30076058c37186450c72147c0378a29041e0dfa037c13b050a0442003c02705ee04a40cd8093027a01340a9810f031e1434041815704820bcc0b986450c92192c045851f0c3219bc144800700ba0b6c14b81e1012e15340eb856502c61b940378133026a09542fc81a9016e149410881010e1e09e204bc1df012e18440584093833606840e58075038e254c04980af004e022a057c04d0e6605cc54582411529024e5488a3d150a272c12082f3041e04041a2408b8a1a0af43228639021e020c1bf81c30cb21b9c2b54039807224e44a4894f127e07240e5820f09de00c4493828312b901ae209841f03cd01a6087806901f22852034c10300d6045c03480b905ea14ac0454069820601ac010836901ae024c5028195033a066c4eb893313f6083c0344093871a25e40e08933015e04a2035c0211422158c2b08513142a285c0e5854706d201ac0e68b1e80d7281408d819313ae024c035408b8206022c0108107074a042409c411789e213cc0f841098042035e1e681288117008404584b30972116c244840f026e144c1db83c1142205c412b83a50afe142450c84f3022d01ee08485e8804301ec01081a30009008603d89e5000a00840db819312e6065406b838d0a8d035e503892f0282280203dc07b01ae0484002407b800a035c03d83651411035e0e489a7038a072c5058005119a233c4ed81870a5a0c8c0e382850a8e2c3c1ad80ab13fa01f44e98a07141a04644f7856f01ad061e5048187032a281c2ae810e83e71a1402e41f1942a172c50c4131835604c20f6c1370356125a0adc36102b507ae1e3810e82b704e41d3401b8396006a063c45d02b5031606280c683d30cbc19040a586b202920f3c3510149078e1a980a483b70f4405241d9862202920e7c3150149019603280a4839b0c4c05241c1869e02920ddc43d014906e619680a4835f0cac052418b8316256a0b0c161000906ae1eb80a4834f03b430b80cc80070cd419d8002834b00a40824001932626544be8987133a16a4179800083172aa419d8a9c8307257c19d8aa482ff086414140a3814622ca064c0c9154d05e64cc81b714dd05de52081bd133105c615d887882df1f841dd87e482d30efc1e38169057221e20aec15d012905061aa8140825b0f5405240db888a0292066c0cd01b604b2092c5e30bbe104420e85eb024a0f7a0b4c3c7077e1fc2056c0ad15550586160879a82bf0b043b6407780ee0e1c0094069804a13bc19b806882bb1584028415b88ce1184237821e820f041c1f183b3028b21fc15c87fc824b19a40458124800f0b7433b85f30c3605cc26080070429050619d80a4827f07c4052406180c2029209cc329014903a6286851301d2029209bc441014904c60b080a4825b07bc09c4129809204a208dc3550149019e03380a4822b19a4052410d86c21df40524109891207fa081c02d0009035606a812b04da01e207cc53d000903de1e6852e81e70b0415b87e4814f029c17882af0ab20c2a052c04901e5005e3f083bf0fcd003600680a501ee16a400b40a9934a26ec054895e81ef06e453d40f594e606dc4cf40f380b21f72075c12705ca0a72072c4af01e5038e53681b31479022602c815c80fb01f404440e185ce031407a40d78a0a013c123837902ed034652481b314e5032e52a81bf156d02fe05f8a790382264205fc1b702bd02b60df8a44815713dc30440a3837a236a050c7eb0f7a0b643cd407f851a01fa047ca0f140624c40be89dc81130c8c14a81f480fb11bc231846908be0a4c03e40818b8a08da03bc00900ed01e602c876c80e30b0415e815c80af0e242a3401185ce0314008818104461554148814503960a5a020c47f0b2100f63f387df07661f82008c1690de612bc25684a905ce06042aa85c5093203e40e5816d02960a74140846908da004405f818b0c6a20aa008c29d08da031400c801301ae004201dc171037206fc515403982fe06fc0d98942806f02b40558923037e247a016c2b7027d00a60ad81ad01c5008e1c1803f011d007e5268a3f143e24ec01b8a52803b179c048401b80ea071c2ef84b5046d005e00681b914e900360528ab90b522aca004c193001a001401e81910012005c0148225026e0442004c00d000a00f40ac80090372007c0e2807503920072004c00d0076))) (q (q (ReplayFast.packedGroup 6 0x4c2dc85bb025e01d2009c5bd054e004400182d280030004009402f81d2043a016c001007900ae0aa810e8053021c08740278056043a012c375021d008e000854680430ddc087401f8d66043a00ec511021d006e287810e803314f408740178a26043a008c00100d9003e2b5810e801b0014004c001056e01b2001c54100090006002801b0252043c00080030012001c08a800f00660032007c0270013002401780010006018403281930332006c00886930126071c05584f904d2020c00780230176022a008c01b0002000c0c9810f002e013c0ad8009008e0184032801900a2158404a801104e1006600d80010252000c0c9810f002e013c0ad8009005e01840328067038e182427c806b01b2010c00d80010252000c0c9810f002e013c006c15b00b100260018193021e005c00d8009010a08f400c81cb02c900260008007022a000c0c9806100ca00241f880110bd1002612c80038002043c00b801b023607340018009039618240068007022a17ac18c80cb07521584559400d8002006c00b811b039a002430481c9000604a40428037063d002600180010036005c08d81cd0602043c00e8055071a2c7c0ae40038002006c0018007022a01a2001c0030036000400b811b039e1b04381800902b2073400f8489026e003405281b900420e5c1b1809e80430564022401f8006006c000801f0226043401085eb01e9008608780590251007e00185eb017d000e08780170036072c1b2801f0bd6000c18c401f80360d941d683ab038e000400b811b0d821c0c0048159039a122409b8397001a01fc00f8090800704a408783cf077e006c00081c902b60512000c10f0002144c01640018252043c1e68017003600040018178800304a4000810f079a005c00d8365075a0322000c10f02520f3400b801b000205dc001c007140d00060878129079a006c00080210d250006094801b004a000c0c681990602043c28983cd0042071c0e4801b072a02ac00081bd135a28c450d8a370d9e02d412082f300a500060678000804b043c09483cd003a006c0128029010a14b404d4029821e04a41e68027803600860038020804b00740e281c70392006c51d8907121226d45478a5f037e06f43678a99132e191429680ab013a01f457e8a9b14fa086c1238710803b006c3498185071a28ec0d98a6a802f043c0028027003a005c09483cd0036001c0e58115021a016200ec01700f604a41e6801b072a13d40ec81cf039600a40ca80250039005e09483cd0036012c00b81950031012e04081950095020600d8129079a005e1ae810d056e005a013c027000901ee2788608804f006c0ca807b004e034203dc01b032a02040e5835b015a02140038186804f06740ca801b030a1a4c2788007008e0d74063807b004e049202ec27f02550046008805c813f033402e40298052017204ec285036102660a4805c812f06d402e409181f60172047c18100b9003e007805c810703b402e4081835a017202fc5c500b9008e14d805c803f07bc02e401b800a007c003838900360e0c0ca81930312043c1b4853d011d007e00d802306ca07240c9810f0252044429e801f0151008e08783af02220adc01181ab03b603cc10586c90d0202042244023821e14f401180f308f2042c08140238252006c0388023056e04ac0b6816b0222064408783d300e6017c0b082e501d60bec09381e50b6a018c11d807880bf026406180630022038408184af0956027c02f815e8037006c0418389012217ac34e409181060e2400d869d01060e2400d80e48107006c02ac0190097001c17e401b8222006c00fc1c70396072408780710a7a0cfc15b812b0096037404e802901be01cc0d5831702c2040c00f83b08097043c09485e900c60f4c25780730246020c0bd401b80360e2408880a30252006c055837b070a071c0e581c9021e03040488055024e051c132814f0356040c15b804a80ab052c0a6849500aa081c04482810469024600d83890d05006e087853d038e07240488071152e001c00d802302220adc09180828103153404082e70139024e3048692808b13e40028365008a1c0c0d38110811b04dc0f140698bd601a2021c3cd008605a2012caf303d20092045c21704720222020c103076201dc0204059879e0efc0a2401780b2005a041c059014100f602c803c81030164082407780b20e8a03ac059058501ce02c87e080df01643f2406d80b21f7a031c0590fd5016e02c872c80af0164394404f8392075c002809500a21584349404d80e20012025c0590fd6016c3f040438912052c0f6403f80ce078a01dc0e70d3500e6096810f078e0082018c641021d009e173805c804b12242f2813080470cfc02e401f87ba10d42cd811d01de1372008c2e7018900360d780a4800f00342f2800d000e007c256811100e20bec17385c50022052c14e842100c601cc046401f800e053417d8110801b040c0098007003e0e2400681ab021e144c29e83f1032a2aca006c0130712040c003814f029a0fc43aa80f1032606540c88077022201c400685c70d7a05d200fc1030252004c003801f021e04a40a7814d01e2001c01180f701b60444038806315960772011c19502220adc16080d1063605ba00fc489021e04c41e680f7032a0342003c129039601d40e4802504b2009c0cd80710502001c009808d0222) (ReplayFast.packedGroup 4 0xc403c80190b561bf4340800e802b003401c8015029500662bc85810496022200ac00d020600bc096848300ce023418080210009004e0068001090604ac081859b076201dc0138137025a04a401c814b005e034c180803e801716ac37a86f70c66074422785cc800f003409485cf0bca001400180230016001c50a40118a9a023a004c19b0046006c13180110602000424a800905c6001403882b700821794059843b090e017c115814304790026002800100220c041318071056e0064004827b0502120c081812b02be005c2cd813706920ec42438199027e00b4039835f00760dca000c129000a003401180010bd6002a008c0230036012400880030026065c00a83b1099e040c2f582e31572060c2c081bb01fe022200ac013032e012400880030046006c1f4807715462ae418185eb023612bc50940138036012400983b1099e008c00880030bd606641718a53154a060c44040138046012400880030906006c1f4807715462944183830902060054100827b050204ac03c870d0d32059c34d870b0c7a004c2e681f908a601d40128128802b004400183e900ee040c13180890432273425e805d0029006e094804d0092016c02b800d000607ac08184830af2098c100827b050204ac03c859b08721c3400f86f7003600740e8849f0b9a)) (q (ReplayFast.packedGroup 2 0x2e0378325083a0034003806300561b0c240801106810016095800f0252003424180030206166c192816101de124c0028073027210d400b8031004e01e41d884870032002a002c00d000a0582007c161001e01cc094800d000b00a4002400f825200340008013090e000c09581030b3607ac00a8435002e) (q (ReplayFast.packedGroup 1 0x1c0318005014e040c00580d5005a0004011800d0012000c369400b80120004002800700c60ac41778034800b0014007841d000e018c005809700e5) (ReplayFast.packedGroup 0 0x2480030002002404c804c8007001c03181f30003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17414 : (runProg 6 (evenMask 217) (s17414,get4 s17414 0) p17414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6387 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h84 h87 h88 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u84 Z1228 84) 87) 88)
  have u96 := (R u88 (R u87 (R u84 Z1232 84) 87) 88)
  have u72 := (R u88 (R u87 (R u84 Z1233 84) 87) 88)
  have u120 := (R u88 (R u87 (R u84 Z1234 84) 87) 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5178 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1307,(R Z7377 u16 16),Z1307,Z1307⟩,(R u43 Z2213 43),Z3351⟩,⟨⟨Z244,(R (R Z5770 u96 96) u120 120),Z244,Z244⟩,⟨(R u84 Z1453 84),Z7742,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2336 45),Z3618⟩,⟨⟨Z579,Z6554,Z579,Z579⟩,Z1731,(R u113 Z2558 113),Z3864⟩,⟨⟨(R u84 Z970 84),Z6942,(R u84 Z970 84),(R u84 Z970 84)⟩,Z1981,(R u62 Z2959 62),Z4994⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5443 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1336,Z7413,Z1336,Z1336⟩,(R u107 Z2240 107),Z3434⟩,⟨⟨(R u87 Z342 87),Z6050,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1518,Z7827,Z1518,Z1518⟩,(R (R Z2458 u16 16) u64 64),Z3679⟩,⟨⟨(R u45 Z634 45),Z6725,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1781,(R u49 Z2688 49),(R (R Z4130 u78 78) u86 86)⟩,⟨⟨Z1042,Z7027,Z1042,Z1042⟩,Z2020,(R u107 Z3042 107),(R (R Z5091 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5613 u96 96) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1365,Z7474,Z1365,Z1365⟩,(R u107 Z2273 107),Z3496⟩,⟨⟨Z463,Z6210,Z463,Z463⟩,(R u62 (R u30 Z1539 30) 62),(R u49 Z2495 49),Z3756⟩,⟨⟨Z773,Z6812,Z773,Z773⟩,Z1859,(R u62 Z2754 62),(R Z4750 u72 72)⟩,⟨⟨(R u30 Z1115 30),(R (R Z7187 u16 16) u64 64),(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2061,(R u109 Z3143 109),(R Z5130 u78 78)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5716 u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1412,Z7548,Z1412,Z1412⟩,(R u109 Z2320 109),Z3557⟩,⟨⟨(R Z507 u78 78),Z6385,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1610,(R u49 Z2524 49),Z3800⟩,⟨⟨(R Z904 u20 20),(R Z6883 u64 64),(R Z904 u20 20),(R Z904 u20 20)⟩,(R u109 Z1918 109),Z2846,(R (R Z4859 u72 72) u96 96)⟩,⟨⟨Z1254,(R Z7322 u16 16),Z1254,Z1254⟩,(R u109 (R u107 Z2129 107) 109),Z3262,(R (R Z5150 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5183 u78 78) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1313 30),(R Z7384 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u43 Z2224 43),Z3372⟩,⟨⟨Z267,(R Z5859 u120 120),Z267,Z267⟩,⟨(R u30 Z1468 30),Z7757,(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u109 Z2357 109),Z3633⟩,⟨⟨Z602,Z6632,Z602,Z602⟩,Z1749,(R u113 Z2602 113),Z3875⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z6965,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,Z1985,(R (R Z2993 u124 124) u126 126),Z5011⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5460 u86 86) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1343,Z7419,Z1343,Z1343⟩,(R u43 Z2244 43),Z3458⟩,⟨⟨Z354,Z6072,Z354,Z354⟩,⟨(R u30 Z1524 30),(R Z7836 u64 64),(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2477,Z3684⟩,⟨⟨(R u109 Z663 109),Z6758,(R u109 Z663 109),(R u109 Z663 109)⟩,(R u107 Z1815 107),(R u113 Z2712 113),(R (R Z4149 u78 78) u96 96)⟩,⟨⟨(R Z1068 u23 23),(R Z7064 u16 16),(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z2046,Z3067,(R (R Z5095 u78 78) u86 86)⟩⟩,⟨⟨⟨Z88,Z5656,Z88,Z88⟩,⟨Z1383,(R Z7478 u64 64),Z1383,Z1383⟩,(R u45 Z2300 45),Z3503⟩,⟨⟨Z478,(R Z6254 u16 16),Z478,Z478⟩,Z1575,(R u113 Z2506 113),Z3761⟩,⟨⟨Z810,Z6844,Z810,Z810⟩,Z1875,(R (R Z2785 u86 86) u126 126),(R (R (R Z4758 u72 72) u78 78) u96 96)⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),Z7255,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,Z2066,(R u109 Z3151 109),(R (R Z5134 u78 78) u120 120)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5724,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1419,Z7608,Z1419,Z1419⟩,(R u109 Z2324 109),Z3575⟩,⟨⟨Z512,Z6410,Z512,Z512⟩,Z1614,(R u49 Z2528 49),Z3828⟩,⟨⟨Z908,(R Z6917 u16 16),Z908,Z908⟩,Z1943,(R (R Z2865 u24 24) u64 64),(R Z4909 u78 78)⟩,⟨⟨Z1279,(R Z7328 u16 16),Z1279,Z1279⟩,Z2155,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z5154 u78 78) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5247,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1319 30),(R (R Z7391 u16 16) u64 64),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u107 Z2229 107),Z3399⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z5978,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1504,Z7799,Z1504,Z1504⟩,(R u45 (R u43 Z2394 43) 45),Z3652⟩,⟨⟨Z614,Z6666,Z614,Z614⟩,Z1768,Z2639,Z3881⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z6970 u64 64),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z1990,(R (R Z2998 u124 124) u126 126),Z5028⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5467 u86 86) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1353,Z7447,Z1353,Z1353⟩,(R u43 Z2248 43),Z3464⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6094,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u30 Z1530 30),Z7843,(R u30 Z1530 30),(R u30 Z1530 30)⟩,Z2482,Z3708⟩,⟨⟨Z724,(R Z6775 u16 16),Z724,Z724⟩,Z1840,(R u113 Z2725 113),(R Z4153 u78 78)⟩,⟨⟨(R Z1093 u86 86),Z7091,(R Z1093 u86 86),(R Z1093 u86 86)⟩,Z2051,(R Z3077 u64 64),(R (R (R Z5099 u78 78) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5671 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1388,Z7484,Z1388,Z1388⟩,(R u45 Z2308 45),Z3519⟩,⟨⟨Z484,(R Z6274 u16 16),Z484,Z484⟩,Z1582,(R u113 Z2510 113),Z3765⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6867,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1884,Z2792,(R (R (R Z4764 u72 72) u78 78) u120 120)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),(R Z7294 u16 16),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,Z2076,(R Z3232 u64 64),(R Z5140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5734 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1429,Z7619,Z1429,Z1429⟩,(R u109 Z2328 109),Z3598⟩,⟨⟨(R u107 Z545 107),Z6434,(R u107 Z545 107),(R u107 Z545 107)⟩,(R Z1621 u96 96),(R u113 Z2549 113),Z3832⟩,⟨⟨Z936,(R Z6925 u16 16),Z936,Z936⟩,Z1962,(R u113 Z2924 113),(R Z4913 u78 78)⟩,⟨⟨Z1292,(R Z7349 u16 16),Z1292,Z1292⟩,Z2178,Z3320,(R Z5165 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5267,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1324 30),(R (R Z7397 u16 16) u64 64),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u107 Z2234 107),Z3417⟩,⟨⟨Z309,Z6014,Z309,Z309⟩,⟨(R Z1514 u94 94),Z7819,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 (R u107 Z2420 107) 109),Z3672⟩,⟨⟨Z618,(R Z6698 u64 64),Z618,Z618⟩,Z1775,(R Z2652 u20 20),Z3885⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z7022,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,Z1994,(R u43 Z3007 43),(R (R Z5058 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5472 u86 86) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1359 u94 94),Z7464,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u43 Z2252 43),Z3489⟩,⟨⟨(R u65 Z437 65),Z6154,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z7851 u64 64),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,Z2486,Z3715⟩,⟨⟨(R Z747 u16 16),Z6789,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1852,Z2737,Z4533⟩,⟨⟨(R u30 Z1104 30),Z7163,(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z2056,(R u62 (R u45 Z3111 45) 62),(R (R Z5123 u78 78) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5709 u96 96),Z141,Z141⟩,⟨Z1408,Z7497,Z1408,Z1408⟩,(R u109 Z2314 109),Z3528⟩,⟨⟨Z500,Z6298,Z500,Z500⟩,Z1591,(R u113 Z2518 113),Z3793⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6872,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1888,(R u87 Z2833 87),(R Z4852 u72 72)⟩,⟨⟨(R u87 Z1187 87),(R Z7307 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R (R Z2098 u72 72) u120 120),Z3238,(R (R Z5144 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5761 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1436,(R Z7629 u64 64),Z1436,Z1436⟩,(R u62 (R u45 Z2332 45) 62),Z3610⟩,⟨⟨(R u107 Z556 107),Z6518,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u49 (R u1 Z1694 1) 49),(R u113 Z2554 113),Z3860⟩,⟨⟨(R Z960 u20 20),(R (R Z6931 u16 16) u64 64),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1970,Z2946,(R (R Z4917 u78 78) u120 120)⟩,⟨⟨Z1302,(R Z7358 u16 16),Z1302,Z1302⟩,Z2204,Z3325,(R Z5171 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5179 u78 78) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1309,(R Z7379 u16 16),Z1309,Z1309⟩,(R u43 Z2214 43),Z3352⟩,⟨⟨Z247,(R Z5803 u120 120),Z247,Z247⟩,⟨(R (R Z1462 u96 96) u124 124),Z7748,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u62 (R u45 Z2337 45) 62),Z3619⟩,⟨⟨(R Z587 u16 16),Z6562,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1742,(R u49 Z2576 49),Z3866⟩,⟨⟨(R u84 Z971 84),Z6943,(R u84 Z971 84),(R u84 Z971 84)⟩,Z1982,Z2962,Z5001⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5444 u86 86) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1337,Z7415,Z1337,Z1337⟩,(R u107 Z2241 107),Z3436⟩,⟨⟨(R u87 Z343 87),Z6058,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u30 Z1521 30),Z7828,(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R (R Z2459 u16 16) u64 64),Z3680⟩,⟨⟨(R u109 Z657 109),Z6727,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1782,(R u49 Z2694 49),(R (R Z4132 u78 78) u86 86)⟩,⟨⟨(R Z1063 u23 23),Z7031,(R Z1063 u23 23),(R Z1063 u23 23)⟩,Z2021,(R u107 Z3044 107),(R (R (R Z5092 u78 78) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5622 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1366,Z7475,Z1366,Z1366⟩,(R u107 Z2275 107),Z3498⟩,⟨⟨Z472,Z6218,Z472,Z472⟩,(R u30 Z1540 30),(R u49 Z2496 49),Z3758⟩,⟨⟨Z774,Z6814,Z774,Z774⟩,Z1862,(R (R Z2781 u120 120) u126 126),(R (R (R Z4753 u72 72) u78 78) u86 86)⟩,⟨⟨(R Z1118 u24 24),Z7192,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2063,(R u109 Z3145 109),(R Z5131 u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5717,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1413,(R Z7563 u64 64),Z1413,Z1413⟩,(R u109 Z2321 109),Z3559⟩,⟨⟨(R Z508 u78 78),Z6386,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1611,(R u49 Z2525 49),Z3823⟩,⟨⟨(R Z905 u20 20),Z6886,(R Z905 u20 20),(R Z905 u20 20)⟩,(R u109 Z1924 109),Z2852,(R (R Z4862 u72 72) u96 96)⟩,⟨⟨Z1275,(R Z7325 u16 16),Z1275,Z1275⟩,(R u109 (R u107 Z2139 107) 109),Z3263,(R (R Z5151 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5186 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u30 Z1314 30),(R Z7385 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u43 Z2225 43),Z3375⟩,⟨⟨Z272,Z5954,Z272,Z272⟩,⟨(R u30 Z1471 30),Z7763,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u109 Z2360 109),Z3635⟩,⟨⟨Z603,Z6638,Z603,Z603⟩,Z1754,Z2626,Z3876⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6966,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z1986,(R (R Z2994 u124 124) u126 126),(R Z5015 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5464 u86 86) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,Z7420,Z1347,Z1347⟩,(R u43 Z2245 43),Z3460⟩,⟨⟨Z357,Z6074,Z357,Z357⟩,⟨(R u30 Z1527 30),Z7837,(R u30 Z1527 30),(R u30 Z1527 30)⟩,Z2478,Z3686⟩,⟨⟨(R u109 Z664 109),Z6760,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u107 Z1818 107),(R u113 Z2713 113),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u87 Z1082 87),Z7069,(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2047,(R Z3073 u64 64),(R (R Z5096 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5657,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1384,Z7479,Z1384,Z1384⟩,(R u45 Z2301 45),Z3505⟩,⟨⟨Z480,(R Z6266 u16 16),Z480,Z480⟩,Z1576,(R u113 Z2507 113),Z3762⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),Z6857,(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,Z1876,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z4759 u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),Z7274,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,Z2067,(R u62 (R u30 Z3176 30) 62),(R Z5137 u78 78)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5725,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1420,Z7612,Z1420,Z1420⟩,(R u109 Z2325 109),Z3578⟩,⟨⟨(R u43 Z519 43),Z6418,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u87 Z1616 87),(R u49 Z2529 49),Z3829⟩,⟨⟨(R u84 Z923 84),(R Z6918 u16 16),(R u84 Z923 84),(R u84 Z923 84)⟩,Z1955,(R (R Z2866 u24 24) u64 64),(R Z4910 u78 78)⟩,⟨⟨Z1281,(R Z7330 u16 16),Z1281,Z1281⟩,Z2175,(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R Z5156 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5248 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1320 30),(R Z7393 u16 16),(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u107 Z2230 107),Z3401⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z5990,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1509,(R Z7807 u64 64),Z1509,Z1509⟩,(R u45 (R u43 Z2395 43) 45),Z3653⟩,⟨⟨Z615,Z6674,Z615,Z615⟩,Z1769,Z2645,Z3882⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z6995,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,Z1991,Z2999,Z5035⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5468 u86 86) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1354 u94 94),Z7449,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u43 Z2249 43),Z3465⟩,⟨⟨Z406,(R Z6098 u64 64),Z406,Z406⟩,⟨(R u62 (R u30 Z1532 30) 62),(R Z7845 u64 64),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,Z2483,Z3710⟩,⟨⟨Z738,(R (R Z6778 u16 16) u64 64),Z738,Z738⟩,Z1841,(R u113 Z2726 113),(R (R Z4330 u86 86) u96 96)⟩,⟨⟨(R u30 Z1100 30),Z7103,(R u30 Z1100 30),(R u30 Z1100 30)⟩,Z2052,(R Z3078 u64 64),(R (R Z5101 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5697,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1389,(R Z7485 u64 64),Z1389,Z1389⟩,(R u45 Z2309 45),Z3521⟩,⟨⟨Z488,(R Z6278 u16 16),Z488,Z488⟩,Z1584,(R u113 Z2511 113),Z3769⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6869,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1885,Z2795,(R (R Z4802 u72 72) u86 86)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(R Z7301 u16 16),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,Z2077,(R Z3234 u64 64),(R Z5141 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5737,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1432,(R Z7622 u64 64),Z1432,Z1432⟩,Z2329,Z3601⟩,⟨⟨(R u107 Z547 107),Z6438,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u30 Z1626 30),(R u113 Z2550 113),Z3854⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z6926 u16 16),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,Z1964,(R u113 Z2928 113),(R Z4914 u78 78)⟩,⟨⟨Z1293,(R (R Z7352 u16 16) u64 64),Z1293,Z1293⟩,Z2201,Z3322,(R Z5166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5276 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1325 30),Z7405,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u107 Z2237 107),Z3418⟩,⟨⟨Z315,Z6034,Z315,Z315⟩,⟨(R Z1515 u94 94),Z7821,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3674⟩,⟨⟨(R u45 Z622 45),(R Z6700 u64 64),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1776,(R u84 Z2670 84),Z3886⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z7023,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,Z1995,(R u43 Z3009 43),(R (R Z5063 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5482 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,Z7468,Z1360,Z1360⟩,(R u107 Z2269 107),Z3491⟩,⟨⟨(R u65 Z440 65),(R Z6170 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u30 Z1536 30),(R u49 Z2490 49),Z3716⟩,⟨⟨(R Z748 u16 16),(R Z6792 u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1853,(R u62 Z2748 62),(R (R Z4733 u72 72) u78 78)⟩,⟨⟨Z1105,(R Z7169 u64 64),Z1105,Z1105⟩,Z2057,(R u62 (R u45 Z3113 45) 62),(R Z5127 u78 78)⟩⟩,⟨⟨⟨Z159,(R Z5711 u96 96),Z159,Z159⟩,⟨Z1409,Z7527,Z1409,Z1409⟩,(R u109 Z2315 109),Z3533⟩,⟨⟨Z501,(R Z6346 u64 64),Z501,Z501⟩,(R Z1593 u23 23),(R u113 Z2521 113),Z3794⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6873 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1889,(R Z2834 u120 120),(R Z4853 u72 72)⟩,⟨⟨(R u87 Z1190 87),(R Z7314 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R (R Z2101 u72 72) u120 120),Z3258,(R Z5147 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5763 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1441 84),(R Z7632 u64 64),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2333 45),Z3613⟩,⟨⟨(R u107 Z557 107),Z6542,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2555 113),Z3861⟩,⟨⟨(R Z962 u23 23),Z6933,(R Z962 u23 23),(R Z962 u23 23)⟩,Z1972,(R u62 Z2947 62),(R Z4920 u78 78)⟩,⟨⟨Z1304,(R (R Z7361 u16 16) u64 64),Z1304,Z1304⟩,Z2205,Z3326,(R Z5172 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5180 u78 78) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1311,(R (R Z7382 u16 16) u64 64),Z1311,Z1311⟩,(R u43 Z2222 43),Z3357⟩,⟨⟨Z262,Z5806,Z262,Z262⟩,⟨Z1466,Z7750,Z1466,Z1466⟩,(R u62 (R u45 Z2339 45) 62),Z3620⟩,⟨⟨(R Z588 u16 16),Z6614,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1745,(R u49 Z2579 49),Z3868⟩,⟨⟨(R u87 Z979 87),(R Z6945 u64 64),(R u87 Z979 87),(R u87 Z979 87)⟩,Z1983,Z2982,Z5003⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5454 u86 86) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,Z7417,Z1341,Z1341⟩,Z2242,Z3437⟩,⟨⟨(R u87 Z345 87),Z6062,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u30 Z1522 30),(R Z7829 u64 64),(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R (R Z2460 u16 16) u64 64),Z3682⟩,⟨⟨(R u109 Z659 109),Z6742,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1784,(R u49 Z2699 49),(R Z4141 u78 78)⟩,⟨⟨(R Z1064 u23 23),(R Z7033 u64 64),(R Z1064 u23 23),(R Z1064 u23 23)⟩,Z2043,(R u107 Z3045 107),(R (R Z5093 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5653 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1367,Z7476,Z1367,Z1367⟩,(R u107 Z2277 107),Z3500⟩,⟨⟨Z474,Z6226,Z474,Z474⟩,Z1572,(R u49 Z2499 49),Z3759⟩,⟨⟨Z775,Z6833,Z775,Z775⟩,Z1863,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z4756 u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z7200,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,Z2064,(R u109 Z3147 109),(R Z5132 u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5719,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1416,Z7593,Z1416,Z1416⟩,(R u109 Z2322 109),Z3560⟩,⟨⟨(R Z510 u78 78),Z6387,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u87 Z1612 87),(R u49 Z2526 49),Z3826⟩,⟨⟨(R Z906 u20 20),Z6897,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u109 Z1925 109),(R Z2863 u24 24),(R Z4893 u72 72)⟩,⟨⟨Z1276,(R Z7326 u16 16),Z1276,Z1276⟩,(R u109 (R u107 Z2140 107) 109),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R Z5152 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5189 u78 78) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1316,(R Z7386 u16 16),Z1316,Z1316⟩,(R u107 Z2226 107),Z3392⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z5956,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1477,(R Z7765 u64 64),Z1477,Z1477⟩,(R u45 (R u43 Z2383 43) 45),Z3639⟩,⟨⟨Z612,(R Z6650 u64 64),Z612,Z612⟩,Z1755,Z2628,Z3878⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z6967,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,Z1988,(R (R Z2995 u124 124) u126 126),Z5022⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5465 u86 86) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1348,(R Z7422 u64 64),Z1348,Z1348⟩,(R u43 Z2246 43),Z3462⟩,⟨⟨Z360,Z6078,Z360,Z360⟩,⟨(R u62 (R u30 Z1528 30) 62),(R Z7839 u64 64),(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,Z2480,Z3688⟩,⟨⟨(R u30 Z688 30),(R Z6766 u16 16),(R u30 Z688 30),(R u30 Z688 30)⟩,(R u107 Z1819 107),(R u113 Z2714 113),(R (R Z4151 u78 78) u96 96)⟩,⟨⟨(R u87 Z1083 87),Z7076,(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2048,(R Z3074 u64 64),(R (R Z5097 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5659 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1385,(R Z7482 u64 64),Z1385,Z1385⟩,(R u45 Z2306 45),Z3506⟩,⟨⟨Z482,(R Z6270 u16 16),Z482,Z482⟩,Z1578,(R u113 Z2508 113),Z3763⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z6863,(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,Z1877,Z2787,(R (R Z4761 u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),Z7288,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,Z2068,(R (R u62 Z3179 62) u64 64),(R (R Z5138 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5728 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1423,Z7614,Z1423,Z1423⟩,(R u109 Z2326 109),Z3581⟩,⟨⟨(R u43 Z522 43),Z6422,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1617,(R u49 Z2531 49),Z3830⟩,⟨⟨(R u84 Z924 84),(R Z6919 u16 16),(R u84 Z924 84),(R u84 Z924 84)⟩,Z1956,Z2893,(R (R Z4911 u78 78) u96 96)⟩,⟨⟨Z1286,(R (R Z7331 u16 16) u64 64),Z1286,Z1286⟩,Z2176,Z3317,(R Z5159 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5257,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1321,(R (R Z7394 u16 16) u64 64),Z1321,Z1321⟩,(R u107 Z2232 107),Z3412⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z6006,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1510,Z7812,Z1510,Z1510⟩,(R u109 (R u107 Z2409 107) 109),Z3654⟩,⟨⟨Z616,Z6690,Z616,Z616⟩,Z1770,(R Z2650 u20 20),Z3883⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z7010,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z1992,(R u43 Z3002 43),Z5041⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5469 u86 86) u96 96) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1355 u94 94),Z7451,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u43 Z2250 43),Z3467⟩,⟨⟨(R u1 Z414 1),(R Z6106 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1533 30),(R Z7848 u64 64),(R u30 Z1533 30),(R u30 Z1533 30)⟩,Z2484,Z3712⟩,⟨⟨Z741,Z6780,Z741,Z741⟩,Z1849,Z2734,(R (R Z4332 u86 86) u96 96)⟩,⟨⟨Z1102,Z7152,Z1102,Z1102⟩,Z2053,Z3105,(R Z5116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5704 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1390,(R Z7487 u64 64),Z1390,Z1390⟩,(R u45 Z2310 45),Z3522⟩,⟨⟨Z495,(R Z6286 u16 16),Z495,Z495⟩,Z1585,(R u113 Z2515 113),Z3773⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6870,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1886,(R u87 Z2828 87),(R (R (R Z4803 u72 72) u86 86) u96 96)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),(R Z7303 u16 16),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,Z2080,(R Z3235 u64 64),(R Z5142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5739 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1434 u20 20),(R Z7626 u64 64),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u45 Z2330 45),Z3602⟩,⟨⟨(R u107 Z548 107),Z6442,(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),(R u113 Z2551 113),Z3858⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z6927 u16 16),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,Z1967,(R u113 Z2937 113),(R Z4915 u78 78)⟩,⟨⟨Z1299,(R Z7354 u16 16),Z1299,Z1299⟩,Z2202,Z3323,(R Z5167 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5433 u86 86) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1326 30),Z7407,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u107 Z2238 107),Z3432⟩,⟨⟨Z318,(R Z6038 u16 16),Z318,Z318⟩,⟨(R Z1516 u94 94),(R Z7822 u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R Z2456 u64 64),Z3675⟩,⟨⟨(R u45 Z631 45),(R Z6715 u16 16),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1779,(R (R Z2675 u120 120) u124 124),(R Z4005 u72 72)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z7025,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,Z2017,(R u43 Z3018 43),(R (R Z5089 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5598 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1361,Z7470,Z1361,Z1361⟩,(R u107 Z2270 107),Z3493⟩,⟨⟨(R u65 Z449 65),Z6182,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u62 (R u30 Z1537 30) 62),(R u49 Z2491 49),Z3719⟩,⟨⟨(R Z749 u16 16),Z6800,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1856,(R u62 Z2749 62),(R Z4742 u72 72)⟩,⟨⟨(R u30 Z1112 30),(R Z7175 u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2058,(R u62 (R u45 Z3115 45) 62),(R (R Z5128 u78 78) u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5712 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1410,Z7542,Z1410,Z1410⟩,(R u109 Z2316 109),Z3553⟩,⟨⟨Z505,Z6350,Z505,Z505⟩,(R Z1594 u23 23),Z2522,Z3797⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6878,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1890,Z2841,(R (R Z4855 u72 72) u120 120)⟩,⟨⟨(R u87 Z1194 87),(R Z7316 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u45 (R u43 Z2103 43) 45),Z3260,(R (R Z5148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5768 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1442,Z7712,Z1442,Z1442⟩,(R u45 Z2334 45),Z3614⟩,⟨⟨(R u107 Z558 107),Z6546,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2556 113),Z3862⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z6940,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,Z1975,Z2949,(R (R Z4956 u86 86) u96 96)⟩,⟨⟨Z1305,(R Z7371 u16 16),Z1305,Z1305⟩,Z2206,Z3337,(R Z5173 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5182 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u30 Z1312 30),(R Z7383 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u43 Z2223 43),Z3359⟩,⟨⟨Z263,Z5827,Z263,Z263⟩,⟨(R u30 Z1467 30),Z7755,(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u109 Z2356 109),Z3632⟩,⟨⟨(R Z590 u16 16),Z6630,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1748,(R u49 Z2588 49),Z3874⟩,⟨⟨(R u87 Z980 87),Z6953,(R u87 Z980 87),(R u87 Z980 87)⟩,Z1984,Z2992,Z5007⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5459 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1342,Z7418,Z1342,Z1342⟩,(R u43 Z2243 43),Z3439⟩,⟨⟨(R u87 Z346 87),Z6070,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z7833,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,Z2476,Z3683⟩,⟨⟨(R u109 Z660 109),Z6744,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u43 Z1789 43),(R u113 Z2708 113),(R Z4145 u78 78)⟩,⟨⟨(R Z1065 u23 23),(R Z7062 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2044,Z3061,(R (R Z5094 u78 78) u86 86)⟩⟩,⟨⟨⟨Z87,Z5654,Z87,Z87⟩,⟨Z1371,Z7477,Z1371,Z1371⟩,(R u45 Z2299 45),Z3501⟩,⟨⟨Z475,(R Z6242 u16 16),Z475,Z475⟩,Z1573,(R u49 Z2505 49),Z3760⟩,⟨⟨Z776,Z6842,Z776,Z776⟩,Z1866,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R Z4757 u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),Z7211,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,Z2065,(R u109 Z3150 109),(R Z5133 u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5721 u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1417,(R Z7596 u64 64),Z1417,Z1417⟩,(R u109 Z2323 109),Z3572⟩,⟨⟨(R Z511 u78 78),Z6406,(R Z511 u78 78),(R Z511 u78 78)⟩,(R u87 Z1613 87),(R u49 Z2527 49),Z3827⟩,⟨⟨(R Z907 u20 20),(R Z6901 u16 16),(R Z907 u20 20),(R Z907 u20 20)⟩,Z1939,(R (R Z2864 u24 24) u64 64),(R (R Z4906 u78 78) u86 86)⟩,⟨⟨Z1278,(R Z7327 u16 16),Z1278,Z1278⟩,(R u109 (R u107 Z2141 107) 109),(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z5153 u78 78) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5212 u86 86) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1318 30),(R Z7388 u16 16),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u107 Z2228 107),Z3393⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5966 u16 16),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1503,Z7797,Z1503,Z1503⟩,(R u45 (R u43 Z2393 43) 45),Z3641⟩,⟨⟨Z613,Z6658,Z613,Z613⟩,Z1756,Z2633,Z3880⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z6968,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z1989,(R Z2996 u124 124),Z5023⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5466 u86 86) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1349,(R Z7443 u64 64),Z1349,Z1349⟩,(R u43 Z2247 43),Z3463⟩,⟨⟨Z366,Z6086,Z366,Z366⟩,⟨(R u62 (R u30 Z1529 30) 62),(R Z7841 u64 64),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,Z2481,Z3707⟩,⟨⟨(R Z693 u16 16),(R Z6773 u16 16),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1837,(R u113 Z2720 113),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u87 Z1084 87),Z7078,(R u87 Z1084 87),(R u87 Z1084 87)⟩,Z2049,(R Z3075 u64 64),(R (R (R Z5098 u78 78) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5662,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1387,Z7483,Z1387,Z1387⟩,(R u45 Z2307 45),Z3517⟩,⟨⟨Z483,(R Z6272 u16 16),Z483,Z483⟩,Z1579,(R u113 Z2509 113),Z3764⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),Z6865,(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,Z1879,Z2789,(R (R Z4762 u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R Z7289 u64 64),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,Z2069,Z3211,(R Z5139 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5732,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1426,Z7618,Z1426,Z1426⟩,(R u109 Z2327 109),Z3585⟩,⟨⟨(R u43 Z531 43),Z6430,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u87 Z1618 87),(R u49 Z2532 49),Z3831⟩,⟨⟨(R Z934 u86 86),(R Z6922 u16 16),(R Z934 u86 86),(R Z934 u86 86)⟩,Z1959,(R u49 Z2902 49),(R Z4912 u78 78)⟩,⟨⟨Z1287,(R Z7347 u16 16),Z1287,Z1287⟩,Z2177,Z3318,(R (R Z5161 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5258 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1322,(R (R Z7396 u16 16) u64 64),Z1322,Z1322⟩,(R u107 Z2233 107),Z3413⟩,⟨⟨Z300,Z6008,Z300,Z300⟩,⟨(R Z1513 u94 94),(R Z7814 u64 64),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3656⟩,⟨⟨Z617,Z6694,Z617,Z617⟩,Z1774,(R Z2651 u20 20),Z3884⟩,⟨⟨(R u84 Z1029 84),Z7016,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z1993,(R u43 Z3005 43),(R Z5053 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5470 u86 86) u96 96) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1356 u94 94),Z7462,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u43 Z2251 43),Z3488⟩,⟨⟨Z429,Z6118,Z429,Z429⟩,⟨(R u62 (R u30 Z1534 30) 62),(R Z7850 u64 64),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,Z2485,Z3713⟩,⟨⟨(R Z746 u16 16),Z6787,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1850,(R u62 Z2736 62),Z4493⟩,⟨⟨(R u30 Z1103 30),Z7154,(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z2055,(R u62 (R u45 Z3108 45) 62),(R (R Z5117 u78 78) u96 96)⟩⟩,⟨⟨⟨Z139,(R Z5708 u96 96),Z139,Z139⟩,⟨Z1407,(R Z7488 u64 64),Z1407,Z1407⟩,(R u45 Z2311 45),Z3525⟩,⟨⟨Z499,(R (R Z6292 u16 16) u64 64),Z499,Z499⟩,Z1588,(R u113 Z2517 113),Z3774⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6871,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1887,(R u87 Z2831 87),(R Z4838 u72 72)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(R (R Z7306 u16 16) u64 64),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,Z2086,(R Z3236 u64 64),(R Z5143 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5755 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1435 u20 20),Z7627,(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u45 Z2331 45),Z3609⟩,⟨⟨(R u107 Z551 107),(R Z6448 u64 64),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2553 113),Z3859⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z6928 u16 16),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,Z1969,Z2942,(R Z4916 u78 78)⟩,⟨⟨Z1301,(R Z7356 u16 16),Z1301,Z1301⟩,Z2203,Z3324,(R (R Z5168 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5435 u86 86),Z35,Z35⟩,⟨Z1327,(R Z7410 u64 64),Z1327,Z1327⟩,(R u107 Z2239 107),Z3433⟩,⟨⟨(R u87 Z340 87),Z6046,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1517 u94 94),Z7823,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R Z2457 u16 16),Z3677⟩,⟨⟨(R u45 Z633 45),Z6716,(R u45 Z633 45),(R u45 Z633 45)⟩,Z1780,Z2681,(R Z4007 u72 72)⟩,⟨⟨(R u84 Z1039 84),(R Z7026 u64 64),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z2018,(R u107 Z3037 107),(R (R Z5090 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5609 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1362,(R Z7473 u64 64),Z1362,Z1362⟩,(R u107 Z2272 107),Z3495⟩,⟨⟨Z459,Z6194,Z459,Z459⟩,(R u62 (R u30 Z1538 30) 62),(R u49 Z2492 49),Z3722⟩,⟨⟨Z772,Z6802,Z772,Z772⟩,Z1858,Z2750,(R Z4744 u72 72)⟩,⟨⟨(R u30 Z1113 30),(R Z7184 u16 16),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2059,(R u45 Z3121 45),(R Z5129 u78 78)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5714 u96 96) u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1411,Z7546,Z1411,Z1411⟩,(R u109 Z2317 109),Z3555⟩,⟨⟨(R Z506 u78 78),Z6362,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u87 Z1609 87),(R u49 Z2523 49),Z3799⟩,⟨⟨Z883,(R Z6880 u64 64),Z883,Z883⟩,(R u45 Z1892 45),Z2843,(R Z4858 u72 72)⟩,⟨⟨(R u87 Z1200 87),(R Z7321 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u45 (R u43 Z2115 43) 45),Z3261,(R (R Z5149 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5769 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1447 84),(R Z7732 u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u62 (R u45 Z2335 45) 62),Z3616⟩,⟨⟨Z565,Z6550,Z565,Z565⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2557 113),Z3863⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z6941,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,Z1979,(R u62 Z2958 62),Z4993⟩,⟨⟨Z1306,(R (R Z7376 u16 16) u64 64),Z1306,Z1306⟩,(R u43 Z2212 43),Z3339,(R (R Z5174 u78 78) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17414 ok17414)
