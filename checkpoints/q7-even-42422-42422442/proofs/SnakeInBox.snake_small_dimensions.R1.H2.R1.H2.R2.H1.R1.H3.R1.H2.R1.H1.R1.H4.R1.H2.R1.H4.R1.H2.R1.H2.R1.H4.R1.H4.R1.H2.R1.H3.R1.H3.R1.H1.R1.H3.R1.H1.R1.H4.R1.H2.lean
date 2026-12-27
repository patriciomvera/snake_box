import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s22082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 34637770743823) (lf 16912449648) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448521) (lf 8781587017975575740452) (lf 14027448521) (lf 14027448521)) (lf 9298276040563618513076)) (node (node (lf 10268778629) (lf 9150404799263056248856) (lf 10268778629) (lf 10268778629)) (node (lf 93696104730989123407855638) (lf 116012436029500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 134148203708472) (lf 1810635) (lf 1810635)) (lf 1153060609606975708)) (node (node (lf 29139004465157) (lf 139646433361948) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307647519) (lf 6272532573176966791180) (lf 34638307647519) (lf 34638307647519)) (lf 15638241445) (lf 3178773)) (node (node (lf 999903581552427150) (lf 116560312827956) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7969930299079227113608) (lf 801718803024461838) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 138554371768524) (lf 3457357))) (node (node (node (lf 1335443) (lf 107212987826206) (lf 1335443) (lf 1335443)) (node (lf 133602945163411) (lf 1062965519663857672) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470204565) (lf 1044926379994873894) (lf 134704470204565) (lf 134704470204565)) (lf 16577781943)) (node (node (lf 11476787339) (lf 138548666662936) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023605) (lf 1062965524495695952) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820701) (lf 936856480001851452) (lf 6241820701) (lf 6241820701)) (lf 9445881521099734106334)) (node (node (lf 954862087049461892) (lf 900806791725056030) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11806492703664705601592) (lf 6272640659568023879692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040911047) (lf 3326245)) (node (node (lf 6778429477) (lf 524346) (lf 6778429477) (lf 6778429477)) (node (lf 1679437) (lf 7674593213570546450452) (lf 1679437) (lf 1679437)) (lf 62129856946281) (lf 3490135))) (node (node (node (lf 11074084997) (lf 136350381572160) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412501) (lf 950352989393338382) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 1071950177185005610) (lf 1777815) (lf 1777815)) (lf 1153058410315284712)) (node (node (lf 9961448981879698046982) (lf 98960341893148) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4094124085) (lf 8707601867903835865096) (lf 4094124085) (lf 4094124085)) (node (lf 942187) (lf 1153051255569743932) (lf 942187) (lf 942187)) (lf 141304359002361)) (node (node (lf 1677893641) (lf 98960341893166) (lf 1677893641) (lf 1677893641)) (node (lf 117111747289221) (lf 1098955282677432332) (lf 117111747289221) (lf 117111747289221)) (lf 15638257865) (lf 3506485)) (node (node (lf 15637733541) (lf 1135019264605519936) (lf 15637733541) (lf 15637733541)) (node (lf 130306960629957) (lf 1153002877057728532) (lf 130306960629957) (lf 130306960629957)) (lf 16846332147) (lf 3285391))) (node (node (node (lf 11208417415) (lf 17047249022) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 116009885696042) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 855781789896507442) (lf 14564368585) (lf 14564368585)) (lf 2072701)) (node (node (lf 1712265) (lf 138546787123228) (lf 1712265) (lf 1712265)) (node (lf 35738356244535) (lf 1044909887320457224) (lf 35738356244535) (lf 35738356244535)) (lf 1990819) (lf 3178761)) (node (node (lf 10671579283) (lf 917550) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 8707908114877520871436) (lf 1646665) (lf 1646665)) (lf 15772246187) (lf 3408193)) (node (node (lf 4093992997) (lf 927851481917931592) (lf 4093992997) (lf 4093992997)) (node (lf 131405532717255) (lf 90163980468260) (lf 131405532717255) (lf 131405532717255)) (lf 112434676543674628493180980) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939990040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 139654889193596) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 679955) (lf 9003056033251550101540) (lf 679955) (lf 679955)) (lf 9298276040562678857908)) (node (node (lf 1253513) (lf 918817891968090136) (lf 1253513) (lf 1253513)) (node (lf 105015642742935) (lf 130856044576828) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 1062963868517138488) (lf 2056415) (lf 2056415)) (lf 2089087)) (node (node (lf 83418980840616371454885892) (lf 10603577374) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 140200551833759) (lf 9445399575458545303564) (lf 140200551833759) (lf 140200551833759)) (lf 16443547845) (lf 3375389)) (node (node (lf 4362330137) (lf 100059853570102) (lf 4362330137) (lf 4362330137)) (node (lf 8560262142083443753096) (lf 936826793187835918) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129856700463) (lf 3440975))) (node (node (node (lf 872488965) (lf 1597486) (lf 872488965) (lf 872488965)) (node (lf 1089970077883973778) (lf 950350790235832332) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9002984002601856041108) (lf 1153012772662378534) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306077753)) (node (node (lf 7453250302387237781643) (lf 927828389891653660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11511308769138242404404) (lf 7674476113383164837896) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14832804045) (lf 1153029265336860732) (lf 14832804045) (lf 14832804045)) (lf 9408965512754617893054)) (node (node (lf 3691241495) (lf 1144001175226941470) (lf 3691241495) (lf 3691241495)) (node (lf 1663171) (lf 765688906493804556) (lf 1663171) (lf 1663171)) (lf 9076870068535266164902) (lf 3309863)) (node (node (lf 1026919682161262724) (lf 14227767354) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928551661581) (lf 765693304271880212) (lf 59928551661581) (lf 59928551661581)) (lf 62129856913489) (lf 3514795))) (node (node (node (lf 13221601413) (lf 13825761358) (lf 13221601413) (lf 13221601413)) (node (lf 31339638464533) (lf 950352989795991572) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827015) (lf 7674728333653995716650) (lf 1827015) (lf 1827015)) (lf 1153058410180968664)) (node (node (lf 13892706443) (lf 100059853537308) (lf 13892706443) (lf 13892706443)) (node (lf 8389107771) (lf 765686707202113544) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 8707800059272789360708) (lf 1925349) (lf 1925349)) (lf 3162371)) (node (node (lf 84122774184073) (lf 12214255662) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412670170696942895236) (lf 936825693676208140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1117020816129425608) (lf 3506487)) (node (node (lf 1908901) (lf 14227767360) (lf 1908901) (lf 1908901)) (node (lf 8117504253868195217548) (lf 6567806592340562624548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9224480056519836713138) (lf 3441009))) (node (node (node (lf 1188963496369373188) (lf 10200776728) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1098977826827436180) (lf 1004407181917274154) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564270233) (lf 1071954575231516722) (lf 14564270233) (lf 14564270233)) (lf 114852675792889672658288700)) (node (node (lf 82814444134824463330082835) (lf 109958679560220) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738356211759) (lf 1152996279987961864) (lf 35738356211759) (lf 35738356211759)) (lf 7852597349) (lf 3293449)) (node (node (lf 4093878293) (lf 819754092523339828) (lf 4093878293) (lf 4093878293)) (node (lf 57730333745221) (lf 9445795892225754628108) (lf 57730333745221) (lf 57730333745221)) (lf 62129722662989) (lf 3547567)) (node (node (lf 7315365931) (lf 113263388508236) (lf 7315365931) (lf 7315365931)) (node (lf 8781650092566125297862) (lf 855774093315112996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664576213) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 286748) (lf 1335429) (lf 1335429)) (node (lf 32439150206995) (lf 1004396184519131144) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728659) (lf 9445795905419894161444) (lf 1728659) (lf 1728659)) (lf 16712130803)) (node (node (lf 1138699) (lf 1116976278525181976) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 950367286265937982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 1153051255569743928) (lf 1728667) (lf 1728667)) (lf 115457138711701987074490430)) (node (node (lf 117110136283283) (lf 819741997895434270) (lf 117110136283283) (lf 117110136283283)) (node (lf 17047216286) (lf 738667308729532428) (lf 17047216286) (lf 17047216286)) (lf 7449944167) (lf 3440927)) (node (node (lf 319523) (lf 1116992771199598646) (lf 319523) (lf 319523)) (node (lf 5302214667) (lf 1152999578522845198) (lf 5302214667) (lf 5302214667)) (lf 110621361574202983892762670) (lf 3375445))) (node (node (node (lf 1409392645) (lf 13087719478) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579237) (lf 116007872462860) (lf 31339638579237) (lf 31339638579237)) (node (lf 680007) (lf 1062942977796014122) (lf 680007) (lf 680007)) (lf 113643749955258445950812216)) (node (node (lf 9887797112474035109892) (lf 100059182383132) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 94902964506261946789871642) (lf 6272559592575707807752) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 1098992666072973372) (lf 778319) (lf 778319)) (lf 70927023841345)) (node (node (lf 10268893319) (lf 116558836432926) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115941660810297348) (lf 8707628891700623392780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66528037642313) (lf 3391789)) (node (node (lf 10846928735012479320070) (lf 17046683706) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114897932) (lf 9002812830075578630164) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 70926084186193) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 1335408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325524299813) (lf 122606552842276) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023575) (lf 8781587021274110623786) (lf 2023575) (lf 2023575)) (lf 8523833403)) (node (node (lf 113810124955787) (lf 4295442460) (lf 113810124955787) (lf 113810124955787)) (node (lf 68723839311925) (lf 8707628889501600137224) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 9003074065242245660740) (lf 1925351) (lf 1925351)) (lf 3227907)) (node (node (lf 972861642219094152) (lf 113254932676654) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6912811079) (lf 1098955282677465100) (lf 6912811079) (lf 6912811079)) (lf 16040960235) (lf 3277113)) (node (node (lf 7181131819) (lf 16643981376) (lf 7181131819) (lf 7181131819)) (node (lf 8707854109071898083468) (lf 7674611236765148987428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 68727597867061) (lf 3178869))) (node (node (node (lf 1188989885655097350) (lf 10200924184) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 31339772796967) (lf 1044951123436044330) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 9003056040948131495986) (lf 1007709) (lf 1007709)) (lf 141304224768237)) (node (node (lf 10403111059) (lf 1117005965339246620) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956079) (lf 8560226073697495678984) (lf 69823350956079) (lf 69823350956079)) (lf 7315693637) (lf 3260685)) (node (node (lf 1302559) (lf 12080070708) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877768) (lf 6272631653468280750094) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8389501005) (lf 3260741)) (node (node (lf 7315169293) (lf 116562057658446) (lf 7315169293) (lf 7315169293)) (node (lf 8781650092016033906830) (lf 1062939679261163556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104933028021) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 136350381572124) (lf 1597575) (lf 1597575)) (node (lf 92487031301390908245950482) (lf 950373879711924232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 91263492096038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114783987)) (node (node (lf 10403029131) (lf 113259898847256) (lf 10403029131) (lf 10403029131)) (node (lf 35737953558553) (lf 1044951125180874820) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 1044939574134423612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358887615)) (node (node (lf 117110136283269) (lf 954849988058759198) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592313) (lf 8560027917512914272268) (lf 4362592313) (lf 4362592313)) (lf 16577798375) (lf 3178789)) (node (node (lf 1368227) (lf 116560447045686) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 738671706776043540) (lf 15772278987) (lf 15772278987)) (lf 139654017663206) (lf 3490133))) (node (node (node (lf 4630683653) (lf 1335360) (lf 4630683653) (lf 4630683653)) (node (lf 33538661834773) (lf 950373879980359692) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777875) (lf 882798990016872490) (lf 1777875) (lf 1777875)) (lf 141303956283625)) (node (node (lf 1171471) (lf 376860) (lf 1171471) (lf 1171471)) (node (lf 35738222026805) (lf 6272631650169745866760) (lf 35738222026805) (lf 35738222026805)) (node (lf 2089183) (lf 1099005860212703292) (lf 2089183) (lf 2089183)) (lf 70926889590897)) (node (node (lf 10671546503) (lf 136350046027806) (lf 10671546503) (lf 10671546503)) (node (lf 112713432342661) (lf 7674647252368028483596) (lf 112713432342661) (lf 112713432342661)) (lf 13282196226605860044872) (lf 3162419)) (node (node (lf 12282290311) (lf 1117002666804314176) (lf 12282290311) (lf 12282290311)) (node (lf 130306155323589) (lf 882786895388966932) (lf 130306155323589) (lf 130306155323589)) (lf 13577380161132323209296) (lf 3309929))) (node (node (node (lf 2617368583) (lf 16643981379) (lf 2617368583) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 1099000915631702052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901717) (lf 9445795908718429044778) (lf 8120901717) (lf 8120901717)) (lf 16980599027)) (node (node (lf 1171593) (lf 139646432919580) (lf 1171593) (lf 1171593)) (node (lf 4094074909) (lf 936823494652919816) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 8781713142954398154832) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 2080612379) (lf 13422362670) (lf 2080612379) (lf 2080612379)) (node (lf 15503843527) (lf 8707745985290935238668) (lf 15503843527) (lf 15503843527)) (lf 16846282987) (lf 3506491)) (node (node (lf 15704875170) (lf 138546787516480) (lf 15704875170) (lf 15704875170)) (node (lf 100948774286038799349235726) (lf 9445498667844487168036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727329169461) (lf 3252619))) (node (node (node (lf 13490004103) (lf 9150395792063801491480) (lf 13490004103) (lf 13490004103)) (node (lf 34638307680295) (lf 122607492366386) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007643) (lf 114354578489400) (lf 1007643) (lf 1007643)) (lf 141304224653533)) (node (node (lf 1220629) (lf 917532) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 9445669789237164769288) (lf 69823216705591) (lf 69823216705591)) (lf 6778560549) (lf 3293455)) (node (node (lf 105014032031887) (lf 1116991671687970868) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107132035269) (lf 747675607495917582) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930598604) (lf 3408201)) (node (node (lf 1351139265865875468) (lf 14227996756) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 62127843434569) (lf 8707718976887310499876) (lf 62127843434569) (lf 62127843434569)) (lf 139104664461525) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 61026049810447) (lf 17046683760) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432137) (lf 9002947946860493013028) (lf 14027432137) (lf 14027432137)) (lf 9298276040563618382004)) (node (node (lf 1122437) (lf 83567179153432) (lf 1122437) (lf 1122437)) (node (lf 93696104730989123407757334) (lf 122609505796156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 140746078781496) (lf 2056413) (lf 2056413)) (lf 1153060609606910172)) (node (node (lf 46732801187861) (lf 819741997224280094) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216672815) (lf 639588116927201292) (lf 69823216672815) (lf 69823216672815)) (lf 16443613413) (lf 3195157)) (node (node (lf 8191210140077751713934) (lf 12080513076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560226109437932765320) (lf 78069352562702) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1957999) (lf 3490125))) (node (node (node (lf 1597587) (lf 112163272884270) (lf 1597587) (lf 1597587)) (node (lf 819754100241744018) (lf 1153037512211431432) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9003002018649834406084) (lf 1062940778772791334) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2039929)) (node (node (lf 13624270987) (lf 139648178307096) (lf 13624270987) (lf 13624270987)) (node (lf 66524279119897) (lf 1071972723750453328) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369933) (lf 1044942872669356092) (lf 8389369933) (lf 8389369933)) (lf 9445881521099733975230)) (node (node (lf 954862087250813060) (lf 927828389891932190) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 565315) (lf 747674507984289804) (lf 565315) (lf 565315)) (lf 16040911015) (lf 3162407)) (node (node (lf 10773348927598900822020) (lf 138546787123258) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162629) (lf 8560036929110215540756) (lf 59928820162629) (lf 59928820162629)) (lf 70926084202605) (lf 3359067))) (node (node (node (lf 13221568645) (lf 138549404860480) (lf 13221568645) (lf 13221568645)) (node (lf 33538930286629) (lf 1004396184921784334) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728711) (lf 1098971775351881770) (lf 1728711) (lf 1728711)) (lf 1153058410315284696)) (node (node (lf 9961593097067773902854) (lf 12080021532) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 33539064504349) (lf 9445471630853560107016) (lf 33539064504349) (lf 33539064504349)) (node (lf 942147) (lf 1153052355081388092) (lf 942147) (lf 942147)) (lf 17249059068)) (node (node (lf 3825410069) (lf 12080021550) (lf 3825410069) (lf 3825410069)) (node (lf 8412670172896167502018) (lf 1152998479011184652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16712016101) (lf 3359031)) (node (node (lf 1368201) (lf 13825065024) (lf 1368201) (lf 1368201)) (node (lf 130305886822541) (lf 9445795896623801139220) (lf 130305886822541) (lf 130305886822541)) (lf 16443662515) (lf 3342703))) (node (node (node (lf 13356032135) (lf 83565970948120) (lf 13356032135) (lf 13356032135)) (node (lf 99517749035156) (lf 122606955462698) (lf 99517749035156) (lf 99517749035156)) (node (lf 16711885013) (lf 936846584397135922) (lf 16711885013) (lf 16711885013)) (lf 68727329366077)) (node (node (lf 114358739894408) (lf 139646432968732) (lf 114358739894408) (lf 114358739894408)) (node (lf 35738356244527) (lf 1062924286098374664) (lf 35738356244527) (lf 35738356244527)) (lf 1597603) (lf 3211529)) (node (node (lf 10671579275) (lf 16643981358) (lf 10671579275) (lf 10671579275)) (node (lf 57729259987013) (lf 9003056020057410568204) (lf 57729259987013) (lf 57729259987013)) (lf 9224444023324234301610) (lf 3440961)) (node (node (lf 2885984269) (lf 116561655005256) (lf 2885984269) (lf 2885984269)) (node (lf 113813078204559) (lf 936838887815708708) (lf 113813078204559) (lf 113813078204559)) (lf 112434676557187076642734132) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852366) (lf 950336496316022792) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1745107) (lf 9445777891021384646692) (lf 1745107) (lf 1745107)) (lf 8523817079)) (node (node (lf 13490135177) (lf 927825091357048856) (lf 13490135177) (lf 13490135177)) (node (lf 1107989974220161174) (lf 134155384815676) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826971) (lf 1153035862406725688) (lf 1826971) (lf 1826971)) (lf 115457138711704186634747998)) (node (node (lf 83418980840616371656237060) (lf 1144001175226794014) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819284126) (lf 6272631652368769122316) (lf 12819284126) (lf 12819284126)) (lf 16443547813) (lf 3391773)) (node (node (lf 4362313753) (lf 12214288438) (lf 4362313753) (lf 4362313753)) (node (lf 1663051) (lf 1044913185855340558) (lf 1663051) (lf 1663051)) (lf 69826438094895) (lf 3457359))) (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (node (lf 1089971177395601554) (lf 950352989259120652) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729159) (lf 801734196187250730) (lf 729159) (lf 729159)) (lf 70926621024313)) (node (node (lf 1155085) (lf 10603446300) (lf 1155085) (lf 1155085)) (node (lf 11511308765289750364184) (lf 8707493781512778776584) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16980353237) (lf 1044949469739221052) (lf 16980353237) (lf 16980353237)) (lf 2105473)) (node (node (lf 3691175943) (lf 109961766567966) (lf 3691175943) (lf 3691175943)) (node (lf 1613893) (lf 7010528436916257636364) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 3326247)) (node (node (lf 1368103) (lf 917562) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 765693304540315668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 70926084202577) (lf 3162467))) (node (node (node (lf 11074183301) (lf 13826023502) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864357) (lf 950352990869733412) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826967) (lf 8707746001783609655338) (lf 1826967) (lf 1826967)) (lf 2056315)) (node (node (lf 10671480967) (lf 900819985864507420) (lf 10671480967) (lf 10671480967)) (node (lf 68723570860061) (lf 765686707470549000) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 9445669822222513602628) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 84122707067016) (lf 4295442478) (lf 84122707067016) (lf 84122707067016)) (node (lf 8412670172895966150788) (lf 1044912086343712780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925227) (lf 3522871)) (node (node (lf 1908873) (lf 1117009263874179136) (lf 1908873) (lf 1908873)) (node (lf 8707800064226900869260) (lf 765702100364902436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007157) (lf 3457393))) (node (node (node (lf 9740205143286557491204) (lf 83570400133144) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1098977826827436180) (lf 950367284923760682) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711884953) (lf 1098976173398392882) (lf 16711884953) (lf 16711884953)) (lf 114852675792889672121417788)) (node (node (lf 10134659219) (lf 13690830876) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211743) (lf 7674701293364533772296) (lf 35738356211743) (lf 35738356211743)) (lf 7047258181) (lf 3326217)) (node (node (lf 4093878285) (lf 100067638165556) (lf 4093878285) (lf 4093878285)) (node (lf 57729259970569) (lf 9445831921022773657612) (lf 57729259970569) (lf 57729259970569)) (lf 68727060930637) (lf 3178821)) (node (node (lf 7315218445) (lf 13691125836) (lf 7315218445) (lf 7315218445)) (node (lf 8191291231262545068174) (lf 882795691481989156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664576181) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 1335324) (lf 1138823) (lf 1138823)) (node (lf 32439284424723) (lf 950363984107126792) (lf 32439284424723) (lf 32439284424723)) (node (lf 1744981) (lf 765703200144965670) (lf 1744981) (lf 1744981)) (lf 17114800375)) (node (node (lf 1006739467) (lf 109961363914776) (lf 1006739467) (lf 1006739467)) (node (lf 35737953558581) (lf 1062972120357503038) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 1153055653616320568) (lf 2056395) (lf 2056395)) (lf 141304358985967)) (node (node (lf 99516071190661) (lf 100066161770526) (lf 99516071190661) (lf 99516071190661)) (node (lf 139650796011678) (lf 7010501415318493364236) (lf 139650796011678) (lf 139650796011678)) (lf 7047274535) (lf 3473695)) (node (node (lf 352291) (lf 1144014369366474806) (lf 352291) (lf 352291)) (node (lf 13893214411) (lf 6272631656766815633428) (lf 13893214411) (lf 13893214411)) (lf 140203773485263) (lf 3391829))) (node (node (node (lf 2483134469) (lf 1335354) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579221) (lf 122604942229516) (lf 31339638579221) (lf 31339638579221)) (node (lf 974919) (lf 1098971775351849002) (lf 974919) (lf 974919)) (lf 113643749955258445145505848)) (node (node (lf 13758472331) (lf 3892690972) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550665770) (lf 666607515668217864) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1040479) (lf 1153035862406725692) (lf 1040479) (lf 1040479)) (lf 70927023808625)) (node (node (lf 12282175639) (lf 9150539910550412492830) (lf 12282175639) (lf 12282175639)) (node (lf 97926681115943859833552900) (lf 8781415867995595816972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13282196226605860044900) (lf 3506477)) (node (node (lf 10847144912193109418018) (lf 918844280247222336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130306155323595) (lf 81367887446036) (lf 130306155323595) (lf 130306155323595)) (lf 70926084153425) (lf 3178857))) (node (node (node (lf 1105927) (lf 1597552) (lf 1105927) (lf 1105927)) (node (lf 64325524299797) (lf 950373881590972452) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002143725928598) (lf 9445669807928862441514) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8255332411)) (node (node (lf 927828394254614662) (lf 475164) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362575901) (lf 801715504489578504) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 8707908152260916215888) (lf 1990887) (lf 1990887)) (lf 3252619)) (node (node (lf 118757524684936) (lf 524334) (lf 118757524684936) (lf 118757524684936)) (node (lf 13893181639) (lf 1152998479011217420) (lf 13893181639) (lf 13893181639)) (lf 16846266603) (lf 3359035)) (node (node (lf 32438747488267) (lf 16912449600) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 8560054952304818077732) (lf 1695823) (lf 1695823)) (lf 66528306045013) (lf 3195253))) (node (node (node (lf 1188989885655097348) (lf 6715425574329711493144) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 34638441930791) (lf 1062965521945559082) (lf 34638441930791) (lf 34638441930791)) (node (lf 680011) (lf 9445777898717966041138) (lf 680011) (lf 680011)) (lf 139105067245805)) (node (node (lf 12013723795) (lf 1135020364117164060) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956063) (lf 8707800026287440527368) (lf 69823350956063) (lf 69823350956063)) (lf 7315693605) (lf 3326221)) (node (node (lf 4228112399) (lf 1116991671687921716) (lf 4228112399) (lf 4228112399)) (node (lf 114912455614661) (lf 738668408241160206) (lf 114912455614661) (lf 114912455614661)) (lf 110016824881924623630630988) (lf 3293509)) (node (node (lf 7315365901) (lf 13825343566) (lf 7315365901) (lf 7315365901)) (node (lf 1712209) (lf 1071946878650122276) (lf 1712209) (lf 1712209)) (lf 136905641205973) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 138549404860444) (lf 1204363) (lf 1204363)) (node (lf 100617462112403) (lf 936823495659749384) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632852) (lf 855775192826740774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880247)) (node (node (lf 11476770955) (lf 116558433779736) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023607) (lf 1062965523690389572) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 1062953972912341052) (lf 1810525) (lf 1810525)) (lf 140204578889919)) (node (node (lf 810731505810817156) (lf 10603675678) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362575929) (lf 8707601870102859120652) (lf 4362575929) (lf 4362575929)) (lf 15638257863) (lf 3195173)) (node (node (lf 1400995) (lf 12214730806) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 8707601874500905631764) (lf 13893197963) (lf 13893197963)) (lf 131407344877774) (lf 3539285))) (node (node (node (lf 4630814725) (lf 548928) (lf 4630814725) (lf 4630814725)) (node (lf 64325524299827) (lf 1044951121422778380) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827033) (lf 936842186350624810) (lf 1827033) (lf 1827033)) (lf 141303956283609)) (node (node (lf 43433863536651) (lf 7516569628) (lf 43433863536651) (lf 43433863536651)) (node (lf 4362575931) (lf 738665109706276872) (lf 4362575931) (lf 4362575931)) (node (lf 1826975) (lf 1153049056546455612) (lf 1826975) (lf 1826975)) (lf 70926889590849)) (node (node (lf 12282224791) (lf 138549069316126) (lf 12282224791) (lf 12282224791)) (node (lf 125908377215173) (lf 76969840934924) (lf 125908377215173) (lf 125908377215173)) (lf 13282196226605860028488) (lf 3195187)) (node (node (lf 15503646887) (lf 13690830912) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 1044916484390223892) (lf 114912724033677) (lf 114912724033677)) (lf 1990771) (lf 3342697))) (node (node (node (lf 13355786375) (lf 16644595832) (lf 13355786375) (lf 13355786375)) (node (lf 99517816152213) (lf 950352991003951142) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 9445831937515448074282) (lf 5973385241) (lf 5973385241)) (lf 16980599019)) (node (node (lf 1712271) (lf 113254932676636) (lf 1712271) (lf 1712271)) (node (lf 68723570810909) (lf 1062924286098341896) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 9445795929609149972560) (lf 1925315) (lf 1925315)) (lf 3350935)) (node (node (lf 3959660571) (lf 13690830894) (lf 3959660571) (lf 3959660571)) (node (lf 13893165191) (lf 8560226075896518934540) (lf 13893165191) (lf 13893165191)) (lf 16040943819) (lf 3522875)) (node (node (lf 128654337392778) (lf 1135043453861691456) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644900102929465358) (lf 801730897383931940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 64328208916533) (lf 3375481))) (node (node (node (lf 10268778631) (lf 819738698957897752) (lf 10268778631) (lf 10268778631)) (node (lf 65425170161703) (lf 1099000916571226162) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608356753915930) (lf 127550328635448) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664527069)) (node (node (lf 29139004497941) (lf 16643981340) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576082975) (lf 8781713103371979554824) (lf 34638576082975) (lf 34638576082975)) (lf 15906709733) (lf 3391763)) (node (node (lf 999886538786652302) (lf 1135006070465888308) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107668906181) (lf 765690006005432334) (lf 128107668906181) (lf 128107668906181)) (lf 138554371817700) (lf 3424585)) (node (node (lf 34637770743847) (lf 136353669906516) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843418185) (lf 9445615761434799013924) (lf 62127843418185) (lf 62127843418185)) (lf 139104664461493) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 83567380234264) (lf 155653) (lf 155653)) (node (lf 34637770711055) (lf 138555109113976) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912791199944) (lf 9445669804630327558180) (lf 114912791199944) (lf 114912791199944)) (lf 9150688575524852891828)) (node (node (lf 13490004101) (lf 10201022488) (lf 13490004101) (lf 13490004101)) (node (lf 105015642841255) (lf 129756532932668) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810587) (lf 936856480001851448) (lf 1810587) (lf 1810587)) (lf 1139548161054703836)) (node (node (lf 83417800140907063963435012) (lf 86865311285278) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823216672799) (lf 8707502790911056789516) (lf 69823216672799) (lf 69823216672799)) (lf 15906676933) (lf 3293461)) (node (node (lf 2080612377) (lf 136351522422836) (lf 2080612377) (lf 2080612377)) (node (lf 8560262138234951729288) (lf 855761998687207438) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 69826572574799) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 116561319460910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089971177462849698) (lf 950340894631034892) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 8117540287063797563540) (lf 1071947978161750054) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 70926621122665)) (node (node (lf 11476885643) (lf 86865311154204) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023577) (lf 630578718649188360) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241755165) (lf 1062957271447273532) (lf 6241755165) (lf 6241755165)) (lf 9445881521099197104318)) (node (node (lf 3691192343) (lf 10603724830) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 6567806579146423091212) (lf 1614019) (lf 1614019)) (lf 16577781927) (lf 3211559)) (node (node (lf 12148056197) (lf 139646432968762) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 8707610881700160389140) (lf 44535388872717) (lf 44535388872717)) (lf 62129856946257) (lf 3490139))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (node (lf 33538930286613) (lf 1004407180038225934) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023635) (lf 1153014971685634090) (lf 2023635) (lf 2023635)) (lf 1121531563521933528)) (node (node (lf 9961593105863866925062) (lf 1116991671687872540) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 68723570860085) (lf 747672308961034248) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 1153055653616320572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249059064)) (node (node (lf 31337759285257) (lf 100059450884142) (lf 31337759285257) (lf 31337759285257)) (node (lf 7822338331541218279556) (lf 855760899175579660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241481) (lf 3408183)) (node (node (lf 1908903) (lf 113257214492736) (lf 1908903) (lf 1908903)) (node (lf 130306960629901) (lf 6272640672762163413028) (lf 130306960629901) (lf 130306960629901)) (lf 16577880243) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 83567178907672) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134152566751396) (lf 116009885728810) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564368537) (lf 1044932977064640562) (lf 14564368537) (lf 14564368537)) (lf 114852675792889672658419804)) (node (node (lf 1204243) (lf 918844280247222300) (lf 1204243) (lf 1204243)) (node (lf 35738356244511) (lf 1071931485487333384) (lf 35738356244511) (lf 35738356244511)) (lf 8929278100447367282850) (lf 3227913)) (node (node (lf 86871821664394) (lf 16912449582) (lf 86871821664394) (lf 86871821664394)) (node (lf 57729796874309) (lf 9445777877827245113356) (lf 57729796874309) (lf 57729796874309)) (lf 1941613) (lf 3473729)) (node (node (lf 7315218469) (lf 13422690376) (lf 7315218469) (lf 7315218469)) (node (lf 131405532717199) (lf 1062939679261130788) (lf 131405532717199) (lf 131405532717199)) (lf 139104933028083) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 13087473688) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 950349690455752712) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 8781713118765142343716) (lf 1728707) (lf 1728707)) (lf 8121147447)) (node (node (lf 1646729) (lf 10201071640) (lf 1646729) (lf 1646729)) (node (lf 1107986125593821334) (lf 140751649374268) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728715) (lf 1153049056546455608) (lf 1728715) (lf 1728715)) (lf 115457138711704186634616894)) (node (node (lf 99516071190675) (lf 98966650126366) (lf 99516071190675) (lf 99516071190675)) (node (lf 17047216310) (lf 6567779557548658819084) (lf 17047216310) (lf 17047216310)) (lf 15369543845) (lf 3490077)) (node (node (lf 158331687895064) (lf 1144014369366425654) (lf 158331687895064) (lf 158331687895064)) (node (lf 5302231115) (lf 1062927584633257998) (lf 5302231115) (lf 5302231115)) (lf 110621361578709332567834670) (lf 3490127))) (node (node (node (lf 2483101701) (lf 100066497396790) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 1004396184787566604) (lf 1482805) (lf 1482805)) (node (lf 974937) (lf 93462515351594) (lf 974937) (lf 974937)) (lf 113643749955258445950943320)) (node (node (lf 1946263557) (lf 1134993975837704220) (lf 1946263557) (lf 1946263557)) (node (lf 11511308769138242387992) (lf 639585917903945736) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 16980353229) (lf 1062963868517138492) (lf 16980353229) (lf 16980353229)) (lf 70927023841401)) (node (node (lf 10268893331) (lf 112160789856286) (lf 10268893331) (lf 10268893331)) (node (lf 46734412161093) (lf 7674611223571009454092) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642341) (lf 3195179)) (node (node (lf 30239724199943) (lf 16643981370) (lf 30239724199943) (lf 30239724199943)) (node (lf 100344827885064449117683724) (lf 801722101290909716) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 70926084186217) (lf 3195235))) (node (node (node (lf 13221666949) (lf 14228414548) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864341) (lf 1004400584444756004) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023623) (lf 8560226092389193351210) (lf 2023623) (lf 2023623)) (lf 8523849851)) (node (node (lf 13892706439) (lf 12214255644) (lf 13892706439) (lf 13892706439)) (node (lf 4362575925) (lf 7231889363602151653384) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 8707908145663846449220) (lf 1876163) (lf 1876163)) (lf 3195139)) (node (node (lf 972861642219094152) (lf 475182) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630279) (lf 1062926485121630220) (lf 1630279) (lf 1630279)) (lf 7449976939) (lf 3178809)) (node (node (lf 127554490237064) (lf 1135023662652096576) (lf 127554490237064) (lf 127554490237064)) (node (lf 8707854109071898132620) (lf 765702100633337892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66528306159701) (lf 3482023))) (node (node (node (lf 1188989884648439812) (lf 86871619387416) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134152566636692) (lf 950373881993625642) (lf 134152566636692) (lf 134152566636692)) (node (lf 761939) (lf 1153019369732145202) (lf 761939) (lf 761939)) (lf 114852675792886373586534460)) (node (node (lf 10403094675) (lf 1135019264605519900) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 7674728314962298044424) (lf 69823350956087) (lf 69823350956087)) (lf 7047258149) (lf 3195149)) (node (node (lf 33537050976269) (lf 9150404814656219037748) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874249) (lf 666610814203101198) (lf 57729796874249) (lf 57729796874249)) (lf 8389533805) (lf 3195205)) (node (node (lf 4093943821) (lf 136353133035596) (lf 4093943821) (lf 4093943821)) (node (lf 8781650092566125297806) (lf 936838887815741476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104933028069) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 548892) (lf 1204359) (lf 1204359)) (node (lf 92484965266054652776169490) (lf 950367282642059272) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135043605) (lf 8707628905994274553894) (lf 64327135043605) (lf 64327135043605)) (lf 16712130791)) (node (node (lf 2885787659) (lf 900803495874592792) (lf 2885787659) (lf 2885787659)) (node (lf 31339772813337) (lf 1071979319612260414) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 882809985133166652) (lf 1663131) (lf 1663131)) (lf 141304358985919)) (node (node (lf 117108257235077) (lf 9371765731446508404766) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356260921) (lf 7231862344203410636812) (lf 35738356260921) (lf 35738356260921)) (lf 7449927719) (lf 3490079)) (node (node (lf 417827) (lf 109963377180726) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 6567779561946705330196) (lf 15772262603) (lf 15772262603)) (lf 140203773452495) (lf 3424597))) (node (node (node (lf 4630618117) (lf 1597498) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864371) (lf 1004407179904008204) (lf 64325255864371) (lf 64325255864371)) (node (lf 974871) (lf 1153014971685601322) (lf 974871) (lf 974871)) (lf 113643749955257345633878072)) (node (node (lf 13758472325) (lf 4295344156) (lf 13758472325) (lf 13758472325)) (node (lf 94905178124558541550665754) (lf 7674512142180183867400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778271) (lf 1062977062656868412) (lf 778271) (lf 778271)) (lf 70927023808577)) (node (node (lf 10671546515) (lf 9298113863140357341214) (lf 10671546515) (lf 10671546515)) (node (lf 117111747322053) (lf 9445498654650347634700) (lf 117111747322053) (lf 117111747322053)) (lf 13282160193960349040712) (lf 3359023)) (node (node (lf 10847144907794593103878) (lf 13422362688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 1062930883168108564) (lf 130305886871749) (lf 130305886871749)) (lf 111225898279995991999184976) (lf 3211625))) (node (node (node (lf 1006706695) (lf 16643981347) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 1004417077119418404) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 8707908131370195288106) (lf 1777753) (lf 1777753)) (lf 8255266875)) (node (node (lf 1171597) (lf 136347495383068) (lf 1171597) (lf 1171597)) (node (lf 8389140541) (lf 7674647250169005228040) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 8781695128555888640080) (lf 1892547) (lf 1892547)) (lf 3285391)) (node (node (lf 118757524668552) (lf 7516717102) (lf 118757524668552) (lf 118757524668552)) (node (lf 15503794375) (lf 8707718963693170966540) (lf 15503794375) (lf 15503794375)) (lf 15906726091) (lf 3391803)) (node (node (lf 90068884532267569981440010) (lf 17046683712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 61028331806735) (lf 8707628904894762926116) (lf 61028331806735) (lf 61028331806735)) (lf 66528306044981) (lf 3277173))) (node (node (node (lf 10268778631) (lf 810731500105793560) (lf 10268778631) (lf 10268778631)) (node (lf 31339772698647) (lf 1071972721200316458) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007699) (lf 104457765879864) (lf 1007699) (lf 1007699)) (lf 141304224719085)) (node (node (lf 12013756563) (lf 1144027563506122780) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 8781587002582412951560) (lf 34638576148527) (lf 34638576148527)) (lf 7852564549) (lf 3162383)) (node (node (lf 86441664369572064459407374) (lf 954862082686713908) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595147973) (lf 8707601871202370748430) (lf 128106595147973) (lf 128106595147973)) (lf 139104127639757) (lf 3342661)) (node (node (lf 1351112876378849292) (lf 136353267253326) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 44535523156041) (lf 1098968476816998436) (lf 44535523156041) (lf 44535523156041)) (lf 136905641205941) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (node (lf 133602945179827) (lf 1004417075240370184) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311307415701) (lf 882796790993616934) (lf 119311307415701) (lf 119311307415701)) (lf 17114783975)) (node (node (lf 13624254603) (lf 10201464856) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136281) (lf 1153037516237963332) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241820749) (lf 1071961172301299772) (lf 6241820749) (lf 6241820749)) (lf 140204578824383)) (node (node (lf 954846693886673028) (lf 1116979577060016158) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 70922862567481) (lf 8781388846397831544844) (lf 70922862567481) (lf 70922862567481)) (lf 15638257831) (lf 3260709)) (node (node (lf 1466531) (lf 136351656640566) (lf 1466531) (lf 1466531)) (node (lf 15772246155) (lf 9002749779680795328532) (lf 15772246155) (lf 15772246155)) (lf 139654017663182) (lf 3359063))) (node (node (node (lf 9463472261) (lf 1597504) (lf 9463472261) (lf 9463472261)) (node (lf 29140480991253) (lf 1062965519932293132) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 1044928579018129450) (lf 1777863) (lf 1777863)) (lf 141303956185305)) (node (node (lf 43433863536647) (lf 139646432821276) (lf 43433863536647) (lf 43433863536647)) (node (lf 35738222026781) (lf 7231862342004387381256) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 1071986461069115452) (lf 843877) (lf 843877)) (lf 70926889525313)) (node (node (lf 12282159239) (lf 139648580960286) (lf 12282159239) (lf 12282159239)) (node (lf 117111478853765) (lf 1044912086343680012) (lf 117111478853765) (lf 117111478853765)) (lf 136904835915977) (lf 3375413)) (node (node (lf 1035927981061849222) (lf 112157702848576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960662733) (lf 1062930883168141332) (lf 130306960662733) (lf 130306960662733)) (lf 8255348851) (lf 3195245))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573477) (lf 950373881725190182) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901705) (lf 97860561862706) (lf 8120901705) (lf 8120901705)) (lf 17114816755)) (node (node (lf 1155209) (lf 524316) (lf 1155209) (lf 1155209)) (node (lf 8389107741) (lf 882780298319200264) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 9445804950002544263272) (lf 1925283) (lf 1925283)) (lf 3449251)) (node (node (lf 3959676955) (lf 13825065006) (lf 3959676955) (lf 3959676955)) (node (lf 15503777927) (lf 8707800028486463782924) (lf 15503777927) (lf 15503777927)) (lf 16040943787) (lf 3350935)) (node (node (lf 128654337392778) (lf 112163608428616) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644900102929432590) (lf 801730897652367396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 112434676557187077582389300) (lf 3408249))) (node (node (node (lf 110511187370119) (lf 819738699360550936) (lf 110511187370119) (lf 110511187370119)) (node (lf 93694038668630720082395158) (lf 122608297689144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 129749620326456) (lf 1827037) (lf 1827037)) (lf 9445872513900345131228)) (node (node (lf 46731190542357) (lf 16912449564) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216705583) (lf 9445795890026731372552) (lf 69823216705583) (lf 69823216705583)) (lf 16443580645) (lf 3424531)) (node (node (lf 999903581552459926) (lf 9150485879449511854132) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128106595131529) (lf 8707628892800135020558) (lf 128106595131529) (lf 128106595131529)) (lf 130307833233612) (lf 3457353)) (node (node (lf 25841409253391) (lf 139652204838996) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858317001) (lf 8560226089090658467876) (lf 114912858317001) (lf 114912858317001)) (lf 139104664330421) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 10200834072) (lf 155655) (lf 155655)) (node (lf 61026049777679) (lf 139654620758136) (lf 61026049777679) (lf 61026049777679)) (node (lf 696403) (lf 8707908128071660404772) (lf 696403) (lf 696403)) (lf 9298262528114529304756)) (node (node (lf 10268778629) (lf 1116976278525132824) (lf 10268778629) (lf 10268778629)) (node (lf 100617327796375) (lf 129757338239036) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 1044949469739221048) (lf 1827027) (lf 1827027)) (lf 1153060609204256988)) (node (node (lf 83418980840614172431630340) (lf 86865713938462) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 69823216607263) (lf 666609714691473420) (lf 69823216607263) (lf 69823216607263)) (lf 15906676901) (lf 3326229)) (node (node (lf 4362330141) (lf 138550545711156) (lf 4362330141) (lf 4362330141)) (node (lf 8560262142083443769480) (lf 882783596854083598) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 69826572574767) (lf 3408207))) (node (node (node (lf 1089541) (lf 1335342) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 950349690724188172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 1098969576328626214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 70926621122617)) (node (node (lf 13624500363) (lf 900806791724777500) (lf 13624500363) (lf 13624500363)) (node (lf 11511056563710617616408) (lf 7231754255613330292744) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8389369885) (lf 1071964470836232252) (lf 8389369885) (lf 8389369885)) (lf 9445881518900173848766)) (node (node (lf 3691175955) (lf 1134993975837982750) (lf 3691175955) (lf 3691175955)) (node (lf 1630403) (lf 765688906225369100) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 3227943)) (node (node (lf 15369412773) (lf 13422362682) (lf 15369412773) (lf 15369412773)) (node (lf 59928820162573) (lf 8781397857995132813332) (lf 59928820162573) (lf 59928820162573)) (lf 70926084202601) (lf 3318163))) (node (node (node (lf 11074117765) (lf 13691543628) (lf 11074117765) (lf 11074117765)) (node (lf 64325524332597) (lf 950349691261059092) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728663) (lf 8707718980185845383210) (lf 1728663) (lf 1728663)) (lf 1153058410315186392)) (node (node (lf 10671480971) (lf 100059450884124) (lf 10671480971) (lf 10671480971)) (node (lf 4094124061) (lf 7674593206973476683784) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 8560226106682844512324) (lf 1892581) (lf 1892581)) (lf 17249042680)) (node (node (lf 3825410057) (lf 100059853537326) (lf 3825410057) (lf 3825410057)) (node (lf 8412634141899923931268) (lf 882782497342455820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712016073) (lf 3424567)) (node (node (lf 1351817) (lf 1135020364117164096) (lf 1351817) (lf 1351817)) (node (lf 8707854109071898132676) (lf 747687702123823140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846315699) (lf 3408241))) (node (node (node (lf 1122313) (lf 927825091356753944) (lf 1122313) (lf 1122313)) (node (lf 134152566751380) (lf 122606955495466) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711885001) (lf 1062947375842558002) (lf 16711885001) (lf 16711885001)) (lf 114852675792889672658419772)) (node (node (lf 3422724115) (lf 13422362652) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956091) (lf 1098953083654209544) (lf 69823350956091) (lf 69823350956091)) (lf 7315726437) (lf 3260681)) (node (node (lf 1946329101) (lf 17046683694) (lf 1946329101) (lf 1946329101)) (node (lf 44535120437257) (lf 8781713105571002810380) (lf 44535120437257) (lf 44535120437257)) (lf 62129722712141) (lf 3522881)) (node (node (lf 4093992973) (lf 1117002666804641864) (lf 4093992973) (lf 4093992973)) (node (lf 131405532684431) (lf 1098968476816965668) (lf 131405532684431) (lf 131405532684431)) (lf 136905641320629) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 107212585173016) (lf 1204357) (lf 1204357)) (node (lf 32439284441139) (lf 950352988990685192) (lf 32439284441139) (lf 32439284441139)) (node (lf 1990867) (lf 9003074047650059616292) (lf 1990867) (lf 1990867)) (lf 8523800631)) (node (node (lf 13490135177) (lf 83570400428056) (lf 13490135177) (lf 13490135177)) (node (lf 1107989974220062870) (lf 140752454680636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056403) (lf 1099008059235991608) (lf 2056403) (lf 2056403)) (lf 115457138711704186097745982)) (node (node (lf 117108257235091) (lf 819741997492781086) (lf 117108257235091) (lf 117108257235091)) (node (lf 139650796011678) (lf 738667308461096972) (lf 139650796011678) (lf 139650796011678)) (lf 1892455) (lf 3522845)) (node (node (lf 303139) (lf 12214337590) (lf 303139) (lf 303139)) (node (lf 7181279307) (lf 1071934784022216718) (lf 7181279307) (lf 7181279307)) (lf 110620845065368920025317422) (lf 3539279))) (node (node (node (lf 4630585349) (lf 12215148598) (lf 4630585349) (lf 4630585349)) (node (lf 33538930286643) (lf 116007872430092) (lf 33538930286643) (lf 33538930286643)) (node (lf 729111) (lf 1044928579018096682) (lf 729111) (lf 729111)) (lf 113643749955258445950943288)) (node (node (lf 5167620109) (lf 98959536537628) (lf 5167620109) (lf 5167620109)) (node (lf 33539064487979) (lf 7674485120582419595272) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297895628) (lf 1071971067906097212) (lf 138553297895628) (lf 138553297895628)) (lf 70927023841393)) (node (node (lf 10671562903) (lf 113260301500446) (lf 10671562903) (lf 10671562903)) (node (lf 97926681079912863791333380) (lf 8560054939110678544396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454227529) (lf 3375405)) (node (node (lf 56628540203047) (lf 16912449594) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947084) (lf 801722101559345172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722695761) (lf 3309923))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (node (lf 33538661720085) (lf 116009483075620) (lf 33538661720085) (lf 33538661720085)) (node (lf 1630359) (lf 8707800044979138199594) (lf 1630359) (lf 1630359)) (lf 8389615675)) (node (node (lf 13892837519) (lf 1116992771199516700) (lf 13892837519) (lf 13892837519)) (node (lf 35738221977629) (lf 7674611221371986198536) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 9445777908613570691140) (lf 1876131) (lf 1876131)) (lf 3219847)) (node (node (lf 118757524684948) (lf 139646432919598) (lf 118757524684948) (lf 118757524684948)) (node (lf 5302198343) (lf 1071933684510588940) (lf 5302198343) (lf 5302198343)) (lf 7449960491) (lf 3211577)) (node (node (lf 3959808043) (lf 917568) (lf 3959808043) (lf 3959808043)) (node (lf 8707854107422429315212) (lf 7010528450110397169700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727597867093) (lf 3506545))) (node (node (node (lf 9740205143286557491204) (lf 83567179055128) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1499191) (lf 1004417077522071594) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 8707800049377184710706) (lf 761931) (lf 761931)) (lf 141304224768245)) (node (node (lf 12013707411) (lf 13825064988) (lf 12013707411) (lf 12013707411)) (node (lf 35738356146207) (lf 8781532959386884407304) (lf 35738356146207) (lf 35738356146207)) (lf 7852630117) (lf 3244301)) (node (node (lf 85837127663780156267462668) (lf 98960341942324) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99135754527527676485877828) (lf 6125057700878335901710) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7584194637) (lf 3227973)) (node (node (lf 7315365925) (lf 138552156323916) (lf 7315365925) (lf 7315365925)) (node (lf 8781650092566125265038) (lf 1044925280483246116) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104933028053) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 1597468) (lf 1335431) (lf 1335431)) (node (lf 92487031319406406334308386) (lf 936823494854443016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762974726248130400632900) (lf 801731997163995174) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130743)) (node (node (lf 2885804043) (lf 112160387203096) (lf 2885804043) (lf 2885804043)) (node (lf 66524279136309) (lf 950373883738456132) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056347) (lf 936853181466918972) (lf 2056347) (lf 2056347)) (lf 141304358953151)) (node (node (lf 117110136316053) (lf 86865714036766) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592317) (lf 7674584201973245181964) (lf 4362592317) (lf 4362592317)) (lf 16040927463) (lf 3277089)) (node (node (lf 1351843) (lf 9150512902146787754038) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 738671706507608084) (lf 13758980235) (lf 13758980235)) (lf 1144045712696983758) (lf 3473749))) (node (node (node (lf 2483200005) (lf 524323) (lf 2483200005) (lf 2483200005)) (node (lf 33538661834789) (lf 950367282910494732) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038938879508502) (lf 855777391849996330) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141303956300009)) (node (node (lf 112159649513604) (lf 113254932529180) (lf 112159649513604) (lf 112159649513604)) (node (lf 94905178124558541550600218) (lf 8707529810309797806088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 1071984262045827132) (lf 1827023) (lf 1827023)) (lf 70927023743041)) (node (node (lf 12282159251) (lf 10604118046) (lf 12282159251) (lf 12282159251)) (node (lf 125907840344261) (lf 801717703512834060) (lf 125907840344261) (lf 125907840344261)) (lf 13282196222757368004680) (lf 3522863)) (node (node (lf 10847144912192639614982) (lf 109958679560256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871693) (lf 1098959680723943444) (lf 130305886871693) (lf 130305886871693)) (lf 13577380161132323242064) (lf 3260777))) (node (node (node (lf 2617319431) (lf 16644333688) (lf 2617319431) (lf 2617319431)) (node (lf 93089501971846011145191444) (lf 1062965521542905892) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973385289) (lf 9445777894319919530026) (lf 5973385289) (lf 5973385289)) (lf 17114833147)) (node (node (lf 14026924173) (lf 138546787074076) (lf 14026924173) (lf 14026924173)) (node (lf 68723839311901) (lf 74770817679368) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 9445777915210640457808) (lf 1892515) (lf 1892515)) (lf 3293443)) (node (node (lf 1269787) (lf 139646432968750) (lf 1269787) (lf 1269787)) (node (lf 13490512007) (lf 7674728317161321299980) (lf 13490512007) (lf 13490512007)) (lf 15906726059) (lf 3440955)) (node (node (lf 11476942986) (lf 136347495825472) (lf 11476942986) (lf 11476942986)) (node (lf 100949364644900102929465414) (lf 8781415881189735350308) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 66528305913909) (lf 3309941))) (node (node (node (lf 1122439) (lf 98966247473176) (lf 1122439) (lf 1122439)) (node (lf 65424767508519) (lf 1098994318964588586) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007691) (lf 107756703416376) (lf 1007691) (lf 1007691)) (lf 141304224719069)) (node (node (lf 7748434236364146507923) (lf 14227767324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148511) (lf 9002947931467330224136) (lf 34638576148511) (lf 34638576148511)) (lf 7852564517) (lf 3244303)) (node (node (lf 105014032031895) (lf 12080119860) (lf 105014032031895) (lf 105014032031895)) (node (lf 110514274869385) (lf 8781388847497343172622) (lf 110514274869385) (lf 110514274869385)) (lf 139104127590605) (lf 3375433)) (node (node (lf 1351139265865924620) (lf 139651802185806) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 62127843434573) (lf 1153011673150750756) (lf 62127843434573) (lf 62127843434573)) (lf 136905641074869) (lf 3539325)))) (node (node (node (node (lf 1597579) (lf 13087522846) (lf 1597579) (lf 1597579)) (node (lf 133602810945683) (lf 1044951121154342920) (lf 133602810945683) (lf 133602810945683)) (node (lf 134705007206549) (lf 936839987327369254) (lf 134705007206549) (lf 134705007206549)) (lf 17114783927)) (node (node (lf 10403045515) (lf 136349643374616) (lf 10403045515) (lf 10403045515)) (node (lf 35737953542169) (lf 1044951125986181200) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369941) (lf 1153025966801928252) (lf 8389369941) (lf 8389369941)) (lf 140204310388927)) (node (node (lf 954862087250813074) (lf 1144001175226892318) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8657575993) (lf 9445471633052583362572) (lf 8657575993) (lf 8657575993)) (lf 16577847527) (lf 3309861)) (node (node (lf 1351717) (lf 138550679928886) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 747678906030800916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139654017630414) (lf 3424599))) (node (node (node (lf 10000343173) (lf 13087146048) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412517) (lf 1071972719187050508) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 1062942977796046890) (lf 2023641) (lf 2023641)) (lf 9445854497302812360920)) (node (node (lf 43433863667727) (lf 98959939239964) (lf 43433863667727) (lf 43433863667727)) (node (lf 68723839311931) (lf 7674584199774221926408) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 1099008059235991612) (lf 942183) (lf 942183)) (lf 70926621089857)) (node (node (lf 1253401) (lf 9298275992726942973982) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 1062926485121597452) (lf 125908377247941) (lf 125908377247941)) (lf 16712016103) (lf 3391797)) (node (node (lf 1368229) (lf 1117004865827602496) (lf 1368229) (lf 1368229)) (node (lf 130306155323533) (lf 1098959680723976212) (lf 130306155323533) (lf 130306155323533)) (lf 7852679219) (lf 3162479))) (node (node (node (lf 13355835527) (lf 17046986878) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573461) (lf 950357389318963242) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901657) (lf 1098976173398360114) (lf 8120901657) (lf 8120901657)) (lf 17114816747)) (node (node (lf 1712269) (lf 136347495432220) (lf 1712269) (lf 1712269)) (node (lf 1564735) (lf 936823494652952584) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 9445831971600308535400) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 3959644179) (lf 14227767342) (lf 3959644179) (lf 3959644179)) (node (lf 8486430125394151096454) (lf 9445669791436188024844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846250155) (lf 3375425)) (node (node (lf 128654337392778) (lf 113263120072776) (lf 128654337392778) (lf 128654337392778)) (node (lf 131405666967695) (lf 9002812838871671652388) (lf 131405666967695) (lf 131405666967695)) (lf 112434528969722038816768052) (lf 3424633))) (node (node (node (lf 13490004103) (lf 100065759117336) (lf 13490004103) (lf 13490004103)) (node (lf 93696104730989123407855654) (lf 122608297689148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 130849266171960) (lf 1810643) (lf 1810643)) (lf 1153060609606975724)) (node (node (lf 46732801155093) (lf 17046683676) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705567) (lf 6051171644292049518604) (lf 69823216705567) (lf 69823216705567)) (lf 15638241477) (lf 3490067)) (node (node (lf 999903581552459918) (lf 113261777895476) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8560262142083443769540) (lf 8781415869095107444750) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 138554371817676) (lf 3391821)) (node (node (lf 61026049810471) (lf 16643981424) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448525) (lf 8707800041680603316260) (lf 14027448525) (lf 14027448525)) (lf 9298276040563618513108) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p22082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b36077825f1a1d1b2e23385470c891b2605081da8d0f1e9c3b9467f84ee1c62331c0b70c930edc1e284988c830d541c345e381de011408d45e18136077a2eec357004916f607785bb833a08a22c8c46108a51606320843f0c9115ce2a8857a8ac31fac3764529895a1a02277c6c90011085e0c88271042d0d2e19283c30695130e19184f5082a0cca260c461084d0f661e083b509310e263f4873886d319fc241868686c70c941a5431d80c6114a157c323066617843b887c10fa90aa60cb8d0a84ef1fa439142758da61c9a139c4c50db61ec210ac7c10e2d017e193805f07ce14841af41d58aa6155424c41078aa21662048c1970a16170c0d4800f044d001e0cb8ad909de2ad4003822d1a19001e0df810715e62b7c00381e9159d001e0038af7020e2b7c2858ac7032213bc55a8ad9032e07540d481c904ba2bc456a80e704e2075c04880a101362abc554805900620e2439286cf0d9a1cec00484c304310756579804703e62aa2083cadf032e0274567800715ee065c28581e71552011c0d4825d15aa0abc563819115b209c42778ab501ce085439d86cf0e4a07245788513020e1602085c7390fd21d3204ec55703b1001e5638007013a0724578409d95be0644289809d0cc2198c57985070af6152c2a8855715ea2b3c0ff8107155e025c68487250d9e1cb416481d4820f03540f38aa8813b2b64289862909d213bc55a81070a6e0d8415485e30fa21b2c3918ad90c5213a42778ab50a26041c29b83610552178c3eb86d90e0a1f5436a87710a6609dc13a82730b9602740b6810b15d905b6192804f0a1a0d1a085c4ef156a0d8415484e91436285c191832b00720da41b18333086e1e7c36e87890ffe042c2b78af282171efc3d5851309d2064450d85070afa152c2a88557098a2bd45678acd0b7a169c684868d0b220e341ec409d89de2ad41d0809d15da0c8c01c8332813b2b7c56c827315d613bc55a8a19064a013c28683490952109c231831d15e60f0c554803102da0274085431d8b5a168457c8af5062b1a6436242a98826105457681b3864a013c2868348820f2b6431484e9115e2b542778ab5032e1ed436787bd0fa6178c2ee8413082a13042dd8aed064a013c286834b07422b7c0838af30ae607cc0f485a115522b3c57a809b0b3d041e56f826f07862aa40f3822b159e006c0ef4007958e13bc55a8ad903922bc427486290a26001c209841515da0c94027850d06920d8429b87b70daa1d442b04007958e0724578851315b218a427488af15aa172c0c884ef156a065c50c8b1515da0c94027850d03522b7c68885330a6e0d841a483470952109c21e843f08c606cc154874d0e9e1b2c36787230e060e240008007020d06ce56f8325158e2bc42898ad90c5213a42e58191143a0c7418a86c70d8a2bac33086950d32178c3428af50a521f441da8ce70d960fa410e8723132e16240d94d118c5213a40c887b30f6a1edc36586cf0daa1c8c38187d30ea20e242f182a90002001c16b8108962b13bc55a803906560c8c0e48af10a262b6431484e903222c543658723036615843a787510d9e1b543b687d30f6e0cc42f18d110a6515862b08ad89a231984688856d15e5344e23184289a23141c2bd85510aae2b3258ac32309d21dac3d987d1066614cc2f183a10ad619842bf8af2820f027408349418aae15f2457cad904e206442df84ef156a039c10c87390d961d340e48af10c52158604e82aa89df2b640cb804b09de2bcc28381a9037e0724116825b04c22b1c5788adf15aa2bdc0c8851304e213a42df85610cc215ec2a8855715ea2b3c0ff82af0366085c392876f8fd61cea277c76f045a096c1308adf15aa2bdc33184ef0ac316fc0ca856115b11dbe3b78aa900962b640cb81a90996140428581bf15e22bdc5638b15159e22bc11a8ad501de2af4090811b026611940a948af8a260354557809703fa016468488af12821c9c0c386d30dee030258ac197162a1dbc554809b03b51dbe0f98ade8ac306fc0e48ac715e209c431485dd0fa21b2c39187390712001c10c43d18026076a1e5c3d109020f2a0eec6ef0fb21dba053c561014e0772687c5c304513436119824d15aa2bdc685c50b0b8608a400781a88b033424557457f8afe13242c04d09832601640fe81b49a0f13fc2a44d058a0a19f218ecadf15f20c7456c4d0380ae144c0da49e78b660db44f34d01887610e404f80a3093133b605081df8aae077a577c7df0fc21d8a3bec7cd0ef92b3656681ff15ea0d945774acd959e0d94566437b896e33b21bac37b06ea114a67fc55d0b3533f62af81da99f733a40c18cf982c6009267bc35506ae06f21c4c513036d0e0e1c4843d0705156e2ad8559093133d623481528a771fc43c945398a7612f429c4cf382c602a2678c39b07e11e360cb819903991b7e36f878c99df12dc1a9839307fa0faa676c35307dd167e2ae81de8b3b167c268859c99d711ac0a9415582b60b0c15a414b82aa11040a54ce9826a05840c14ce78aea15dc2724ce585a60aec4694ce385260b84140c20f0501338610782b904b1264622f829d0c6125b62d485a5196921e643c896d13220a544bc487991222204149887892db0a7c14c896c813b2ad40a18ad88133026404e8498962b1374264804b03512af60778226954f2af4019802d154d2af658a80291579) (ReplayFast.packedGroup 6 0x1e862ad859a8daf1b5c3d04d598ca21a326abc4a70c9e0b2c3344cfb813602da557caaf0c591c06277870099c3013c28681a8955f10cc1b747fb8cae1a823f8c38d07ad1fae2a383870fd3113432247e1809a0d1a3efc39307d50c0e2c383030d210ece1d984988fb3151c1c147d3834e06941b147cd8c2e19123e1c03f008610923e0c13d00b6114a19fc33f14391eee09b80248f5f12c455747ad88ca355a3d5c5510af90abe27a82ae8f5312ec67d46658d6619923b4c29319c11a3e1298d58813b066404e43d18336027210cc19b07a106c60c881b0832b065410c41b5832206d2197c323065d0cc6191833086670c8c199441b880e106a20bc407082d1a36259868c82eb12d40ba468b89661a3a1eec4b30d150f6e25883dc87af12c41eb41a389620f6a0c7c18f03451d6e3b4875a88f71ea423d44378f5210da37dc7a90df51c363d4870c80131f6400446e58fb21b9237fc7eb0dfd1e9e3f587d28edb1fac3b6471b8fd61c6a3c0c7cd0f0103a63f080e88f4b1f843ef46d18fe21b423bfc7f10efd1cfe3f8873e8e631fc439846fd8ff61bf23a9c7fb0ea51cd63fd87348ebb1d743e147a38eba1eea3bac75d0ee91be63d386f88dd31e9c37447518f821d42262c7e9098913be3f484ee8deb1fa437a44c58f5613123d0c7af09891bfe3d684c488f71e9423d46fd8f4611ea21bc7a1086d03a637e80e88df71bfc07446d18df603a2004c6d1001135a628981b7832206da3e5c46109521f2a6a2c12f02f91a462598690932318344c8433b89560cea30ec4b90c39265e2358d44898706744cb40398072130a364c19b0d9133b60cd8cec9a1f067468742a984ba0aa2048c25d012133de0cc8cf699fb066c67e4cf1896e33c22cfc19b0b3d06a60cb81a886870c941a14349864a0d222e4c40f0b9103de20880f6837b06640de41d78336075a212c40b084910a62058428873f0ca41cf4345864a0d121a3c325068d0fae25b83ea86bf0c9c1af41d9833607620edc19b03b50fb625b83ec87d312dc1f443ef896e0fba1f8c4b707e11aa625c86a88d4312e435046a589721a9255fc007157d089e0ce8226844706741114225833a089255ec19d1579359e0998cea830312ec0c0417b897605ea0bec4bb02f91a8e25c86a28d4f12e43534d378cae34da2f0c19b0bc1029e0cd80a699d312ec6744d65825a05320c1c4bb0305358e1a98401070d35861c983cc9abf1efc012417f897605fa23ec30908f9357633a83ca8ee7100c1c0433b881617e419d461d8c3a1dca6adc451029d3566126825517c1355e0a78153021e347a3dfc4bb0f7d3556045812f19e91e0e3d487829aa71e643fa47798ef20dba6a8c0c701960092693c60b0d5a193425382db0ba2349c3344d4f822e348a577caef0641353639d83209a97196c32c84e49a930ffc1e34d47890a125c342477b8fc21dea387c7690e1d1fe631987db0ff612cc3fc868c8f13194425982f90c1e1a323aac7890ea9351630b86469a87194417c8d14955f16d41eb8565155d2bae25d835308022baa6a0c60d0c65344e2328d128e2f12ec18487169a7f02d40124419880e10621b8c34f06e12be62318af89437286c1b44d3d8d82184c32146d780121e9c36b4d138bfa344a213c40b0956109a69dc3811a73113c0a647998f521e623c2c7fb0f09077e0cd81de95f3102c57c4ac7880e116408185d70942106a3e5c40b158d1c9e20587268cfb1f343e54423895a19f219dc33b084534de25c86c10c261a8a260c40b095617f42604af98bde2be2689c40b0956344a69ac12f097605ec0a9814f018e043468f47378ed21cda699c4ad0d09349e31887ef9a4e1fba698c79f0ec134be69086309a5b046408880249a5712ac3424d2987261262332c49f0cc9349e3f887dc8ccb1934305840708b2173c3324d258c9e174416286689a4704cc232814e8fa3101c2e7841a88fb121423e87d08f27022c67a466588361e4c3cc87f10f521f743fe87f50c5a1a2c2d086649a4314ec3ee4d1f810201d40124d1d8bae18c23a2c2b50e8a346e3f887548e871fec3a1479d8ff61e7421b46198c321874272442788ca109a3b3c7690ecd3466400878b8f9a1e2a68bc5fd09561a02140c60d052e0a0268ac20f02a9344e08b84269a23117429886329a1b02640124d0b8cb21a0258ac6170c852be625584268e8f1f843a34af78c2a1844272473b8e761fe257ac65f0cba1392578c0450236006c05b4aed8816344a575c0cf07d52b5620584a9084d2b362058426958f0cd42114ab587fe0e4c1e44aaf87160f3a50ec40b0845286e2568a178aa21c0a4cbc0ef044522be32782bf0cd11f5e1078c608fab11ac0a747d1827605f23b8c46b0ee11efe0b180c702f51d2e3b4874a8f7b1fec3fc47b78966183c176868c8f630d4c1c3479f8fe21fba3bcc7930fe21de23cac7e10f291e263f887fc8ee7145c35047718266053a2f6c5e50bda139238ac7a90e291c2e3f8870a8e771fec3af47398266187c145472d8bee118c321472789520cd4212472380da149e39187e90dc11496293852508a51c662ae85988e2f187c351422989b2137407a82288e0b011405b470389f615f2376c5230b311b76052849887a3148c2ae83d103791b6e23586d98c261912366c19d0d991b5628486008457067411546d38b8616f2367c5170b31)) (q (ReplayFast.packedGroup 6 0xc5e18b84b912ad3a2618b89549d0f12dc25c859c952b399454a4e8584062a52549ce751cca242c0ec8a3514fe155c0f98a929d0702840eb4e81830e207a681c1911a0529f600880b6862f12ec25c8311062e242c53f4317862e0c6c53e4e7f889610ec6d64e758136075a738c187127921b60c5886c9cdf1c7c37480689cdb01b4374871e934b13442be495d830a2232494ce711251242e25c84bb121625747378e7492bb2574485ce6d1215257625c84bb1cea245c18389a4929f16144ae430585e60c144a3490b897212ec485894f05e62412485c4b909760b94173890a9cfb01540344e7b84ee399a33fc67f1ccd39e617982ed05ce243a73bc30505f2245a73ac4b90976252c48382ff12ad39ce02b8e5e9ce30bdc4d24e6f85f60bf44944a098d6e1af45044e6d897212ec17882ef05c6247a735c057036d39a628885349ccf01641038e5e9ccb12e425d83109cc712dc4ae4e61828e01a272fc5150369397602c85130369396e050859e9cb314d472bc7a30e553956235864684ff09141248bf484fb09fc21a827c83bb00d419781dd0161018e031805d07d50f7e2a8852307be166a729c06d1ca31dd4375428988a21a843518523051206f2727c3f707f22772726c5510af1392e23184ab0bde2872068c0d119e536562568d948437119c10d4e4989f6140c31f4e4781da027c0124d938ca2364a040c465010204540a645438a86191210bc5bf042d0df602184ff06fa0d1a722c5570a0e15f2721c047016d2f2625584ad06c52c96282850906d115762ae8dde961b2c345e48c2b03da2c925e4c1e103c62cda586cbc917ba079c5864e319c6239065f681e3169138c60f381e1162d31be61d8b2d03da2f42631c26d01de08aa5eacbd518c62ca40f28b1098c707ac7184bd5969a2fc40f18c3e96372c6c0f381ed17a92c6e59881e116352ce66318b3903e631ba71fc1eb195938f606a80df07d52d5671e8e3f188e079c5aa4e3f83d207cc5954e3d993630dc0f58b449c77216c29888448033005c00c86189c73214c42283f9109538de5a98e3583c63112719c1cf186d38c60f88bcc9a0b12ac2fc8d051439262e4c581cf129138a671489429c5f26144d6820f133938b62ae81d89c57006c0904e29839e25c2713c0cf0b35389625280af02dd36d62918db48273113c09a81391c4a0faa6acc60b1ab1389606880249b07360c29a4e238096013c2124e2189aa136c2cd4e1f8992166a239c47307ad387623b83d69c33287470c8acc9c372b3450e80ef1c33013408d4e1799d2385c0c187a9092a0d6c1f54e17889e04e41f58e1587360092393c4610e4d384e26885489c23011402484249c1f1e943194d518e92354467cc749030205fc09c8cf89c1b020c03b80249c17011c5454e098c9e19a2703c493078d3816220844f0709380e20183829bd30d6c6b6c0cd07d51d2e3c4874b1bd11d260b0813502f91d160b08d6c82bb0574162864f0e891c5617b81291bea05743a4871502e91fbe31887ef0cd9380629a8dff80da350e37487b88eab350c3aa87889bfb058424c41a3871a068a352c4930d4935e609c8d788e8b083c17b87451be910de21b86329bf7193c2b5866a9beb04a46fa4df989b215f26fbc20f05ee0b146304df585ee0a0223dc47b0fe91d0632f86a884b3106c3a082589be7012c6f8c50b035137be02683629bdb116422f889a8a33146c28c84529bcb13f46f24a8b8a0e06a253dc0cf02f50c4e25d84b9062529e62eb849d1a5d29661968418949b29345458a51047e29e2526ca5914f609445264a59847608dc52c474b8e96200a6f5c4590b9e127c69747418f321d026f4c2f90501048e047813319e9047e091800f023d379e2c386909bcb13ec1b44de38ca20bf43464de18f4a26426efc09b03b5377619484989bb7150c2c04dd98a2e2bd26c9c2fd1b25375e02381a88a8b15042a284e49bab154427243378a8a0cdc1bf4dd38b2a164c2724dd18a0a0d1a690c35f08a51f96690862c886f10dc3f247f78a120d0a3adc75b0fed373e1cb83ce8b8317043004dcd852e18c26e5c44d070d37261a983e89b8f04cc0a94dc58f7e1eb26e1c477075d3706045814a9b7f18442e44dbd80920d126ddc509069136e606680249b6f0d2428283cc9b6b01740de4db38112052a6d8c6c10cae36be30986a09b5b02240a94d39887a34e26d5c54309c936a628683629b4f11440a94da5825e054a6d1c32b0b9628726d0c44d07e1367e184817c9a5f34bc20d4d1980920d1a1eec3d71a320f726cec13b0c3e0c241454d9b89260f3a6ccc61f06121aa26cbc01502351c4e3c587129b2b352c24c4d938b0e1a2a6c8c4350c61363e1c28d8d889a191a6c5cce7072a0f1a10ec61b043a17226c4c33d0701349e22f82a31a4d0f96326860b07b904de00d811a81ef04dc07b439f8ab60f941cf4d41853a35026c3c35307d536166a586809b071bfc3da4d818882060a6bfc5030af51eee09e87ba9abb1f2c19a8d5c9afb023423385471ac50eae1968419075635ee3c0879695b7050456d4779893a0cb43bc84188f9f0f5c2da86df8dbe1f3a6bcc135004935de24a83f09aeb0c340c047e988ce151c10dc7e9070903de10d80f69ae714241a34d718172038a6b7c39307d118262c483da8c07182426586029adb04d407b479d8f3a1e426b5c5230379) (q (ReplayFast.packedGroup 6 0x270a775c5cf139e105c757c12313691fce770879512ba21922b4cee10f2a3bac4468edd137625dc23282db0ba2273c2b487ed0fe61e143d28dad131e0a5c3178eaf1386068c4a94eed9aca0092775cedd00e22572774c3f91dcf0d3c05f85891da13b96022811c9dc714142bd4ee1830a3b7222fc45f053a183421b4edd8f2a23723efc3ff0fbd3b2e268857a89bb13742bd4609869e1822763c2c90cd53af62018335079137ae1fd8ebc8f2b3b1c236ced70f2a061c466860d053611b447b8deb1a9f03e46d948af857e234a236c07108d91e562368ed71a9e061c6d98ecb11ee1e5424f85cf0fe622bc4694edb805a063a6dbcdb70791021e0438ed98226052a767c3ff0cd93b2e07c8c9311ed251617789449d230e4c1ff83cc9c07113c0a947c3867a1f0c7088e2300a1324e24f8e908b730cd40458e0288db3b2c0c3846d11f911d61fc85b888db0a8423685d10c461b1c23a446d9d9e061c4758ed91dae119416885d10542061c25a88cd11f21834175812908da2bbc3178d110a563b6a236c4a905420fcc1ff840311de11b447344758c06324a236c45d0a620d3c31a84370fe611d423686689db33b6476e4edf95de18ba76ec6230c060b442e882a119013b6e473833501160e0a76cced51daf06240c388689dab11946d645c18926120c3e583350b82140c1e34ed3859e235a768c5b90dbe0f6a6c8c42f1b213b3e76581870542234c47e82e5057e193c2518ecd9a6219a236ac4250daa2b32765c187118518d6298845d0f4a18d42198d10882f0fec20b4ec9831221a2763c18711f921ce14d82a1054a21ca666c32d0a62333220bc49d065a14c420b4ec58a0a0d0a20bc45d082d34763a18d1c9a6334c41904ec386a610047214d1d8fb63472760c61d0a912abe13a86ee882f105c3cb853b0efa1f745574ebf898e166a2eec3270bb925a6151829d12d13af624e853114b21de429d84330fba34426d1c5610dc518d63d2877b0c6a368c1b743af8ade0eba75dc61f0d4118c6306829b0c61247e27d854885e70bcc48f4eb99a06015c3914e8784da140c7434eb19d62009275bc5f915993ad6200837a9d6714c41fd85b883470fdc05f81a29d631eec0dc8077019a0d6c032471387ee02fc0ba871303453abe2958531136a100423083530f1702341c346fd8f161e5a218c38d0f0a1bf421887f085ff0bfc4d082f313610bfe17282ff13a9180627086009d5b0bbc172894c9d570bec4a94ea99902093c5f34ea7899e135c2a44ea5899a13542a44ea38a32152271dc4d5064e136c1948e3a9a5f11646974da9809e36a2750cb2506853a7e0258a8a98c7318c1324df9899e13742be4adb86ae0e7a1d8c4cb1bf10eb61d6846f07612ade55b8ada9d3b10fc220828c9d2311643e841b184ee06c22bcc5050aaa15e25dac441087e0a347448e90956f050c0a38ab6887710ec24c4adb95b62ed274dc45908ba278a74cc357070d3a5e0648db89bc337843f94e958cae1a0a749c4b706a60e7a748c1b9004939e66598c5303d2336a6f7c5051bdd37361a9866c9b8718346e649cd839e0ada4c6c7c3029925ee1718589064216e43b2c67d0ec9247e17582e51319245673c8915123d19a616885d10cd1068e2c481a28ccf11c46e145698ba215ac33345678ad2159c37f497592f617442e7897492f725ec2eb89cc96fb2e345ba81e116f93a3e25c840b0956195c04c4d6588ca043c6b24e8d8872111c0a64d5b887e356a745c13100c93a260ce8199051939de222840f0b760a3248ac2e51229390e1c383811c2b13fc1b14d1d88b23472039c7fd1a360ad2038c1171b650006038800100e518be317842d0c6936b60998dac84c709b413185c30455361e2008d869bf70aec1904d9f893a296248ac2e105ce24526a0c4a31bf51de622b877892bb061c4ae430785da39da182c3070609085e11a82168607183c181427f826a05ea126c24d04fd1bee22f8d408813102437d40e9881203a2368c4090da11a3635a868c8843142421042b38c9a0aca144c061051103461cd80d08ccb026c72145c78276367a2e2c5c509b2134c2cd85c70d5112ce25986649be709846f9433b88c20cea346c65105ce182c346459187de0fb41ad8e14873f102c2c843778932028c1cf405b80b60ddc1af4e8784da098c2e185fe9d0b04bc0a987bf1a3d3a0615f8dfa9ccb0fc42024c8f8be20da2607cc0f191e091c1288be4991f31f465f824b17e1303e6478c0f048632fa66fc5cf19bd29fe2018a7e9cc70c9426f84cd08ca109450e81170c0138ee2cc83f09c6338ec4294dab9c0a33d2637ce3118dd2a560e5814a9527067c5ea81ef163529a630f8a6894ff0c94193808b08d20e02537c46b081a0c9c30b8a698266114a531c13b051d1ede27287b710b620f435b88610c2612e441e840d064e29142358453025e28d2522c80d1487062c40b4a359d02205a516c1c90b01284663f827118491ede35f883c8cdb03241cd83ea88f339342bc85530d411086210834885671ac43db42b1856611e4158453f8a7e36aa333c66708e219b24abc56d0b6d0d2e02485050695242e53781e115050c5e4858a93089610ec18b895714ce290c06c80d51422054c5168a63028e05ac4344957862e399453f8a4501aa079c51a4317862e2a4c7328a691d0e3a1218bce87152a398c18b85851d11) (ReplayFast.packedGroup 6 0x3436275836b00023944197498d88ca04544c64c718b86089262fc055181300a40364be789ce144c1b685af0a692ede2758d03172f0cbc3b68724845f08bc5ef8c6b0486317a117c22f17ea08c4640422f845e08dc5f34adb839e0b041078c2a950311ac3214a7f8a4a3482439c87310f1157e2af81d894f303b408d498985e2379a4b4c61f0d512516227817a922b0dac197483b97662edc1288b96905b040c16c8b068fcf34d40b08e848fcb20b42f9c1330c2e3a2219fc5f308c60cfa179c2f31229128e35e84a28af30ed42bc445788ae367a13fc16104fd128e2518e808f7b3b8c1e447af9b421a9a3cac5ef0f95181e12e85c30c0d1de621e8d8c86ff148c38c43558a7a0d541bf474f809606a23a6c5030c0d089e208840f044d1d2e1ac83ea8cd715b4335471588c62b522eac5d50dad1c4e4b48875052e21f2388c4011b990bee17d89888e1f0e5c05446358aee374a2fdc7270bd613942fd87268c0310346ee45678a6216d22a4ca8103c229b2262c3ff08670e4c1f644218c9e15b47634417896e34a21fec34108490eae677854885ff113403242eb9ca60cba0d1c535065e05d63b687b4819b0e4c1fe8dc880330bac4a2801905fe25dc1d589c90bae03344e7853108ba0d840d184ad1b6603e446e815909422b1c0ba87910f2e1e6c29d84330f0a19f438787dd0c5e254c20b84c5009a0d24090842109fe14340778c09046231c2262c4c5156a270a262c3f90b121eba20bc0ab05b205ba1d5c0cd128a0bac4e782ff12ee11946d6898f0c1a0a5c20b8d1085ff251404481a3128a006468980cd095a0bac4e785311b66021c08683ab05fd127616389a085ff20e441e836105fe04c40a9843d12a63ba44e183931ad90eae1ff89c307e63b9c4a943378fce1ff20bac7e5083503361758175066e03344bb898f1392175c22c8dc30fba14ec56388dc866f00646a78403128a29fc234808b05d6068c6c588390756044c19b43ab9b82251219bce7f0f26111c2278131070e0cdc0128541072e02cc6ca833b813e038a17fc025072e02cc6db4175928a006417581a31a9e29fc41c87f280330bac4dd801905d60bfc4bb88dd1392040c56381590f361c3c1a84129888e04c4686401985d626ec00c83ab03460bac4a2833b08ca12ac46e89cf131e05641fd82970c6a1c443e489530c1a117429886330fb61d0c094830102ea0a0c1038eb2882f1f6c3a18df513410eae76a894486a30b64712433b9a2625da00cc2eb0032275417f8977019a263c094874b134103364a282eb1d5d006617f82eb137626d44bb88dd06a2263c30682970032272422c810314f1006617581a3128a0bfc4dd88dd06a2273c4c7812902b2022c4bb8839107a12ac6b2833b0c0200640128e8f13420bdc38a80b901c610046d34019825212e44a983010e26270c0668d8702622b6c1cc801886a3048c4a242ff893a0bac4dd89450346344c4e4835108ba36cc07c8d9f0f221ef44ea82ff1ab226821c7c6510f290d464a2808905d625140d18d13139212744dd89cf07f614c446e835108ba36cc07c8d9f0f2e19f43ae89cf04de26ec32b817106161aa42c1856f0b690d466d989bb1a262724252883b106e1174116813f01f2273c29883fb082e37ac3bc85d30b9a0d44153874d0e9e13142b3838f0755127624e8159128a068c68982eb1a9e022c2348dc71376273c4c78129010e3b0c4e1895306021c4a6d3c9c30e26254a6c5c12d021a05326a7c2eb136934ae07e841a9a3b0fe41eb4a598022008408d494592ba12723fcc099016d1fce2568403011a1f2c19a85e9070615046c585448fdf0e4c6f447e79a360ada2dccea70f1912d62828362893b2374175c18705d510de14d82a510fd0bae76481a30b7223e4298843711860a8424e88cd0c1a0bac68887e70ece13f4190449d91860a846d68465117223dc17785d709fa3b7a21bc5311026205c22e84b51a2636cc043810d11ee03e4203849d119a04a4306829b086e37ac1a6834f11d623bc1ff83930cda36e41f5449d8a62204c40b845d1b5a10f445c87ef1dce23bc75887f3019223ac678849d14b2160c3cb867d1d651fce7678eb08fdf204c40b83f307f223bc3368eb08fa7013421047d1837201923e1c2eb12891d7621f8da68e571d7439547958c161fe2393c21d19ce1a12300c469022a1f0a2e0c19d03320a422dcced70ad216e40c38123119a0a6c2e088f70e4e230c30088eb080633942dc8123119a0a6c2e088f708b21834172846901161e4c2278387064214ac70787628e4f183468e8df48c0333941d081870b8223dc22c8123119a0a6c30681290b720b94045879306421d7c3b187430f4a0a0c31981ab0a5638143e981cc8b83048c466829b0b720b940d18d1311860ae46fa87430ebe0c822dcc18711a515a60c388e689fb0b34461449f8bfa34aa0d1c79513a61fcc3ca81a31dba11642e7849f1342355c3fa87991a9e1f420d1c7950fe627240d187950c4613f476e84a71daa26d422e807112ee263c4e785d105b60a5c306856d0fdd13f62018727022a045c3e585b90ad213f4300456988ca12a42058727066a022c2e0810f070211242ee8099072e3af20d1cee10f2a15a44468edd1376272425385cf08b2273c20b89b5011611a4775898f0c1a052c07c87d10f2214ec3c287dd12a618b40d1852b1ac6)))) (q (q (ReplayFast.packedGroup 6 0x209622d8d2a9047187c5ee425389e2094a3d7c6b713110cce2088332862713e418947278aa23b62356c06714d11a4622d87ae87cb1ab41f246699c760a9219fc4a9067d17ee25685fa8c5f12b43934431896210c230ac6bd12ad0cce2238e76863b1aec334431380760cca030c313037a018418e451d8c2a147472a4601828a01ba2ffc46b0d8d08a6114855a87fb12a41fe40a18336003400f80a119f1165e0a182a68b17162c4ae8ec911b9162e455886d1249138e090802502621eb2152c2a51069136e2c582f10d2113560458384899b119c1c242a5907a0a9440b818b101a061c6aa881e854b28d442d82a50bfe12ac19284d508ca28742e5842501f2344c51a883d099a3a94718882b0b2e0a8477e862f10621f7439f876889ab291441e44cd89b6137c27184d5099a1edc42945ff90a6180471c84050bfe28d4752884b10ba162442283250a62331c411832d1049217651a8e39080a3a9442285311c423352300c601102d20a61e780df078d180615284ad107a17fc51a8ea51096136c26f84e309aa133415e8e311c72214c3db85970972195c3008efb10620a6c4bd88288b2f137c27184cd09b6135442987b7109621842cb86c50b0a33722ffca3510b50a9651a885b09be138c26684db09aa28d441e86c7054a214c3db85ff1d4a38c442e8cdf109d0a964298a3510b6137c27184cd09b613543db8a351d4a3c047318e31101a0a946464f0189be138c26684db09aa1edc51a8ea5080a38e47188cd688bf049422f447b8c9e12c41c6847a939b0b8c4e64e638952398a77fc4651b493bf6206832708ca25e277dc4db09aa166c6f34d9f8612367a77cc3091b1b04ec0c04b0b86121c5c09d8d8c95272a4c585423f845e3be411f81949df308bc12381949a830b2c6a04a4388d636b251ac83d146a290c774880c9b0717dc2328d8282fb12540be4ef7895628725a0cb410c562d8a77ac6170c3e1b12483c24b120d181e28586069de71eb44af4ef1832214541394eef9dde2ecc0a38ab29ddf050c0a08ad69dd70504574417f819e2bac24a817e9dd304bc6fa4ee7895a105a2f5c38707060ce42ee421d8bd608726c1c11708511b7e1a783f50b123acc36f87f09077045c6e6447b88f635022e9c0f9107517362e985cd1b0512ce07e84b29d7f154475f87aa9c47388c6f84a7f863a29fa6fec4111bf9097e2e1825e9dc71d0c6714ee18392099276fc6590a520ec248ac02f1229376620183cc88db184c2368dd90d453b761dc8dd09db71d5c3a3827c8c03007c01181650c011f5e17087d69db313ec2bd4ed780aa0dac0368d430a713b3e0fe80591a12030437c87289aff15446bf4ecb8dc201a2763c145005601ba761c5110a6a1ecc13b81ff1a05395e28985351cae3422380c4651439041638081049d7b1e8c29b4eaf84ee1ee43758e6b0a6e0a740374e598a260dac01784f1176e340c2b78e588713039c1c44ea980ae35a2753c27102153a0625c86c48bbf104c2ef4e7f8a6e350c0374e0f82ea14e26fac08919d5273615d89cc9b1f119c6c74deb8316230a6f3c5c7092e36626eecd7908a51e3e3098d3d0cae36c436085e50c8e1a0c2a8853e8e6f1cdc3c7421d8cb20872695c0fd08311ebe2508d2a8d4b1a943d74dcd8bee1c52624c5471891370e30986ca9b8334b45664db9895612626d3c46b0fcd354e17e8d4f8ffa346c5ef4d2f85be0c8265cc495090a100c19c80b5079131262338386922b13ac48a4acf987a30840fe8b8a954f31241b58ace94d300bc5534235998631140ff8c28821708d4085493f8bae34ba11cc66104711f56096810d0fa924d620785ba926704bc0bd45d18ba224fc2ec89328ba317442eb8934920b136411549038f86241448782e31205241617082e9120925e625c8a688f870b943e14975875207724a5c4c71d95251e4ba89db139617644bc490789ee3b6a17bc94b120e0bdc4a34c93826604bc1854129825a04a25eec55f1c5a1a824b6cbdd12da32ac2d08cac97bb32bc65b85af19792f6e06a817a9077173c6ab8d5319251a3e0b1817a85570aac315862719710aae66286291975094641d868f1d5108fe1288bda847708ec1174195832a08d41258bdc832b2f8411f8c5c82170aac08581949a6b00ac274836b082a0cc40ba853697eb185c145466b894e0b74335403f8ee2359c01f812080e7083c039878897bf056c16389cc97ab193c16489cc9763193c165815b05692ebe38b84970b8d2e566368bf70462320a58dccc117ee1ace0f28c448cff13ec2c0438f85fa0e3a236c6130d4d0e7634c859c81530e742b1849701510e8e4e789d50d5e274a129c3a306ce0cba127cd4f1a5234d435989d4847b19fc0c742398d7611b211bc239047a093c1288237176108e658d823917ea09045ee42398472094c5ef4b1b972a2e6411d8b9c849f08f45d7823f177d08f612a824f047a31aa585cbd5163607cc0f48b0a832b16fc0ca403789ee095401b818e9b4313b40c7438984e20e226cfc13b12d2363624b818280fb11a42ee802500fa0e0268fc7491aa2347c76c4d8b8262032c0bd42af8b7e0aba082c0e7020935b6574836b1951097e12f8abc9ab300ec3b6856f065d0e661cc83f09a9f27444ff86b7140d34d64e78d298d6a1afc50140f38446130c079814c897f03b40b2438984ee0e2473584bf0329) (q (ReplayFast.packedGroup 6 0x1843f28525131d01863a3815d04a20b94168831d059608e432e826f044a1b542358613025e09bc24b8d450cbe123c25c869d00c11b56168831d0cba09bc1128747047224941858df68a4b12e43cc425184a208e424b85248d3706ec14742518cba09bc11282e505a20c743a3823905960944446415d847225dc34d815d0472197424b822504de149234dc15d05ca0b4418e82cb0472125c292820f04a2317414b88908a4b162c2e3898e826f003409b415d8a4a120c32b865d0daa16f4232874705ca0b4418e82390d362744492815d0f8736b44c7469b8596197c24b848f097204bc2e38d450d3a1a6c030c061131e254c1078c691492305a292c7470cae0b94168831d059608e432e8497128e180c3e185c7044a149463547c393a2249400c86b9139d1d1e11c89768c9704bc6c58d5e8a4b083c4c7431d84722682128c29504a10b9611c88dc85a308e432b89d28473195c11c898705ca08e44c4831d0a4a0b4424b8d45025e197c24b869502f61b247148c448a4b08e4461431d8d7a08e44c142e5847221dc11c8dea85a3061c48640618a4a018211cc2e50e8e0b4411c86bb05421f0c63a42398e8e0b9418e82390c96197424b85c7044a23544be88ce8c97197424b85c7044a0b4432f864b0fae22046a2869d12c626b44ce8e2f052634546348a491db5220643c8c5d0316221c10788808faf0b44253864b0fad1f0e34a8c8284730b943a382d10c9608e425387c30faf1aec1508ecc8f870c7411c85d1830e24e211cc31d0e8e23ec11c88aa863b1d1c168865d063a1744469858b0f86053c11287d711991f0e40b88130b161a54515830a8ba30c74469865d092e171c112831d0e8e25f4466431d8f8605c418e85d08f87061c18e891a8f3329bc51545d183163ba4442431d8e8e0b4432e8497063a171c112818b0ba21f5c6a2887e8ba3062c32e84970b8e089416886950ba231b418f8c5c8ba3125c2e3820f1dd221fa18ec7470b16207440f831d029e1a54515431d85a21974112891306161f5a172c4970f86171c172858a81ff03fc43443198d7627fa172c7c305be1d1c172814f063208e40c388d486330b7c3e1814f05ca125c2e38747114a129c24b85c70266187c32e86570c96120c48e831d0fea1e6456389190daa16f414542e5892e1f0c2e3874705a2195c32e848305ca243c2de87710daa180c2e8831919011b5623286d4921f1f0c16f87388f870b7c3e182e30e8e0b4432e82250fae25223e1c7c310f70ba44a647c38f860b7c463890f141e062c43d4a0f892e35120a7c65d08d604cc39c85bd029d1d1e52087470cae1ef24cfc1fd040630923dec18712751d5e3de857e8e8f1d1c32b89ae8e8f290432e84970b8e089432b8a0f0e8e083c4cf4747892e171c32b899f0cbe195c325829305c2345463087570d3a1d1c634827d12ca292610381ff17021b246154a458ea61d7a520c65711f928ae32e865f0a7e265a507c2b91da5262616b82bf117d24d6208893492fb0a4c15f8251841e317211fc23f04a22a82429ce870cea09b23fbc40b088610e425a8ec500860e1a11fc3a5047d18060ba85348357054c3fb4091888e10e40a9406f90a6283c0d58a4b00de37cc524802b037e072452d8a6114e2015c289897d14d60dac30086e104ee06dc13782710122297a4bec0570356292c6f98a490056102c0d98ce106c208b412e86011312297a037c8530356292c2058443088a10e453b8a41037e072452d8a6114e21914274862900de36a40d9838707720eec5328a7303e628aa037ca710a26283c02b81ab1496110c21c8a6b070a00bc1b585370f661ee413b86e9036e01bc14a827112fa096c52f4a4194c2214c5078a49005606ac525840b028a06fc0e48a5b14e2015c28984e90c5234d453581b306c239fa429c1ab038e292a3fbc40b0822047238ec4ed0a2614d2113c517044d06ae0d58a60881b0dac4294227881e103427d8dd48357299418d81ab14b6089c53a81c3141e148c0cc840f081a110c2228439176e154427284fb0a0614145388a770c8a29ac1c2862906d626e2299c5510b35089e11381ab14b6070c0e28a0f14e200b42888da10a661c7c2d486e914da036c52080551cc114ce2768a65044e102c507802d1b421c843d185330a6a18a41b0836d06d629dc5368a6b0fee0ee45224597888e10e406e815286672f6c2c542a7828e20d2113c40f045a09241188a490b7a297a0d5c1ab054e08b41998226854f103c20882a704de09c41158a5e854f29945798a2b173a1c743a8840b08220c6c2cb82a7149204fc77245978636165a5dfc48d081611fc6db8344973b102c5ce818f007600cc5358a2b06962ede5228a64973b102c27c84f314d629cc1a58a2b15e707b45324227845a08c41138a5e94d3291452b81e9149529160f781e114e510ee21c843a946b00b412481451cde063a2c7c5151cce1cac2c7498987121b823d8c3d5074f399c39486f9018909461d48a96849b131c2648598847f0e9c54d408f88d2023c3d8423b896e110c1f18498845f09444c4824d1732092c5df419584760654117423b847608fa4c4c251049a090c1238b9c92f72d3c5f981f11979257636286c30c721a124abc0ef023921b66e98db090bb0dac579433186d60cc217bc90305ed214e0178bb6909700bc686484589f2356241ac0291cf9) (ReplayFast.packedGroup 6 0x47c43b8103041e2eb41118225026a058426984d91c4e05ea211c6ab0316175444e88710cae1c5c43f88850846187433383fb1afa224a30ec5f1112e0f3421e8d3c884721c444e88990846225c1fb8666884717c46d88657084615d42cd861d0b01170626c859a85af162c0c582d7113a131445086c11b6221c444282bd1c5a073c62244c590fe22141708a3f10e111ee06784c4879b033c3ef42d783160c24406861302760b5c44b85c108fa379c0c08d51019e02d4147859b01b60f3216bc18b061234dc09d84a1080e228444e888505ae056c23d88990cbf033c0c043cd8cbe0e546cc855107990a3e291828e86ef12bc1bb45d5913a1af4450438f93f20e3c4fd41018f0609f415886530caa049c0958d91020206bc0e985d4871f27241c7895f0e661afc4cc818712620ba414d860d13520af419087630f4a34446aa89e28f070af40ad82e9041e338c68a82570ed209f41588127025611c4329865509ee06bc0e9816f00661b5a1c7c78313921ccc498895f13520af44d482e3109a213c35f8dad024611544f185310fda2604150838f13fa0c2463a47ed9b5a10f46d9808902661efc043810d1aa22ed401282850fb7032c0324783830e2722239c6570d8d10c61fb8d410b1210c222fc4b10c1a0a7429883f91a220d3c3ed845f0f0a11ca218c4310fd91cce4e4818b11351cbe6a78d928ccf02bc163856f039e07dc39787330ea61e0c3338a2a892712042498680875f02bc1d74a419cea2d4a51fc15b094e1d6a51dce2d0abe36ba51ccd531b2528de17082b9041e0c8452282b4945f12ec2f98a6f1b4d1d6e210875b17a928ae17a8bde94530fc41524a258c261aa2511c0b31a7d28860448da4943f287c5108bef03e62c62510c1ef03e22d2a50fcb61180e07b465a4a19960e2ef40f58baa942b2d4c6608a1383d63112507c5ed06d1283661681fd1705282e6f48393131127762058e110ff126965458df106d126260058013016d260e02b85131c0125ce0178ed692cb0c9c19483e90549256e04d85e119fa1a0a4a3c3d10abe1a0a30dc4ab0cb217a4340401d803a29f22e4c01b001e02da270c40b1b710886270861b004a08842e4491788ca245a49cc903097d0eb61fd832d0759050e49c814102862b2249ccab1028e2ea219bc15b066d24760eb8e83123302940bd43378ca2073c17e83371bc5245e2558ce11c463bda367c5510d9d198e00780f50cc5240e0068e2a8a17142c6eb48d588d62c52351c61300c21a8a462c4930d3a0fc244fc347085122561c98d4890d702343f448518cae1b04341484794fe0a3226ac4d5059e0ae446a44d5918a0af44b943018b16113421f84d485f7047c4ab826485ef240c17b82fb05ea0c0448b42fb85f624423fbc89f031623ea246c0990e0911fe6198c350c4a30ba11fc4ab1d6d089e2788035065d06ae229840b01b6036406a823f0356089c48c8a26844f214442380d501b2282c06d8011009a28940a0847f044e28f42468a0b14720e1c51d85af06da2252246c4f3038a28a402b8a35145d089e11387f688ff035406c8a0b009a28940a0847f0022036c51c848d079a0ce41138a3b06da224a113cced00de00b40e28227145228fc293c05703fe01a42938e72908f035406c80db091a11fc42383cd19da01bc0f08a3090a303640a941ab847e114c06c886b10a201340d548518816036c06c8919029a214248cc1b303920e1a428c47f01aa036c24683cd19da01bc06c885103c62832428c47f01aa036c24683cd19da01bc0f18851127121ae11f845301b6035406c8847009a246448e485183c62142433c86b10c616244334919829a102c6d480af1232078c5068939948e0504434491d88a6035411f80db01b2211c026800d081636a4475885103ae078c037485182ce291a423c40b1c862efa2b4c1e303ce293a188c4c713490bbe0ff8886847f036406d845305de286454b893901aa123423f83c9070208fc4ee836b153e036c06a848d08fe0f2406d8311154207240f88a528623211c0e28a5d19da089c0378aa303fe256a11fc0d901b6114c1778a19152e24e406a848d08fe0f241c0840b047e0c4442889b5123a15a475f491d891a0fa455189df0b122562428cced00de102c1b5832d153e21340e2822714ba2a8c0ff895e8623279419689f885df114c49c80d501b6123423f83c901b20e0448e8947142a0db454c82ef047e0fd41fd89f310a2089c1f442ef81b228541b68a9901aa036c246847f079227ac72789bb108e27a41f480cf12b6089c4968a9b05de16c454883111539251e06d80d901aa123423f83c9074a0d9c1b28a1f13d6035406d848d08fe0f2406c8e4f1376211c4f483e9019e256c113892d14420bbc2d88a130622288a49cc0d501b6123423f83c901b20e0451c8a0b146e0d9c48ec9e5136a393c4ef8569819e15a449549199d0601ba487c5e50b91229625683cc910f00a475c488192a6258435f89628fcb118c1a4421f843e17223ebc6bd12c91e6623184528e8f0d2436ac4a91ac10c4634c83108a4b12b41e4431d8636322a172ce19023d0b4611785bd032909460c289368473002c6cb415d820609620a7c3ff07d1018617282d1063a1974128874700c2053c13782250d2a0b2c1078c6105ea09bc24b8d4505ed053e0ae80610d2a094411c814f131d01860ae82510472))) (q (ReplayFast.packedGroup 6 0x30b2158c1b50e561632141c6bf1102073c4d5428185c221ea139c12f123a0b4c08580f306aa34a43628c448103020477642098e9216ec06785c4825712840858459054204aa0fbc6bf0d7628020fac2a1053625aa0d7c4a71a4906b656a816c820304042c5415d8c9a19aa080c10b0202182c35a82d310e20cdc442410182020b4c07988a310e2221418486a705c6073c7168c368257175c0ae4101913a042c35f82d31016201c21b887f110a21c430682e102b6073c51f8dfb11421d7c3b087630e6a1d0c3a987850e161cc439f87a514560ac40808d1108e211dc32a8653042621dc449812b035a22640d780cf19de225a0d7c0af03ed06b608586bf0c1a3444449880710161624104820b035e02ec0d6842b1bda0f5c2fe87cb07ee225a0d6c10b0c1a1afc169842f0c6614b436b8273015a1c840b7803703e904ae0d6812a83ef15bc0fb410182160a8417182bd0c1a083c14081011a2904ae0958282885f0a6c577863082071284081893e87fb1ebc1788d4c80e7194403943dd92ca16421d1c5f50a850cc62758330871308cc1c4425784ae0e8a1c5c6a31025089e1d4822686a31844487431989422092129c02f04a50be623283fc81e7188c0794129889604a2039c2f900e50bb604b8ece859f3b7c1b442b78d7e1b7a147cbbb02ce2d2a12cc5dd070d04e61ea82070b1d04661af801302c9042e07985d10272042c079811913f504e607987f68233216c42b812f1b89045e19383291451045663f8c2d04062e0a079c10b030e046423581391b5a061c08b8ee9121a0b3c217891301e624f421a890881e7061c774811705ae24ec489890d1b66045448d897d022e11ac1128c7101e6130c265808b0e2a227a108c0cf1d6904e677489308233062c18c858b113620344048119110a21c4171813911461adc1a8413982761efc30b840b09760c246f3847d03020a3c06580cf0a52166c1148bf482330c640c5887f0422228c09c811910ed04e60c582cf086a21c208cc31903160844451887f110a0bb430786b703162024406858b02b60af432887890ffa20043858d1b0cfa0adc12c88a115f203e408c8e25112e1e54449838b11320ffc1c981391bd21efc696438b8b0a0d3c1fc83dd0b6e11bc0f5816e84b31adc25382588423184c0c5887f08c6162c18c887105d213142e0887700c20b5c16788a10baa129c190875f0ec21e143cf838b0422225c2518884871722842e58e0911090846254840b097638643e58ad502c203ac4498499082e114c1c58899069a0842262c18b0c261cb436088a10d5613121bec08d0fb1045e23585f7022e20ec6c1814b1ab60df21fec11507f911d62c484748a53118c2fb8dc086fb0df432244d58be629bc3d64455809e0e0a20dc3eb05490d564d881cf12cd0b5e23185ef1a7908462c48d1c83a7100c1aa415583aa15ea085c2d703a6093c16b896313fe0b5c29485d9130a26b43aa899d0fee062c1738651020613542508d930ffa200c68d853b0ece05541908211021636b422a841a8bb30b5c2e882d710ae216c2ec87ed0fed176616b81d310b6215c3fb85d1025e1efc1868d1e8a530b5c0e98a0689b70bc4176894888db14e46a1800088430bc4173894c85af0b5c236842088470c8439d84da88430c6416bc1d308420b5c29484231ce211ac0c3890d059e10d46d68912886b0bc435b84348847108c294cee9084100fe09784bb08d63a1401f816114f510d618182931a990b5e210846b03a6061c3ea82d70d6e3ba448482f106a2246a210c1d30316228c43886b705e222141a8c6510e5d0c660c5889c85af217c4308e8512790ace2568ab484fb2bdc322403f825e11ac30b8a2f0ee200fc6aa841101de211a12cc2b30ffa1e7c2104257941228043588a0283a70b5c2e885d90fce01840e986ab0e2e0b5c4ce8293059e040c18c84a112c61ef44d6815b04b2172c29489ed06a238bc4d687090ea6073c15841d385ae1da44b189ad05c61764167812f0fce01840e983091b32190c71989ac83a70b5c4d682e302b6215442c82cf02061f9c250899d1c5e0a4c1908a3704b21d7c3b086550ca6176c3a187530e161cfc13e8783056205bc12b81af035a10d40e980330da21b5a2ecc7e705ae261218cc2d706321b1c20987e70c06135466289850bb228123f3c7e70ed20b5c2e8884d8266187c74483090302033c15287ec86330c6450247e785ae17443b482d7135a0af43f3831f12c626b4097891d039e30b23f3c2d70ed226b415e87bd13fe258c4d681cf025e24743df885b10ae311461b86991b66021c62087e7021a162421e802513ea032c6bb8d8a8f7b267417089ac86331af418c476985ae1fda3adc50507051cf60e286a98c3e0c2453146a78c3e0c24239c6a708e61aa2351c1871039190e2cf8e5b1231187600a812d1a41170643b829310fd09a608e8268885b134c2e0427998ba306413c8c7485af10b416b846d830e3ba449b442f830e24da216c2d708d6184c30e846d0d46324c774830b132e235404481510d9a190a12cc20f0ed2096439e842f085a3b8a399c48502f5190e0e2828c88db0b5c30e846b0c26190c2fa86471dd2061c40e881f08da36b4185461d85ae1b0477486ab0942061c3de89091236056c171875a8847061c48442d78b160b5c0c586ab0baa195c6d88717063e108c43f88850826) (q (ReplayFast.packedGroup 6 0x108465d81a3185205d466181310742399c39285610eda00ec5a982b7006602c201dc4ed07420efc1e18cb3195200ec16941a39986108465d851117ee13b40ba81310742108c62281e316a60efc1e18cb3195216a401d83650345108e210817519da2e442f08b5303860cce65d813107422ba4199836d1ada0ee4659442197ee05d46618131074207146148421188a08d40f18b53077e0f0c6598ca90846072c574442389f200ec02b8367172e397a210c13102ea2fdc0e28c2919860e846768b9108422d4c15b803306a910862f0817488330154062417582ea071c6608bf703e203745a941759986330409883a115d20f5c20c8c4503d62d4c0e48cbb09ce16840ba81c919760eec0df8cb318520db4761441995d233042a68131074206fc61481c91976139c2d0817508322d4c0148e831722024c1aa441987760354659813917210ff611e822d1906092c1188249198a31b43698bc087af33045fb81e5188a07c4520417595d205d465443559cce0cde55780b0866700a40498c5f1b4602c20bacd6d122a05d417042fd9b52345c67042e98a0e1eac66186650392037c62280d5037e32ec659854f172230a44cf85a905d10bc6278897485d30f542c742e7828e223a170c5a11cd10b4e1b2832e856f025404982b718890af62828d188547071c0e482a2856f33b45c842af9376272419689b485170abc14588b305c222c2157c8d1116a0bd44644137826e0abc17182f111b10abe45982e711790a8e6b68cba85170b8c17488c6843b08742c28587116d09ce72789df07f627a211cc2390b0e253a11cc9f70b12259a10ec901117a162447a41879c6e2fda0b7c1e316a505662ab80a70dba076a09bc8b511a20bf4471413191d6234c47c88b90ade073c66080fb87a23112056c4cb09b215ea01fc03f027e05bc33080ad151e2a3407d8131023e04dc11c8a59082612ac415815915e201141d08a23134a29e40778bf718da061c1e18649195219cc01d82af1989061e660895b0d6504c6056803f178204c406e8eea82632f040b38b5281f702b40b7803f027e03ec5e0813702b20114098811a82b32d4c0858e9f17ee078c1394131934a03bc5ca410b99820da40f88186815b08740b7803f015a04fc08f84ab081604dc3628e4b0bde118c670804d1c32386c53c80eb149a0ccc08586710a0a04c2085c68519fa2a4a056c087007e05bc07d828b02b227240568675045e33840e481c717722eec559836b0fd226d2056c0fb021602b2145caf902b305644e8410b81ba3bba056c82d021602b40578ce10392071c0df8bb917762acc5cf836b122a015c729428396762f840f18c2c82630f64098428196762f840f88c7c82df05bc10e427383be31120b7c03f027e1b0c07d8bc1023e2a34547808713a627542538d270c9a27444e7856d0cd633043fa8e9f0afe1c345fb84a9067e15ec0aa855702ae31140f1816e843b021c4bb418b831628042b789ee831715b42b889ea82b30a8c5d9410b97322ef40f88b0680e706fc549403f810e25dc446818b007e24940ac801913a211ac4d080730f8500fe0438977107a20e4446818b04e608744e8803f021509ce043888d025e12ec4bb818b0f7e09cc26a810a84e7021c4e8821d8c16021c4d0833712a508265f8823118cd07d60fa856d0ade27020fac9d90ae226f20d7cbf3169e078c620413183aa15f2096c0b30f5a04b40988a228317021c4ea41879be62fda085c10b131d04ae30d822518d9042e3aa89a0810f062c04341038c421a6a080c60d053618ca043c187010d03ce0948152810f03cc08580870c161ad4484891b057a0cda043c187010e0af4079891a810f061c0d7810301e624f4079881f103a04040858909011224dc35f812b121a344c498891b05c636cc0918dc7010e03e4086892b087a14c40fa892d08ae0adc3cb892f0cfa3ac474b8eb30b0633c20fac21d103e2074104892f03ea02cc75842098b1211d41a783f90f8a1d4c3c28e1d17bd07d625683ff1ac218d46b7412b81e624dc08586bf0202187c09982a103ea24c40958ac7041a1e6c14587671a5d07d676a8100835f061c08580f312260a6c48482e9061631d2081c103030e03cc080810b1276246c35d80711b66174c4984103830e03cc484893b121a246c08586bb054206bc1718d3081e7042c079860b0d6a1a24080812f03ea1efc14084210412209c08187ed1285040e413810b0542040a104c2d30216182c35a8337106609cc15087ed12e107d6169810b0d6a1a2409784db061a1efc14087490302032c06781f51292253414d820883eb0b4c085860b0d6a0d540fa842305050d5630586b5010e009441788490536108a081c1031de50a0e08581f512fe212408187ad13e10a0615280cf0cd109ce30586b507fa353434689aa8413353434640f3820204bc13980f3061221340c082090e7103ce0808089025e24743df82d3021603cc1aa808700e228846d98793071e3a6c21e80f9021a12841eb819313160a0c306829b0502320c190842f15ae31d43b087630d3214ec3d28c7f083218cc2a7832306d6212c28885cd134e25642d4866687af0224616829b106220bc4cd8995004a14c40658c3d038a3a2a1aac101025e2474169810b01e607d41aa83d70506320a1ebc98b0216183471481f5011203cc35581031dfe0e3a1aac10b03ea) (ReplayFast.packedGroup 6 0x1c421185510a421b3c2ce8599049a147c06c80d50af60c4415986470c6a0732290c42300e215442cc85210baa16722edccab15be0dac65045d58fbe0c4220dcacb03c62aea194cc3d03c62fba193c3270652106a2e9c4f30af5108e03883d10845173604389c28b5b021c35b88fe8a9b36bc241849702a9108e21180db0a9a01cc0e485cd0a6a0a8a211c42300e516ae2ba86188ad3021c41c454d80e6108c06a80db035e31bc2d582a28a6b16cc2d58cb68a3b01bc2b48a30859f179416744f38a0619fa21acbef1696078c61e43fd97d230dc0f18b4487af17b46c2407392c222042ed8db112a61adc4b3407180e206fc03983d6830b0614060407380e201cc1fe852304321c621fec071038a174c151433792e62e22085c71b1b4208b460782310492319c3698bbc80e701c40858072851f0a3c63d410b8216037c30842e7932e14740de410b838a01c621a8cc107fa2d4c03881c70ca901c621a83fd16a630a419b8cbb198213cc0388cc11906007c043856d02ce2f046f9810b0b020aac4ed407199062ba401484e713060d846b681b319c2007c043807105cd13ce21a866907fb10d419b8cc101ba32ec2738c2901aa2e4427985350b5e0ff229ac5131cae14d462287b30aba09dc7338cc289e72ba41b683fd81be32ca19bc435198207245fb8337086a30a406a81c917ee072c574802d198213cc5c881e5188a15741fe8cc28347081c2a681a285ff114417f459186d6383c48a4435886a0a8c2c880df01c207342ea869b1be636cc14785ad169a2ef455b831f02ce2192147cae1051e051c18f88648d370da42c081f68b8330ec71f8b488b6323e404389d68b1f38b465e44358b1e072421a8e7506a9163e0e485c11526072c2d8869b01b6396c2c782a28d372a4c5718c7d08fa38b45a6897b054f399c39486e9054d170606a85b118fa2e3406f82a3063e163c4a9855d0b811a365c481fd187518c645d808712a916c60e485b115260a8c2d18e2d12f516c631885b10aba037c2c745b1839218c42d880df077518c606a81c90c62157434385d08c6339d43184687863e273a334cb53198219560f88bf68ca7015c604463588c6119c0d946338906366a318c42312c1185e0bd858a8c231644151460f91ba1af447e460b810e2682151c9cf010e23e20fbc2a303ed180e04388b88c0322e42f9c08712a5176e3eb89528bb32b2c57181eb1549174e2e98cb50b4632da2eacc7d0b5a31ea2e9c5a70b5a32f22e8cc2d18fa07945f042a38546274435e8a0485471afc15145cd983e30ec0ff8cae8b8307f461f424b849632c22c8c591195a16b465545918b6216cc65a458f8b1e32bc2d18cac8b1f16ac2d88cbc80c70e4c031452d8ef2312226cc52d09b1163661e81eb169515c62968ca309b30db456e41fb83f61362296c36506ce2b82278ca0d183111c62388cb483f713c45bc81fb16f513c610282011825136e55d8ae303ca2b2a26ccb85183607f461b43bb877632b226accb7187a080c5c544cb986e2fa40f28c9a898b2d3c5948203160512a65a381eb187111f65c68b0303e22dca23bc55f0d4110d621a8c2286ab0d54611447197de079461e446f96e607945bd445995962b941018aac8897102c3cc4435964607c45e3442f995a2fb40f88b488847108c6128c1304062de2211c423133e10ae0ff8b8e884731041038b7a88432fac0f28c38877730ec0f28bec86ab2f1c0f28c12866705b436a81b2856320fc407818910410a8e35c89d284eb12ec6ee42359af2060a10cc823043107de4e781f713fd07763dd828c8347145415841758a9a04e2098c14516d9000e00180c48077051c5c1401f8346007c0e48cbb038e2ba409883a100762d4c15b8029037e30a402b8175077232cc1b680b11b4601b20bac1310742068c00f81c7039232ec01d8b53056e32a46b684eb03b900ee0e38ae907420f0c0e48ca9197606fc15184eb005e24546148c830ed61a1c3ba80570a263aba00fcbf7003e2ba411a8c4501ba05ba00fcbf7034604c4033803b185209d4659801f188a05bc02b802d07420f0c65484f906ce0baa00fc1a302ea04c45468a8f033633b42f081df014e2e445a9801f014a0ccc27d85171b2a1c9a13acbf7034604c41df8b531c6a08d61e881a280772fdc01681a30262071465d8c83013a31140f18b5300761a1c38f8da1120e09241188cc517821b3463641a387760d5411a8cbb084230a4289813102ea33040d18b5300520e842118b91012602c437782751a1238b4622442382ea04c466082351976068c5a98e5b142510860df83bb97ee04c40ba8cc1046a32ec0d1833783e22d4a0d1c1a317ee0cdc1aac1c715d10cde0d18bf7074206fc614835519660cdc64143558aba31141d083bb195210340fe80d517210cde02b851317ce0db43d987b50f7209dc3b686e91cd62454763827119522f04636825b19c108d611a81c917ed08d60ba823505a72d4c0f88cc0846b33040e48bf703471574359417582620e8466181750346071c57482d319761084614842316a60adc0148355172233b411a83371ce50d5601483548847144457483a1077e0f0c6598ca91ada16a42758601122910860df81a285a707240d1c175198604c45fb84211976068c61482d3172233b462281e316a60efc1e1803b196632a434385a906ca1ee438e42d397ee))))) (q (q (q (ReplayFast.packedGroup 6 0x45e14e899a82031c4c43c40fb8992384a038c0711252264a038c30500e103c63288a3880e30c1c488401f95de0402001c05d00e2000c6768c45003e06fc07d401f80ba30a402e80f119662ba402b8003022e32ec1b6805d00e233b46228ae9003e021c06a828f16a62fdc60481670dce2f0464187511be63a7c0a382ab045a0ab208bc07100ba33b462281c901f70a3c5fb40f181b6000e02e8ae9003e021c5c880031852071465d80f1198603ec65985a906da0f544db837b138903ee02e80031852071465d81bf17ee2ba4641801f00e2037c0fb8b53188a02bc0a3884b195214141dc894081e301740018c29038a32ec0df8bf715d200b46418b9100aa01c42a8852302a6166c1e98219188a025c0fb8cb306da01b437086e30dea1c6c0628da1120e08041248231198a327c5e08c6d050a097a001c05d15d22e4402a80fb197603c46618e67030a081c3948cb30dd21be41b683d5000601b2078c05d17222ba40788cb3022e31142ae80e2822f0db4289805500ba01c40fe8d09110e045c3948b5305d21ba45fb802d00d903c602e80f1172103ee02e8ae9172201540e48c8317ee00b407d8cc31cce04c639486e91cc103ee02e8b9100e203ec02e82a919662ba40e48bf7005a01c427d805503fa078c5a987ab078632a41b3813100d90aa602e81c917ee01c406f8b5303c603ea147c0d502dd07de02e80df02dd03c603880df16a60adc078805d15d2015c0388d03110e1ca41b08d6d0df20ee406283d30809061602e8071003e037c5a98029056e081c02b8e730e521ba437c818500d104c603886e10dc609dc3b681b5097a0cbc1d087aa822f0e841b6805700ba01c4681840d0e5232a437483c318122d4a078c1fd01f5018e27d87ab0a2e0eac299405d80ba07dc12b8613097203c40e280710c8e13cc21c854d00e201740fb80f1038a35fc2c0405d851e018c0388ced01e20714154805d049e195c75d83df01aa10d41418c6f0b661a1a02ec0f1055206ec147806300e233b40e2805d0b020b9c27985e50ce604c40cc85510b32045c3db871705610aa6078828f00c601c467681c51b6a04c606a80db086a0a0c0988686851f06fc07842898ae2176a128c08711d1054e2a886ec822f06642a885230a66374c2cc411584a223e204ecbf316e6080c5e6407382221302031c0f100e207140e1809d01be1784031807308b2135408a862b0262054c1d083c30b22045a0a9c0f1038a027406f806300e2178403984d50262045431581c3033215fc18885b109aa1164193807109e61de4296828f1a320e6408b868d066d04c629a85a7195d045e1548ca680c7027406f80f1038601c42a885230b36166408b83b700c638f40de843d161636b42c5411781e201c42bf87ab0cae140c14484930d0238f4242843d17b6054c2c5409d81e2070c0e281bf033201c4198811700e602741e8813108060e0c2968505049e07dc2d587fa82630e8422c8283035e10d431585a70b220aa41dc83b518de0fb44f3836d13c2160423683d50fa604c2154cb87040630e204ec33100e603c40e181c5037e01c404e8459050606bc21a84c50c56169c15483610a721ee43748c5f068f2dec0f18b72855301c40788331022e0274188857f03320aa428283470fc23b146a5800b15f206f475d824e855301c4188857f066203c40e181c5037e066414181af086a18ac2d385b1022e0a3c3bc855507320aa43468c6e866303c40e181c5037e01c42a885230b36166410c8283086a18ac19883ff19de0e4c63783eb0ef2279c1ebc41b15490cc607881bf038a148c03885510b32086421a82830c56166c2bf87ab0cae141428184f30d02124c2558d870b621a6c4df89cb1372237c19680af168d0c7e01783308553363c3bc8e64854b10f42268e48851f17b42c042238ad2204a078c0f1084601c40fb85510ba503c607880d501e20374038842301e2037c2ae822307420f0c14782a5183e32ac3088adf081a3282152c2a30b662b3c300428f8a42195c0788223095a1a0403883b70aee108c06f83270a2e14cc6778e3d123e113c167886d0be233ac52c8eef1011088e038842301be15743d58ebf142e141428184931c7a10f42268e4911022b3c26c861081e3088c06c80db01e2148432b842300e207343c685070f560e8425686811be636cc2c580cb018e033c15482a50e8a0094027831f09b20a3a18fccab15be328463c81471095088e078842304460f5c0e38e2d18de0a0c343831f0b662b3c4a944d98b660e0c26c43d781c6088e07885210cae01c421180e107ae3afc2568681044622041e88acf039a13c46f9831f0c5636cc7778890844701c41e880f101c2108c03883d71d7e148432b84ad0d0217c42a8859b0a3e131c29081cd1caa1d3c6f8858b1dde003c35482230c0613c418f887510fa2b6c44146038c0621ba1ebc0e101e2108c03883ff0f56141c0e643258a6226d2078c0710846145c29986a119da072427d85210cae12e42a88a170a3a0a0c256841705660c7c19288390c320f5c48f8cb901e20dd2350c0710846145c29985210cae145c27d8551142e12b41c98cef07fe1a0448f83270bde0f5c0088db68d37021c35f88fa8d1b27944f583f513e519fe446829d131d19a64e88655810e23ea26cc4d913c918463468c1e81e303c474b45d583360c3467c4521849e) (ReplayFast.packedGroup 6 0x181c3a246a3897637f4290c197004a187402783c88a330b5415d88d6867f13ac1b5898285630cfc2fb8463081604ec15885210a3217b2350c05d19051a6e02e8c448d1f2e4434c8b848d1b3664184812f0e920604067842d0b761ce2343c68f0049198e29f86518c32191207fc0ff1185192e63e8629196918be05a85b28c57017466043059cda063a052c3050149148618285208c430c143254431860a10c213ec30504f9175618285d483bb0c140ee4275860a09d211ac305046904b6182812c81030c140404529860a14a230ec3051445186e1828a0e8c330c1457b43db860a0f6a308c3051c19182e182878e8c070c1474b45fb860a35e22fcc3051b4d04a6182812880fb0c1403e45f5860a17ea2f6c3050c5d17a618287f28bcb0c14758453f860a14fa2edc3051b29174e1828e468b670c146a845ab860a33e22a2c3050a89169e1828dd28ad30c146a54563860a17b22adc30515e913961828ce689bb0c142724025860a00920b7c16f188a2cd40f68bd8899f2b7c2d48ae08987051c63e44c1899e1372217c42f180e078462a442f83de07a45e943e3885e0f8c0f781f3162d03ce18280dd016a03ca0a9c30502a5046e08d811f009a3bda25fc44f08821dca01fc22d007d120e0f781f3161d092e2cf8a92848f091c1258bec848f090c1238c0288cb08b4261444d936a270c1fc89ce885311ac32244278a4614ca212c9b5010e239a1f3cbd703da2cca0b7c3e703c205ba1f3cbf703ce2c7a169c2d317ee2c7c0f98c1085a70b4c0f781ed16d10f8e5ff81ed16b90f861b588868757294c52a8498870f10fc226838507720e1a183c08710310b660e782bb18890a4630f8199033a0c2409d829080eb131c70f40178906381a009c01700ea004c0a542cd92ee08a604388c2802b0054461417983da2f4a00ac1790851004e1828013002905e61638970807f0b6401f41198d320fc2087c5f1098102a62e5886a814b192c0bc8d5081470a8c2b7815080bf2c6c02f8c1103d22f6202fc1e103de316202dc05b0c3e0c1a02dc2cd0956102c23289790c3e04cc02f8e9304520c24051805b097e16ac212405b881611944bc805f09563bf41668119014602941148699013e3a3c054870106e6187c0998e9300b6038a051c11904521a6430f813300be3a4c2328efd059a195c2b484ab081625e425c84e1014e043c2ee8e8f014602a4380805b1b8d0e6e0a883f70477173447741519376021c475410f859a12ac0998465021e109402d81508453187c02f81331d26195c4b482cd1a2612ac25c859b04521ce202fc1190d82119477e86570ad2344c255840b12f212e409983ab06b6017c11d869907c2126439c839b01ea156a1cdc4b90816195c2558499097e3a3c0528d1307be0e6c672808711563ab41fe439b847e0ff416088c1058e25ba11fc9a11d56249211dc11907563bf4205846512f215a4166835b0476195c25584b91a46043c01283dd1d1e0e6c24c80a501521c0476e8569081611944bc83ab06b63bf416681190476348c08780251d1e12e432b84ab073612640528685015317e42f486750152139211dc569081611944bc835b0cae0b342558efd07ce0f8c11d8e47013e109c11f85e90cea13940eb856280bf1a9c184805f0f51156e68784268757102c2328979059a0d7c25c861f0f82371a08ccefd059a195c255840b08ca25e430f84b90e2e1fec2d3855b0b26048c1d581188b57016c0a545a788ca341430d84e48b23034c07142cd8c42134c0998d1303760a342de8d2285830b6416082cd11a116062c08bc504062dba2c0c20703fe2dc22b8c0b3072e22922b4c4ab026626322a6c1bb1d3914e60f48b708a6b14d457f81f316e914d60f781ed1609050e0a18ab703d23bba296c2290b3506b612e81ac8047003c01180ef03b9053e1c9814e844b31c468582248a43123c24485191a95147e6d48daa89870654261822e80ff01fc74c44fd84da03bc13244f3887a380a16dc05d19750b1647e88d3058a230a161c2db135e0b0c4c342db85b60b2c4b844f187d60fb41ac87188853017401f4115822a22720d6c25b035a10a2218ca810b02379457b4113822610c2271c6c70005137e18a825e802b002c00a83da89b305a40b58b0889ab33a42dd44c5895a0f34221841684fb17c432c865b18c614fc0d3827c8983195c3608db10d02286c2c044a7810e0b7416389a288ef2d0c3148b6a88db0aac6414459858e0172218c1a504d9108e21b867e8837021c27e4327864e385a074c15f01d104064398100881b09cc34642e189ce0b820aec6af02b904f609e87d083a7119c0e943df9a26245a15ec3c305790d4632c835087b7138c08d43cf8036198a1d5c4110c3908a649a82288443137c110433780ae28d202ec6ab00b90cc625680a707a207640eb8e75014a0f3c264800d09c20d22197c0f10c010c1e0998e88803f0a6c00f420b84161cdc1ed4305902e021c41e42f3931e021c4664189831224b2074c21301d10ba6492808711550b9e30588d2856f17d46ed42b18bee118c3e6415b82b6193c253843085530aa44e942ad9bc2355a154c08711f90a76716891d08a211da147c2f5147d097e06783cd089e060211ec8f3010e271a10cc927010e22b2038c2f300e10806019823c83ef14c446541859242021c4534117822e223a0a9ca230795)) (q (ReplayFast.packedGroup 6 0xb942348461023d18262a386c489b700a40344269887a04d20cec36b0a26182429b402186d6335a008c19d0022008413443fd9886078c5a842c985920ff21fbc89d11160fdc444445589f2015c182404180821152262c4db098a07bc0f08ad08c1f30140f68b5e88ff11b40f3847e88af32440f98b428507115c14145398c1e14e40f581f3185914e659381e90a71183e6188b3f03ce31f2304c36b0f721ba432944e789d613a42738cd08bf3206c0438842871f0e3c47b44878bf212440e38e8d090d17e602581c708161044048811c870b0e142058da90392110c21c84030f1517b604388ec870b07242218439038e0e12243c4870886111422384390356185a24ec22910e9115e22b81e7093916b60f08a26859316b45e781ed059117560f68b208ba311dc0f68b708b5b0ff40f382c887cf0f9c0f181e717310f9e5d581ed17250b261fe8b2b03c22c4a133c2c905ba234a0d7c3e7035d03d607a80ed04cd0d7604f85d306ba05921f3c3e703ce078458e44d19732050455d43c795160f1a231c4d1098e118a1e2c3c503aa05542be86710c910f1633c83c50afd166602686028b0b0fac1f6835986b216622accb8f16ee07845bf445788ae2cea2a6c24d0f5514fe7168a92890716bc2d484828a7331f40f58b3a851f0db41478c848a6b104407683d888c7118c1684523838e0e0a1cbc447088610441cb44cb887a110403244a798f232240f78be28837106c265446f96fa11bc0f784a687770eec28cc51903d207bc5e84519989e07845ff44c5957207a456044a78a722df2238cb5d03ce313a1a3c34708ed11663388154886b10d459781f318a910d60f481e716c10a0622c828082f310d40bc81e708e112765e58b2703da30b2241cb67197a07b4606447d950a28f40f68a5688ef2c0457f81e1160511c60f08b18885f10bc238446d88da2d8c59e862716c911b623b8625168111662418b3f03da2f9222bcb2703c22c3a155c46d055631ec3128c808897029c2af86dd03ad05e60bc8b2e885b14d423e441b883607a40f08bf888372f3c0f78c46807b00f4022814a875b115c6bd83ac87eb195c34642d184461942150c22d05a10a4e1508292867f00bc19f43db87f21822074c12701d10f3e0ce85c309b90ece11183da86a310441e7432d865a0d42011c02300490e5e032802486fb096c74f43658ba20d945e581ef18610d960f081e917c90796534806f150a0794527435d81ea099a149c0870526233a1a8c3f519950cbe2f8826c82a70b040a982c705762302162c0d515250b0e1508297131d0ac62358db31b5a2af2147c36b06ca2b6213ec3fb136909e61de83b284af113404380768307052c2c5417d8eca18520a9c8bf010e25ba09ac5fb0fb60092050cdcd036500fe00d8197007e10b405084ad0cae087436086990c0204dc0c180cb018e054c2728523026a05f406d86a2826b031c0cb8135025e04ec2fd82f3045606940808278830738b40c1421d843a04de672849d11b90286050813701ee036400141378036028409b82a28143006c34c80a102ae054e06581970b661d2402780db02a507ee34c85b28143006c34c81970142002c2d540a180361a6430080a103f508d616182c483f7167c07b8183837e07ea07bc4a70a3102860cb801b0d3233a430e816301421c3a01fc01b07fe033c1c983cd1bd2113c07b82350d261a640c18485007d08d615180cf026f2c2c09b805d094e183a09bc2f30c0204dc47e88dd11a60afc10ec1c7000504de04386a9051e268207bc39307fe37a400d84ad0cae131401fc1630d45006e00d803f07fe033c1c983cd1bd2113c1ac84f10b321abc2ac87330d4500fe2ce801b80360a8c09b808713aa087401f825701ee0b74661421d8b0616140d6c47b138504de15181370b0611ec10e41578a0e15ca09bc8ff11ba03dc00d803f04ae04dc0d6844f079a167416a8cc2826f193412b8157026e1a2c3fe8d1b1172273446941ad91ba095c0d68a7b0b3906b64578cc281ef0aa401fc0f7010e035c01f801b11a60b6430040f781ae26844ea82a3065e237206bc2a30b5a237422c89a0807f12b44a3801b80361aac06b8087034a00fc4bb40d791ba1b0c00d804f035a012c36288f71dd2069420d886901fe230c14f8bb280ef23bc1fc88e680371b0c00d84030d8a119c03b85f1011a1faa03bcce106f9006e00d86c5032e01dc07b8df1095a035a07bc4ad0be2035e3428d47002e18cc06b80b30bf605ea03bc01b0d8a06b40cb85070aea19d43388a8b056201dc24a839701ee009430880cb04fa08d207bc1971516141c2ba8619056201dc2fc821f0a7e03dc328430d810e0bcc14c8868846b0c3411a4077895a12ec03b849902c6058401242b18872103c3314077819601dc13e830d0b6509f62f6835d027903de54584410f7e10fc0cb85b3092a05ec0658025043e139407b89570a9a0c3207bc0f7061906b672586c48037065c25d81b30d861b142f786350e2a06b400d80b3018e058c387862102360ac42ea41ad83661b1431a86c30a1a065c25d85fb0d62338415881ad04fa0d4424f84e50aea0d7422546b1832e06cc36186c50bde1c5431a840b0a1a12ec012816101de0d4433184d1072a176a225c61908951abe05981630e1d1aa604389d2878f33841e345198a32234416488e08c0f04346d9426184c2) (q (ReplayFast.packedGroup 6 0x56038830f0591004e151810b0026016c00a8c6f07fe0bb200ac10b00b62a4c33886750aea01bc009801504460fcc11780ef072637a41598ee7009a174c2c240ef802a016c5498675045e065407783f3095a095c6ae82e50242022c02684bf19e9016e00a805b0cb219bc150405b80b6037c1dd80130d8a005411184ad0d0a257431d85ef085e03cc1b285af023e0404000405b802619d41db83bf0ce215dc362801504460374160810f096e37a471e861d0886016c1e2410f877e19d4111811d04ae043a08ec3c3077e19c433a80b3016a074c233838109ca0d5c1108464821f091c63c410b802a0b04081406f80de14740f385ac802b004c00a4101848a090c5cd81e91725016e1a880ed046d008e18582f70591004e25c865700b6040425682230046004c14982cc82030a0c1b280dd012302d4059814b01220ecc076864880b7004c166815302061b0402d810106c9040e02e800301ba05ba02dc67508c9004e256865700b6004c2c5405b89720c246cc813b1b3a097c081852c8027088c2568013004711ac30540138112195c2568013037206ec0118a931b66088c272840f07ea195c25c84ad00b6240c49c8279082e1642011c1bb0372071404484b90446037c2cb861d029603b40a98649082e1e844b682a28027022430f8223021602cc05a814b0026008a085c61f01120734099828d0216134c2de8a9482172a4c04481cd0246247a075c0eb023a04a40a485b881cb0c1c42040c398ae079c5b240818516021c4c7860105ea0b9a01ec059034500ce59181eb182500c60a28526800b0f5420c40018002001401e8ae3010232d45a6803117e200cc5c68c7d028e20d408586e2807b00140188a9300022e345a6809301c232b40e18c23007a163a040c00500622a4c0e28c2303962b8c63e858f00022e3400282a71699012e02c8207074d00c60258501038200c4611404b996a012c08780e500022e340e38ae300aa00145a680930a1a0934652836b18be1b8437a8081018503961e980e5021f32f40e38ae3000a2d340008b8d037e308c01882070a1a140465283e11969039603a804b806206fc6114031800a2d340e38ae3005200045c6805500622ef40258df30352072465f822d04b631f43258cb518ce067428984e904e216fc65281b7021e1c941b087a70bbe06ca01ec059040e1ec2018c1bf00022e3401e8cad01c22b8c0028b4d02ce050441a86e104ee03e46118059032200c404981c91b660b1465a8863100a35a40fe84ef04de30fc07284e0807b001400083f3038e038a002c0dd15c6037c6568001171a015401e813d039232d409f800500562ef46f9825b18fa32fc63381bf098618a47538c22827f00045c680dd15c6015406f8cad007a072465a836d00da1b8413b81bf1846144c11f413d839232d41b6850b19c232fc2738ca5037e192c0178c7d1cc2308c37585131d7900f60008b8d01ba2b8c02a80df195a2fc40168c7d1cc21b8c38d8907197e094411682090492088c09f85c3177a00f42798abd01de04f409180250c3a0a8c336827284a331f406e8ae317e200b40008b8d00aa3984371871b0dc209dc6d0818f196a12f40e28c23047f399c6848cbd0aba30fa09fc0dd15c631f40a3849d18fa2fc410482490bc62ef2040c17319361a6431540019d06035454980db195a0364571800106da072465a400181aa2a4c06c80db04a200040e483828003036457180d51526130c02780db032e32b40008da90102162c6b28603018f0e6c15140818196033c06385fb010221a404383f68003036c06a8251169a30fc04a8a9301b22b8c01483a1047e02c437786e50002162c19988f880032b8c09f8000847f017406a8a9301b2021c15183330b160ba400c89d1047e359c1858c9a866718ac027819701b62a14543801b007e031c2fd85b312da1a5c1ba4251952632b42dd8ca50666095c128844c8b772d34656832b074a0f2c4728087136511260b68da9087e0e7a206c449096e2a0c624840c8a93035406e84ca875715542ab85530756152448581d48b4f301465981e118a513ae01782531ca2398206bc0d700ba195c07b44e1920a076223ec47d03de07cc51344af895e31640f98b34895f079c0f48b6885270a4c2574395872a20a2257c2c313a110fe21f8dca88e3140c1bbc5570af50bb62ce8239035d0b8e2e0847103e607a459641f783ee266a152c3eb054a169a16fc55d07d90b1663e8bbd18ce308c57183890056015c7654291876a0ee41ec84e1070a36da134cee504d9087e0ed859f0e8107ee5688b3118aa312c60a819d89d606720d3c2e705c618020c3c0890eba10a2087c0570e463aa2041c083058a069a041c10f1c5a088c14881870016003c0418d6b04c6073402287271525061e716810f01ee017410f80dd03f6061a10fc1fb0005069e0878197034a069c30984bb1c5a00fc0df82df1afa169c2c9816d081e19742f38dbf043e096c57684af0ff207240e380d104d20b4216fce2d021e065c0d2803f01ee16cc02e810f034a184c25d817105be1a6434e868f0d361cb46148a8d095e0bb43fc850f0a662852162c6130976032c0638e5b019e0b140cb81a5007e00942d9810f0822058434c869d0e5a0dda162c0d500ea043c2b98a9285230a441848d9d027616cc08187490c86060406785c50a6616ec0d282c485cb) (ReplayFast.packedGroup 6 0x242128531054502f6045865705ce109438b80f305ae12ac68b80ff059a0894081808700120ae416d80bd0255040e045898f05462744107853118e503ce079808b05ce1094085810d0a62040c318410d8c4603fc15d82da8217188c07f808b0cae0b9c25c8425054614c408589530662073c62b410b9d420abc66740ff8cae379476040f38cae198407f89d1044636bc08580f3019e195c6d785930b2a158c249861b011628ec167857d054a141c06f816e8217195c25c803f06620042079c05b011610947508151080a0cb44e440bd841e07da05dc29b1905016e2e688da80130a8c300805b01fe198404380f711a6069c477864f0b12002403a80bb074215ac7268000817703fc33080f7034e021c02d88d30c9e23bc2c48009084a0d3c07788eb007e02ec05c80db01aa390410540bb80b6195407f866101ee069c0778ef90116021c46680bb1dd221a205dc29902fa0c82004c8ef102a20440778171193a32bc184840501b6037c07088cd07422e3c5a78ae5017602f401480b10dde1bc4004821502be049c109818d056a0504204875880b7195407f8661010e1094067808b0546042c23d8d9f051603dc4698151031603cc000805b0619042e067810b0d3233a413385930546022c043810d0446234c0878c97064e0fec005800d11d618740ed803f0591043e06783ff0302054409d812f061a03ca086c0cf010e3634145410b8116042c2c9808711a622e40ec82d88217033c3528daf092e251446240ff810e23ec04388fd01160b9c77482d71b621b04041808711ee08a408f80ff05722f02081c29d05b103ce15f8d310945039604c809b070a079206bc3a906d62d2a048c6a911c101be6ff82e080b7016c044894b098201842358613074615cc2ad80e51449018636380f70005016e2bf8089097202b44a58061046a000c36385ff0c2603cc048805b00160be43a6806f07fe040a037c6db039201bc6e1835f12f21194166405b8112018411a80030d8e252c02d853301ae2892083cc6f035e03bc2d4854702f1016e2bf84c107fe016c081c089072602b411a80030d8e35f40a581030db61c9c279814e82071d343e9841f079103ce238854306ed016e06a80f300b617242a683dc80b7016c083843281e712dc044806101e602442e440f394161874012857f1d1e240c69c866c81cb022406bcc9319d502ce6d9858a811704dc02e407d893219cc0aa407988ae1a8203bcbc103e62f0a032c56d0001017e2578a148047314c0f38b5e802b15d40ec8010802718a462d4011802600442f880170aea005401183c31c9613f4111826d08623b92011c4ad002600442f880150d02035c0b74015802600442f884fd0046004436082a3002a0acc1764015802600442f8826d009a008c0378317002e19c41ec83b9076a088c360857500be37a4301805b004a17d40b1801480bf008c00886c105da0a8a011c2230022005c1e18e4b002617c42bb85750c32008c21482688047004c00b80110786392c33885f1095a18f413680f31dc9004600b85770026017c33a8671004601941df83c3016a02cc07280770f960e0c04580790022009203bc013002e15dc02f86750ce2019407280b3076e008c256807d0b1601dc0cc80f302ca10ea072c317082203941e2407d877e01f407784df08f501f6151810100fa03aa080ccab189a07845fe40ef84ae0a8a075c32513a101f604380ea80cb01f40438065004605e4075c2a311ce14c447d407d80ca008c0bc89d1064a0a8a032c40318de008c0bc8065035e16a41514065802e100c011808d07060ed40328427039901960478aeb0b15008e00b805f0cea004c0118517123e14cc03184fd044609b41c983531c7a16641594023802e017c33885750026019448f80cd044617d403e81af0506008c6aa860101d616242d88437022d03ae2e688db086e23c203ec403038a15dc18b80b50166037406a807d072e0f12032c51b09ae134c00b81c500be19c433a8575002612b42a281cb09fa09b407583c300ca1872075c01700be19d4009826509fa15d426b84d30a8a146c0d786c5020203ac077858a8203134c39e822a81df004c00b805f0cea13f430e802300de07143388577062e12b40898133004a3a8c68080ef0c02160410382030baa304a077c477068e079c2e840eb802e072c07782bd076a0ee41f480ea81df004c00b805f0cea09b40e581c50ce212b403282b301d707142c58e8b0546036c12b8c6e80cb002c06a854900ca2874075407d8cea02d4111867101ca0f0c3e5807d1dca214a072c31701da039203ec31700fa0434072c35104d501de04481cc80bf04dc0814017895a017c00b807707262a4c06e80d501be20a46c384c508de10cc1dd805b1a0e10bc18a836d0836097c0b9818480ef005c1c98a93002612b42f886851a8e19640728bdb089e38f200bca9301be12b400980770be21a1432c8d4715260eec00b804901ca02cc06a8bdb054624cc2fd82570f2a0042072ca9301ba162c6b38c6280ef017c3558a93002612b43628657093e01dc06f858b07760a8c12b846901e603941c58019124901de07780870d8a2a4c06a80df04fe0eec15180771aaa3b941118263061218ba077ca9301ba035406f82a304fe0eec12b8d55111a3b940a1405f802612b474a805f191e093a038c4670a7a190202dc3930e95)))) (q (q (ReplayFast.packedGroup 6 0xdc0a485390bb2286401981450056015c27180691b9a1b843758dbb07121e8c2018b3917ce319201bc5090546009c01b819719c2013c0df81c904ba17f45e48dbb06c6000c2018e911bb225b421f8571073a029c01f81dd05ee2d5201bc2a3004e000454980370cde38b416985a3006100de1518027000200dc29f80310b4a16841f18a1f06f21f4c0048182806f009c1518a930002000c33b895d143e16840e6837f00632d3c0f88bf2804f01cc28280cd0afa00c401b802702be0a8c040804d067a2be421280fb0cd214c40bc40818a0a03342be8027081600c4095815f006e01cc04081d51bf20ec46e88461000619d456680ed0222046c1668dc708c90446230840b1a26162c0b185dd04ea3bd463141078bba04d2039c0310a0a03346fc83110ad215f43d5812b004e102c0af8ce107be0bf402781bf039205b418b85fd08c201cc0ea810701b6027c12c410781c60dcc083845105fe03fa083c6cb073e1b1423981770b1503360188037004e057c28283b9066a0d040088575084a06a41ef81c90bfa0a8c066841d02220b4433485311956034e0cb80e30c0603ba066caf900061b14004858a806300dc013815f0a0a15fc2bc84c10ae615ec1dc83350682154c01887d3083a03040e4808118de14d4077860307d9030600186c70db201aa018c57f077214142b9803702be00c41eb8ae50392133c1514031804e15fc19a842506820f041dc85050af200dc0af80c1039200c4015802d1731030606081a91b9a138a060cc6f06da05e2035c6c3000500de2828941077233b40af80e2804f057c282803703660d241a1800d004e01341dc83c1076a077c018c42518de00441eb836d0eae15cc0bc80fb035e0714141803100fe01ac0a283e7160d01fe60981e3164501ae2938bab066e13dc0ac8c4280632e645e68031178d00de0af850506c201fc1dc87ab06f215fc1888df90afa250425a8def1b5204ac2b485550a3a003400780270102126401b8b11179a02541eb80db068e0274268805500d61b8437a80c102e2059201bc57f12820f5c0bc87ab06c213b401b8b0701b6000c1a3867500aa0ff412a8304806f06bc0bc85110afe0d841f381e3006e310c063c675000500de0f184ed006e1c843d185370c5230b2040ca3314ce078c528407f818e01fc0af85050782000c0b08081019901fe03f8505018e000c0af80cd81c60a8c67680110ae61b1c066810680ff141406380030672057c0cb81a903920e1c0b98157019a038c04f86c7015a1b2c03f85eb04c2034a0bec025099617aa0bacad7167630b460c8c7f05de31ea0b9c1c9037e065c001867501ea05cc03f84cb0196043a0b9c33b004905862478489092e1162063c15f0a0a1eac2be89411b5215546378dc9018d057e28283c3057a0d2c230857f062237e4095856901be000c0aa89dc8167011405941598c72000a0aac40d1d01047601f8896822b04742b78114829f30e41b38c3a829317b40fa413f9cb6029c6e4413d86ba06a2095c679000504a62568cfd0d09049e61e836b187104965a3833f1695048e5628ae515be05d4556412197160dac5c3411d823a225a07fc0ff0b1504760c489ba823319a408bc01905d1043e234858a821b2b94653836b196d042e5628c1d06d63082081c3830512109207fc27f0d0d03e62d282a281e70dac21240e9850a0602033c56d00cd030e1478c86817b248c04388a88177187c18486a7007e171c24b81630e2e087c00886c68103020418b83d8802711b415581e708fe004c06140ad88ce1f92040c40b070a06ca03dcd550011019e16a800080a711840428d88803f101c092879d0631002600f80f7003e014c00486230d8e2ebc00f80530012188c27186c7011602ec04381f703960b6a029c953003e024415180810ada019c029801f05ce01ec00082cd1dd222340e783d1015a30b414a898f061213546ce408180ce007c04882a300ca0b9c029801f00ce01ec0418d9f01020a8c25c80bd0afe11ec077805b0b1232745448caf0d2a0ef40ac81cf188102f604186130546022c15b8cc308f216240d6407b8d8e27442718b0b0d42022433f4067803e03da029c0cf01720b9c00f808b0122193c151842500b60f6c3c3879f0cd6237200fc425003e0a8c4a980530eee1e1403380b907b6033c02d4067803e02f436089d1084a0a8c29880f3131e022c029877d0fc61bec4468933017a1b0400f89d101e6263c306808b084a1174151853100a61df43f1862d0b961bec4468d1105860b340898223025e1dec3e48953092a05840b18d47004a159403d818109e60464151808b01de016c2c485b480a7007c4a980bd0d822744079842508ba0a8c298808b05ce040c077805b069e16241b8836f005e0c8c07f84250546022c4e8853100a61f8c33e847480a71094151808b13a2263c2c4845f111a09fc499812f0f7e019c1a7860d08ba14c4688862d0586172c6d985b9059a044c6a380f9004a159402985670f9e01a43e483910dc203a441b84ee8207007c15182e70206054413e895301e6263c33388dc820711ec01f8e2d002103ce05e86c10d4e007c4e88425054614c404580f301de016c1a78583061204ec0c080ff81723b42079c3090276197a00fcce501e61094004845d0116069c07f8309003e0bca07fc00901e633940d38c990e7a0bcc14d8c7481e7) (q (ReplayFast.packedGroup 6 0x1600280df17d900160178bcd06ce001406a8b72800b01541018097000a1bdc372806c804f00d40718029007200c40138035006e2dcc5e6809300aa00ac01e81c505062f1c0a381fd106a1b8413b86f51a12399c062850f00b22fca01ec0290072009c01a8037002e2fac015817906d6109420184011c0a0a0c67a8ebf028e02744384037806e00e61e8802a806f00c4013803500520d1c0158037074215fc1418147106a1b8c38d8907018e0ff201bc031004e00d4014834703c6005c61c86ad005630b427c8147109620d419486e309f61c6c3b68907031e0c4c1fe822d049208c420983e7161a047c2e182b10c0900d60158ced0062009c00b80290d5a036c0818c6f038a00d40d78283028e00e40f1807f006e30e40a7845480732f342938bc6806f06840f1807f1872053c02b83a505d500c600b8031160600dc0e28038806f00c45818017006e00e606d8102806f009c0148b111646015c0158031160633b45948017168e13e43568035169e14540ff81b50e4a1c6c0c78b3b120e09241188b51160e1b3459b403589f61eac2b98517056614ca019c7ab002215ca018c02700aa005c5a38029162213e401586ad1ae200cc1b08403080200c4182806d0afe3afc0018b4b0dc61bac5a786750eda1e8c2888b51063e175c29b403380aa13e4212836b169613ec0e28b231676051c03486e10dc609dc38d8e67120e063c5a78b510462154428b83cf166d00c62128055017207142a38b2300da018c3708e7b169d00ae013801700521ab4000802b0062040c1f1825306ce1dd43758033038a2c8c02b806c8067000412987750dd60d9c0f881c50ca62f1a018c02900022a4c0138033006207c406d842d00aa07145e38281028e136c37082771cce00fa018c033002e00a4000802b1526009c3568b11000600d41b080db080210b402a81c50a8218240368b2319fe1a243718031108a00f201ac02700522c44019800305022a4c00b86ad01b610b402a814700d21b8c38d890716a218e407d81d88067005c0148a1f004e0004015836b084a3814549840319ea247408a402b968e07c45f54029802e00e41f9819f0056159401481f90e621f1c01381bf1646015c00b8b47005e036c58181c9169604941b5806d0dc2017413b8e670b6d00a601381bf005600a40e48017020600cc06d81208067141c21280db08062e1c5c58b7912821eac1f0842b16f500a601380290056141c0df8017012600cc0e48103006a00dc21284030006138c3d5867502ea01bc035820703fa3102037cc21184e18a4334406b812600a4443806a806f005c0198027005606fc093810b03fa00dc035cc7b00aa01aa01ac027002e0724049803300aa00a401581bf006a1094093810b03fa00dc63d806b828e01a437082770dea399c0da80c5196e143c02cc3d30a6500de02a836b1cba1ca43748069028e31da01ac0170392040c0158403000615fc33a821a80670f44015c1c9002e009c0df80010056040c0018033006a0dac5a580db1716024c06b802f0216015c63d814700d21b8437182770ac2399c058810d010e0a8c2cf89bb0ada373c2568090806b009c0df8017039200040158103000600cc0858057168e00a406d8b8718ee051c03486e104ee399c7168ca6806700cc5a38c1d1946015c014842501b61004443806f170e0814653839d192900ce21280db0806100401982270eea1bac01a865316f100d61d4809305e2021c4dd4033805e2c0c5a58b2300aa39640378205169e0e745a2402b8392005c00084a9004e040c2c6836b084a100c0514027804e0f5c01581bf158900ae0138acb032617641eb801715ba0c8c552803315a600dc57384f50b7e00ac5598e9f1dc22b5c0818ae101b6144c5568d090e4a1dbc37f81d1042d00ae57385bf002e2b7427a8507064600d40738241005610541d080af02121eac3838ae50a9e3bc201bc03315a62a940138acb012a064c1eb801715ba0c8c01a8df3006e00e60e48102806f2b5c559823301ce036c55681671dde01640824033804e2b2c1eb85d9154a005c1be8ab30392040c06d814b155a059c77781fd10c500ae00b8add15ce025401a80390eea1bcc0b380b0804f0f445528001004e2b840158e2d15c900ae2d082a2804f07c40e48aba802f00ac06f802700020a8c2b78017039225b42ae80331be6052c0c18143023900ce001802700e600cc36340178056000c06f8049004e0004151856f0ada005c0a485f90d8e01ac01b84ff0a8e00241a4812d0b1500de000896d0aba0eec2d7842e802f00ac00180df004e000400b80370cee02042b881d7002102060018049004e02dc6b9815501c9005e2af8017014500de02482a31a661a1405b84ab179238541a284c7099225b4388859a8057009c015803700e600040408d33014502062af8a9280e70da4027850d03922f2434286570cb61b1405682d0806f000c0138001054615b42b7814900561b1c0358033006e036c20183ff085a002411e8219017e180201bca9300020f8c2d785a5143e00c427f8517049633fc00687110e8d00ce0e48635018100ae013802b152600041518037006600fe7168030806716842d18a1f05a618e4363402b804e0004151856d0ade00dc0a48ce1039237cc01580031c5a25b43638403014100ae670825d1be607240df804f004e0004151856d0ade) (ReplayFast.packedGroup 6 0x196c32b83588067002c00e85c901aa037c06e8005006e0a8c00a80070202146402287ab0a9a15442818657005e1a0421286c10065011606f80d501ba0fbc1ee83ed087a113c022849517b605342c54037802a072400885190e06285c2aa83ec8017002c009c1cb004d002e151801307fe100406d80e1084a022c01b8179152605bc29883111bf219d433481870d82162c068804b0016013457c8ec48017392c005404b84fe17ec2f28d748017002c028811f039a09940de828701d100de00980e1000a100421280db07fe0a8c0df816d009600dc02ac1a502a5012e0028539086a0c6c29889bb0ade07ec0f38aab06d62d6201bc19707620c4428387ab09ba0e64227835b09e603fa009c2a3096e00541718c6f032e071c2838005006e0d4c6b183830082022c2208023089219d43f7801319de0f3409e4037800a0b8c63785070096109429886690116008c360805502da013c1c9803680ab0014025805703ce2a9a025ccab16b6079c6264037811600d41718525004615d433a86c5015a194200ac015006e00841514015806e0fcc00a857100aa01742cf80690096287c24182a280970fcc06a804a80d30fcc00a857100ba04a401b800700b20f2c1ca8dde80bb005401b80070022017444a80ee80bb00dc02c807280ab0fcc00a8571006e01540e4801080ab001c0948cfd0d0618e407d81da809710cc07740158096001c2bb8161043a0052025c04b00aa125402e806381ba009a02ec03707e6149400a8059836617f4670404b8096015601b83f3062e03bc77383930872111c222844303560faa025c04b038e0052025c04b00aa077c00840558096125401b83f3000e015470580f50a42282c0774055892a00dc1f9852519c2013c07a80d28097122c248800707e6027c04c80e2802700440e48383076a0f0c2868041090e00d400382910bb601f432b816100e2093c0094037811a009a01ac19703360042017c57d0e061d6a003c481095a001c1f982a3073600846c38aeb06a6036401a8c490cd1008621283fb02a1001e01080ab000e00bc01b80e1000a05ac46e831b05010126279858a806f00840e3800503e600bc055808b006e19dc6f9807715fa13640a08db300f20c6c43240378392001c06d82a3005e0da401081c7000a07cc25584ad090a36a401b84250092162c0a881870cd233341c7404982f6002422084510c8a1b1201bcdab1c0a185a017c007006e038401740378cf20084055808b095612b46d48b25128205ba017c021000a07b433d86790156022c2568485005e05bc5618bfb0aae33b43818c0b06d61094702817b0602043c31f8036805f072428380210cf619e4055808b095a25040094007804202ac04584ad000e19e4659860f1c8a008a003c02101560f8c0e384ab095a008405583e31b52001400381f3199200bc1c180f319a500be01080ab03920f8a010c4ab095a121402a804b0042054406f802f01ba2f6c02482a30882113c2b78381055e3322017c0550096037c04584ab095a19e41a58ccb00ba0abc2d381c90a450086256804b011612ac02c84251b7a00bc06f8ccb00ba169c0cf81c9038e008455f405d8bc232cc66d8e7903de1994602402f8096037433c84ad009612ac02c8dbd084a015406f802f01361c140c1402f800a0a8c28c81c9137615bc0174059809612b404584ab01be037402c867906960e0c0e484fb1282169a02cc0dd000a037c02483830392146404d810f0b161c1469d404981ba001406f8da9009233ec28c404b80aa237402c82a300aa12ac256848100ba26ec0b4804b075a1094031805b1b0e2bac200813f0b1631bc0e4808e80c712b44dd808b09360e341d7877f0f8e16dc2c4895280bb12b40514059800a03845a44013945a004c334405796ae2aa45ad838301e5015625584ad00aa037c06e800500ae01646d481c9000e0e0c18d80c308490166002831b094d015e02a80dd000a037c0458679063901560458055026e2d4a02ac4ad014619e4000831b167d012e04389c8807f132c17f8644807b022c00c403b865e0b3201cc4e50b9100de0458118806b022c08b40338a6219a2017ccd3005b2174664402b858e0b9a014cc5103c23002013c1370009005e5088c68800b009c00b8005039200a2002c027002e00140e28028800b009c002855d005600b40188027000a1574015802d098a005c0008421005e0d5402b83671ca6094a016c4fb0065001601380170052009c06a80df000a07142f08001005a048c57285a515bd00b6002802701be377c2a585e10002071406a8017005a00d46508b87183a169409c4035805e000406a80df038a03e460f8b8900ae081c01e402d804e035406f8017194e32bc5c780550bc231fc2758000800b009c00b8005006a2b946208ca7005a13e401580df01aa32bc2ac836700aa10940e2854700da0c1463f899f184a19a43708297036100d60138017006a00a4565802701be035456f8aad07aa025c0e2804b158900d60028027002e00b401a810301aa00dc5c38ca118720f5404b81c50096307201bc02701aa005c08181c5006e2de45bd803b0a4d00de02a8039007a0d9c1ea842506f600da01ecc1f18f204c472f4039840e080c6094037916e021c4a8403581be009a002c00517e500c606f83ba8057005c0148026800b005c5f58abb000a009a014c0df0205))) (q (ReplayFast.packedGroup 6 0x1414008806301c6033c0248d6e804f018c07180c9019e002436a80270016013402780291ade34e42c5402980c6092a013c06301c6132428686c9152500961fc823a80130024013402185f60082011c9530b12016a010c22f04da0b3200fc5f70031005600a8866803b0aa40a980648007180400188dc8037141400840198a12002a00bc00706ed005600185f28023001c2b9400f800e15fa006c0071295002e1b0834880130234212400585aa0012001c08700122494001800b0266022c00c8df50cd1002e2c58009800e021c00182a905460024334800b13aa161c1f287fd0f3e0572005c6c7175d002617382a3001208ec0458d7d01e2002a004c01105ce19840048669010e0a8c2c4808b07a6000c165815b001e26ec05d803d1249002604388390546162404583d3000600341738007055203dc0ad800f1376002418485c7197216ca007c08b0b3a1b0c661400d8006290c2c5400b810e00244ea400385460bcc011800d0cd2005c0048003001e3554005400f810e172c00a87cb1391002e043888d0cd20024111808b13221f7429d869113920b9c15685e90551000e0058023002e0024006801b001e05fc18a8002801f1f1c3bf8151094a003a00dc00b0f8e1dfc0118151094a005c0048211001f08ec1cd800e8017008c00b8009010e002c2c185890422016a005c00b0fba14ec01180170012021c111801b0b9601ec4468691003a272406783530e2210040bf840b08c2014c75a869f04e9006e0118017001a006c00ec39b0016054411d84a5071a1f743bf83ae803700240678d871d6a05fc18a808d0039002e011801700120bcc00686690116006c1cd80cf1b0e3ad424a800b13221bec2e5852b011a00746b183151b01007624980608017021c005401b8046005c004800d0cd2021c04582f30036007400f83690b9626446aa888c803f022c0c585b6803b022c2b285b68037003400386c6802f0bcc00686690c1a022c04389d50d8a0c0c2c387ff10021e9433e80170036109401080eb08ba159c31685650316172c1b4401b801a1b14001c08d0056000a00bc08b05e6008c04389d506061ffc3d2800d0cd2005c6aa888d1322172c3e589c90966004200bc08b05e6008c04389d506061ffc3d2800d0cd21834111842501d61174688862d08460b0c2e5812f12ee006c08984fd014a35d2006c2f30116021c00689d506061ff43cf808713aa001c0ae82a8801f0e341d7400d80463ba400682d70552008c004808d003900360118087111a009411d85890012272400683f3080605440468547001e13341a687f10f0e14ec0548690801f0e34250832b06321e5c3c083ae801b0bcc0118025047616240068087111a272407e845b09620024046854718921f64038844f069a33dc1958319003e1e443a9800f002e1d14014820d04f60b9c5d88010802f00242a384670c26047c4ab86470106005c36080f680532e8c5d38ba10b5e14cc5d2400f8012023411187bf020d0036043888d1392009411d800908ce088c006800f010a31241a685470fb217ac195815107360c6437e87f0804b35f40044023800e0aa42c58089003b0b7400240158b9e004600382a8801724cc4464007802a00740088029006200a4003800b01ba0012003c015003a0044011802f006600a406a8197004a109400382a301ba14c4016866919c205b40d98059037e00fc2b885288017005400e8011004600bc0198025084a002c00381e9054614c42d0866918a221442ce4033989a334c0f48caa805f037c014c0230022007400a82e31526071c0028435004a109400582a30a6219a4014801b080900a62c581831be6061a012c011003a00540038023004a0b8c1dd804101aa03740cb84870706022c0398e79037e0c5c6f9866f01ca060c3fc827f02f9009601182a30022007400580df0806038406d8a93000a022c0cb805f0a72009418d858b1376016c4468953006615bc2c48147073a2bea011c011003a005401180df03922a4a011c1c90775004600e80230022071c013401b8012006a011c0290046071c0a98004804700a40d280290a0e07240df8007090e37e41888569005e15f42aa81c7003a002c011840501b600942c5827f19e6041a012c3df0a3d008e04580290a0e15f42438007062e07546fc83110ad200bc0e38005003a0054011867501ea038c04f802501960592017c047062e1fe2014cdf907620c4400e800b002a001c01a86ab0ce219d4151804b01be00e406e80d5000a3afc014802f006e1b1401d8186806f36c4334801900f600da017cebf01ba001406f83b10b1608e425d8d9f0012054c115802f04d60eac248848c8077005402580df0016262401a86750ce20c4400387030a8e18f431b83ab062e0d7c24887f908a61234059813b08ca00ea025c015003a31bc022c0e1004d00de3008589017900d600e8015011605bc06f85a6806701542d5401d9cea0f4400a801d01c2071c1f1401d800a007418b800708950076243847c8017002c716801d01b6002c05384b7000e0fc4221844a803b002c00e855f002a001c01980d9019e33b41f186851be6060a019c0a709e20fb42c981d8803b029c06a80df05bd002e003800b01aa037c505801d006a0e4c05a80110c3a0f1c13f86070b15007600580df1416035425b80070b9200740198487008e00941ee87f90cda) (q (ReplayFast.packedGroup 3 0xaa400082a3001e019a000c04500120a8c00880250002001427d81c900c6005c6374005800600441518009004a000400382a900220a8c0048063001a001416a853301b2070c04481c7195e32ac63c8b491712307c00a8bed0a5e0a7c100400180120044009806307960a8c003801d055215b400082d50046016c1fc8cd319b20f8c171853119fe01d402786690016007c231401380220a8c00480630392072c00383e305520fe4002805a8023004c00382a90022006413381028033018c1c980110792121406c83eb089e05ec044858a802300440e380d90866010c00480630112006400d86d4803300640104011804e) (ReplayFast.packedGroup 0 0x3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22082 : (runProg 6 (evenMask 217) (s22082,get4 s22082 0) p22082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h72 h78 h84 h87 h88 h92 h93 h94 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u120 := (R u88 (R u84 (R u72 Z1246 72) 84) 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1162,(R (R (R Z5864 u48 48) u112 112) u120 120),Z1162,Z1162⟩,⟨(R u72 Z2082 72),Z7476,(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2994⟩,⟨⟨(R u72 Z178 72),Z4999,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1383,(R Z6578 u94 94),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R (R Z7739 u92 92) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3207 u94 94)⟩,⟨⟨Z476,(R (R Z5189 u78 78) u120 120),Z476,Z476⟩,⟨Z1589,Z6888,Z1589,Z1589⟩,(R u113 Z2552 113),Z3412⟩,⟨⟨(R Z775 u80 80),(R (R Z5638 u48 48) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1885,(R Z7119 u94 94),Z1885,Z1885⟩,(R (R Z2786 u86 86) u120 120),Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4240 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1296,Z6014,Z1296,Z1296⟩,⟨Z2201,(R Z7534 u94 94),Z2201,Z2201⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z232 65),(R (R Z5049 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1426,Z6658,Z1426,Z1426⟩,⟨(R u45 Z2336 45),(R Z7776 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3258⟩,⟨⟨(R Z510 u78 78),(R Z5268 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1647 u24 24),Z6946,(R Z1647 u24 24),(R Z1647 u24 24)⟩,(R u113 Z2613 113),Z3496⟩,⟨⟨(R u22 Z901 22),(R (R (R (R Z5712 u48 48) u93 93) u96 96) u112 112),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1943,Z7209,Z1943,Z1943⟩,Z2841,Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4578 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1317,Z6118,Z1317,Z1317⟩,⟨(R u107 Z2230 107),(R Z7602 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3100 u92 92)⟩,⟨⟨(R Z321 u8 8),(R (R Z5117 u78 78) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u22 Z1524 22),Z6789,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u49 Z2499 49),(R Z7793 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3291⟩,⟨⟨(R u16 Z576 16),(R (R Z5511 u87 87) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1775,(R Z6999 u92 92),Z1775,Z1775⟩,(R u84 Z2664 84),Z3569⟩,⟨⟨(R u84 Z1019 84),(R Z5766 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1986,(R Z7264 u94 94),Z1986,Z1986⟩,(R u113 Z2924 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4708 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,(R Z6410 u92 92),Z1353,Z1353⟩,⟨(R u107 Z2270 107),(R Z7697 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3158⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5155 u78 78) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1573,(R Z6851 u94 94),Z1573,Z1573⟩,(R u113 Z2519 113),Z3351⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z5577 u48 48) u87 87) u112 112) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,Z7027,Z1837,Z1837⟩,(R u113 Z2726 113),Z3615⟩,⟨⟨(R u22 Z1100 22),(R Z5798 u120 120),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2034,(R (R Z7444 u92 92) u94 94),Z2034,Z2034⟩,Z2971,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4102 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1170 u24 24),(R (R Z5868 u48 48) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7481,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2998⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R Z5013 u96 96),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1403,(R Z6590 u94 94),Z1403,Z1403⟩,⟨(R u109 Z2320 109),(R Z7755 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3211⟩,⟨⟨Z484,(R (R (R Z5230 u48 48) u87 87) u112 112),Z484,Z484⟩,⟨Z1617,Z6916,Z1617,Z1617⟩,(R u113 Z2556 113),Z3451⟩,⟨⟨(R u16 Z783 16),(R (R Z5653 u93 93) u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1889,(R Z7139 u94 94),Z1889,Z1889⟩,Z2797,Z3683⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4404 u48 48) u87 87) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1305 u93 93),Z6046,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2205,(R Z7538 u94 94),Z2205,Z2205⟩,Z3067⟩,⟨⟨Z244,(R Z5066 u78 78),Z244,Z244⟩,⟨(R Z1435 u20 20),Z6725,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u109 Z2360 109),(R Z7781 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3263⟩,⟨⟨(R u43 Z531 43),(R Z5276 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6962 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2626,Z3505⟩,⟨⟨(R Z934 u86 86),(R (R (R Z5738 u48 48) u93 93) u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1962,(R Z7217 u92 92),Z1962,Z1962⟩,Z2846,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4654 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1321,Z6182,Z1321,Z1321⟩,⟨(R u107 Z2235 107),Z7612,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3104 u92 92)⟩,⟨⟨(R u72 Z330 72),(R (R Z5128 u78 78) u96 96),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u22 Z1528 22),(R Z6808 u92 92),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u113 Z2507 113),Z7819,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3317⟩,⟨⟨Z593,(R (R (R Z5527 u48 48) u87 87) u112 112),Z593,Z593⟩,⟨Z1781,(R Z7003 u94 94),Z1781,Z1781⟩,(R Z2675 u120 120),Z3578⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z5774 u48 48) u96 96) u112 112),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1991,Z7412,Z1991,Z1991⟩,Z2942,Z3828⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R (R Z4916 u48 48) u78 78) u112 112),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1357 u92 92),Z6420,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2277 107),(R Z7702 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3181⟩,⟨⟨Z429,(R (R Z5161 u78 78) u120 120),Z429,Z429⟩,⟨Z1577,(R Z6855 u94 94),Z1577,Z1577⟩,(R u49 Z2524 49),Z3357⟩,⟨⟨(R u16 Z683 16),(R Z5588 u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1851,Z7033,Z1851,Z1851⟩,Z2746,Z3620⟩,⟨⟨(R u22 Z1104 22),(R (R Z5818 u48 48) u112 112),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2043,(R Z7453 u94 94),Z2043,Z2043⟩,Z2978,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4169 u48 48) u78 78) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1260,Z5980,Z1260,Z1260⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7485,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z194,(R Z5018 u96 96),Z194,Z194⟩,⟨Z1412,Z6602,Z1412,Z1412⟩,⟨(R u109 Z2324 109),(R Z7765 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3236⟩,⟨⟨Z495,(R Z5248 u96 96),Z495,Z495⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R Z6937 u94 94),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,(R u49 Z2576 49),Z3463⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5669 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1905 45),(R Z7144 u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2813,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4496 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1309,(R Z6066 u94 94),Z1309,Z1309⟩,⟨(R u43 Z2216 43),(R Z7593 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3075⟩,⟨⟨(R Z269 u8 8),(R (R Z5103 u78 78) u87 87),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1487,Z6751,Z1487,Z1487⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7785 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3268⟩,⟨⟨(R u107 Z547 107),(R (R Z5298 u48 48) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1755,Z6967,Z1755,Z1755⟩,Z2645,Z3528⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5746 u48 48) u93 93) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1969,Z7246,Z1969,Z1969⟩,Z2854,Z3774⟩⟩,⟨⟨⟨Z87,(R (R (R Z4694 u48 48) u112 112) u120 120),Z87,Z87⟩,⟨Z1325,(R Z6316 u94 94),Z1325,Z1325⟩,⟨(R u107 Z2240 107),Z7620,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z341,(R (R (R Z5138 u78 78) u93 93) u96 96),Z341,Z341⟩,⟨Z1532,Z6814,Z1532,Z1532⟩,⟨(R u113 Z2511 113),Z7828,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3321⟩,⟨⟨(R Z615 u92 92),(R (R Z5544 u87 87) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u43 Z1792 43),(R Z7007 u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2708 113),Z3585⟩,⟨⟨(R u22 Z1051 22),(R (R (R Z5780 u48 48) u96 96) u112 112),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1995,Z7417,Z1995,Z1995⟩,Z2959,Z3842⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z4974 u48 48) u87 87) u112 112),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1362,Z6430,Z1362,Z1362⟩,⟨(R u45 Z2300 45),Z7725,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3186⟩,⟨⟨(R u65 Z443 65),(R Z5175 u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1581,Z6869,Z1581,Z1581⟩,(R u49 Z2528 49),Z3376⟩,⟨⟨Z724,(R (R (R Z5603 u48 48) u93 93) u112 112),Z724,Z724⟩,⟨Z1862,Z7069,Z1862,Z1862⟩,(R u22 Z2754 22),Z3637⟩,⟨⟨(R u22 Z1114 22),(R (R Z5838 u48 48) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2048,(R Z7457 u94 94),Z2048,Z2048⟩,Z2985,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4178 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1278,Z6006,Z1278,Z1278⟩,⟨Z2177,(R (R Z7522 u92 92) u94 94),Z2177,Z2177⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z225 65),(R (R Z5037 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1419,Z6634,Z1419,Z1419⟩,⟨(R u109 Z2328 109),(R Z7771 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3246⟩,⟨⟨Z505,(R Z5262 u93 93),Z505,Z505⟩,⟨(R u16 Z1631 16),Z6941,(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u113 Z2603 113),Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5693 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1930 109),(R Z7193 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2835 u87 87) u120 120),Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4570 u48 48) u96 96) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1313,Z6078,Z1313,Z1313⟩,⟨(R u107 Z2226 107),(R Z7598 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3089⟩,⟨⟨Z300,(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112),Z300,Z300⟩,⟨Z1520,Z6780,Z1520,Z1520⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7789 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3275⟩,⟨⟨(R u107 Z556 107),(R (R Z5304 u48 48) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1770,Z6986,Z1770,Z1770⟩,(R Z2653 u20 20),Z3553⟩,⟨⟨(R u84 Z970 84),(R Z5758 u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1981,(R Z7258 u94 94),Z1981,Z1981⟩,(R Z2865 u24 24),Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4699 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1330,Z6344,Z1330,Z1330⟩,⟨(R u43 Z2245 43),Z7629,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z5147 u78 78) u93 93),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u22 Z1536 22),(R Z6842 u92 92),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u113 Z2515 113),Z7837,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5554 u48 48) u87 87) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1827 107),Z7018,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2718 113),Z3595⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R Z5784 u96 96) u120 120),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2018,Z7422,Z2018,Z2018⟩,Z2965,Z3854⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4988,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1371,(R Z6500 u94 94),Z1371,Z1371⟩,⟨(R u45 Z2311 45),(R (R Z7735 u92 92) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3198⟩,⟨⟨Z459,(R (R (R (R Z5183 u48 48) u78 78) u112 112) u120 120),Z459,Z459⟩,⟨Z1585,Z6873,Z1585,Z1585⟩,(R u49 Z2532 49),Z3388⟩,⟨⟨Z764,(R Z5614 u96 96),Z764,Z764⟩,⟨Z1875,(R Z7086 u94 94),Z1875,Z1875⟩,(R Z2781 u120 120),Z3653⟩,⟨⟨(R (R u22 Z1121 22) u24 24),(R (R (R Z5853 u48 48) u112 112) u120 120),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z2055,Z7464,Z2055,Z2055⟩,Z2989,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1164,(R (R (R Z5865 u48 48) u112 112) u120 120),Z1164,Z1164⟩,⟨(R u72 Z2088 72),Z7477,(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2995⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (R Z5002 u93 93) u96 96),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1385,(R Z6580 u94 94),Z1385,Z1385⟩,⟨(R u109 Z2316 109),(R (R Z7740 u92 92) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3208 u94 94)⟩,⟨⟨Z478,(R Z5223 u87 87),Z478,Z478⟩,⟨Z1590,(R Z6892 u94 94),Z1590,Z1590⟩,(R u113 Z2553 113),Z3413⟩,⟨⟨Z776,(R (R (R Z5643 u48 48) u112 112) u120 120),Z776,Z776⟩,⟨Z1886,(R (R Z7128 u92 92) u94 94),Z1886,Z1886⟩,Z2787,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4392 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1301 u93 93),Z6026,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2202,(R Z7535 u94 94),Z2202,Z2202⟩,Z3052⟩,⟨⟨(R u65 Z233 65),(R (R Z5050 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1429,Z6662,Z1429,Z1429⟩,⟨(R u45 Z2337 45),(R Z7777 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3260⟩,⟨⟨(R Z511 u78 78),(R Z5270 u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6950 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2614 113),Z3498⟩,⟨⟨(R Z907 u20 20),(R (R Z5715 u93 93) u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1955,Z7210,Z1955,Z1955⟩,Z2842,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4582 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1318,Z6120,Z1318,Z1318⟩,⟨(R u107 Z2232 107),(R Z7603 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3101 u92 92)⟩,⟨⟨(R Z322 u8 8),(R (R (R Z5122 u48 48) u78 78) u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1525,Z6792,Z1525,Z1525⟩,⟨(R u49 Z2502 49),(R Z7795 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u16 Z577 16),(R (R (R Z5516 u48 48) u87 87) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1778,(R Z7000 u92 92),Z1778,Z1778⟩,(R u84 Z2669 84),Z3572⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (R Z5769 u48 48) u96 96) u112 112),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1988,Z7289,Z1988,Z1988⟩,(R u113 Z2928 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4907 u78 78) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z6412 u92 92),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2271 107),(R Z7699 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3176⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5156 u78 78) u96 96),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1574,(R Z6852 u94 94),Z1574,Z1574⟩,(R u113 Z2520 113),Z3352⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5578 u48 48) u87 87) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1840,Z7029,Z1840,Z1840⟩,Z2731,Z3616⟩,⟨⟨(R u22 Z1101 22),(R (R Z5802 u48 48) u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2035,(R Z7447 u92 92),Z2035,Z2035⟩,Z2972,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4103 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1172 u24 24),Z5954,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7482,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u72 Z185 72),(R Z5014 u96 96),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1409 u92 92),(R Z6596 u94 94),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2321 109),(R Z7758 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3232⟩,⟨⟨Z485,(R Z5234 u87 87),Z485,Z485⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z6933,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,(R u113 Z2557 113),Z3452⟩,⟨⟨(R u16 Z789 16),(R (R (R Z5658 u48 48) u93 93) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1890,(R Z7140 u94 94),Z1890,Z1890⟩,Z2807,Z3684⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4452 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1306 u93 93),Z6050,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2212 43),(R Z7579 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3070⟩,⟨⟨Z247,(R (R (R Z5068 u48 48) u78 78) u112 112),Z247,Z247⟩,⟨(R Z1437 u20 20),Z6727,(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u109 Z2361 109),(R Z7782 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3264⟩,⟨⟨(R u43 Z532 43),(R (R Z5280 u48 48) u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1731,Z6963,Z1731,Z1731⟩,Z2628,Z3506⟩,⟨⟨Z936,(R (R (R (R Z5743 u48 48) u93 93) u112 112) u120 120),Z936,Z936⟩,⟨Z1964,(R Z7218 u94 94),Z1964,Z1964⟩,Z2848,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4656 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1322,Z6298,Z1322,Z1322⟩,⟨(R u107 Z2237 107),Z7614,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3105⟩,⟨⟨(R u72 Z331 72),(R Z5129 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1529,(R Z6809 u94 94),Z1529,Z1529⟩,⟨(R u113 Z2508 113),Z7822,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3318⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z5532 u87 87) u93 93) u96 96),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1782,(R Z7004 u94 94),Z1782,Z1782⟩,Z2681,Z3579⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z5776 u96 96),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1992,(R Z7413 u92 92),Z1992,Z1992⟩,Z2946,Z3829⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4917 u78 78) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1358 u94 94),Z6422,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2278 107),(R Z7703 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3182⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5167 u48 48) u78 78) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1578,Z6857,Z1578,Z1578⟩,(R u49 Z2525 49),Z3359⟩,⟨⟨(R u16 Z685 16),(R (R Z5593 u48 48) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1853,Z7036,Z1853,Z1853⟩,Z2748,Z3632⟩,⟨⟨(R u22 Z1105 22),(R (R (R Z5828 u48 48) u112 112) u120 120),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2044,(R Z7454 u94 94),Z2044,Z2044⟩,Z2979,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4170 u48 48) u78 78) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1266,Z5998,Z1266,Z1266⟩,⟨Z2155,(R Z7492 u94 94),Z2155,Z2155⟩,(R u107 Z3031 107)⟩,⟨⟨(R u1 Z195 1),(R (R Z5024 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1414,Z6616,Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R Z7768 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3239⟩,⟨⟨Z499,(R (R Z5253 u48 48) u112 112),Z499,Z499⟩,⟨(R (R Z1624 u87 87) u93 93),Z6938,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R u49 Z2579 49),Z3464⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5671 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1918 109),Z7189,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2827,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4534 u48 48) u93 93) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1310,(R Z6068 u94 94),Z1310,Z1310⟩,⟨(R u43 Z2222 43),(R Z7595 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3077⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5104 u78 78) u87 87) u93 93),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1488,(R Z6755 u94 94),Z1488,Z1488⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7786 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3269⟩,⟨⟨(R u107 Z548 107),Z5300,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1756,Z6968,Z1756,Z1756⟩,(R Z2650 u20 20),Z3533⟩,⟨⟨(R Z958 u20 20),(R Z5753 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1972,(R (R Z7248 u92 92) u94 94),Z1972,Z1972⟩,Z2857,Z3793⟩⟩,⟨⟨⟨Z88,(R (R (R Z4696 u48 48) u112 112) u120 120),Z88,Z88⟩,⟨Z1326,Z6326,Z1326,Z1326⟩,⟨(R u107 Z2241 107),Z7622,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z352 u87 87),(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u22 Z1533 22),(R Z6830 u94 94),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u113 Z2512 113),Z7833,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3322⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R (R Z5546 u48 48) u87 87) u96 96) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u107 Z1815 107),(R Z7008 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2712 113),Z3589⟩,⟨⟨Z1056,(R (R (R Z5781 u48 48) u96 96) u112 112),Z1056,Z1056⟩,⟨Z1996,Z7418,Z1996,Z1996⟩,Z2960,Z3843⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4979,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1365,Z6434,Z1365,Z1365⟩,⟨(R u45 Z2306 45),Z7726,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3189⟩,⟨⟨(R u65 Z446 65),(R Z5176 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1582,Z6870,Z1582,Z1582⟩,(R u49 Z2529 49),Z3380⟩,⟨⟨(R u16 Z732 16),(R Z5605 u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1864,(R Z7073 u94 94),Z1864,Z1864⟩,Z2755,Z3639⟩,⟨⟨(R u22 Z1115 22),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2049,(R Z7458 u94 94),Z2049,Z2049⟩,Z2986,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4182 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1283,Z6007,Z1283,Z1283⟩,⟨Z2178,(R Z7531 u94 94),Z2178,Z2178⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z226 65),(R (R Z5042 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1420,Z6638,Z1420,Z1420⟩,⟨Z2329,(R Z7772 u94 94),Z2329,Z2329⟩,Z3250⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5263 u48 48) u93 93) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u16 Z1637 16),Z6942,(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u113 Z2604 113),Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5698 u48 48) u112 112) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1931 109),Z7198,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2836 u87 87) u120 120),Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4571 u48 48) u96 96) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1314,Z6082,Z1314,Z1314⟩,⟨(R u107 Z2227 107),(R Z7599 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3090⟩,⟨⟨Z316,(R (R (R Z5111 u78 78) u87 87) u120 120),Z316,Z316⟩,⟨(R u22 Z1521 22),(R Z6784 u94 94),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7790 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3277⟩,⟨⟨(R u107 Z557 107),(R (R Z5305 u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1771,(R (R Z6992 u92 92) u94 94),Z1771,Z1771⟩,(R Z2654 u20 20),Z3555⟩,⟨⟨(R u84 Z971 84),(R (R (R Z5763 u48 48) u96 96) u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1982,(R Z7260 u94 94),Z1982,Z1982⟩,Z2893,Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4700 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1341,Z6350,Z1341,Z1341⟩,⟨(R u43 Z2246 43),Z7632,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5150 u78 78) u96 96),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1538,(R Z6844 u92 92),Z1538,Z1538⟩,⟨(R u113 Z2516 113),Z7839,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3328⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5561 u48 48) u87 87) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u107 Z1828 107),Z7022,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2719 113),Z3596⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5786 u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2020,(R Z7434 u92 92),Z2020,Z2020⟩,Z2966,Z3858⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4991 u93 93),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1378,Z6528,Z1378,Z1378⟩,⟨(R u45 Z2312 45),(R (R Z7736 u92 92) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3201⟩,⟨⟨Z471,(R (R (R Z5184 u48 48) u78 78) u112 112),Z471,Z471⟩,⟨Z1586,Z6878,Z1586,Z1586⟩,(R u113 Z2549 113),Z3403⟩,⟨⟨(R Z772 u80 80),(R Z5615 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1877,(R Z7098 u94 94),Z1877,Z1877⟩,(R (R Z2782 u86 86) u120 120),Z3654⟩,⟨⟨Z1159,(R (R Z5854 u48 48) u112 112),Z1159,Z1159⟩,⟨Z2061,Z7473,Z2061,Z2061⟩,Z2990,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4051 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1165,(R (R Z5866 u48 48) u112 112),Z1165,Z1165⟩,⟨(R (R Z2096 u112 112) u120 120),Z7478,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,Z2996⟩,⟨⟨(R u72 Z180 72),(R (R (R Z5007 u48 48) u93 93) u112 112),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1397,(R Z6586 u94 94),Z1397,Z1397⟩,⟨(R u109 Z2317 109),(R Z7748 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z480,(R (R Z5224 u87 87) u93 93),Z480,Z480⟩,⟨Z1591,Z6897,Z1591,Z1591⟩,(R u113 Z2554 113),Z3418⟩,⟨⟨(R u16 Z778 16),(R (R Z5644 u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1887,(R Z7137 u94 94),Z1887,Z1887⟩,Z2795,Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4400 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1302 u93 93),Z6034,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2203,(R Z7536 u94 94),Z2203,Z2203⟩,Z3063⟩,⟨⟨(R u65 Z237 65),(R (R Z5062 u78 78) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1432,(R Z6722 u94 94),Z1432,Z1432⟩,⟨(R u45 Z2338 45),(R Z7778 u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3261⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5272 u48 48) u96 96) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6960,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2616 113),Z3500⟩,⟨⟨(R u84 Z923 84),(R (R Z5716 u93 93) u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1956,Z7211,Z1956,Z1956⟩,Z2843,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4604 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1319,Z6140,Z1319,Z1319⟩,⟨(R u107 Z2233 107),(R Z7604 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z323 u8 8),(R Z5124 u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1526,(R Z6797 u94 94),Z1526,Z1526⟩,⟨(R u49 Z2505 49),(R Z7796 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z579,(R (R Z5521 u87 87) u93 93),Z579,Z579⟩,⟨Z1779,(R Z7001 u94 94),Z1779,Z1779⟩,(R u84 Z2670 84),Z3574⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5770 u96 96) u120 120),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1989,Z7398,Z1989,Z1989⟩,(R u113 Z2934 113),Z3826⟩⟩,⟨⟨⟨Z139,(R (R Z4911 u78 78) u96 96),Z139,Z139⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z6414 u94 94),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2272 107),(R Z7700 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3179⟩,⟨⟨Z406,(R Z5157 u78 78),Z406,Z406⟩,⟨Z1575,(R Z6853 u94 94),Z1575,Z1575⟩,(R u113 Z2521 113),Z3353⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z5579 u48 48) u87 87) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1849,Z7030,Z1849,Z1849⟩,Z2734,Z3617⟩,⟨⟨(R u22 Z1102 22),(R (R (R Z5807 u48 48) u112 112) u120 120),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2038,(R Z7449 u92 92),Z2038,Z2038⟩,Z2973,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4104 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,Z5970,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7483,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (R (R Z5016 u48 48) u96 96) u112 112),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R Z1410 u92 92),(R Z6598 u94 94),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2322 109),(R Z7762 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3234⟩,⟨⟨Z488,(R (R Z5242 u48 48) u112 112),Z488,Z488⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z6935,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,(R u113 Z2558 113),Z3456⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),(R Z5662 u93 93),(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R u45 Z1892 45),(R Z7141 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2809,Z3686⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4474 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,Z6052,Z1307,Z1307⟩,⟨(R u43 Z2213 43),(R (R Z7588 u92 92) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3073⟩,⟨⟨(R u22 Z264 22),(R Z5071 u78 78),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z1439 u20 20),(R Z6739 u94 94),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u109 Z2363 109),(R Z7783 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3265⟩,⟨⟨(R u107 Z542 107),(R (R Z5287 u48 48) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1742,Z6965,Z1742,Z1742⟩,Z2639,Z3519⟩,⟨⟨Z953,(R (R (R Z5744 u48 48) u93 93) u112 112),Z953,Z953⟩,⟨Z1966,(R Z7238 u92 92),Z1966,Z1966⟩,Z2851,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4674 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1323,Z6308,Z1323,Z1323⟩,⟨(R u107 Z2238 107),Z7618,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u72 Z333 72),(R (R (R Z5133 u48 48) u78 78) u112 112),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u22 Z1530 22),Z6811,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u113 Z2509 113),Z7823,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3319⟩,⟨⟨(R Z613 u80 80),(R (R (R (R Z5537 u48 48) u87 87) u93 93) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1784,(R Z7005 u94 94),Z1784,Z1784⟩,(R u49 Z2682 49),Z3581⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z5777 u96 96),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1993,(R Z7414 u94 94),Z1993,Z1993⟩,Z2949,Z3830⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4932 u48 48) u112 112),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1359 u92 92) u94 94),Z6426,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2298 45),(R Z7704 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3184⟩,⟨⟨(R u65 Z437 65),(R Z5170 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1579,Z6863,Z1579,Z1579⟩,(R u49 Z2526 49),Z3373⟩,⟨⟨Z688,Z5595,Z688,Z688⟩,⟨Z1856,(R Z7044 u94 94),Z1856,Z1856⟩,(R u22 Z2749 22),Z3633⟩,⟨⟨(R u22 Z1112 22),(R (R Z5829 u48 48) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2046,(R Z7455 u94 94),Z2046,Z2046⟩,Z2983,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4171 u48 48) u78 78) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1275,Z6002,Z1275,Z1275⟩,⟨Z2175,Z7497,Z2175,Z2175⟩,(R u107 Z3033 107)⟩,⟨⟨(R u1 Z200 1),(R Z5025 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1416,Z6620,Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R Z7769 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3241⟩,⟨⟨Z500,Z5257,Z500,Z500⟩,⟨Z1626,Z6939,Z1626,Z1626⟩,(R u49 Z2588 49),Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5675 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1924 109),Z7191,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2830,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4536 u48 48) u93 93) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1311,Z6072,Z1311,Z1311⟩,⟨(R u43 Z2224 43),(R Z7596 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3078⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5105 u78 78) u87 87) u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1489,Z6758,Z1489,Z1489⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7787 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3271⟩,⟨⟨(R u107 Z551 107),Z5301,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1768,Z6970,Z1768,Z1768⟩,(R Z2651 u20 20),Z3536⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5756 u48 48) u96 96) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1975,(R Z7253 u92 92),Z1975,Z1975⟩,Z2861,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4697 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,Z6328,Z1327,Z1327⟩,⟨Z2242,Z7623,Z2242,Z2242⟩,(R u45 Z3125 45)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5145 u78 78) u93 93),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u22 Z1534 22),Z6833,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u113 Z2513 113),Z7834,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3324⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R Z5547 u87 87) u96 96) u120 120),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u107 Z1818 107),Z7012,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2713 113),Z3591⟩,⟨⟨Z1068,(R (R (R Z5782 u48 48) u96 96) u112 112),Z1068,Z1068⟩,⟨Z2006,Z7419,Z2006,Z2006⟩,Z2961,Z3847⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4981 u96 96),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1368,Z6438,Z1368,Z1368⟩,⟨(R u45 Z2307 45),(R (R Z7733 u92 92) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3195⟩,⟨⟨(R u65 Z449 65),(R Z5177 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1583,Z6871,Z1583,Z1583⟩,(R u49 Z2530 49),Z3382⟩,⟨⟨Z750,(R Z5611 u96 96),Z750,Z750⟩,⟨Z1866,Z7078,Z1866,Z1866⟩,Z2768,Z3641⟩,⟨⟨(R (R u22 Z1116 22) u24 24),(R (R Z5844 u48 48) u112 112),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z2050,(R Z7459 u94 94),Z2050,Z2050⟩,Z2987,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4234 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1284,Z6008,Z1284,Z1284⟩,⟨Z2196,(R Z7532 u94 94),Z2196,Z2196⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5047 u48 48) u112 112) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1423,Z6650,Z1423,Z1423⟩,⟨(R u45 Z2334 45),(R Z7773 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3252⟩,⟨⟨(R Z507 u78 78),(R Z5265 u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1638,Z6943,Z1638,Z1638⟩,(R u113 Z2605 113),Z3493⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5699 u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1936 109),Z7200,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R (R Z2837 u87 87) u120 120),Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4572 u48 48) u96 96) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1315,Z6086,Z1315,Z1315⟩,⟨(R u107 Z2228 107),(R Z7600 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3095⟩,⟨⟨Z319,(R (R Z5114 u78 78) u87 87),Z319,Z319⟩,⟨Z1522,Z6786,Z1522,Z1522⟩,⟨(R u49 Z2490 49),(R Z7791 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3279⟩,⟨⟨(R u107 Z558 107),(R (R Z5306 u48 48) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1772,(R Z6996 u92 92),Z1772,Z1772⟩,Z2662,Z3563⟩,⟨⟨(R Z988 u87 87),(R (R Z5764 u96 96) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1983,(R Z7261 u94 94),Z1983,Z1983⟩,(R u49 Z2898 49),Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4704 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1342,Z6378,Z1342,Z1342⟩,⟨(R u43 Z2250 43),(R (R Z7688 u92 92) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R (R (R Z5152 u48 48) u78 78) u96 96) u112 112),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u22 Z1539 22),(R Z6849 u94 94),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u113 Z2517 113),Z7847,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3333⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5567 u48 48) u87 87) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1830 107),Z7023,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2720 113),Z3613⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R Z5791 u48 48) u112 112),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2021,(R Z7435 u94 94),Z2021,Z2021⟩,Z2968,Z3859⟩⟩,⟨⟨⟨Z176,(R Z4992 u96 96),Z176,Z176⟩,⟨Z1381,(R Z6540 u92 92),Z1381,Z1381⟩,⟨(R u109 Z2313 109),(R (R Z7737 u92 92) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3205⟩,⟨⟨Z472,(R (R (R Z5185 u48 48) u78 78) u112 112),Z472,Z472⟩,⟨Z1587,Z6880,Z1587,Z1587⟩,(R u113 Z2550 113),Z3405⟩,⟨⟨(R Z773 u80 80),Z5622,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1879,Z7103,Z1879,Z1879⟩,(R (R Z2783 u86 86) u120 120),Z3656⟩,⟨⟨Z1160,(R (R Z5856 u48 48) u112 112),Z1160,Z1160⟩,⟨Z2076,Z7474,Z2076,Z2076⟩,Z2991,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4101 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1167,(R (R Z5867 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7479,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2997⟩,⟨⟨(R u84 Z181 84),(R Z5009 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1400,(R Z6588 u94 94),Z1400,Z1400⟩,⟨(R u109 Z2318 109),(R Z7754 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3210 u94 94)⟩,⟨⟨Z483,(R (R Z5225 u87 87) u96 96),Z483,Z483⟩,⟨Z1592,(R Z6908 u94 94),Z1592,Z1592⟩,(R u113 Z2555 113),Z3420⟩,⟨⟨(R u16 Z780 16),(R (R Z5645 u48 48) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1888,(R Z7138 u94 94),Z1888,Z1888⟩,Z2796,Z3682⟩⟩,⟨⟨⟨Z35,(R (R (R Z4402 u48 48) u87 87) u112 112),Z35,Z35⟩,⟨Z1304,Z6042,Z1304,Z1304⟩,⟨Z2204,(R Z7537 u94 94),Z2204,Z2204⟩,Z3065⟩,⟨⟨(R u65 Z239 65),(R Z5064 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1434 u20 20),Z6724,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2339 45),(R Z7779 u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3262⟩,⟨⟨(R u43 Z528 43),(R Z5275 u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6961 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2617 113),Z3501⟩,⟨⟨(R u84 Z924 84),(R (R (R Z5720 u48 48) u93 93) u112 112),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1959,Z7212,Z1959,Z1959⟩,Z2845,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4630 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1320,Z6174,Z1320,Z1320⟩,⟨(R u107 Z2234 107),Z7608,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u72 Z328 72),(R (R Z5127 u78 78) u93 93),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u22 Z1527 22),Z6800,(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u113 Z2506 113),Z7818,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u16 Z582 16),(R (R Z5522 u87 87) u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1780,(R Z7002 u94 94),Z1780,Z1780⟩,(R u84 Z2674 84),Z3575⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5772 u96 96),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1990,(R Z7402 u94 94),Z1990,Z1990⟩,(R u113 Z2937 113),Z3827⟩⟩,⟨⟨⟨Z141,(R Z4914 u78 78),Z141,Z141⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z6416 u94 94),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2276 107),(R Z7701 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3180⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5160 u48 48) u78 78) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1576,(R Z6854 u94 94),Z1576,Z1576⟩,(R u49 Z2523 49),Z3355⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5580 u48 48) u87 87) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1850,Z7031,Z1850,Z1850⟩,Z2737,Z3619⟩,⟨⟨(R u22 Z1103 22),(R Z5811 u120 120),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2041,(R Z7451 u92 92),Z2041,Z2041⟩,Z2976,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4108 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1255,Z5978,Z1255,Z1255⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7484,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u84 Z187 84),(R (R Z5017 u96 96) u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1411 u92 92),(R Z6600 u94 94),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2323 109),(R Z7764 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3235⟩,⟨⟨Z489,(R Z5247 u93 93),Z489,Z489⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z6936 u92 92),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,Z2575,Z3458⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5667 u48 48) u96 96) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1898 45),(R Z7142 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2810,Z3688⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4494 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1308,(R Z6062 u92 92),Z1308,Z1308⟩,⟨(R u43 Z2214 43),(R Z7592 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3074⟩,⟨⟨(R u22 Z267 22),(R (R Z5102 u78 78) u87 87),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1471,Z6742,Z1471,Z1471⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7784 u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3266⟩,⟨⟨(R u107 Z545 107),(R (R Z5293 u48 48) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1754,Z6966,Z1754,Z1754⟩,Z2640,Z3527⟩,⟨⟨Z954,(R (R (R Z5745 u48 48) u93 93) u112 112),Z954,Z954⟩,⟨Z1967,(R Z7239 u94 94),Z1967,Z1967⟩,Z2852,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4676 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1324,(R Z6314 u94 94),Z1324,Z1324⟩,⟨(R u107 Z2239 107),Z7619,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u72 Z335 72),(R Z5135 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1531,Z6812,Z1531,Z1531⟩,⟨(R u113 Z2510 113),Z7826,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3320⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5541 u87 87) u93 93),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u43 Z1789 43),(R Z7006 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2694 49),Z3582⟩,⟨⟨(R u22 Z1044 22),(R (R (R (R Z5779 u48 48) u96 96) u112 112) u120 120),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1994,Z7415,Z1994,Z1994⟩,Z2958,Z3831⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4969 u87 87) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1360,Z6428,Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z7719,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3185⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5173 u48 48) u78 78) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1580,Z6866,Z1580,Z1580⟩,(R u49 Z2527 49),Z3375⟩,⟨⟨Z696,(R (R Z5598 u93 93) u96 96),Z696,Z696⟩,⟨Z1858,Z7068,Z1858,Z1858⟩,(R u22 Z2750 22),Z3635⟩,⟨⟨(R u22 Z1113 22),(R (R Z5830 u48 48) u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2047,(R Z7456 u94 94),Z2047,Z2047⟩,Z2984,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1276,Z6005,Z1276,Z1276⟩,⟨Z2176,(R Z7513 u94 94),Z2176,Z2176⟩,(R u107 Z3035 107)⟩,⟨⟨(R u1 Z206 1),(R (R Z5031 u48 48) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1417,Z6630,Z1417,Z1417⟩,⟨(R u109 Z2327 109),(R Z7770 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3244⟩,⟨⟨Z501,(R (R Z5258 u93 93) u96 96),Z501,Z501⟩,⟨(R u16 Z1628 16),Z6940,(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u113 Z2602 113),Z3472⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5690,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1925 109),(R Z7192 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2834 u120 120),Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4569 u48 48) u96 96) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1312,Z6074,Z1312,Z1312⟩,⟨(R u43 Z2225 43),(R Z7597 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3083⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5108 u78 78) u87 87),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1490,Z6760,Z1490,Z1490⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7788 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3273⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5303 u48 48) u112 112) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1769,(R Z6983 u94 94),Z1769,Z1769⟩,(R Z2652 u20 20),Z3543⟩,⟨⟨(R Z960 u20 20),(R (R Z5757 u96 96) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1979,(R Z7255 u92 92),Z1979,Z1979⟩,(R Z2864 u24 24),Z3797⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4698 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1328,Z6334,Z1328,Z1328⟩,⟨(R u43 Z2244 43),Z7626,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u72 Z383 72),(R (R Z5146 u78 78) u93 93),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1535,(R (R Z6839 u92 92) u94 94),Z1535,Z1535⟩,⟨(R u113 Z2514 113),Z7836,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3325⟩,⟨⟨Z618,(R (R Z5550 u87 87) u96 96),Z618,Z618⟩,⟨(R u107 Z1819 107),Z7016,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2714 113),Z3593⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R Z5783 u96 96) u120 120),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2017,Z7420,Z2017,Z2017⟩,Z2962,Z3848⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),(R (R Z4986 u48 48) u112 112),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1369,Z6442,Z1369,Z1369⟩,⟨(R u45 Z2309 45),(R (R Z7734 u92 92) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3196⟩,⟨⟨Z455,(R (R (R Z5178 u48 48) u78 78) u112 112),Z455,Z455⟩,⟨Z1584,Z6872,Z1584,Z1584⟩,(R u49 Z2531 49),Z3385⟩,⟨⟨Z762,(R (R (R Z5612 u48 48) u96 96) u112 112),Z762,Z762⟩,⟨Z1867,Z7079,Z1867,Z1867⟩,Z2777,Z3652⟩,⟨⟨(R (R u22 Z1119 22) u24 24),(R (R Z5846 u48 48) u112 112),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z2052,(R Z7460 u94 94),Z2052,Z2052⟩,Z2988,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4236 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1290,Z6010,Z1290,Z1290⟩,⟨Z2200,(R Z7533 u94 94),Z2200,Z2200⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z231 65),(R (R Z5048 u48 48) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1425,Z6654,Z1425,Z1425⟩,⟨(R u45 Z2335 45),(R Z7775 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3255⟩,⟨⟨(R Z508 u78 78),(R Z5267 u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u16 Z1644 16),Z6945,(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R u113 Z2612 113),Z3495⟩,⟨⟨Z883,(R (R Z5700 u48 48) u112 112),Z883,Z883⟩,⟨Z1939,(R Z7206 u94 94),Z1939,Z1939⟩,(R (R Z2838 u87 87) u120 120),Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4576 u96 96) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1316,Z6090,Z1316,Z1316⟩,⟨(R u107 Z2229 107),(R Z7601 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3099⟩,⟨⟨Z320,(R (R Z5116 u78 78) u93 93),Z320,Z320⟩,⟨Z1523,Z6787,Z1523,Z1523⟩,⟨(R u49 Z2496 49),(R Z7792 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3282⟩,⟨⟨Z565,Z5310,Z565,Z565⟩,⟨Z1774,(R Z6997 u92 92),Z1774,Z1774⟩,(R u84 Z2663 84),Z3564⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5765 u96 96),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1985,(R Z7263 u94 94),Z1985,Z1985⟩,(R u49 Z2902 49),Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4706 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,Z6406,Z1343,Z1343⟩,⟨(R u43 Z2252 43),(R Z7695 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5154 u78 78) u96 96),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1572,(R Z6850 u94 94),Z1572,Z1572⟩,⟨(R u113 Z2518 113),Z7848,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3337⟩,⟨⟨(R u45 Z637 45),(R (R (R Z5572 u48 48) u87 87) u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1833,Z7026,Z1833,Z1833⟩,(R u113 Z2725 113),Z3614⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5797 u48 48) u112 112),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2032,Z7442,Z2032,Z2032⟩,Z2970,Z3860⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4997 u48 48) u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1382,(R Z6572 u94 94),Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R (R Z7738 u92 92) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3206 u94 94)⟩,⟨⟨Z475,(R (R (R Z5186 u48 48) u78 78) u112 112),Z475,Z475⟩,⟨Z1588,Z6886,Z1588,Z1588⟩,(R u113 Z2551 113),Z3408⟩,⟨⟨(R Z774 u80 80),(R (R Z5633 u48 48) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1884,Z7104,Z1884,Z1884⟩,(R (R Z2784 u86 86) u120 120),Z3672⟩,⟨⟨Z1161,(R (R (R Z5863 u48 48) u112 112) u120 120),Z1161,Z1161⟩,⟨(R u72 Z2079 72),Z7475,(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2993,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22082 ok22082)
