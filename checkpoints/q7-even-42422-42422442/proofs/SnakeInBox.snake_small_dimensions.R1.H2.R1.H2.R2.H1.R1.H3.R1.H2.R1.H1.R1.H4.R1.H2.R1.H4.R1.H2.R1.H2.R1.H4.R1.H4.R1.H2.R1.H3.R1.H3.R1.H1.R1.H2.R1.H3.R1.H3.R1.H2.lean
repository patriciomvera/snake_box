import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s36076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 57349) (lf 57349)) (node (lf 1026919682161262724) (lf 864770301614358544) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377215173) (lf 7084369478396991160372) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 8707709960891962720276) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 3506545) (lf 110512261111943) (lf 110512261111943)) (node (lf 34637770711055) (lf 7822284261949826400280) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871749) (lf 1153044109549633548) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194637) (lf 846767993437749286) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600770206283894702214) (lf 131952334995484) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098981675319574692) (lf 900819985864507420) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 132505178546321) (lf 1153055659186454644) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107210014928) (lf 129755526299716) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1253401) (lf 109964250021960) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 819742001921966110) (lf 68723570810909) (lf 68723570810909)) (node (lf 761883) (lf 103363488743436) (lf 761883) (lf 761883)) (node (lf 114852675792889672658419804) (lf 9445831958406169002064) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 900803493189877784) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503843527) (lf 8855301946572114755638) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 8560054952304818077732) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 954846692208443416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132620) (lf 1004417077119418404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 134151828045866) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220161190) (lf 954873077803057180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134705007239381) (lf 8560036922513145774088) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329300565) (lf 140753461313646) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1269907) (lf 7084234350616960499728) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 9371864810638310735902) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 9445579719443640451084) (lf 1728667) (lf 1728667)) (lf 9445881521099733975230))) (node (node (node (lf 13221601413) (lf 3457359) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 8855148807692109463576) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 8855365002464456196160) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 6936777502612443775012) (lf 16175145191) (lf 16175145191))) (node (node (lf 5167521805) (lf 878301993096364056) (lf 5167521805) (lf 5167521805)) (node (lf 31339638579237) (lf 1144001175226662940) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297862) (lf 14966882372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017742) (lf 107764085456946) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 29139004497941) (lf 819750800632234030) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511056563710617616408) (lf 131949717749788) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 581655) (lf 7231970428395444469768) (lf 581655) (lf 581655)) (node (lf 2023655) (lf 1044938474622779448) (lf 2023655) (lf 2023655))) (node (node (lf 999903581552427150) (lf 927820693310242832) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551833775) (lf 7084360464600666636328) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832795852) (lf 90169885884436) (lf 14832795852) (lf 14832795852)) (lf 17249067201))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 7315218469) (lf 783709906368053272) (lf 7315218469) (lf 7315218469)) (node (lf 13758980235) (lf 1080980467123880020) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 8781496945983028166692) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96216999387275) (lf 95668450738204) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325524299813) (lf 918829986595848220) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965261) (lf 140752454680632) (lf 7583965261) (lf 7583965261)) (node (lf 70926084153425) (lf 104466221613116) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7822230218758660702340) (lf 1144021519950659638) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16845889707) (lf 7822203200455068467230) (lf 16845889707) (lf 16845889707)) (node (lf 2023575) (lf 6936714439023520940044) (lf 2023575) (lf 2023575)) (node (lf 140753999134936) (lf 8707800054874742849596) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 319523) (lf 8855193839290336739344) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 9371873823335123632168) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 127553281785876) (lf 1892547) (lf 1892547)) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 900799098633388048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 9371810779537410097204) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 9002947938064399990804) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015105904807) (lf 7600959361861928157208) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323589) (lf 14161182740) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152652) (lf 8560136018197622521894) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7600842271574514024582) (lf 139648916504604) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339772796967) (lf 1080963973643681820) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360086160) (lf 78074452492296) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153054011731804368) (lf 129756331606096) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3825410057) (lf 1144026468625399884) (lf 3825410057) (lf 3825410057)) (node (lf 1564735) (lf 7600923336363444011038) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 127552744914956) (lf 1007643) (lf 1007643)) (lf 114852675792886373586534460))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 1080947480969052184) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1144014369366966326) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 97867541135396) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 11289920812058490978322) (lf 1143997876692549656) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 44535523106831) (lf 14966636582) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192058063) (lf 1153014971685601322) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 79724123619464) (lf 1080971123556745246) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 927853678659469340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 9127264264) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662549) (lf 1062947375842525234) (lf 16443662549) (lf 16443662549))) (node (node (lf 4093878285) (lf 7822104113566684741648) (lf 4093878285) (lf 4093878285)) (node (lf 106115691372703) (lf 8855392005370522796062) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 9445831921022773657612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2105473))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919873962120) (lf 6641584554839210524696) (lf 92919873962120) (lf 92919873962120)) (node (lf 128107132035209) (lf 954868682440998976) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257833) (lf 9002812838871671652388) (lf 15638257833) (lf 15638257833))) (node (node (lf 112709673787525) (lf 918841536568459288) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661834773) (lf 864783491727163420) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092016033906830) (lf 15571083368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762097385646) (lf 130853829984306) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980840614172431630340) (lf 900827139535339566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819341483) (lf 6641584558137745408030) (lf 12819341483) (lf 12819341483)) (node (lf 1827033) (lf 9445579717244617195528) (lf 1827033) (lf 1827033)) (node (lf 17114783975) (lf 1153024867290284088) (lf 17114783975) (lf 17114783975))) (node (node (lf 253977) (lf 1143993478645252112) (lf 253977) (lf 253977)) (node (lf 1581121) (lf 7379517376979811090472) (lf 1581121) (lf 1581121)) (node (lf 729169) (lf 7674584206371291693076) (lf 729169) (lf 729169)) (lf 3195139))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 40134926016521) (lf 40134926016521)) (node (lf 4093943821) (lf 7600869289869380583448) (lf 4093943821) (lf 4093943821)) (node (lf 8634004080183119200394) (lf 14161084424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 9003074047650059616292) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431687) (lf 100066497314844) (lf 113809185431687) (lf 113809185431687)) (node (lf 93091568025198314593222676) (lf 95665833492508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436416017) (lf 1062965523153518652) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132323209296) (lf 129754989428796) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3691192343) (lf 927847087293972544) (lf 3691192343) (lf 3691192343)) (node (lf 1126004373065187498) (lf 6715425577628246376478) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 5973385289) (lf 8781388846397831544844) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 9003074060844199149628) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 7084333429808762830864) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 140747421515796) (lf 1925283) (lf 1925283)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 9372026932528314974224) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 927840487606960180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 91270471270436) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746027) (lf 9371846792941266337816) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323533) (lf 1062965520469164052) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233612) (lf 11408965674) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 44531361898509) (lf 783715955963707422) (lf 44531361898509) (lf 44531361898509)) (node (lf 93694038668630720082395158) (lf 918839882200645660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 6936642379230459625480) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 129757942218856) (lf 16846332147) (lf 16846332147))) (node (node (lf 972861642219094152) (lf 1144046259834699888) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356146207) (lf 9371810767442782191646) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810635) (lf 140746884644876) (lf 1810635) (lf 1810635)) (lf 14093889002893577470014))) (node (node (node (lf 4630683653) (lf 3457353) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 6420178589958019465240) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 900825486912454720) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 107763145932836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 878288798419763216) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 819741997224149020) (lf 16308936883) (lf 16308936883)) (node (lf 12322920481182758551566) (lf 14161428530) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507191861423) (lf 8781496949281563050026) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 114358941237384) (lf 1144003926154002462) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953558569) (lf 1144026463994478620) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002018649834406036) (lf 127552476479496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 8707709977384637136946) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080595983) (lf 711647907975233552) (lf 2080595983) (lf 2080595983)) (node (lf 140200686117023) (lf 9372026940224896368670) (lf 140200686117023) (lf 140200686117023)) (node (lf 761885) (lf 103363622961166) (lf 761885) (lf 761885)) (lf 8658083953))) (node (node (node (lf 4765048839) (lf 3539285) (lf 4765048839) (lf 4765048839)) (node (lf 127554691563656) (lf 756688308603781144) (lf 127554691563656) (lf 127554691563656)) (node (lf 8560226109437932765320) (lf 1144019866925105216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 1044925280483213348) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112159850864778) (lf 1080953530968047640) (lf 112159850864778) (lf 112159850864778)) (node (lf 64324987412501) (lf 954855485616750620) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434573) (lf 15973736558) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084202605) (lf 12751192120) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117110136283283) (lf 107214061666350) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685041819) (lf 8855193846986918133790) (lf 12685041819) (lf 12685041819)) (node (lf 1728711) (lf 6936615359831718608908) (lf 1728711) (lf 1728711)) (node (lf 16577896681) (lf 1099008059235991608) (lf 16577896681) (lf 16577896681))) (node (node (lf 237593) (lf 6715326490739862650896) (lf 237593) (lf 237593)) (node (lf 4362575929) (lf 8855301938875533361192) (lf 4362575929) (lf 4362575929)) (node (lf 106994141370981130044981282) (lf 93468420816916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529))) (node (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351139265865875468) (lf 7600878297068635340824) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 59928820162573) (lf 1004392886252634124) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 11140530214) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 109962102112284) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 900818886352863260) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595533) (lf 950367286265937982) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 107764890763326) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893319) (lf 1080969474624847936) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372394033306) (lf 7600869293167915466782) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 14564368585) (lf 6936741460621285212172) (lf 14564368585) (lf 14564368585)) (node (lf 17114816755) (lf 9003074061943710777406) (lf 17114816755) (lf 17114816755))) (node (node (lf 3557105701) (lf 7084360451406527102992) (lf 3557105701) (lf 3557105701)) (node (lf 1613893) (lf 7822284274044454305838) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 8707664924895688933396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 783709901133414424) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 7379562420672666271798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 8781397866791225835556) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 3506557) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384938639) (lf 7822347312344609701912) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 14966620196) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574767) (lf 114360618450986) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1140957193) (lf 819744752982736926) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 105561438289948) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 6936714436824497684488) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 130857722298476) (lf 16846315699) (lf 16846315699))) (node (node (lf 118757524668552) (lf 6198790635077291409424) (lf 118757524668552) (lf 118757524668552)) (node (lf 69823216672815) (lf 9371846796239801221150) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056415) (lf 7674692288364302270476) (lf 2056415) (lf 2056415)) (lf 141304358985967))) (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 7379409281792660979736) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147973) (lf 8855355995265201438784) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 130852890460196) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7453250302387237781643) (lf 89620398440472) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 927828389891653660) (lf 16308920467) (lf 16308920467)) (node (lf 131405666967751) (lf 14161510460) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 9445777894319919530026) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 864783498371137576) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542169) (lf 1144027563506122780) (lf 35737953542169) (lf 35737953542169)) (node (lf 729159) (lf 846751500763332616) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 8707718984583891894322) (lf 2023543) (lf 2023543))) (node (node (lf 105014032031887) (lf 819734300642738192) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 7600842277067709333544) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 130851414065166) (lf 8389369933) (lf 8389369933)) (lf 70926889525313))) (node (node (node (lf 13355786375) (lf 3490139) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 7084333434206809341976) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 1144024264971616328) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 1153011673150717988) (lf 16175145161) (lf 16175145161))) (node (node (lf 43433863553039) (lf 89620801110044) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638464533) (lf 810743593928343580) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583965263) (lf 1062972119552196658) (lf 7583965263) (lf 7583965263)) (node (lf 70926084202577) (lf 15838576696) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136283269) (lf 918841538581725238) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819259563) (lf 6715398556030482104350) (lf 12819259563) (lf 12819259563)) (node (lf 2023647) (lf 6125057699778824273932) (lf 2023647) (lf 2023647)) (node (lf 16443580633) (lf 8560172059089269456956) (lf 16443580633) (lf 16443580633))) (node (node (lf 532505) (lf 8855148803294062952464) (lf 532505) (lf 532505)) (node (lf 141300197744829) (lf 9371846801737359360040) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876163) (lf 9932570644) (lf 1876163) (lf 1876163)) (lf 3244301))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026049810471) (lf 9371765728147973521432) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 950367282910494732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 127554489745446) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955783) (lf 113260637044764) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702859460773) (lf 1080962874132037660) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178595473) (lf 1153037516237963332) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347177) (lf 130854635290686) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10671546503) (lf 1144019869408149568) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311925) (lf 9371756724247253647390) (lf 68723839311925) (lf 68723839311925)) (node (lf 14564270233) (lf 8707628891700623392780) (lf 14564270233) (lf 14564270233)) (node (lf 2056427) (lf 9445804930211334963268) (lf 2056427) (lf 2056427))) (node (node (lf 810740302977712260) (lf 7527136352371890192400) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681115943859833552900) (lf 927837189072076846) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 936830091722686484) (lf 7315693637) (lf 7315693637)) (lf 3424553))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 9371810759746200797200) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111478853765) (lf 7600923348458071916596) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 9002857866071852417044) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 3277173) (lf 84122371432581) (lf 84122371432581)) (node (lf 61027123585063) (lf 8855301930079440338968) (lf 61027123585063) (lf 61027123585063)) (node (lf 112713566560397) (lf 14161133582) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 1044926379994841126) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 131954482479132) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675319574676) (lf 918834384642424860) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1080978823360118984) (lf 6051162634893771505672) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1153054011731837160) (lf 134153572876356) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677893641) (lf 927853686511222860) (lf 1677893641) (lf 1677893641)) (node (lf 8389107741) (lf 9371765731446508404766) (lf 8389107741) (lf 8389107741)) (node (lf 1007699) (lf 104463000387596) (lf 1007699) (lf 1007699)) (node (lf 114852675792889672658419772) (lf 9445795942803289505896) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 918817891967795224) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893165191) (lf 864791192335286326) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 8707628904894762926116) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 9371900836136794882072) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 1062972118612672548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090831) (lf 140748897910826) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114908697059469) (lf 918841536971112478) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974220161174) (lf 1080973869248479260) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704738771141) (lf 93467615510536) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 140753863966836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 7379382255796850196496) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 7822347315643144585246) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 8707718963693170966540) (lf 2056395) (lf 2056395)) (lf 9445881521099197104318))) (node (node (node (lf 11074183301) (lf 3490127) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 711652312329994264) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 927847084676726848) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 7674647265562168016932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167620109) (lf 864780748853870616) (lf 5167620109) (lf 5167620109)) (node (lf 31339638579221) (lf 783718697226534940) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191291231262545068174) (lf 14161674320) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017710) (lf 114361155321906) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46731190542357) (lf 878301994572759086) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511025036863824265240) (lf 1144046255204073500) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 974871) (lf 7674692286165279014920) (lf 974871) (lf 974871)) (node (lf 2023607) (lf 1062952873400696888) (lf 2023607) (lf 2023607))) (node (node (lf 8191210140077751713934) (lf 954842291477118992) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 810740300225347624) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 6567779561946705330196) (lf 1827023) (lf 1827023)) (lf 141304358904001))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 4093992973) (lf 9371729699350954491928) (lf 4093992973) (lf 4093992973)) (node (lf 15772278987) (lf 9372026969911710318676) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 9002857874867945439268) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431691) (lf 107214061027356) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325524299797) (lf 927837185984806940) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436448785) (lf 950367286131720252) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991999184976) (lf 107764756545596) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 954862087049461892) (lf 900825489529700416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12013887643) (lf 8855220868584682405918) (lf 12013887643) (lf 12013887643)) (node (lf 9076798002143725928598) (lf 7674584201973245181964) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 135256306680024) (lf 9445669817824467091516) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 352291) (lf 756683910557270032) (lf 352291) (lf 352291)) (node (lf 17181450430) (lf 1080956277868068904) (lf 17181450430) (lf 17181450430)) (node (lf 1892515) (lf 129752305074196) (lf 1892515) (lf 1892515)) (lf 3473693)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 8855355968876922372112) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840311429) (lf 918833288352202804) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 9003074038853966594068) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218744414351) (lf 7822320290746845429784) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 14966489108) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957302051044) (lf 8781505954281794551846) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1187857) (lf 139651063988252) (lf 1187857) (lf 1187857)) (node (lf 65424767508531) (lf 100063880069148) (lf 65424767508531) (lf 65424767508531)) (node (lf 1080978823225868432) (lf 6936615357632695353352) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1153054011597586640) (lf 130855843250256) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 84122774184073) (lf 131952335093872) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356211759) (lf 7822284265248361283614) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765696388744587329562) (lf 129751768203276) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 2089087))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 83571205439512) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 7600959383852160712768) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 11006312484) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 878285499884830736) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 756691601501437980) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806735) (lf 14161362986) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058031) (lf 7674692304856976687146) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 936828446616682632) (lf 89620801880094) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558581) (lf 954875276826345500) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 103363220307976) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 1071954575231483954) (lf 16443662517) (lf 16443662517))) (node (node (lf 33537050976269) (lf 8855121781696298680336) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200686117047) (lf 954849990743326750) (lf 140200686117047) (lf 140200686117047)) (node (lf 761941) (lf 90169483231246) (lf 761941) (lf 761941)) (lf 70927023841393))) (node (node (node (lf 1006706695) (lf 3424597) (lf 1006706695) (lf 1006706695)) (node (lf 127554691580068) (lf 6715371531134182948888) (lf 127554691580068) (lf 127554691580068)) (node (lf 128107668906121) (lf 9371900858127027437632) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 9445534696641506197540) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79174300680324) (lf 927848735823216664) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325524299827) (lf 900812289282998300) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 15839420524) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 134152364916786) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83418980840616371656237060) (lf 918841538044854318) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819341467) (lf 6715371534432717832222) (lf 12819341467) (lf 12819341467)) (node (lf 1777863) (lf 9445669789237164769288) (lf 1777863) (lf 1777863)) (node (lf 17114783927) (lf 1062953972912341048) (lf 17114783927) (lf 17114783927))) (node (node (lf 253969) (lf 6198817656675055681552) (lf 253969) (lf 253969)) (node (lf 4362592317) (lf 9371765736944066543656) (lf 4362592317) (lf 4362592317)) (node (lf 1056849) (lf 8707601874500905631764) (lf 1056849) (lf 1056849)) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315365925) (lf 8855247886883911794712) (lf 7315365925) (lf 7315365925)) (node (lf 1679437) (lf 14966390792) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 9445795905419894161444) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 107214597963804) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996995749) (lf 1144009971319816220) (lf 103915996995749) (lf 103915996995749)) (node (lf 62127843385361) (lf 1071979319478042684) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577380161132188991568) (lf 130854501072956) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3691241495) (lf 927848738507571264) (lf 3691241495) (lf 3691241495)) (node (lf 1126004373065187482) (lf 7084360459103108497438) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 5973385241) (lf 9445471633052583362572) (lf 5973385241) (lf 5973385241)) (node (lf 8523849851) (lf 9445795918614033694780) (lf 8523849851) (lf 8523849851))) (node (node (lf 1400995) (lf 8855220860888101011472) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 7822230230848925761582) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 801722101290909716) (lf 1990851) (lf 1990851)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 1143993478646038544) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 1080962874937835572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 6936723459416915230756) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384971407) (lf 7822338305145354944536) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 1098994317488193556) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957302001868) (lf 103365502009386) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1140973577) (lf 878297595452440606) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855654) (lf 927847081589604380) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 8707529810309797806088) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 130857453863016) (lf 16443662515) (lf 16443662515))) (node (node (lf 118757524684948) (lf 139651063988348) (lf 118757524684948) (lf 118757524684948)) (node (lf 69823350956079) (lf 7822320294045380313118) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056413) (lf 9445534683447366664204) (lf 2056413) (lf 2056413)) (lf 14093889002893577404478))) (node (node (node (lf 4630814725) (lf 3375437) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 6641539518842936737816) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 9371846814931498893376) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 114360215797796) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 878297594512916496) (lf 13624270987) (lf 13624270987)) (node (lf 133602810945683) (lf 864777994168942620) (lf 133602810945683) (lf 133602810945683)) (node (lf 12322920481182758518798) (lf 14966734898) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140203773485263) (lf 9445579735936314867754) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114358941221000) (lf 1144001175226966046) (lf 114358941221000) (lf 114358941221000)) (node (lf 35737953558553) (lf 954876376337989660) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 129751499767816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 8781496953679609561138) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080563215) (lf 756683904920027152) (lf 2080563215) (lf 2080563215)) (node (lf 12819292335) (lf 1144001175227432990) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 114358739402766) (lf 6241820749) (lf 6241820749)) (lf 70927023743041))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 9371702677753190219800) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 7600977402648716738632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 1062939679261130788) (lf 15638241481) (lf 15638241481))) (node (node (lf 112159649513604) (lf 1080971123154092056) (lf 112159649513604) (lf 112159649513604)) (node (lf 33538930286629) (lf 1080956277062172700) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535523155985) (lf 16376291444) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946257) (lf 13153894456) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190661) (lf 1144021519413788718) (lf 99516071190661) (lf 99516071190661)) (node (lf 16845873331) (lf 756691607138664478) (lf 16845873331) (lf 16845873331)) (node (lf 2023635) (lf 81373255860236) (lf 2023635) (lf 2023635)) (node (lf 17249001705) (lf 1153055653616320568) (lf 17249001705) (lf 17249001705))) (node (node (lf 237585) (lf 7084261372214724771856) (lf 237585) (lf 237585)) (node (lf 8657575997) (lf 864783495753891880) (lf 8657575997) (lf 8657575997)) (node (lf 1892581) (lf 765693304271880212) (lf 1892581) (lf 1892581)) (lf 3260681))) (node (node (node (lf 79791760605869320014209030) (lf 3342697) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 7822239225953552613400) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 14161117196) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 103365233573926) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 109964249595932) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573477) (lf 918833285130780700) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858316945) (lf 1004417078864248894) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419363561) (lf 114361960628286) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282175639) (lf 1080971125838446656) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 7822230222052832739358) (lf 1548349) (lf 1548349)) (node (lf 1777877) (lf 7231889365801174908940) (lf 1777877) (lf 1777877)) (node (lf 17114816747) (lf 9445804926912800079934) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274414891845003001860) (lf 7084369458605781860368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 8855301942174068244526) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 9002812830075578630164) (lf 7315726437) (lf 7315726437)) (lf 3211559)))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 1597579) (lf 1597579)) (node (lf 127005338427527) (lf 810731499300290584) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893181639) (lf 7527136373262611120182) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 93469494558756) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 855780147877691534) (lf 8855364980474223640600) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132676) (lf 116009483042852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856700463) (lf 127554758180906) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361882121) (lf 878301993499017246) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642742935) (lf 1144019866924613660) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 8560027915313891016712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 134156257230956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579283) (lf 6420151563962208682000) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672799) (lf 7822338308443889827870) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 8560136003903971360780) (lf 1826971) (lf 1826971)) (lf 141304358887615))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 7526983234382605828120) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 918839885421969472) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 134151425392676) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 107212584484888) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 954849988058529820) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858267791) (lf 14966816828) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452463) (lf 9445795908718429044778) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 878307491728326696) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 1080980466318344220) (lf 31339638497305) (lf 31339638497305)) (node (lf 974937) (lf 1044909887320424456) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 9002947954557074407474) (lf 8523800631) (lf 8523800631))) (node (node (lf 999886538786652302) (lf 864770297587531792) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 8855220874082240544808) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 140747018862606) (lf 6241755165) (lf 6241755165)) (lf 8658067521))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 1053937981793255562) (lf 7600842268271616311320) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302231115) (lf 8855365009061525962828) (lf 5302231115) (lf 5302231115)) (node (lf 16175145129) (lf 7674692301558441803812) (lf 16175145129) (lf 16175145129))) (node (node (lf 43433863667727) (lf 107212987154460) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864357) (lf 819750793317302300) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465169) (lf 1153044112099770418) (lf 5436465169) (lf 5436465169)) (node (lf 70926084186217) (lf 15972810808) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 810731505810817156) (lf 100066497888310) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819259547) (lf 7084333437505344225310) (lf 12819259547) (lf 12819259547)) (node (lf 1826967) (lf 6272631652368769122316) (lf 1826967) (lf 1826967)) (node (lf 17248887001) (lf 8707746011679214305340) (lf 17248887001) (lf 17248887001))) (node (node (lf 532497) (lf 711647914283483152) (lf 532497) (lf 532497)) (node (lf 12953567420) (lf 918826691282436136) (lf 12953567420) (lf 12953567420)) (node (lf 1876131) (lf 103364025614356) (lf 1876131) (lf 1876131)) (lf 3162383))) (node (node (node (lf 110510650499207) (lf 3408241) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637770743823) (lf 7379562404179991855128) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114897932) (lf 1062965519932293132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194661) (lf 129753513033766) (lf 7584194661) (lf 7584194661))) (node (node (lf 113811198697607) (lf 113262784528412) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702859460757) (lf 98964368424988) (lf 134702859460757) (lf 134702859460757)) (node (lf 132505178579145) (lf 1099008065611399276) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 134153170223166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282224791) (lf 1144021520621748288) (lf 12282224791) (lf 12282224791)) (node (lf 8389140541) (lf 7084369466302363254814) (lf 8389140541) (lf 8389140541)) (node (lf 1777817) (lf 8781415867995595816972) (lf 1777817) (lf 1777817)) (node (lf 70926889558125) (lf 9003074071839315427408) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1026919682362613922) (lf 7600923328666862616592) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 117111747322053) (lf 1080959576402952238) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 1062930883168108564) (lf 7315693605) (lf 7315693605)) (lf 3457325))))) (node (node (node (node (node (lf 1106053) (lf 3522863) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 7527172381168909221904) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907571875973) (lf 7822284277342989189172) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 9445579723841686962196) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 3309941) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049777679) (lf 864774699660869656) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 14966439950) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 1062940778772758566) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7600842271574581174410) (lf 10939760668) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1098981675319459988) (lf 927841584031383580) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 941365585509941392) (lf 76974940848136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1085498367919587536) (lf 140750642741316) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410069) (lf 1080976073842098252) (lf 3825410069) (lf 3825410069)) (node (lf 12953559221) (lf 7379562407478526738462) (lf 12953559221) (lf 12953559221)) (node (lf 1007691) (lf 107761535320076) (lf 1007691) (lf 1007691)) (node (lf 114852675792889672658288700) (lf 9445831974898843418734) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 927825091356753944) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777927) (lf 9371810780636921724982) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 8781415881189735350308) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 1080947481775046680) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1153044111160246308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 7674647268860702900266) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 114908697059465) (lf 927848736225869854) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107986125593821334) (lf 109959484866588) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704738771093) (lf 765686707202113544) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724904574675183108148) (lf 846774590507515954) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1946329101) (lf 7526956208386795044880) (lf 1946329101) (lf 1946329101)) (node (lf 17114341567) (lf 927828392979054622) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 9445669791436188024844) (lf 1663131) (lf 1663131)) (lf 9445881518900173848766))) (node (node (node (lf 13221666949) (lf 3539279) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 9371657641756916432920) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 9371873836529263165504) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 8707664933691781955620) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000833945388945089052676) (lf 878307490654584856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864371) (lf 810740295393411100) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125297806) (lf 14966980688) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 127555295051826) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801155093) (lf 864786796906020910) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056563710483300376) (lf 139646433460252) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12618104419557378146326) (lf 8560136001704948105224) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 17114783987) (lf 1071960072789655608) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080612377) (lf 1080943082922541072) (lf 2080612377) (lf 2080612377)) (node (lf 140200551768223) (lf 9371756729744811786280) (lf 140200551768223) (lf 140200551768223)) (node (lf 2089183) (lf 738671706507608084) (lf 2089183) (lf 2089183)) (lf 17248952513))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365931) (lf 7084360455804573614104) (lf 7315365931) (lf 7315365931)) (node (lf 13893197963) (lf 1144030862041382996) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 9445579732637779984420) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 98966985670684) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 954858784151683100) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 1004410481660166204) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577380161132323242088) (lf 114361826410556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 954862087250813060) (lf 900827140743299136) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16845791403) (lf 783713204902936606) (lf 16845791403) (lf 16845791403)) (node (lf 1777753) (lf 8560027917512914272268) (lf 1777753) (lf 1777753)) (node (lf 140753999036632) (lf 8707908141265799938108) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 417827) (lf 9371702673355143708688) (lf 417827) (lf 417827)) (node (lf 17181450428) (lf 9372026945722454507560) (lf 17181450428) (lf 17181450428)) (node (lf 1990891) (lf 130851816718356) (lf 1990891) (lf 1990891)) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 918813497142902800) (lf 96218610196615) (lf 96218610196615)) (node (lf 7822338331541218279556) (lf 9371864822732938641460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 9445804903823055896596) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403384971431) (lf 8855337958876459368472) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960662733) (lf 950362885400789012) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218402152652) (lf 9445804913718660546598) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9346855575561) (lf 756694358199435294) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638441930791) (lf 1144014369366392860) (lf 34638441930791) (lf 34638441930791)) (node (lf 696403) (lf 6272559592575707807752) (lf 696403) (lf 696403)) (node (lf 1990771) (lf 134154378182736) (lf 1990771) (lf 1990771))) (node (node (lf 119307280490633) (lf 131954482577520) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356211743) (lf 8855301933377975222302) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827037) (lf 130851279847436) (lf 1827037) (lf 1827037)) (lf 70927023726655))) (node (node (node (lf 4630618117) (lf 3260743) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 1143997876691763224) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 7822320312737077985344) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 103365099356196) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 89619861569552) (lf 13624254603) (lf 13624254603)) (node (lf 133602945179827) (lf 783713199668314140) (lf 133602945179827) (lf 133602945179827)) (node (lf 12322920481182758551622) (lf 14966669354) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140203907735759) (lf 8560136020396645777450) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 936828446616682632) (lf 107212987924510) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813353) (lf 1080976068271767580) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406084) (lf 107761266884616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 1098976173398360114) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 85837127663780156267462668) (lf 684626316519211024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115691307167) (lf 9371900839435329765406) (lf 106115691307167) (lf 106115691307167)) (node (lf 761933) (lf 91268994875406) (lf 761933) (lf 761933)) (lf 8658083965))) (node (node (node (lf 2617319431) (lf 3473749) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 7084306412609045069848) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769540) (lf 1080969472007602240) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145189) (lf 846766893926121508) (lf 16175145189) (lf 16175145189))) (node (node (lf 918813498284261508) (lf 954852741401444376) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 918826688060915740) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523156041) (lf 15839518828) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 140749434781746) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 1080971124630487086) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845889725) (lf 7084306415907579953182) (lf 16845889725) (lf 16845889725)) (node (lf 2023641) (lf 9445795890026731372552) (lf 2023641) (lf 2023641)) (node (lf 16577781943) (lf 1071961172301299768) (lf 16577781943) (lf 16577781943))) (node (node (lf 532511) (lf 6420178585559972954128) (lf 532511) (lf 532511)) (node (lf 4362592313) (lf 7379562412976084877352) (lf 4362592313) (lf 4362592313)) (node (lf 1585337443753328720) (lf 9002749779680795328532) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3514795))) (node (node (node (lf 79790579942186610048679940) (lf 3260771) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315169293) (lf 9371756720948718764056) (lf 7315169293) (lf 7315169293)) (node (lf 59928820162629) (lf 950340894631034892) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 9445831934216913190948) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 105564055535644) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996995733) (lf 819754091852234780) (lf 103915996995733) (lf 103915996995733)) (node (lf 7583965201) (lf 1098994320172548156) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 134153036005436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893331) (lf 954868685058244672) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065121946) (lf 7379508364282998194206) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 729161) (lf 91268860657676) (lf 729161) (lf 729161)) (node (lf 8389615731) (lf 9445831947411052724284) (lf 8389615731) (lf 8389615731))) (node (node (lf 1466531) (lf 783705508321542160) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 7527136368864564609070) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 6936777493816350752788) (lf 1990819) (lf 1990819)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 127004935774343) (lf 711652306021744664) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8560036937906308562980) (lf 15369543845) (lf 15369543845))) (node (node (lf 6198790635083801870468) (lf 3441021) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015105872015) (lf 8855355973274968883224) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 1153037513016737812) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 104465013653546) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 810737553727979550) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 954868679756480540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 90169080578056) (lf 1728659) (lf 1728659)) (node (lf 16846348531) (lf 134155988795496) (lf 16846348531) (lf 16846348531))) (node (node (lf 972861642219094152) (lf 684626310076760080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823350956063) (lf 8855337962174994251806) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 1152998479011184652) (lf 1810587) (lf 1810587)) (lf 14093889002893308969022))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 6715326495137909162008) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 7600977398250670227520) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129454243913) (lf 127554355527716) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 864780748316999696) (lf 11476885643) (lf 11476885643)) (node (lf 12282388627) (lf 900806791724777500) (lf 12282388627) (lf 12282388627)) (node (lf 12322920480632667160590) (lf 1728568) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 140203773485231) (lf 9445615764733333897258) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3422724115) (lf 1144021518340046878) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 1080977167783411740) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002017000365523092) (lf 130851011411976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 9002857882564526833714) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 4228112399) (lf 783705503086903312) (lf 4228112399) (lf 4228112399)) (node (lf 12819292319) (lf 6715398561528040243240) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 127552879132686) (lf 8389369941) (lf 8389369941)) (lf 8658083905))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 6641611576436974796824) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769480) (lf 8855355999663247949896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241449) (lf 1071946878650089508) (lf 15638241449) (lf 15638241449))) (node (node (lf 112159850864772) (lf 107212585271320) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538930286613) (lf 92367298560028) (lf 33538930286613) (lf 33538930286613)) (node (lf 5436465225) (lf 17181597824) (lf 5436465225) (lf 5436465225)) (node (lf 70926084202601) (lf 13959299128) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117108257235077) (lf 864791194952532022) (lf 117108257235077) (lf 117108257235077)) (node (lf 12684976283) (lf 9371702681051725103134) (lf 12684976283) (lf 12684976283)) (node (lf 1728663) (lf 6936642381429482881036) (lf 1728663) (lf 1728663)) (node (lf 17248985321) (lf 7674701321951836094524) (lf 17248985321) (lf 17248985321))) (node (node (lf 532509) (lf 7379409277394614468624) (lf 532509) (lf 532509)) (node (lf 8657575993) (lf 9371810772940340330536) (lf 8657575993) (lf 8657575993)) (node (lf 1925349) (lf 8707628896098669903892) (lf 1925349) (lf 1925349)) (lf 3293449))) (node (node (node (lf 79791760605869320014209028) (lf 3244399) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 34637770743847) (lf 8855256894083166552088) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947140) (lf 14966423564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 104464745218086) (lf 15772246187) (lf 15772246187))) (node (node (lf 113811198697611) (lf 112161125400604) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702322573461) (lf 927840484519739420) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178595529) (lf 1062965523690389572) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 127556100358206) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546515) (lf 105564056027200) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 8855247890182446678046) (lf 4362575925) (lf 4362575925)) (node (lf 14564368537) (lf 7674611223571009454092) (lf 14564368537) (lf 14564368537)) (node (lf 2089211) (lf 8707800059272789360708) (lf 2089211) (lf 2089211))) (node (node (lf 99517145063557) (lf 9371765723749927010320) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681079912863791333380) (lf 864786794288775214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 9445534687845413175316) (lf 7047258181) (lf 7047258181)) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 127005875298439) (lf 819738698689249304) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 7600923349557583544374) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 6936741473815424745508) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793767399558) (lf 3359103) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1071961176664260774) (lf 9371873814539030609944) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117504253868195217548) (lf 1004406082002976804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 129753781469226) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5435957261) (lf 864780749256523806) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322663) (lf 918844280247222300) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 91268592222216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 140753327095916) (lf 2007157) (lf 2007157))) (node (node (lf 10671579275) (lf 6641512492847125954576) (lf 10671579275) (lf 10671579275)) (node (lf 69823216607263) (lf 8855355976573503766558) (lf 69823216607263) (lf 69823216607263)) (node (lf 1728715) (lf 8707709956493916209164) (lf 1728715) (lf 1728715)) (lf 140204310388927))) (node (node (node (lf 10000375941) (lf 3408207) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 7600770210677578252312) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 9371864829330008408128) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960348811304) (lf 140748495257636) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1946296333) (lf 878288798956634136) (lf 1946296333) (lf 1946296333)) (node (lf 1482805) (lf 1080950779503951900) (lf 1482805) (lf 1482805)) (node (lf 131405666967695) (lf 14966833214) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407143362735) (lf 11945836594) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7748434236364146507923) (lf 92369916493864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94298575369917379513745432) (lf 116556554731548) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 729111) (lf 1062924286098341896) (lf 729111) (lf 729111)) (node (lf 2023667) (lf 9003074055346641010738) (lf 2023667) (lf 2023667))) (node (node (lf 999903581552459926) (lf 900799095143366672) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 783718702461075496) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 8707709957593427836942) (lf 8389369885) (lf 8389369885)) (lf 8657969217))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 4093992997) (lf 7822203197156533583896) (lf 4093992997) (lf 4093992997)) (node (lf 13893214411) (lf 1144026463994871884) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 8560136017098110894116) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81604190059559036492267526) (lf 92369915805724) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 864786790262095900) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434513) (lf 122608163455032) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 16375513144) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954846693886673028) (lf 107214598537270) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845889715) (lf 7379481342685233922078) (lf 16845889715) (lf 16845889715)) (node (lf 2023623) (lf 90169349013516) (lf 2023623) (lf 2023623)) (node (lf 1153056760913527000) (lf 9445615774628938547260) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10625612833327407104016) (lf 9371657637358869921808) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 140750441922748) (lf 9371864816135868874792) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 107762072190996) (lf 1925351) (lf 1925351)) (lf 3277077))) (node (node (node (lf 92919001325703) (lf 3457393) (lf 92919001325703) (lf 92919001325703)) (node (lf 61027123585067) (lf 7527136356769936703512) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724082885) (lf 1071979316256817164) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 130853024677926) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198828687) (lf 116559171977244) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702322458773) (lf 1144013269854748700) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 1153052360651571310) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419347153) (lf 114362363281476) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159239) (lf 918844288233209928) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 7822239229252087496734) (lf 4094074909) (lf 4094074909)) (node (lf 761931) (lf 97865930522636) (lf 761931) (lf 761931)) (node (lf 70926889558077) (lf 9445795929609149972560) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1026913085091496068) (lf 7822284257551779889168) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125907840344261) (lf 9372026949020989390894) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 1098959680723943444) (lf 7852564549) (lf 7852564549)) (lf 3359023))))) (node (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 8855337954478412857360) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377247941) (lf 864790092823658548) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 8707800032884510294036) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594819598) (lf 9371810764144247308312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510062301381) (lf 1004417075643023374) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823949) (lf 1071947978161717286) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7600842271574581174406) (lf 13087244316) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34638441930803) (lf 954863182198259740) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080978823360118928) (lf 6936606350433440595976) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1153054011731837136) (lf 127557308317776) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 31337759285257) (lf 112163273277516) (lf 31337759285257) (lf 31337759285257)) (node (lf 12886450356) (lf 7527136360068471586846) (lf 12886450356) (lf 12886450356)) (node (lf 614427) (lf 114358605185036) (lf 614427) (lf 614427)) (lf 114852675792889672121417788))) (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 954846689523630104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 918834387863830582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 9445498667844487168036) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 11289920813158069854242) (lf 9372026936926361485336) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 1695823) (lf 14161330214) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 9445534699940041080874) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114908697043081) (lf 1080953531370700830) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974220062870) (lf 1144024264971190300) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510330671253) (lf 97865662087176) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434676543674628493180980) (lf 936846584397103154) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 4093878293) (lf 7600743184681767469072) (lf 4093878293) (lf 4093878293)) (node (lf 106115691372719) (lf 9371873817837565493278) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056347) (lf 9445795892225754628108) (lf 2056347) (lf 2056347)) (lf 9408965512754617893054))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 6420223625954293252120) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 8855392024062220468288) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257865) (lf 8781451909986754379812) (lf 15638257865) (lf 15638257865))) (node (node (lf 112709673787531) (lf 900827138058944536) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538661834789) (lf 819747494782369820) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125265038) (lf 15570985064) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762365821102) (lf 129754318340146) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801187861) (lf 878307492130979886) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819341491) (lf 6420223629252828135454) (lf 12819341491) (lf 12819341491)) (node (lf 1777875) (lf 8707709954294892953608) (lf 1777875) (lf 1777875)) (node (lf 16577880247) (lf 1098981670956531768) (lf 16577880247) (lf 16577880247))) (node (node (lf 253981) (lf 79173158928400) (lf 253981) (lf 253981)) (node (lf 9371810785588483047582) (lf 7084369471799921393704) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1826975) (lf 6936714443421567451156) (lf 1826975) (lf 1826975)) (lf 141304291786944))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 7315218445) (lf 7379508360984463310872) (lf 7315218445) (lf 7315218445)) (node (lf 15772246155) (lf 1144046255204171888) (lf 15772246155) (lf 15772246155)) (node (lf 16846266603) (lf 8707908128071660404772) (lf 16846266603) (lf 16846266603))) (node (node (lf 96216999387271) (lf 107214463729692) (lf 96216999387271) (lf 96216999387271)) (node (lf 93091568025196665124454420) (lf 1080959575597105180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7583965257) (lf 1044957721713770556) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132323242064) (lf 127555966140476) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1237015) (lf 918839888039215168) (lf 1237015) (lf 1237015)) (node (lf 855787295240175770) (lf 9371729702649489375262) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 729173) (lf 8707601870102859120652) (lf 729173) (lf 729173)) (node (lf 140753864818904) (lf 9445777904215524180028) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1351843) (lf 6715398548333900709904) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1144006672785571880) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 134150351650836) (lf 1925315) (lf 1925315)) (lf 3277089)))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 1080943083728535568) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 8855364995867386429492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 9445831925420820168724) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105904783) (lf 900803496679899160) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510062301325) (lf 1004417076045676564) (lf 121510062301325) (lf 121510062301325)) (node (lf 131957302051020) (lf 97867943788586) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1140973581) (lf 878294296917508126) (lf 1140973581) (lf 1140973581)) (node (lf 34638307680295) (lf 900825483422728220) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 81372987424776) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 140751448047696) (lf 7852679219) (lf 7852679219))) (node (node (lf 84122707067016) (lf 1144046257687216240) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823350956087) (lf 864777998195752990) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 134149814779916) (lf 1810643) (lf 1810643)) (lf 14093889002893577470062))) (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 6198817661073102192664) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 8855337980866691924032) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 104464611000356) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403045515) (lf 107212047613968) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 810734797835190300) (lf 12148170899) (lf 12148170899)) (node (lf 12322785372643846045710) (lf 1153044111562899498) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140203907735727) (lf 8707709972986590625834) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114358941237388) (lf 1144001175226703902) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339772813337) (lf 112158508154908) (lf 31339772813337) (lf 31339772813337)) (node (lf 8117540287063797563540) (lf 114358336749576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 1153019369732112434) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 9371630615761105649680) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 1080950780309930014) (lf 140200686117039) (lf 140200686117039)) (node (lf 1024093) (lf 93468018163726) (lf 1024093) (lf 1024093)) (lf 70927023841345))) (node (node (node (lf 2617368583) (lf 3490133) (lf 2617368583) (lf 2617368583)) (node (lf 127554691580040) (lf 8855193843688383250456) (lf 127554691580040) (lf 127554691580040)) (node (lf 7969930299079227113608) (lf 9372026958916594040896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 936838887815708708) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918813498284261508) (lf 954870333587488792) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412517) (lf 927833887449874460) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465229) (lf 15973638254) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 12616958008) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235091) (lf 95668451377198) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685041835) (lf 7379454321087469649950) (lf 12685041835) (lf 12685041835)) (node (lf 1777815) (lf 78074720927756) (lf 1777815) (lf 1777815)) (node (lf 17249001717) (lf 1098992666072973368) (lf 17249001717) (lf 17249001717))) (node (node (lf 1946361873) (lf 6641539514444890226704) (lf 1946361873) (lf 1946361873)) (node (lf 8657575999) (lf 7822284270745919422504) (lf 8657575999) (lf 8657575999)) (node (lf 843877) (lf 9445471637450629873684) (lf 843877) (lf 843877)) (lf 3178761))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315365901) (lf 7084369463003828371480) (lf 7315365901) (lf 7315365901)) (node (lf 44535388872717) (lf 1004384090159480844) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 93469628776486) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198713999) (lf 107215269134364) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460787) (lf 864790088797028380) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912858317001) (lf 1153044112770859068) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363565) (lf 140750105870396) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671562903) (lf 954870336271843392) (lf 10671562903) (lf 10671562903)) (node (lf 1126003272882405530) (lf 7527082316872943042590) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 729113) (lf 93467883945996) (lf 729113) (lf 729113)) (node (lf 8389615723) (lf 8781587032269226901566) (lf 8389615723) (lf 8389615723))) (node (node (lf 1351717) (lf 9371729694952907980816) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 7600923345159537033262) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 7674647256766074994708) (lf 1597603) (lf 1597603)) (lf 3326245)))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 756688302966538264) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302198343) (lf 1144013269855338548) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 8707610890496253411364) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 3473789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131404458746023) (lf 918817895189413912) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 14161313828) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 107763548586026) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435957263) (lf 878300893987373086) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407757334) (lf 1080969471201902620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 738665109437841416) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 140753058660456) (lf 16577880243) (lf 16577880243))) (node (node (lf 118757524684936) (lf 5829855753602429288464) (lf 118757524684936) (lf 118757524684936)) (node (lf 34638307647519) (lf 900806795214782494) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827019) (lf 7231970430594467725324) (lf 1827019) (lf 1827019)) (lf 14093884496544902529086))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 7084261376612771282968) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 7822338327135587500096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 129753378816036) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 878307490117713936) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 918821190502694940) (lf 16308953267) (lf 16308953267)) (node (lf 131405666967755) (lf 1826872) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407411798191) (lf 9445669807928862441514) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10134659219) (lf 819747502097350696) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 113258019799068) (lf 35737953542185) (lf 35737953542185)) (node (lf 729171) (lf 140746616209416) (lf 729171) (lf 729171)) (node (lf 1103514964915290292) (lf 9445579740334361378866) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87421577519247) (lf 810727101253779472) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325175) (lf 7084333443002902364200) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 129751902421006) (lf 6241820701) (lf 6241820701)) (lf 8658067569))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 6715398552731947221016) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443753096) (lf 8855365006862502707272) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1098968476816965668) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171471) (lf 1144021517937393688) (lf 1171471) (lf 1171471)) (node (lf 64325524332597) (lf 1144006672784883740) (lf 64325524332597) (lf 64325524332597)) (node (lf 62127843434569) (lf 17181696128) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 15570108472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136316053) (lf 878307492667850806) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845873323) (lf 6641611579735509680158) (lf 16845873323) (lf 16845873323)) (node (lf 1827015) (lf 9445399575458545303564) (lf 1827015) (lf 1827015)) (node (lf 17248985305) (lf 7674728343549600366652) (lf 17248985305) (lf 17248985305))) (node (node (lf 204817) (lf 7822131135164449013776) (lf 204817) (lf 204817)) (node (lf 11806492703664705601592) (lf 7822320299542938452008) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 97866467393556) (lf 1990885) (lf 1990885)) (lf 3326217))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 84122371432583) (lf 84122371432583)) (node (lf 25841409253391) (lf 819738703387082776) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 950362884863918092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 114360350015526) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 112163272884252) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915996881045) (lf 954862082686615580) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858284177) (lf 1098994320709419076) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419363537) (lf 129755123646526) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12282159251) (lf 107215269625920) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977629) (lf 810734802667208734) (lf 35738221977629) (lf 35738221977629)) (node (lf 1777865) (lf 8560054939110678544396) (lf 1777865) (lf 1777865)) (node (lf 2056435) (lf 9445795923012080205892) (lf 2056435) (lf 2056435))) (node (node (lf 125906229469349) (lf 7379562399781945344016) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 9371810776238875213870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 846758097833099284) (lf 7047258149) (lf 7047258149)) (lf 3309863)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 864774695634042904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512007) (lf 7822284278442500816950) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 7674611236765148987428) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071952929991475342) (lf 8855392002071987912728) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707800064226900869260) (lf 950373881590972452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361578709332567834670) (lf 130853293113386) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5435957257) (lf 878307491057238046) (lf 5435957257) (lf 5435957257)) (node (lf 855784546461073558) (lf 927851479636181020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726248130400632852) (lf 6936723444023752441864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 64329148440629) (lf 134156391448686) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1302683) (lf 6715299469142098378768) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 918821193724297246) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 8781496932788888633356) (lf 2056403) (lf 2056403)) (lf 9445881521099734106334))) (node (node (node (lf 11074117765) (lf 3440975) (lf 11074117765) (lf 11074117765)) (node (lf 10920940896786378440740) (lf 7822131139562495524888) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128107132035269) (lf 7822347334334842257472) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960214593576) (lf 801730897383931940) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 42333143965709) (lf 878297595049787416) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286643) (lf 86869740339228) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405532717199) (lf 14161576004) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 103366038880306) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1220629) (lf 1144021519011135528) (lf 1220629) (lf 1220629)) (node (lf 11511056563710617616424) (lf 1144030862041055260) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 974919) (lf 1152996279987929096) (lf 974919) (lf 974919)) (node (lf 2089207) (lf 9445831941913494585394) (lf 2089207) (lf 2089207))) (node (node (lf 999903581552459918) (lf 918813493921284112) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015642808479) (lf 9371729708147047514152) (lf 105015642808479) (lf 105015642808479)) (node (lf 14832804045) (lf 8781587005880947834894) (lf 14832804045) (lf 14832804045)) (lf 17249067249))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 2885984269) (lf 8855220865286147522584) (lf 2885984269) (lf 2885984269)) (node (lf 15772262603) (lf 1144027563506499662) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 8707709969688055742500) (lf 15638012073) (lf 15638012073))) (node (node (lf 87420906365067) (lf 107213658325020) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538661720085) (lf 900815587817930780) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436448841) (lf 122609505796152) (lf 5436448841) (lf 5436448841)) (node (lf 70926084186193) (lf 17180917816) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 954862087250813074) (lf 1144014371850010678) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819194011) (lf 7600842271570151194654) (lf 12819194011) (lf 12819194011)) (node (lf 1630359) (lf 738667308461096972) (lf 1630359) (lf 1630359)) (node (lf 140753999134952) (lf 8560226102284798001212) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 303139) (lf 7084306408210998558736) (lf 303139) (lf 303139)) (node (lf 140750441922748) (lf 8855364989270316662824) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 114359142055956) (lf 1990887) (lf 1990887)) (lf 3293461))) (node (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810447) (lf 7600923333064909127704) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082829) (lf 1098994316951322636) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 140748629475366) (lf 8389533805) (lf 8389533805))) (node (node (lf 6420178585566483398790) (lf 116561319460892) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 846776247694688404) (lf 864791188308672540) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 132505178579089) (lf 1153052361456877678) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314385) (lf 127556503011396) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6715326495144419672198) (lf 927851487487967304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389107765) (lf 8855256897381701435422) (lf 8389107765) (lf 8389107765)) (node (lf 1007709) (lf 9395699724) (lf 1007709) (lf 1007709)) (node (lf 68727329366077) (lf 9445804936808404729936) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8412526037914533249156) (lf 8855301925681393827856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 1144009971320455214) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1153002877057695764) (lf 7852564517) (lf 7852564517)) (lf 3440943))))))
set_option maxRecDepth 524288 in
private def p36076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x324010451d8a1a1472870c417086d437e0f38300a1bb1d943118562a1b71cfc3b050d78602435c1815035876e40d286cc6030be140862e29020a1af010c0fe50d58af2023c0998131014e034c020803d089e434e2af8190909f219c427483b913e20ea868c035019541760f5905ca1930e6486450cfa0ae21e229ec53d0a760c5a296c50f0a5940962879024a19b0ff4252487d90fe21f2865c54f0ac21d8281ac2ab206940be1de85c5205d3e3e2e3902e9087171c7c7480f82de171c0dd81970326037c40746c99cf208f4364480f829a42e2402c81f10092036407880d10ce222442188a3096216143cb50c984060c5a863c28710032294298c87f10010566287853082a305640a88020a18b171c0bd819f038510ee22e85a8864310ec2b1431f863e158419043df8f860f7a861c173218315d40c950bf8b2616541b55021876e408285ec3b720a542ee0478848a173020c03b8020a087171c82150b78ed6413a85ac035019d42ce35a90b090a7227c4298544a1631d143a485f0903b207c40e50af914a210643f8840a15b05bc84b50ab8b8e0ef47c7453182ae14c2826cfa9209942a61ce9066a14f15b427385cca14b03b47cd50a38a2616a2826c3b306d60db415b904ca1433e2c010509f89f2131a84ec7430ec121b640b85d110ee21b284dc60903f5425e2e39096a04f171c1d49065204e066c010449f8a1a159c2e6851d09960fc424f50998ab2158484bc3a31f1d42560778f9aa1270b84725509191122032847c7410e7a17c240dc81b113942362e283b10f42169c0de508b8ee61dc42f85089807a056c843c01701a5421628987710e35420e30186608fbf143c3ef508184fe3baa83fc5c50eea0ef43d3507d81da130a83dc50f0b7e14c283cc50f0a6114b61fd852ca0ef180c34550758a1e14b2432c86710c9027e2e283c50d5e1e9204ec09d000a027a81dc64d20753fb630f86031fd91aee35a86bb0be141ce39587310be141c63028736a0df0aac1b3506d85560daa835c6a10d4e17c2834c57b0325419e34c8792a0cb171c1d4817b0379418e2bd9038a0c3067406f81ba9023207c408505f8aee19643b2505d8cd6096a82dd04f20b3217482bc89f113941563a1817b20a70aac19150518e760e3c3c8504f8e760e6c3c8504d84ae17c2194c2190651412e39d838f2065412620d84549123224c4485047912a411428f484b90961e144448894a07b15ec81e50459112212a821c3b502f63e3a819c76b0f5e40cc3c890419122224c450503f8eea1cfc2e287c1074a1e8281ec16f032540ee39f85c50c8217c43b986a10f3d40e60b98192a06f143c3978fa30be11f8644987e09037227c40d503582e61d2c19150338f5e40c63b58784a05f05bc7c7502d8346119c2d4502b8e6640a62b98760a04f06740de50258b7e0fec297468f81560a34347462f8c5e18b42b150238ce21b0a810c775203f1d2c3d04fa583d218bc7d2501d8bd2177402b8222910f00f406948758156032a3fac03d1f16032a34fc7f50f1a221c43a869ea02f189480b40d58c161a42068c0d1000e035280dc5770ac540662bd81949f6f18ac3388fb7044d405e02e8226a02b15ec39f8762a02703fc808c05b0ac5403e0e98a1ea01b074c50b500b83a226ca4f0c9e10f6e278a40ac7eb111a2052804c5770cbe1d8a414c85b10511fa63f887e8a00f121424c85a8a00b107422a5003955e40060e48a1a9fff04ec7fec03d02b53fee24a85a89ff318842f84ff7883e00827fac3e70a320fda7f9c5710ac53fc630286609fdf011429581629fdb1bb43304fa580c608923b3c0451f491d7e3af854d0ecd3fae332868a9fd3068c0d080209fcf0eac3614fe58bca1b0a7f1c28b00ba096c2ee82269fc3071c4e74fcd83420daa3e4c61f0de63f32001c7c900053f7e307868a9fbb12643484fdb8ce616a2209c3eb092e104a7ecc3e70bfa14641fc4fd783ce010c17b82009fab124c24085a8900f222c40348858b4612823e5c7cb11093f4e3ad87530ac53f461f584129f9f018c2b14fcd8f361b0a7e5c61f0cc1220e43b88829f93079c01f81f89f8f017411147f191161fc27e2c1e7008e18540ff47e790ee1f9a7e1c6670cd216a210ec5f1004208742f880210e9a05f41934fc183ce184c389820100120aea7dfc005000e088c2ee825a9f7b0fac0238615081d3eee1f580470c2a10423efc5730a651f2e3e587de9f7315d40cb4fb7801e096a252c4a50b22127a412c46109411f663ec888710493ed60f380470c2a07f2349c03f01951a3e338825a820f1a3c2ea8692820b041400781069f6702dc2d44f998c561994365483190fe20c2221c5c31f3110e622184390ac53ec633886c49f5f330465f85629f5b19cc12d4fab86de3ea63bc87770be13e9e7c981c308af0674010445188ae152c2284fa587d614ac30884129f4719bc33685a89f4315e40ca48498af2065a31fc85f0c7b224c42445cf8c7e173c31e4f9f88b611da7cec46509911f363e688429f37170c20d845d09de130a7ccc41b098d3e5e3ba87a29f2b0ee452c46c99a3a34a41198d308d8f1b242ee86c686d315ec0cb41998cea16a20c7c1990a9e063a1b3c3690b4e0d9a7c9c1750336070a7c8c299044d3e3e0cf81bc9f1b15742a6809308a53e2e05480ad0b513e262f485d5008608027c3c13b0575) (ReplayFast.packedGroup 6 0xa3412d52198cd63f7a8fec74323fa0aac3b1831f06060c040218609048607f290bc0ab04b5485635884f10989484e1d292118d5e3e5a907c3f1093948363e2905ea4170e841ee52098d5a1302903c3af0d7e1e92902c61f2115480e2b081c2a3e71e843d291f30eca1dcc3b8861f0c0a17c2900d08b0f3d47fe058825aa3fb153c2a6839f20a547ee01f8200a3f3182c8fbc6650be147d6105824ea3e71f0486d51e98e961ae48f451f18eea0daa8f7c2990d8947b632f8764a3d7095c1b651e98756422c3d051e790561fba8f2cf050a3237a28f1c6b90d6617c28f0c60d081d477e0ce80f30375477682b91950f26035c1c481c0909b109c2b1447b8a36213423d51db82d642dc39d85451145476623084a2a3af05c404c51d5814e032a8e9c7750f4d47462ae8454a39f106c26051cd82e6065a8e5d061111547262c28478a38f024c0c751c580fa05c480c51c38af644548dd51c18b4a12828dfc0410c2210428dec417221546ee2bd91b98cb61d928dbc08d04a145262d5856709be0fcc8a451b581d200828d9c65b0ebd46c6208860d094103de0e180f181e203dc01042a780ba0a9a8d7c7bf0e7e1d928d6c42d086234ba8d5c08d031d46a639f879ea34f02340cb51a5856e1c6a869c54b21a5468e39d9144a34319542f8519f8c2a3f428cec561032d466e4208862a33305bc0cb5197899e442a8cad05710761dac34b878f0a7e12ca8c9c6650d19464602b824aa31f1574264518d878606f223bc3f108ed462e34a878ea31301042075187a2021e028c2cfb704a1460e2da81450e46147a8c0c5a3094545fe3a583c30f4d45f60298096a2f70ef48bb51798022056a8bbc7750f4145d624880cea2e7197c3af51718aba1d928b7c03b006a12928b6c03d019545ae22f85f0855b1d1c156871aa2d316143c7516784aa0db2231c4630d4613028b2c3650b51458e01b8096a2c3005c0ad515f801e025a25fcfa3097e11a28aec41b0985456e230849ca2b3182c345515788be16a28aac0910cba04cc09884510082454e05380d2912705f444951518ed61e028a7c0910aee197c890514d837e15842d387a6909b20dc4264d3d830634f28a5c4b3215e1e4a8a4c51d0c7a217c2e6514782ea00828a2c76b0f21450e0cf81baa283035c095513f882e12ca89ec69b096544ee22d84ae8c7f18fc28f513982ea04f289bc62b044d44d6303840ea26702ac06951318cfa1b8a887c0470c2a0802885c45b095943ee155831ea1ef16143c350c988ba130a854c743044d427e34c83990f2940ee105831ea06f197c22850278ed642a27f1c7430ec5000e03780030fa13efe20d844c9f6f00dc01d852e9f4f01642b14f91880e41d244fc0430a65224e0bb8020911b1ca481b488b8aea442a444c57b21f521fe0bd902690ef171c7d348738af243da435c73b2191219e3df903a90b70b8c88748598b86427a42bc1eb1fc5207e0f58fb6840b07ac7df41e183c20812153c1e91f2107960f282a685530794154420983c20822103c1e1040d0fd61f383f487ef0f9c1fb43f987ce0fe228fc50d0a3d146e286851a83e7077c0f9480b903e202a2c5c8670b15215643388568ba322342e84003911a000a411c88d10451fae44687ea906f21fc41b47fb90fe1fea2a2c8890a891fe644487f8901322244044835912620d23fec89f0ff9206640c88729057206441547d590b61f5240bc877102d1f7643b87dc8fb7222c3ed45d190d617422c5c8590b15151642a854490af215c2a2452d8ae216fc296512f82de06f2873c57b21cd43ae2bc90ea9fb300c47ec501783d2405a7e3c1e91f8d1a3e0f5868e9f830bcc7e04fad83d63eb27cbc5c51f2d3e762e18f9c8403079c10041ff83ce07fa208c3eb08211c6e289871a827b145409e41fb83ce07ea0fec1e703f907e60f381f8844b07a4112422783d2089a111c1e9044508860f48220843f07a410f45358a1e14d2297c50f0a5d14ce287853288d30fbc234440d87d61032207c3eb081d130e2e184c2884f0fb4213425b83d6096a262c5c3098913062e184c0898f170c26344c98b8613223d3c5c50f4d1e7e2e2879e8f4717143d142bb83da0aea7c3c1ed1f0d44b60b983688383171c0e041bb8b8e06ea0dec5c703791e862e287a08f4b17143d250c5876a4312842c74521093e4e2e38f92a25705b40c851298aee19643b141c38b8e070a893c41d0ac544961f98434a247138433e8f7ca243106c27b845488eb116c23a511f88ba128288ec0eb2237067c1dc81bf8b8e06fa88cc0350129445e27e844ea22b15840c951138b86106c2b151118f521e2c3b587c70f0a196438e8762a21f0b741728e4ca21b1d843b287292075442e0c98197029e42e2830c5c720c1442621e8562a20f146466951058cf21292823c723208d440e047816f109120e644c88671071411e28685bd0702411a880c84f113143fe3048660a1fb05cc0ca50478f0a051c82350fb8e7e1d843b2872b207543e606f80e5004143de280808f032220b62af8454883320b420c50f582ae430a879c4d521c1426e0f3909aa1e30f5476750ef90360f5a876c4f3093520be444882e8fcb207c3f250eb82de023c0c850e9840639c244ec89f113a1e42873c7430ec943960b785c701d604c40dd80770106066c22b507d8b8e106c27b907ca03f171c1e1901ea1c7)) (q (ReplayFast.packedGroup 6 0x170c2e28bb90d362f825dcc6990d2e2ee25efc5c30b8a2f945dd869d17bd33ae0d48cea9797012c0374b4b96962d541cb8bca96970e741cc8b4aa6a7237c85c89b28fd31fa499e53178ab6152498b9351038e07240e58a1f234e26ea9a8c55b0b8e152455981d103a628dc8d389d2a69f07540e685c7269b076c4d853478b8e07349a3534b8b8a1f1a9a4c223002a17c29a3c1d515554d160268208a643170c2e380a726414c9e1469326a687014c084532182424c829a0c6170c754cfe02e829502114cf6027828504114cee1e88cb6a673171462793378f5a313299ac61f0b86171433286ed0d81082630d8208a667071c58d53318d9a464a997cb4d0396277a996c9d3038a26ea995c1c716994ca60938250a64f170c2e286710c561b2a992c6f70d8d4c8e3b287610c8241ca990c05302014c7e0e38b52a63b0744517531b838e285a98ccaab0392285a98bc5c7169a071c5644f1f8c563f1a189c313196d3bee2bd87648a870b5416c8e628627332411c8c9884fb3bec750827d1e3d0c46189854306214c5611d8d28a62715dc2bd809a8fb302c4145825a818b00b41fa87d9018947be332862b0de212f48f7440f9f7a103c01d8250888311047de52618526096a793c82b0fad37ae7938deb05be38fa793c2c9058e3712727c3ad24c1390e34e8792895f105c26a84ae9bf31a6c26c84b09b931c4c15d4c5b9b9237e472782cd1e4d315e62b8c5509aa316a6f7c2d9058638a26e4cdc91bde0b647214dc985820b0c6e44e45a6260b641618e44a627394c1668f2898a7138426c84e718a5315e26784df18ad448e3db91228d531aa421084c0a62316fc22e84f10d0e101c24d530f888a181c01d841088f715a423d530d8c06182c3ae530b8ada13542e65309827202bc01053078ada4c162d785cca60729ec2968a7ca603017495752ff89b21a5c97e878f0a7614fc2e6919b09594bf645288a71082219425685390b994bee2ba808302aa064297cc56d09ce059297bcd811c5a09b477452f58caa1d8a979c763032a4b7601d8607088a103a90bc66b1d07183c3464e51807e034a70acac103a22912690c1d11481346e6908e511c2a08c468d4d219d0608ac11b8d209d0734ec1168e829d5721f44314e5b9cb608ec1178d1c9cb74b7468a4e239c7a09a46c84e1f9c7609a46c74e1d9dce38d412e8e9a9af319c490b4d759dce36241348e349ac7358c72d825f1b31358e131825d1ac535c67558d7504d2387a6b0cd791c3a35c41308d609c3b099c70e4d799b3a397c12f8eae9acf359c13182691c45359e6bc825d1acd4bc6003801702b94bbe002801102b94bb61178e2ca5d7006c00680d2a5d338bc77b826b1dc14b9e01c92e58c1e07f2971c28d04413b3630981fa9c3b09b470e4de99d9a3b7c16282c305823c8c6f4924b1c794b860e38b68a5bf022403e8020a5bb08d470852db838e2c2296cce8f1d8e098471452d7802e058a96acf8b252e032a6f9d2d51be6392416e8dc29be70b6c16c8df2a5ab3cb46f582e51c7d4b4e6be825f1c514b4630781faa59f00f40b152cd8b76030c0d642a78c560a9a965c1d314354b260228020a58f1e8c3d2874921154b162d685cca5870ec487c52c18b5a13842e652bf8b5a137c2e652bd81f203cc01052bb8e3a14b295cc0ab01994ade0218534a56b010c023852ea56717842f386c4a563175436252af844e1d2431587a6981716bc2d68c0aa55b19fc3408c0aa55719143558708a5531614256521fa43e0daa952d075254a41e2953d07920ea04ec952c04502b54a8e280865d08a94a862808fbca53f18bc113529d9f264a6c0e188770b4a108c261529b8abe05e4261929988ca0082812c57120494a5e01e80410a5d43e693990f8a52b180c1265293841a0a6a87cd0f9252349cc0e081bf02f2115a7b9c69d1ee54a3e85887a4a51b03840738020a517021403c8020a51300fc91f5287814e040a942c49702654a0e84590b38f4242cc3d1528189ea1ab438448198f0203048e447ef83e618ec40c87eea4ff168c24d527d8746067c1b5527b833e06fa93cc54f0abe114a93bc42301d2130a93ac1cb132949560489254a4e7066c0ba81bc862b0b2c18a51e7a3ce0fd2938c0212273066c89c526f82ea425a936c63b24d701bc934c7d510e145562809154a4cf1dd484c87a0a4cb066c2d4526388b612c238cc7190575451e0bc9146a4c303ac0df525f875a03ac0e0525d806a45f292dc0fd037d11ee2d983f308f549666c7825f1d41495e3418786a4ab19742808450a4a7494c92a8e9304d235ba92ac25d04be3602929ce2d1aba098c70d525184ba0984774524f826e05fa926ceed1b1e098c750524b808649263098200a48f1a647b9524581de04c282cc79520b21732921c6230c42158a918c5ab0a3d424e12e8ea29edb3db491890931e6d48c616582cf1cc93db673692311ed9490634c86e682cb05942e6523f8c1e080291ec0ed037548ee1f9851ca20344048185239954207245d5523790ca173291ac36b1f5a0d9a919c00704b548c61638f3e90232044454522f8d5e1e9244ec7432419059644e885c82bf0594004815ea45b15dc32c844ca4571894113522989fe04b2913c007012d48961d383dca44702c401048578162215a910c0fd0991487e0588faca43b1dac82351fd873e0e148fe521b8ce2) (q (ReplayFast.packedGroup 6 0x509e0e688daa25715d40a7912aa84b073446c534d839a4d32a11d4231e2e1bec78e54238dfe1bf47885421855e5052a0fc5470aaa0642a0ece3b28373c6c1308ea0a833363c28c8d52a82f3c041338e96a82b05b409e54139dc638c41358f00a22b153488a541182e20192a07d28904a150360f681e90649502e7718eed0a32376aa04cedf07a23bba1e6d40907a20f3477054099da20f2c767540788aa113c3038fd080eb014c01a809880e723ac4748020800301cc0008074a15f1e548579262a80b05cc8d3491b9232246c0105403925624b401053498772210a8aec0ef09ee45721dfc17b077e070291dc5a5037516ce2d9923aa5ff07340ed8996a32b07a49a44c578f624bfa5efc7ab232922263df888897732ee45ef4c5398a6315a98ac2392629427e39d909ea4cf05d40dd454385ba150a813c3bd24cd10663d5902687d30fa420c4f698b8a3da28c3c5ab230d4f1e30893c6a78b1dac9e252e38c564b8a728c0ab1ca146360bd918ca30715ac8c1481f851a207a925c2fd249550061589084a5531a5c9548792a533131c262842325314f4685384e710c621f43754749855607dc0fa93d08e8b1d243a2908b20d61e8a7f9c50f1fe512b626a8417095912fe2d480b3097d42f63a590bca7ff05bc0cb906121714ff622d84ae9ed314441f6857b1e871cfc2b14e698f8a0f9272fce691cbe0b5c1708e529cbf3d0c7b482db1cbd4fe69fc89870d022632734cf511cd20b4c7b453fb811a1982425c723109548de91b88989097212c28f53f98d0619fc4c253f787120f8a9fac73f0f823bea9eac4fd27a94fce0c58562a7e321f437153ef9be637f41608dcca7db1b0c26453eb8d361a5c4a953e98a024f529f3c3a107b535c693c88489ac7358c6b853e5838e072c45753e3838e22ba9f0c1c927bf071c45d53dd8cb6093a9edc1ef1ac209ac6b353d986be16a29ebc2c113073a441308ed892ff4e741f0497d92fa133c26f897e92fb260c26a897ca7ab0fac1f6808f0af2113a916c4f907de0fb49044f4587d60fb49164f338f621ef42f88f451e654f4e2b9852ea11b15ec28883ed0e8605cc2b14f458f621edc3d48993120e1cfc0e381d1125a23540b7908c9e6725ec79585c50a221cfc1f6857b0ac605bc9c54f2b918a07444774e558aee47b2723ce471e5639541638f449e570b0415f8e609c8f391c79582d31e654f4618f821104263fa47d4836aa79f038c23284c2a79b1efc8d453cba3261a24333879ea30f159c2e64e5b8b6a461c28f4d1b9cb6346a9e4c20b07660c9a9e3c52b08214f163d79050a7870eec8bb51a18c9246823c4c61f0cda17c23c1c7830afe1e22930c67f0dcd3216058867124c109fe6568cd104fe32129e0c557274a4c5c9de93bfa73a0f6a9deccbb19320974656539d81564e661d0905ca723003c065534b800a003c0675317997632641358ccc8aaf155c9cc934b262e0c4c9c08ca8a62f155c9a593908aaf155c98b4413808218342095399a6964e9465d8c9904ba09ac6568ccd015641741d9906ca713072c4d053838d561a942f8535189123ef29a5d3890aae4e0c2ab934b2732072c9a853898aae156c2a4939d271207f29cec6130c124e729c4c04327114eee5c681c7162d4ee69998b9092a300140038108929f253c4a885f0a7430bc41b5538d932e074c50a5275838e072493a534f971e0724542534b8ab615248d3533b969a072452645578aae4cea9a3c0ab20b932f60f681eb06dd322e38d85f08aaf155c66b83d5196d155e2ab8cbd0ab21524645876327564d1c2ac855b19524e449ad938105560ecc1914c8b8aae0be43aa8313268d155e1e48cbd0b8a15242ac93a10ec60be417787c7049609442ab8c8b06920be464c8ccd04c232b2645c59b0b320dc4347934f024e1c122abc3c9197a17142a4855927421d8c17c8251006a1f1c37e87310e66104c9a593210a92155c22685590ec60bec9c685c3196e33146648cc119a2322c642842d030a12ac54453b780ae02529dac5dd04b54ece09380caa763002c069534b8dde4d2a9d7c03f25c94eb62ea81fca75718249d3c03f03f94e8e0328020997b4cec63a8cb7079a32f49d18ccd04ce4e9a9d1c3cd197a0f5466b83c927560be49d153ab8ab217142a487c70df21d8a9d4c62504410aa638782a8a74731d49d18c9904be4e9e1a48caca74b31d49d1cc9904d232ea9d0c5c50cb61f1a9cfc609048e4e6a9cec5590a921d8a9cdc03903f94e061229380a733171c4e981c71375319e3da8c66a72f072446d5371a6e2171c0e3939583a2290a9c9c62b04494e4665b8c99046e31aa9c7c44901314e362ad854903254e2e48f81c711dd4e260c99383a706071c0e48a1ea70f1894112533ba67632ea9c2c05700a60a7a9c1c5c715664dee0e88a36a6734ce49bd4ca9996e32641158ca8a70318949bfc05704494df60e38b5aa6f7171c9bccb8f26ef071c58c5375839228a29b9c39f07b54dc62e3936f94564db60e48abea6d72c649b4c1d115092fe634b8bf8a6cf18ac110536580ba087a9b1c2b10e354d866548cc9046632da99cc7b70f764ce25fec7ad17f94d7e50c81c9155941b62cd859920d94d763d68bf6a69318949a4535b993232dc115823704520c4c654935518d54d6602b8222a6af015c10f535580ae2f8631282229773170c2e28bb9177e) (ReplayFast.packedGroup 6 0x3e42918c567246150560d09414a99f1404a6751a58e8e4692a2fc48128bd16ce2b485b280eb048403a52678336499a24fc5ab093d1d260f38748a6a723749a952d58a1e4b5297cc7b125f137a615e8de8a53705d494d55718e121224381467788be19daab7c2f32adb1c4c39b51718a9645c2ab5d56b0f6a1ef4508556b94061ec44ff55698dfe1be425255678c8e1074226556598c21ef46245535aa6a2aa262ccc310f6a3162ab1c6952ac30eec8e9555f8d5e4f32aaec6130e6d556e31b93d0aab30dfca9755578e821d92aaac5af0ace212aaa9c6092aa3010c100554f841e093aaa6c6470ec9552e335868aaa93182c39b4407a492101c10055478eee1de48d08fa90e821d8aaa2c3ef07d6128aaa1c78105ae1e1aaa0c76b0f0d54fe32d8250a19b13f486652a98f2a14fc954553d8f7e4082a9dc76b0f2554e612a80b8a66f2a143db8a82982f305c62887b7189d305e3d89336982b1eb45424c139826305c3db8c1498271ec43d68c12aa6f54d455387b7155154d63d887ad154953e619a886aa9df53e4a778c2ea9f3139ca7c5533a3420942a98c4f3025954be33f8786a223417c2bb9110aa5b15cc83d552b8cb21142a94d28d0259549e1ce8e42aa4b181c38255058f8a0f72826c3b32a0a4132a91c55f064d50ee27b943aaa4300fc95c54798af251e2a8fc461017154761318ea298571a5425644db93ee136c6155517aa2e27dc2768c2eaa37128c252845d0a11546627484d513f5545e27484e713fd54562d79030a82b0ad4a0a526383da498aa89c0ef2a2313cca87c45d098954363ee8826aa1732f41b691d30d7635e2988c50f0b86117427886a9262110ee2e1843aaa131024297521588ba48527becf630efe3df2a23c20f049503d607a94468d6f0a6c15082190d6e17c2a83c55d00c9541610c82a28c7718ec1fa9503904621baa80c45d09de473aa4bc3bb21654c469889496a14717c47d490a2a9ff1d2c1d587a4a41311742789208a9fb068c2d454ef89ce53baa7dd28d025153e626c8c2aa9ef071c47650a18aaa05c485054f58842158aa29c5ad28a550fe270943ea2cf3fa48b38020a9e71a5c589432987660ca2a78cf8b01a51d163a287a0a9df135462054ed804e17ec0f954eb8276010c0b153c7808a4f1a8cec54d233953a641d9196a9cf010c0fc5421829a5082024c57902aa0122a72ceab0dd1538e0f681eb06cd216607786b110b120c64188862899b49dc7f44435882e133421a54e182e642eaa6fc1c9039a071c50f54dd853a536e15094d980ba0892a6bd12b0041435628090d4a9ab18343059074a9a700f40ae54d18c1a1a2aa67c55d0a9a1974a4050c989e6432223bc45b08ed53360e38b0ea41f1774345451b90ca213c2e6851b0996483aa65c5b5109553261d583e2a98f219498554c58bd21a2aa61cd7f04ce3a4289ec417227953061bf889aa90f16d4a4354bf89fa0fec24e501180be4042a5ec89910ca429aa4ed49d0a3952ee0298020a973020c0c754b789fe04caa10c1a1284146c68d8849ca96b054c0c753ad807e02ac9d6825aa96713fc2524407880e14d2a58c72d0e3552be22e84f3094150ce2af8196913719fc3c14837812204ca1c6c391071a2b6a201c05d01fd01262018fb7252e4ad402447e38fc61f9441b889b286552b605d812ea37b13348de54ab827e430aa54c3fb0ae23fdc03d844ea94f0fec22854a58be21a1422f82570ced528e0538132897312e42b154918d7e5242a50c87d112d527e280870aa93b0fc4228513b899e44ea6ddcd911a6e04346dd5407883613dca03549ba172063a7d0c0931f4152662dc837b24ad11a633a8468a92f3ea42d454959eae11cc6cc5211877648427fbc3ed1fed50c61059430a9271834301844ca9231d2c1e087a6a45f1d2c1e0922ea91f082c124548d8d0211e2a45c74b0f3d522632e8704a90f05144255485841a0932a41c37507ad10962128630888713dc2214f7b89a2036c7bd548181221152a3fc133097a04a2a3ec03f289551ee7a382df1cad37ae6f58e4d1e4a0b346fb5479a4f20642a3bc62b049d51d63178224a02f092480b8250a7db17841f685e707de4fb2a39c05301fd467e023919ea8e3010c0ff546f8d021baa922c4f7248951b6048824ea8d7010c91f5469843e0884030862ea8cf1a040608d8a99ff2ee467f546583e238da69ecd131a79518e76782c91d7944d621f9134a8c304ec1b5545f8c1a19a4344545d8a9a153c1914fd180a60252689c1850312344a722c0411fa1372e7228dfb1b960b046f8545b8e961e92a2cc5490b51515e105829aa8ab182c30685349a7b34f46fd4d3f9bfe060c69f545388b6133c34e9451a5fa1e5220fc41f08a9513e26792c4a4271f0c90951b581c646d2a26c7c307c53f167e28450a897184c0ff42e983e20ba2a24c4f909893fce2e1841b1fe5511e07d8020a88b0e947cb5191a3220942a21c41d0c6146468c8809687bf0eac1ef54419ec63adc1328f7ca87f133c620543d8ed60592a1dc41b279d50e602b8098a86f1314264841b0a1550d62e287751f660db240cc891106a16e43418818a4c7079c17f4a0789be281a7bdc69b24c53dd6002800701fd381e7bd8e070a323dd2a19c787239315fc8e45431876643eaa17c6450ca2422aa16ce3724a23a72a15c3ed0a22158aa14c5ad214d)))) (q (q (ReplayFast.packedGroup 6 0x17e601f964d05ee46320a4c5190bf204d40a486831c09463606880cb091e005c0b1815b1feb15d483a487180623fd2437c5bf23190fde28c950c855304d4154407190de21c41fb87d500e1594e2f28736aca3540c2e7564f8bca1a42291cfd705f2593439b95990a464ad2a86d50d0295593617c9248ac9702341b456499f6a14ca9e4c173279147b62bb874323d9591e3d483e2908f211c2d952b78f8a0f8a8c6c047256d45fe8c685a722fd59168a38562ac870234094483f907a20fc31e90910a7a147a8a5c69d229557a6af49186ac831eb43dd8c08a4af1cec5bf4ca7996a32c41848ca6a2d316f41c1925696ff4c2c34e885d1076415c584d169095929d65bf8a7503a22c22423c847107646f2b1fc73f22ed4a5e07590f9252e3edc094483990721e1a8b2c36322c958f639f917aac771ccca96563987720702b1bc65f2c5941e60a89078ac6b15ec40752ff88923bea044c0890329308601c818e96ff2dfc97f90ad18414bfe0ea8b08a5b705bc83092ff21712dfe96d8b7eac671ed41c99452ac6315dc3b255f58b5a133cafa562f82da41a2a54d62f0b4a165427e9025297e012409c958d018e52a40a8562f8b4a165427e83ff01921272b16c57708a94bde30992f6887b158c21e8196ac5707b40f4831eaafb17d4abe5629833e1dd41de836cac4f16fc1fd849a8e0357b43805625878a03f43d385a30b4e13242af81c2ac471eb450156218f5a2722b0fc7430af6439c3b086052ad958760498848ac371a6c143561981e20a3c939561784a2093c0fa820d22cd5856283852d0a11584e0b781baac23362c08c8d32ac1f044c0878d04ac1b05c47d3560b84ce386ab04c5d3241d581e0f481eb053d581668481191a9d42860b690a0a0ab0ed482a46218c42490c21c96038ae6104280dc6610e86406a928ce2d24a23a4a72dc5691cb551ee0ce81ba9c7f08dc1188e129bfb1244068485b9bfa216ca3d42e185c238fa165c2cb1c913c9679282c505b63902792ce4d059e3c92b00c39f1f0d3f1628086591f8a346aaffc6f52bd957ae41d9057221614fc3c7552f8e860c8a4fec1730645275e2de83832a5d270e1c29372935357ac4fe89c3135242b44eb55fda0c644b401b8162abf7174c31287370ec557e61d683daabef0e9c1f149c383a2270a768cedf07b23b42833c76b20cd57d634e845b25fa390aaf9d01f0b4e4632af8d1a1049556ae8ab85f0ab0756acac150538e86414aaf7c063044557b64338771279957ae0ea89c293af275c0e389c2abd3568442e55e786f20cac1eb55e587720daaaf1c17100fe2122759cf6b1cca098475955e18d0e17c2aefc6030ebd57763b587ab0f1d576e1d0825a8ae3515429a9079092e15c48c455d9851618947e355d78c0e1042722c6071c89575631287e99f4a0894030856283e71fa40f955d3a2860f1aae8c0cb015206ea9a6d34d039a071c0e589baa69b4d34ae7c1d503a6274a9a6d34d1565573600780070131359e4db81cb155d358600780070129356e6b08d6704de09946ad45ff8bfe0b9401781f2ab97001c0fe45f78bee07caae4c5a70385571e3d795409fef15e47fb802100fe113a92dc3ad24b54c0607684f926014aa682b883b0d2e56840da92a8a50f014c943538982de065c9ff92ff824a475e0cd81ba9e6f05c407281ba8093023c2bc85bf07f6409427e8049089e053c7fb80c722b51f2e0c991d7031d1c9e0e981d51341052609a85190e1e05243e587269c0b0524a8683f89beb37d416c82cd1e5d37d66ff82c11be90b7e1168e7e85934bfc9c48a36858f38141638dcf0592392a163c2df058e37d2702ce651c0a0b3479b55c59a9210c47ae42f585ea3e1aae1c5770a1557060a9928cab7f16ac2d685b1165556f67d282250c4a114aaddc1c7176156e60e38b50ab6f246c0e38072ab6b079c0f48248ab6724340e388dcab6309441258057044d56be1de819f22ee3e5c2b08c8503853c9e2fa843100023c9c1fa55ad87625132ad5c1bd032e064c0298037261156a601c95a78c1207faacad1ab011a3f5c12454718a2a143c0b14f179e2e1b5c78753a1a35602347eb8250a60305bc83081bb0262066c85c52f785fa51c2957c3f510461fca1fbc6010fd6208c1fb81f2a4074bdcaca4f47897e480a79ac19f0eea41fc642836c9e5b0bdc9d04e63a55e4c040bc81c282b315d40ac4749873e1d22724ce631c923cd41698f2c9cc7569c73182c11e8d569e15f82c71cad56963a193c8ab4703ac86255a19076415cac351f387561d2c3e0857323e5567e1018286ab3b003c111559b8af61d82accd3d30e6d565e02b8241013537166e282d11cad4bdeacb8d8b04d24bdaacbc26b04da3602acace371aba09bc97b55938c5e213218bc73b062d3efe2778fbeab231cec3da8164ab1f383c7a982d91cd9563609c815aab17143c2898736ab1305bc8a15587896612c429f9168ab0b1ac4a89558382de0702745c39904063a2aac0c7750f3d55fe57781c716d50fde0a283f6aafb10c41fa55178216545a6fecdf71bfa0b846e2480f901e066c9ff50338e7e1efc8dd484b8b6a1c8c425853b206555ee33a825aa3ff19ac8ff557997ea1edc5f9557792aa50360b98743281955d63298647211555ceab987b50f763192ab9cc490f5a312a62ccc590f5a1eec619524f80b6493a7c8c72f0ae6) (ReplayFast.packedGroup 6 0x23dc2b68417038e25949f0885d10764ff40d995b720ae1cec827858310a54fde11c8d14a1c3019c31990e0a7c7062c09453dba8564bf49ed81c7121623cc0e3896527c2217441d90572b4212b40da85850f254f862b692c5260e261a9edd42b1246248449a85ad237a20ec42e93db26154d4ea1588cb0d2a4d4c49189210b5a46f441d885d26164acc81f893527b71eb449653539b7e179c2f0903f12ba1b2a455c8ab27b54bf639f87bf2b0122c62d6845b25fa57ac3c7885d0a761732455c1af115622c40eb81d303b64d4c46253d58aee114a458d0ad1156075cb5c48aba7aa22c485688aaa7ab22dc0ea88aea78716b422d876b18ad23569e188d527aa22c69f188b0a7ab235400d80152d8e22aa9e1c1cb03ae074c0ed88bb26a7236c85688eea4af3ccc48149178e76245a584c73f0f7e4f0a4aec7c52ccd246e34b873b0f1d245e34b8b0891ab246c46a891712ba36fc846858d02e615ec08583eb001a007c00d85d9073e4734a0290532bfa4d4c0ff9075062637ce3aa83e292bb071c46a4917a7c22352487d42b1299235646a895d2d56246c46588db122e37cc1f583ef0af64f54846912d280a24842c68067121e15b426a930b093a218427f882f125218dc870491791aa246c465800d0bb25abc48f839f24ae15ec9ea908d02e64734a02892120a6049c0fe890f09aa245c0f88ca0a4af236c6f9c1d11179246eb3e895d1196003400f801b002a5aac48d93f71be6242c039839b0e76241c3b581650ada495a9fbc1c712375aacb3e895d11aa232c006801f0036005446d893512361cecb57891f125a1dacb6189290f8a50ac490856d09aa4fdc0b256c38d2e5774453886503a2429c45e93d5124125ae1f5800d003e15cc2df907512d65a4e2df93d2acfb235481f95919b7e4ace46d81d5123d25763d4895d25661cfc9e152b392ba1ea4b3396ca92bb23544ae903f1b7e24b43dd891e9b7f071c0e688ee92bb179c2f086cb12ba24d40e3896492bb17ac2f785d90bce178479987ad0036005408488cb0bce17ac2f085d9125a253c4c680db0d3a13fcb3e8dbe91ab232c2f385e1223a264c365895d2d9642b44b281d111aa1eb446b4965920e1eb4485495da08644744ae92b312ca255c85681d11181259688e904312ba4acc4b2897b215a5b0a7b7c38507b525964b28947215a3d160e888be92cb1cecb5583990d3a2dfc0e88f4527aa42b44b24f45918a231c1d18f4509fa3dba959d6ab001a007c00d801511de241c6f9890b00e6238c856873b0ed60e64b4988ba92bb410c88e96ab001a007c00d801512ba07546f9890b00e6238c1c7873b0ed62dfcac8925791e615bc9ea88ba93271cfcb6492b320fd2576b5585e70bd617842ec890712ba253c0e888d51ed24f544c9925713015b2eb6587b50f76264ab65c9770f5a25eab64c73f0f7e45eab63d5892cea040ab62c2bb06e15b0e0e888d6ad83261cafa8992ad4f0764b5356bf81d6584ab5ec3c3203e05ecae456bb8532040ab5cc1d31175395e0e8890a9be7135426c88f32856240a6e2ce571be60b141678dc4a7bf4f7c45e53e589aa57a2455c8ab03a222ba9edd3e51162074c46d4d5ba7b6356a6c1cd831c5d0b8672496b905c23c92b5cce4905ae3c92b5bc7c523755ad60e38902ab6f003400f801b002a56dab55c5af2d550b7e16f8e59046239fab59d0cb20d15ac6391904aad5f075446d4f45899613647a288d2ad5b076c4d456ab8b62241ab54c1d512155a9e0ea88ba9ed305bc7b4567d919613542658f45130150ae2808f44813f1cfc3df809e92d71ccc0ad49258ae61d0ca1548fb8e664fba465c8cb12d6075447d48cb91f6071c0e88925215a232a9f7c5752cf9395e6f993ef05860b3472b55a9848e56a2b52c7430b8e05eca1556a38b3e16642b150f38ada43cab50c0c9010e04ca6c1cd8304be3a52b4fc66b0fb15a76622869b17ed5a6e0e98a02ad3307c4715484980860bdc0fc482d909215e4416556f8c2655ba86fc04303f943060ab90c0a1af437c86b5697834a2b6a6fbc08d24553446b4b8df703123442b4bc185030634e291ad23504b6179415d522b849248ac128569582de592ab49c56f02c95a4634b95eaad1f136434b95e8ad1b196c385568b8732514ab44c1bb0b4a41f2b43c0fd24295a161158ed6ad071b1c79051b98e8646e2b40c5a5093559fe3a382b706451af635e888cacfb055c299567babfa0ad4a9756798e7658cab3bc1572c7559d60b79348ace703f488d5087807a421c0ae5671a56a4922ac9c1e903ce092a7e7cfcf2b2559be9d48203066239c2b36c1d31351499628a9264acd71d0c2b156698e7a566a0ccc19906e1599e1d083e285eb1c4c17a55f782e6065cafb9358accb05c40cb56638e8219043b2566185f23b32b2fc7410e7a47e2b2eced51c6608ac73b51f98e1647e438454f982d253e2b2dc3a307c54b2604790bb2bc6063c0b692c8aafb00a4abe54c98f525322b2cc5730ec9595e27f8690acab089c12745698ad2147a68fce3f1a3d51361d2944ca40b1cfc7cb92050f4109de7398db104ee3a4ab20c29726cd4c462df9310a4d308849b2821f0bc2001494845cf8c061bb4345406f809610c403792690b9d18e61a5834d200d0fd62fa842d0dae0fd4a818638aa1b2ef43dd8bb6a31b59046035135891644d2702c6072311)) (q (ReplayFast.packedGroup 6 0x5b9658881d914455336a668b84ac0717142e186c68873181c21c96030ac51c6e159871a991707ac1ac8c8aadc716fc21d56e18ae6158a88fc5bf223d3696acd892c9a97369408c8d4aadbf15dc2275579aaf21eec3de8bfaa50705a436292830d815b761218e08adb7183c7eb48398b0e162441c8478a51f1dc43b986bb251d5b660f481eb05395b5e3b8877320d64a3ab6ac1c72da545e60029178ada7074451956d1838e2452b67ce590586392ab66c1d3139d5b1e0e38b7a8283051c0a08a80a2c3001c8b056c3839626e2b60c7c107c55aee1fd8fbead73051458a56858a9e5a1486556b583a6276ab58c1c714855abe0e989acad53071c57d56a5839a2abab50c1d5155d5a163028764acfb184c845565b839a2ac2b2cc3c91259594e02195a6850b39cc1428eeaa52b183c94a5625839a2afaaf5c1db138d56de69582351dcd565e1d9905281ef0ee407b4b47977e0e6c5a34cfb86b20f6a67ac66b0d2132466488cfb0a3233d286cd219195514460f585130a224362abdc34f064554560f585130a2219ac30785f0aa17174c9cd50d98cd64362a84c28d26b1537e3329158a97f18ac14b8226a97709049ac549783aa2c0aa2cc0390401514e3668106a8a315542a38196a86b180c37d8660a3ef187c28985110c0647daa15c6650d89506604880d0a7db071c51053eb824e37f29f4c03d28e10786248850a809f013c14081e0a7b300d42888515014e52ea792c54728b139267248f251ade09946c04f2584de099c7494e499b163a741318ee89c07530c76c4d5ba4960bec6ad4dcd8c16562a62ac5d30baa1b0a42dc4e909da31523cec55d0f3a13022a1c0b101fd0b8642d8dcd0a86371c16d8e0285970b2c7928e4885970b2c1704dcd90b6150c16982d71b9947c61b093d89ff31d1c7fc4f4582760572393c1d90e4e076c4ca4947a8323612489cd7f1c56097c74848e3833e47c2459c8b3128e075447148b39166244c0e388e2916722cc0b480ed07460704471816f1e8922ce45981d311c54f6e0538123097a0174b5d53b38eea525a79ac3bd1e693c9e0148f26a6f713f4b504f858c023e12154c2d10551173e33285ce90e317f443853538072565a965d3ed02d111a605b8468a56702dcabd4f918b7e3e42916d22d02d14a8e1458fc70bba1f62906c7752a1544469069110a09b581c826451b8ace146a10ed62b043947a68f494fe880f16fc20351e5834650d27cac3a31f2946963d69514a0cf024495143298e9a0ca2806c5bf297d402e17b804302b53e1601983f89ef31ba475591869e9f1d043128efa9e77174c2ef87410c92596439b4f2384320c9a78fc03523a93a1e536814315f939e63bb91a49caf00d405593b29c1b5984b244e0985323c7a4b0c9611356074c514496183ae25826dfcae903a229824cecdf91b7e26726fcd2cb1b7f075c0e889b693cb16fca844999a3ca3c8a4c9c6d314e91b264c986c91ce2264e4c98d29046a3b5a4c9c233046234c24c4c993131238ac1198e349327384473882391cf126261179684930f171c2d48555037926162ea9652930307ac003801b01624a424becf3b1c120b0c7a7496183a227124acc579011606424a9c95303ae40324a9d00b133125366b68d8d050a353a4a5ce7b1e320a146db494993ca1eb44f1494395f61eb457e493f958a080c576492da9be24b455981d9142924b60ea937a921f0e8c076927a8f731ee41c9906691af1afcb1248d58af64662469c567208d232e0b1802102e2222a464c3a507c5214e7c288531ef114be83a82fd0a5d14d617882f30a69231e1c288c187460f6a45fc69d07261e52429c5191c19160e83f8561215515fe1d08f6e836716d40d94545914222444eb41b386f25ac20b4c8d5115606cc2bf81690b061514b6496a88a8b15fc42985831196179c2f089910d8222fcb3a8544917f4fac4a985e1002a410c4b0822703b2235cb4a893f0662080c7434583833e232c22d85e70bd617bc2f085d90b06214c4c8897b1e6642b41d18e4f037e235c4a980d70ade37e48cd92c090a744744c94583ad9225ec85685459cae235a0b4c8d5115606cc2bf88cb02d21ea43c5965b2d9505a626785ad08b6243c496873b28a21cec48788c1099e16b434b85450ade05a42e6816510ba160c4298417223a23222a2c90f1182231c2b68417099e16b42e6816510ba21842c1883b27fa151406b81672b1207041dc88be918f250cb3a88d32856231a4a1c8bf129a4fa44a4492d9182410c88e8942921f0e2446084cf0b5a447493d8f8f117e035c2b785cd10ba20ecad093fd0d2e232648789489183133c2d6869d11621dac29f945316fe0e241cc927b01ae568442e8981289e15dc2b796a51f1e230229fc4cf0b5a14ec29f85cd2336442a2bfc8cb125a410c88e89591326252c4c4869d07321cec4be857f0f2a2294453884110ca173429c856f0966232406b958892fb1eb44c3492d919613644be942b130915fe2bf85af2d8106ce46a81b3125a36fc0e388f69b7f23540d992b3125a40fc6df52b3925a5ad449692b3038e242a959c8cb2786071c483492d9196248c49492b3207e24d49e1892c836722ac46a88cb285625f49a993db03664bf449a869d12265abc4ae891e8367232c46a88ab285625f49a981b31b7e4f863e288f3873e0f8a0d9c1c725fa242ca1581c711e6) (q (ReplayFast.packedGroup 6 0x438e8719777873e5dc60b990532cf5463e22e86bf231e5582a44c4fb2911438e856903f2ee25ddc87190ad038e2df45d58ba90a8a2d843b585b103a626a44eb888f1132415c432891b214e2e8c84a8b928a8b1dac2a2909eaeef5ddcbbcc3851cd15dde87197758f8a42b46e98e69256e0d1c6f450e3a15a40fc8719771838e2eb2871d0ad0f5a071c5d548cd919a438c8219730ab431eb459e556589b25682871c8cd204f410c51f4bdf8e7e1e9a595c0eb24522a2e06390e2919f15842a7865b0ec523365498b2b119a233c59e90270b5e23f447f856f2e62075c0cf83a3135206fc727890f21f2035c5998a8b167613642e6885d17be318e81f8b3e951703245728b0709fe52dc9bd808526ae2c8456884d5040639da467c1d1119b2a4c5958a2718c629cc466903f1545233639d85b1119e233451f81d3033e0e8c4d490f91c9e243c52e937b15322dfc54552398aaa0702813c1d9162931960e88a2718c707545404b2b8f522cac631963d2ae5318e5958c630f52409c55181d1167d318e3d68b3d03a22a825cdd5650f761edc6234b2b96562e6a61bcc630f6e31925cdce15207e24b2595c7ad24712a4e5959771186e071c5cd90ad15255dce05e8d80aee3075459556ef8f7e58fa7a3c7751e8d5ae632d96ee9e8f067c2e383bd22f63d1c7cb5121811e4482549c1d11525531ea6388a6a30b0a547e34469a266480a18ec46923e10c6e18d831d1f9d317e0aa94b8862b4ad48c2416b8ed61cec0b5839b209e2284451889121221e043c3954306292fe65fc8c5f0d362ffa5fcc69917f14ec601f95a682830504b5c8a1ea47703b4b9d84f9276248ecbb7c131006a04ba525d73b251604c219cd76f06720cac525576f978e0cbc5264c15982a2a1abb6c7ad17a95dae93b845d2eb95da66ec8edd2ecb0b4475e53b181da13e409780ed2eca157c9f9845d27615d9e0ec88b8aecb03b48a1523b81da008494d923b24ed5d8eb9b92ceaeb75cf4116975aaec316541b74e1f9c3e3bb279fce991c6609747724f2f8156221a72cd75d270d392e72c8f2f1c960b6c79f4e6d838e2d5272cce6d1cb20b3c7a952d3a5a63a3ab87d2d913060b0cb87575f84ba3a5abaec005001e034a936c04d0c3249b2badcd2b04ba348abacc54b0a9a18c2037c02900dd5cee1f7973aaeaf3a6c6c482631dcd5d567718d8504c63a5aba9c2430c4a5362ba7ce3d2e9e4e0476f822b1cfd5d4671e974f9a6e08dc76f50939dde424c71e574d87da0fbc2608168a85b4944a168e3704ca386aa16d25104d650b2ba5cecf1afe09bc76c4fcd855e3f32ba4c3ed07de05a427c97488c871aac3218708ae6b02acb9a57498982321435892b309855d1e058812eae8b394409457438156576aba0c1d103922aaab9fcecf1d220974715573d9ce60974737573b87da4fcc0b44e239c463bbab9cc6b102d24e0a9d8c0192761518ea3197391bb1518ea319739ae720b541618ebeae73376c15f8dd698eb32ec63a826319595cbe944972f247d5cde00b800901a55c3e6e8970f1b815cd601a80d2ae675b548015731944e072455d4a3f83a2071c51f572f807204a270ace15038e5c9a9f9c4f9098506360c6947127e55cb60e38b48ae5700440028162ae5300e491f5727839228b2b92c0431add5c8e34c8f18ae4303c49484983930638aab8fc1f9109252e26e9c1c716e534960e38b7896df071c5b74d0d9a1a060c0c28d249a1b34340c48dd2a89303b4a244beb97d62b640a18a54aba300d478f95d08d53117435456fb80724e7c924875ead9f375c6f382c51bb1582e01c824103f1490e1628ea09ee3354c1338de29e9748fc7014f39ace241d274acf391e960b147b84df59c7a3a8c12f8d909adf5bec6aecd5d04da582a6aecd5d04c235ba66cce951c5d32ce66c8cb318e1373e6fa96cf1b9d32ce65b82c11965336665b8c99058209b466c4def8c5e490c4c442cd9bde5c7c6ec82cd1d795c7e16c82c11bad37be7158def1b815c7600b800901953a5677b82611d294b5e00392d6ae3700dc0ad571985b231c2b87c2532e1d0b961728dd8ab1f563cb8c82db05ba373ab8ccdff05ca3962b8bc6091fad5c5630991faae27090c84d5711807207e284ec57b21395c3e4c182d92e1b37441308de2ae171894b84d359225958c639f9630a2ff1d2c0bd832722fe38240e056ff82ae063aa9ac7b72a693f965698ad50f562b5a5a5c5df1fc91c661b3871906d9272e5a596ff13955c1e0e58b52976b1edc5f34b4b838e072c4d94b4796962d1c5da57058b7e15cc83a57039dae08dc71a5701839a2b22b7fc1cb03a62aaa8ecc5bf23b11d163ba8744a24315e48905595811a56541248609049d5bf600281f5245504ae2d28595019213cc076849d007604aa876c45d21d944c62709130a5bf4b7c0c750cfabba433c37156fb9c6e3a7412f8d8aa65b3f3c1924ea79b26392c12f8ea69cdb0b041628e6c85930b240eb932c9e8b057c7a28300a9fb096c95994fc8caf195c7c656f99f16221ab7bd1e504b53d1e2a98f46ade75bccb7b8ecb058238eab7bc2db058a38a2b7acd7d058a363ab79cedd1c560b3c75e4ec39d863b541628f0cade30cdc1eb56ef8f8a46ccb2f8764addb46843af532d8592076499648e3877a238ab75c29300a612f409280b102055ba60c1806cadcf28a450c869b1449) (ReplayFast.packedGroup 6 0x4a360b4928ca3af475c91d567b811e1404b16566d811a233c1b4557b869255ea991d08f26454886b9c83ef244205a2ae4c16f0b8e477c57295c900414f9634e93e498531ed461456398f76284a614c7bb1851587e23f80d0a80f145ca0350ef81da56223d9c3930f6643ba568c16f0b8e15ec9ff8ad1033648f2877d09f065643ba4fec74313f9050e0a3814314d557be0b88077032d578688e892cab97071c4cb55c998ca58328b5d47b00410ff625284a107fa45aa9e4c7432791565e0b99596a65b158c31795ee81fb03f44b64e87828e3a1a568c16f0af61d0c56890632bfa440c28a813b26593fc63b08ff10ec9206e40d96f0ab430cc4877553984063a32a88d0431259528e1c9838f14ad4406880851e98cf1ef4633548d8e8605ccb0f832298cf1eec63354378cba527a85ec17b217950a6ae5825aa80f051c5f55207878a235c93981692e41235e1e288d701fa481a920d24120fd42066d890811d254fee1de8f96850b0a146d847a58f4a1e8c2b095c8a48b45ec920c3bd240f15840e05173877a067c1b8514188fe123c2d4484d802205b442651219af2480a87bc5c5281a423444443f58c2e0fd2867c3c32ddd1b7e36f8ee48d771afc0b486baa193422c8d44f479d9e3b841868e7281e30f140784da38e3a4272632c5a10375311e2ca81ba975b5c2c1924a8d89aa2a325d5c73f0f5245ea5d4c0ed2a212e8e07690c8972718dc3744b7d8d3612b25b0c7bd0f762eba59fc4e10dcd2cee35f956095cb477c07c802092db05bcb1c487b877a49ea435c28712d920b607e8f9a8f2f1b9c43c887b1076224487b84b089cb3194143c2870f2e13948568aba89cb13946238a930f2e2cf42dc92b7073e2c1c81f9779167e2bdc3d688038d0605aa272c797167a311c5498b3b0cfa40fc59f87ab100626a42728f47105a2c1a401c797167a40fc59f876b16761eac143857b188e2a4c33e85b927862cccbbb8b07073605ac39d8af725f231844018b20905b42dc1cd88a510fa20b49208ae4905b0e844d48797167a311c5498b3b0cfa041c06880c11b451e5e0e38797050e42b481f882d2ef25dd2401c08f280d1e5eb368803050e42b46238a930b762d8443581c717522eac5b98b7d0cfa0e0481f8bad27861dac39d8ba30f0e223c44c905710ca5774a14879715462e4a435cc4715260a1c5b0839f10d52d8640190ad0b760e144e193e7038e2ea45d58b7d16c219f42709141175a4f0c3b587970e760e645d192f9219e2e4c3199120a2830e141d283daa1c70cb4b4c50278cfa05aa7a3d777050d318ea51813098c3020ca5a4aa3811e4912550c41d0d952a7e341868118c12a6639f920694e71cfc25fd30d27950a1e1438b3d097e1eb463144bf850e311c2e08a2714e612fc7a38b3f20862c1c39d83a3033e311c54981d724f626a472780ed15ca5a2c5994a73850e2cf4513856f188e2a4c59d92c110ba415c25f819f14e62c1c81f8b3f2786427c599925b15c929ce82184bfae620a1e25f81d1207e0a1a401d03f1005297639d968a947f50dc28344bf988e2a4c2e08a3f204e07445508a73097e297454f44bfacda0e8c0cf85c7152649ec0de890f0aaa2a649e18aa30eea12fc2c14a5d9e8e2a8c39d90e314ba5a2c54c81d3121e26a2871c19f1c9e59b27a3c7c31e8d431e2d185a506d5407e061948c988f11ac11f4c3787464ada616c75f0e7a1cda602c6d71dcd2e6e1d3952e95a3171ca06908d2c6903c693980f1038125be2c985a3093925b60ea81c7171523fe04793fa91fb00d404b48cd87865b5c80f482d975a1eb45d54803986e1ec43d68c60850f2a843d68aa2847f08fc54988cd050e200c466823f15260a1c4168b070766270c435c1732cf5200e58a9675100520b64169675157520b64b6903f167e568481f8b3f07420f6c4ae838516762cf457b867f0b5e05aa143c28712de25b4bbb82868ff31a647904287850e2c54b568ae5160e0a1c58a87f9167621ac1c58699096a229429881cd15765624b4a80d72b3e2b42143c287160d1ffe31984fd10590a1e57290ad15760e5c3fc8b3b11fa23fc81f8b3f2b421a6425a88a5114e14c443281cb13522cf42d790a71642023c27e90bb105a157c32f96df15a24b2410180c722820a1a3fcc7ff0ff225be8218aba8ff31fe44b6c1cd16291ffe57287f9162a2c1c3ff886b967e40bc401c1cd15751ffe0ed89a90f6a1cec1c581cd15765624b4a80d701da2b445998203117e1a7486347f98ff2513459f47f9ab421f1473483e3070a0d1c6f48af68f9b13fc872453dae9e26221d5c3ab2d8112d63d8909e859f031c23081a301c254e211fc8cd21c6071c167823e86ef1a14af042cf83aa59d45c5423f847e07548218b8a84c3098478e423f847e0754167431189f6024cb1b42cf92da25bc5c596352cd908fe25a81d50b62307c5f88b8b180a0ddc8178c4718922e6c62587c707321cec8d1876b1142228c45392f911221fe48488865185a40c43c3871d047e45cc5e7423f84060cb429e83110b9a0b3c36e823e896b075460f8bf1171659b4b648c4b096a30123cbcb610d322ea225ac73b07325a54ac48bcf01ae03b41968203187e1a7414388030ffe14c43e69091114a21ac3cb85410b0a12d2bbfc6090c261d8a1bbc37707023122bbece23268e424a871c8cd21c62a4abbdc4c902d1))))) (q (q (q (ReplayFast.packedGroup 6 0x480c01a913324a107ce78f9202819b00d409380cc804f009c0eec1dd1dc9077e2558db083bb172c777402783ba11ac901848b1c5a3ba47758ee30bf6009c77384312a05009e777920303ba11fc2478eeb08d638b477486630d3e36c42458ee307ce17ec01381df0f1a39cc30d933d03e61fcc15e88230ba20fe4386871f0a2e41c4776478d83ba3ba47758eef0da232e465d9203091e11fc92891f10f1a13fc1f083cd162d1e3677792512406077423f848f197632e42358e2d1dd23bac36891f10c4a1a7c3f5848b1dc602ac8b68ddb0fee1fb44148fd91dda18141ea92e90f461e345a1865b15ad1fdea7682d91d9d1fae1f6977a8d3f3ba43688663197232ec92892030156048c2018e730d3e3eb42d491f12f82067c7ba44038fb2100c0cf8fda88070a2c20141dda4a2480c05581dd0e0e3b947748eeb0da6034c596804108da3b8a3f3c28907b91f5608580fe83bb494405581dd009a38b47758027255e36c499e87f70faa0344443810b2dd2376a34fc61b04e60a3c9a2869f25d10f560f58fa883bb3bbc739925107aa38b40ee8db087ab02ac091805d0516215c82180fe83bb3ba476781130096009c0c483d500da1f443e987eb0fce53b40ee82c1036a3afc1ac8ee0a55f048c06842098c0200cc116804d085e4abc10455098c3e0914a8457ed893212148f89347209a3c7c151504d8c0607ac9a3805727025fb401a8fe920995fb612295d8afd7184cb9c57e9a0421b0a255d50f0955281602b824514095f9e37d9076a5070a5c94157e58c5619c425e82a720421b2aa81d57d2a060312bf1d73725315f860e68abca71f183c3485341887e3ef287fceab2581282e3789192940b00d4093938e90b72814271885a818b1b3c9a040a3814604440624a078c3e091c87f4a05940a138450340c5885a11bc2fa80c4940b282c2738a04a31318348c444ab89562cd2befc62521fd1e961e286af0f493f4601a8fd0a9e753cc58d40d981b22c4aae2d5c51ecd5f76bed86970d322b8abedcb4315d61a6c59c55c38af629ca25fc73f2b8612fabecc5b92a815f5e5c3867d171d5f564e4869913695f4e1f2892c941b02f40618a0cafa3175c2f2868aae1b5c346e0546182b65634a3050c788be576c863515f806a457c0655191806a4642be7c0eb20b94a962df92a4af9b14a47e14de9869e37a2be5d4d52d1515ae3b5856aaf935c440fc8043031d5f1e9ad932caf8b0484124564f8bae593abe1d2b323e15f0606580ab01520db2b38c575221e59c47fa4f238e9a3c8a54bc39923451336279845d099a10ea521ca43154a1a0c54a4a438cfe1a0454b4a339466487452157bf858235f2bdec13b259d3ac6758867f0d0230ea758cc4d0d0630e2730c1d5017a030c4fc4d9f9cc2367c12f8eb0af771d0c7c357b9818e222c0b68171151554beb8e92cea54f4a9c95281772a5d5ede4f2979caf6b0d2c1a88322af674b2422757b1811e04a2bd7c69b1dd552b6a5681ac9883310434c869717dd3106620869d17e55e1e3e291b8a15f143cbc34c0f8d321a7460744d38d3a134c06c90aeaf5b16f481857ab8cfa29f2bd4c26d1e395e9e2198ee4af4b4d64096528f88ba13cc93b928eaf4734ac772842f1dc55e860b480ed2e764b2a07bc19f01ed05260188148a9af4beca6b52d581a216fc96a579fa0f63ef2b6bc76b13ad559634b9564ad0b0e247c752f586ee126a6fcc10b1bf122c626788b08e031efc3805299ae9a4a62872d1cb21c920960638824a2ff1cc497a43c3878645fa706c8491c191c9e1e48726ac33319c60b561783aa50928e5c3ed239545ce3ba917295331f0454c53638eee4d8a78fc1211e3d537e37794deabf71584b424b15850e2c524f2c57513c944d60209134aa671a9c35086ad02d217c2a7ad5b52c2d1adeb6b86b6887b15e421e54a58bbe57ea310c5d30c413f161148fc4a2cf538c8b34917ab6a54ca28dc5ab0a351f8e2dc87e280e31ec448b402f805e01c2964c3eb25911c06ba68700a143156c8504749870a1d22291c6130a4549a60f49268a90f07acb0c456b8ad6521a9c1cfa927065292860c16f218150561579138a52f03acb6b9296a51f2a2c0965221829e5052412c4ff104940962e1874d29e912ee25d85629fef118481283fb09f6053c7fb51cb8bb217ac91050b382de472a835c3ed07de5dea40dd28f216508461c587af04211d763df873f0eba1ca483592fc8423206c9e2417d82fa0844192579d9fd25e12bc4c091206d443639f87bf221959de2bd873302ae59dc47d818f222a5e22bcdc16909f25d323aec5730e5e19343ae492582d2170c49252dd8e664b72b3dc6592cf55e6685c94fa93cb05544f257978b7e59c296ed0cb25b95e56a0097938d765582bc8d07323655e3e14686caa0f315cc3999078a5bb1ccc0ab88fb2cee406496e875eaf1b1ef43dd8a0eaf171ab49e652f38ae61ccc0ab92f311f55e2696e8762a5e759dc97957878c5e5e162878f910b7e56ae7d495aaa94f13eca5351578e82423c7d49156af0703ac2215781a99e4022bbac0912c6d48ee9e7923a8a7f1a7429f9632ae635034846888aaddf130c0b4489fa21e227a59fc67d167d529e32c94a6965716fc07582cf07725cec0e08f9302f25b5c0108fb716555b5e0f481eb05355ab63a1902aaacf13f4ab356998a5a1982b45cfc30d15) (ReplayFast.packedGroup 6 0x7544ef963f2dc22f4404a93f503a2293ab70d7f71dd158fe734963ead4704646c0563f9aa2009c0ea8be703a2071c526902f169949b67748d2b1dce3b8c2f98431005249b2890d5ed17cd277e6a889df07ca2f8a4efcd512c7e277c1f28be70d5e5a8c890563f9aa25f04b1f979b2bda5a061f28be6ac7f354401381d52f820f9449d95ed29291b463688ee893bf0f944ef8026a2131d443ac910883bf077c7165109a21217ea0d2c1a51bb51b463688eea9aa339cc6a881df2c7e38b20d2c1a51b0159f60e88c14ac7f4e7cbfa563783a628026a8cd2b04623b3a685c5952d01341e6858d510226341ab16c4c90a1134e695986c72046321469c523383f607e42ea9232ab0315cc2bb8fba940f071c50348858b2622128c0c593230151f60ea8a28a5db063c49651c18b2a470268cc5c5007251f42fd4bb597a207545694095976a02524c5cd1913152f8e9768be2977f5fbc0ea8bd10f622f525decbbd0f5a2efa824c1d3038e27323d2c7a52699073e0ea8c15039e4aba7fdc4831ff52a862bb962d20922a824a7c5ed0bd2253c3dd8944a92b5fbc4efc1d503a6277a80dc06120352ed63d88bb4a5db1ef43db8bd2a027408497144398b3610e27e5c7650aee0272740c6091f95393639f9580935726ac0e58a409c7f1edc5de4d398c52130a68fd33d202534663de87b712e908b61158d1f1d0108ae115822d1c7e3932115cd19045634e24c5c98b0f7625c27accf9717cd3d068b896369d13079ca4a4e419d124bb47a0822b1cb935166a28f59086635026a2c42d085e35125f3cbe70f765db26e3cded1c820b0c6e34ded85820b646f652eda5da3a22ad3d5a71cba346411e8e4cab4f569c11b82391a89569e7a0823b1a71342e08781191a15322e110821f0ba600140fe446d88da3d846458d9ca92b1cfc8d4875f22e218c4b3e489d913a45c42648504a76b087c110800f2769518eb31822697cf2f9c3da8bd283bb07743dd87b517fd47b628796e0a23f01d427a92869d133a2470982391d01433e26493d50a09322e2378f5a88db5254238846d1b2d2a7e338861f0c125e3c3624867953e2a4a013c867004e3bbc81f8c3baef61edc3de8b1890cf009ca818eee8ef747ec724402787ca009a156d11f0949009e7778027055a1abc25542ad9dde5ba4ad382ad0ef6219c77380270d4e1a84be086ad02d21cfc767875f1df658fc3ae907325ee55bc61d946315892c2e58c893f83b228aa433c77b2dd2009c35386a12f821ab40b490332f2224b486790331d9e46cc3ae956f02be518c5768a1b06662bba3bdd6e91dde009cad382ad1dce58f4a9e892d20664d9c73992ed063b2b243dd8ad4855b009c77797c10d5a05a439f8cb91dd232ec32686f50cb24814433893f055a3924b118fbb094a0c72156c6a70d5a05a4326908b10ce196c350935d27623bb415688890ef628ac56a8b0b066a3b3a49fd7c10d4e1ab40b4864d2116196c39f86a124a238b4bf88c8b2a7a3afc83993671d9e39cc160893ea0e341c48f68c5caff308b469557f78db63b9abfacee704663b3abf9c1151b615fc61ac9250afdf2b243da8ad6afd7049c12657c183ce07ac928578f8d7e05a40f5829124095dee5a087bb162d5ba62558eeeac8b003c003809aa23f3ef488f8fbaac7f527c38584ff1f7a079c91686a70d5a1a842e2875f235e4d743ae85471c925914b1f56a383ce48b4356873f0b8a193432c88670e8a144cb5196231f765912b51c1e7245a1a9c43386a11c924d74a0093b0ac8b35e4a59831d8b820c72b11c729205144868909250ac432b543d68ad6ab4f2b743dd8ae896c3079cbf54a0796c22e32225c03903ce112c3af90732895112e01c81e72b4e281c225907321b55836bc689feaa070f94b0c4f3b9e761d7a4f6c9ef0f5a27b2a3ec73f20bd516e4d787ad1359511662c83f32ae5211e62c9573108e4ede62287ad18854d760f3907328f94d163a1905ea67b171cb2252afac4628028c8d27b059141c65fe90e718b93f6e007825a991b408440f47158e2a5a8a62ec24b0c5656c261ec6710c565e3a5fed19104a1009e0138ee91dde3bac3688bfd162e2d043d69445168530ee11e82331a5639cc5fdc039276d2f8e5e887bb17c5224e4b987bb13191e8e4498324804f3bbc01381e70e0e1c0c3d184f102d22fea3d1ceef004e3ba4383870326823b8c0f38c3b1b0211cc47b95ed0f4530ee01387030e3f196c9d5470d8e3e1c325fec7bb16812feeaf683e509552846b1089c6941f28443d68a0e97cb154c2cf879e875f0ebc7cb47f797fa2fea04ac09517c51fce1e0945a8f472cbc3d68b30895712ac3c6c7bb0f6a2d1238fc7bb0f6a3172386cc3b0f5a30f234fcb430f5a2d02331cd071a8e11cc6a0461b8eca152c31845fb813202742bd960c89572c643d68b1a879f33b46718519191907769ae8bf4812b1eb45f24027804e38b40ee80951ce6077e1158ece83bb0f3c901812703b902561e780570956480c01a8cb91976009c1149251015607ac04a80990af254040b4802102da18bc9ac828b0512077a255ceef095617462e58ee489570f3c9289203019b02ac06643cf9a5638b401382371d9d077e6d88ee11dde07041f083cf03bd07ce01a887483bf06d455940279dde009c7748eeb1a561b4425585d10e0e3b940f981de8ba3480c72b92508957)) (q (ReplayFast.packedGroup 6 0x35067738ecf047a34aa5b0d76d13fd211e1f28846940b4d5cad3484780d61b44936481f873e207a37ac29707c101ae1f2806a8d4b0e7c11341ff99725f1a035c0bf00d61bd438581ff0d4a1abc42384ff140a5f945b082412e892d860ff86f50e16211c9949202940b1bd4385884709fe527c085806b03fe08a405f86cd24a239241208fbd27b601be6958db11dc601bc773484780d61a9435786f50e1602fc42397e52fe5211e03586a503fe1bd438580bf004e4944724824127b6044c81997f48d4b07fc37a870b017e01ac315802703aa1a9442384f9293e13fc61e92511c92090401f8fbd0e1a46cc77194450e6615cc8dc8765044e46740088c1502b63442423c6a503fe1bd4385806b004e075405f88472fca4abc5028241055a341a502d0712405211e0ff86f50e1601ac01381d5017e4944724824127b64482352c1ff0dea1c2c0358695004e075405f81e9051a1a94358925102d20904502949f09fe3ef438691b30c262d84394908f288a211c8dd8d4103063052502c0bf03fe01ac146925104820a6497141ff817e01ac0ff862b0d5e408411041ff817e01ac70486f50e1618ac01381d503fe39241468c3d26b213e49d141ff8dea1c2c05f806b0c5607fc1468c3d044613c427c934a83ff02fc03586f50e1618ac928803f1cb213e4a4f84ff1f7a281411086cb0baa07fc38696ad288a3b8a502c06b0d4a02fc7048e592e761bd450292509cb3494405f806b0dea1c2c315802703aa39649ac822326964ce469552e3804e0754890c113255d396603586b102d21a9405f86f5140b18ac9ae875e8deb01ac37a80bf04861d1e928868f24051bd603586f5004e075405f8e090e8e3924a849013025a4e8a3a3c06b017e1934502828d264e19c49718be1232a018473c85130e8e1d649964a05a7564942331d77b1a5501ae01381d5017e07a43818707140a392490182430c1250dc72c850109fe4d04890866318b201ac3864663a70256a49a9906305fa4272035c0bf2406009c0ea866300d630542bd90fd8c12090c0fe8005008643f49c34e59817e392490182432bb2009c0ea8e592747341c9574e598486112401c9438940b1c0c32d87030e0e4e8c27f80bf140a5d745f04a05817e1c0c38393a3140a3964ad18da49cb302fc3818707274613fc72c53a38e06196ca1793a3017e1c0c38381e92bb241acaff5437abb241ac31281e921161d14a458289275150be381865b017e009c0ea87030e0e50bc068933989f62f9c99c92aea85f281469553a3817e1c0c928939184864eaa99cc06918b1436e81082a6a03718945f0806320353f6e80990229f6318acace921a9d63174c2ea8fdb04453696896892c98734c4c3b24c2fa212427254fd6bd2699277e8738f4f044d1f6e00293908f435af449644b7abda11b695781d5142102fe77780bf1ce50ace2b09506855b02ac34940bf87ca02fa087d42f0f3d02fe01381d513be043c1599203017e091cb7096190e7e3bec7b040bf821e0acc9018e49004e0754be089df017e1b44b7086df0ce2187c32a97f11e66144c2f596232c324ce49028a9f096e47c42e084f303aa1edcb1b40bf821e0acc9018e49004e5f044ef80bf049e07544b986490caa197c0e9963f2c32481486482911f6213cc15640bf821e0acc01389df017e093c01381d5187225cc90197c10c92195432f8fbd08da140cb0c947f219102fe0ea8c392c7e02fc6c042b3821e5f044ef82b30f421b44b7086df048e192432a865f024e1424928850b0b8612dc338848f1e66144c2f5961923e248123d0c2b3021e009c0ea89df286e02347b042b3821e5f044ef97f705661b44b7086df0c3e1954bf881232f1e1f6c27991fb02d2586484587a1153e09dcabc86b5078a41cc6d247db93be5b8432f86d10dbe140c72882772c321afcabc42b3afee043c01381d52f82277c4b98249049e00fc32486550cbe5fc46178eb1018e47ec81595d72c320acc09197a2856743243ed85f120e6421486d90cb0566152c9d147db8ce21ad43ed4eb193be043c127865f04925fdc7288eb10a06048c13b8bf3053e1afcb0c4f6183a22a0a758c02703aa30e432f8c2f09be3ac47b057f7821e009c0ea89df286e1b44b7086df0cbe142425e81132dd55fc639f9618add71edc5004113822634aaa1bc10f24db069401347db84ee2fca0d2c1d32c7d043ebe0802713be08a436687db1c92480c08794370cb65a3438184ff09f219c47de816924da023404281252366184c84787650a9e24b40d281bb05fa5632936c10b24d9043e3ed92031c925f0401389df2fe21c2c38186712fee00e48d98613021e13ec2788169211e1d948dd8573012e4bbc0d2410fa4061c0c724870b2dd6110401381d51dd236046d88ee308e6043c4fc57f7afe25fdabfac1d503a22682b51d6a31a551f6e3ed97f10e16049cbfb47dbafe25fd401f87030e165f044ef80d10196475427d800f003602ac13b97f7012e1f6c35286ab2f225beabfbc24f13bd5fd612589deafe749149a657f18cb6277abc7c24913bd5deebf98ee48227044c6d85651a032158477d557d88625944abe576d83b6074c58b47dba06607723e7c7db0f9d5ba64f481d513692fce57381d517e558fe4e281d513fd277e4ef8eeea897026c7d3c0551f4d1b7e36f8ee8a24324ec89053f58072512a4efcd51004e) (q (ReplayFast.packedGroup 6 0x27e02c806f08f6009c33292530c1e027c49d8d511c273964b0c4d518c561b149ac95309277384c23dc62b051a3f6a04fc05900de009c33283e10c56590414b8fe680df354449d805900de11ec122809e88f7009c02c81e912765cec6a8806f01763ab41288709099613fc280928907ca183c33c91b30e661a4438e85dd1cba1c3462c847b2ae53ab649d80271d131bec098406f9aa224ec02c802700de090412292530e1219ac27f898c80df009c49d86cd0452042c09692290df614041288fbd00dd354649d80270dda3a24128808d1aa21abc62e96bd2fa53546013893b0de21bb402c862b0cca5cec0f48f571f325e448d986df211e45c43b28efb1d5a47e4389872927e64f3c2a782510b4a35449454f57804e24ec37886ed00b218ac332973b03d20834146829707ba5e4436f908f0eca3bec2a78ead04a2494c01a887712593ab6120928902593a2649d802700b21bc41208130927724ec726ce4d2a053a0600380170e66057272ec6df219124ee49d80268deb1bd402c4e598c5607a435f92829cab42041f295789aa3057c09e4b4b83d219943158c55169617c22e8c54b0aba4c3202cc0591aa2009c37885d09c7f07549954e13a326183c9294da1ac1a5e34b754d51804e016449dc6651275350e8cc934c9a3304849434bff807204ca5f5d26320e52f965f59407028a28625eec6df0d112f6e9448132941f2e043d58b82863b0c745074bc58e4e075c8074bc39ebe350c2188f56932326446c04bbf97861eb45e24bbb8f5a25d2539c3ed07de5bba02cce4d00b1043e301810e947f1bec0974a13a42241724c8cdb102223b9202cc3e500b2586249dc6df0d15141634c97da80b324ec01380590cd6264430787092cae141230dd349125914161f2850512761c2402c80271322183c33581eb0d225b2c248908f2376284c01c861b0401284e25596a32fe9141602c80271322183c3359429241624ec4c880270c1e07f401c85052929186e30d979093c7003c91349919276092c49d8e412d01263636f869092770164013893b2432009c37d974d0c0619ac0f5865b0c82423c96885f120e64d8a4c5c6030d2124ee1f2893a92ff2f743d68bda927724ecb0c494facea4d3249dc93b004e016433581eb0c82144465d897f004e32ec33581eb0c061becba6908f0c82144432c86912fda253c2bd974703d642e482e9513109925fe32c86030df65d34847865b0bf600d437d974d09565dcc25b494f825e24b405897ce92770f9449d822d04922efa49dc059045a009c37d897f129e0164013897f0cb624ec4a4497f8cb62f9a4a7c97f026524ee1f0866b273a576c0588d06908f26343d68990863b1ec4423405987ca009c02c860f063a58642e28be52352164c3f5c5a72d151d1e01c8c38863b016418e81e70e8e1facbcd95ed1d111fae8d485a30e7e2f9401c8d19048e40cc744963122fa1faa3a3c059063a009c3a3893b024a4e7c384493ba5ce00e402986d50ebe492c8e181ce8f3b029c8ba46d58cb6196404c431d863a3934b0c431d80b21b54282824f06391d1e13b829f03b9073e0e784aa863b2f9c18e81d512763a2236ac02700b2183c0f3865b0df61904ba690c91aa22f9a282d5b71ce508ae77586d51dcd040601f91d4819f34ac6c0811b1dc9025e260879d0842480202cc0cf24a6016408083e5012d040632d97eb0e11027e0938708812f5f14115405987ca253c8d48771004e199c02c9253019e08ac4c5809709225d34af840978e7e29ccae193cb0aee497494a405987ca253c92980cf004e196c9e690330e1209342488035013e01648be9281250d01662d1873f17ca1714013827720d61d1c02c85770641016604b850500b2132204fc035053e027c9c280a722fa4a04080410fa162043a4a7c3e5129d1b6636c8ee4929f253cb0c46d98db23baa4a7c0cf127b196c12548478f6e284a3fbc7f70f621edc5ff47a18cd228fa3a3c73f0a9e157c9868631129e422a25fc491097d033e1f280ce8dbf182caef46d19c7e2eea223ce5d1b36097c75641df94be074457340cf819e077c5f1422b84ee0a7cabc41df83be39ca067c0cf0456111ca86422b804e390437d974d0c06033c11584479ce63a4c13c8eea84570774320894f2bd9033e14f80cf24a608acbcd81230e122f9caf6893d0f7624e2115c0cf053a2f9c1e2932f0f765c1c4f140cf853e08b4067812124a5033e14f92530456029c03a8035019e13ec32c8708845708acbad8e12834b09b46d040bf8c12406c9d44027804e3bba035c46b2af9009e1f281a500d602fc0f480270da25b8436f844704865b743048e8109ee58640b49205052e5904b8587a0888f02fc01387470da1009e223806b004e075405f8e4d21b64914225c1c71719111e0359618834b02fc2238e492406069442383e50895211e36896e10486404a0d2c02700d602fc2238e4917a21b440d2444787ca111c05f884704865b842254847908e02fc3479250834b0f940d24bd18c560a348114a9f8c4a18b47a78e5517f9112e035926c888f02fc423862b088e1f6c1114447888e02fc37a8846888f02fc4238e0900d6111c9b38a9f2c31111e42380bf051a494403581e908965b8436f860927623a04bf884472c321d8439586ba889702fc1469251052e18ac035802703aa07a45e889732c321ad440d844b0c12) (ReplayFast.packedGroup 6 0xf8202bc059039e027c18d806f26b218b402b8be113be3f2a18dc3df20d60c6c0e780590482091404f806f004e11b423d908124a6077439f88fc88f7009c02c806f013e073c18d83df20d6015c12289df03d219ac3f489e320b911b6120824500ae0f742369253153e42a447e446d80ae09144ef824103d219ac1ac87e922c60bfc79d86a487bf009c18d86f114e601640e78245013e090462e862b00de07a48d991b920e247e44c89021056e51741cf846c8637009c02c809f039e0b267268241048a199431597e918b907fe2e98a3e839f07fc3688059004e01bc04f81cf25fa0b246838663268e1bec84086f517790b2683581e9129227b4840866b08f632ecad386250c062f849d491950a223fe4030932d0eb239e20ffc059013e073c9b3806f004e0c6c37686f121ce198c1ef81ff2d7a0b221efc3df0f410c6e04f81cf00b218ac111801526ce009c33281e90d8a1b0c18d86df23d10a5e4fb87bb1411073e04f8027039e4d1c14b908120d601bc02c81e90f1a46a43338771234208ac25f870909224e3c12844bf897e27aa3c6c09f004e073c9a38297210201bc02c87f713da077432d8663092209449c7934b0bba19a444e8226852f016431580270cca073c0f483e506361bb43788a732f22503a0e7c1cf1a0e01bc14b83e525fa368214bc1cf20d6341c04f806f00b207a4013831d13da196c8408709052e11b23a3c1d50f190a5e33586df07ba423c3b292b30d22151c2a4848d23e1073e683806f00b207a401386650c560f946d086cd0dda1bc4539979103fe3234929860f221e1a4423581ce83ff009c37886ed0cca027c5508c591a565e9c77341cf9a563b9c114957d1dc5027e04f805903fe0a5c3f381cf00ae439c2bd96630449073e02c806f013e07fc14b87a50e8e073a3f4c6df211e417a3f3c05900de027c0ff82970e8e1e94b0c47478fce015c7cb873f05121d1c9298efb22311f9e02b828d2726439c88c8bfb24a51e9602c829700ae07fc04f806f244a08943168efb0e8e44643f3429783fe027c01386d1052e1e949d795a724222f9a3d2c6d1052e01bc3d28d0708d90a5e04f80270fd20a5c3688709092201bc06847e983fe1b44909809f00de341c3d0cd4112911bd668393af2b4d0a5e0378059004e0a5c37a86f10d5e198ca82846c8deb009c0ff809f0dea4ebcad3806f004e02544f084bf897e198a37ac059051a009c332806f1a0e494c3078e59063907fe04f806f00b2009c37a81ff0f421c246fe87e891fb46ec82f8bfc8fd3009c02c81e900de027c37a81ff0f4241ac1f286df0482494c3358289211e46ec8c847a18ebe090410681e90de20a34539965f24a646ec82f88fc83ff0164013820f03d20f940ff906b1cba58620ffc6df03fd1bd602c820f013e01bc0f4802707ca1b443d087090dea12444c681130fd12636835955f2192168c30685d1219d1fa6037846c8deb016403787a107ca082c68387e91f2e1bd23f4cd07004e01640f4806f041e1e8483583e50512494c30790c908d91e8636883e500b2082c03780270de21abc14b86630deb4abc6148ee1071e58e2368c3e5063701bc01396191b42198c25f8d06813f009c18d86ed20d6027c30180590c4a01bc0f486590da2015c04e93810daa427401c803524a619ac14485f10e2627f2368c06f0636009c37d86630dda41ac02c81e907ca12da18dc02700b2189430181e90da20c6c83590c92c311b46013809f00b21894301806f03d248949c39381002a1b4486486f50cc60c7237ac05903d2009c3018625013e48949c380150da243249c0806f063a341c24887a10d111b469c380150c4a180c330857703d219948fb9335211e1fa204fc65b07ca1b448358059048a009c301862500de07a432f90c92ad6027c68346d187ca0164013831b8c0607fe3328e12813f0784331406f804e01bc04f93af03fe1b4418d934721021bd438481272b4e0f94a8646f580de0c6c02c81ff004e1bec31286f4863707fc90886d103fe009c037809f275e0c6c38481272b4e482c5f3431b8da207fcb9d802700de027c9d7805903d21bec32c898d042e3a24826803526260a849de8cb906365614bf1498d8df64e0409846d183fe009c03780590c561bc436886f5a6b204c2368c05903fe1abc01386ed00de027c9d786f517ce569c02b93932b460ebe873892c83ff009c037809f275e01641d79347131a284c84095790da253fc0ff8a0494270ebc013806f00b207a4332862b0d8a4d641118011002a4a3c3328bdc931b027c01383af268e01649658b4b1ca907fe312860317c24ea433080610e8615dc0ff43af80de027ca81898d20d601644c68027275e0ebc8d4873f17c6284cad38057006a30e2509c1e90c4a180caba8660931b016401386650dbe396249dc05728e9027e49d809f00de01640138a131aa21c2427f898d1f32494c81093b49f33183c64586910cce522a509c93b013e41ac037805903d2009c4c6922f14261d14144925303fa001401c8225245228fe2ee86909427174c307822524a6003c509498d87ca24ec04f806f004e28fc38484ff1eae494c335898c9ebf067c4964f57804e183c0fe80391d5b35045f34a3f927628fc0134d518c4a1becbd247e78fce494a49dc09f1c9911ee335860f2851027e0378059004e18ac04f86f1025a4d6414692e724a5)))) (q (q (ReplayFast.packedGroup 6 0x26445c54c2fa9ee2472503cc3b0f6e281a614c7310eaa48125fecb7b04062d6a5fdc33517f623b40e988b5011a56d25fdc2eb17f64d32386c57b05ee1c340c74bfb8e7e0cd42bd917f102a0234b2591ab02e20bdc91548158e7e5e4c395979485df20541a242eb866a05bc2bd873f077a41fc0e08c8522e60bb417782eb20321d8c78f85cf1add2f8e0f681eb22e52f762bd876305f60be480c935713112f0eb1a91030bb6178c330487783d6488c43b4335870a0cd24f0c7b713210cd6496833513c20f0a5a5c50f0ae64cb235dc0d72b3d18b62ca854f252d0cd619a8bab12590cd6496873f066a1aec5428a1f2d9241fc541869503a626843168a81132213843f18a7c9323461c75592608fc7139c26c87e314f518b639f862c8d775b244c885af0ade1cfc1de907f0d2a074458b86bb03ae17344dd84d924f603b458946bb90c621f40eb92611376139c27084d9161e1aec5884b3783a617344d084d90fc7429453f46bba14a2c4a316c7330ae61d8a19ac73f13c218cc19a8a85118629bc52696c92c7a41fc2d78a830eaa173c33f940127a229ec32986bb27521f8c52c4335ad92264439f89e103a22bfc58b8ac9066a41fc2e7862c9577136434d8f7893c30e144f0892c95431ccc2b98fe293c342f41c289e0953f49d49c681d703a226c251fc1c71451284e0e481d1157927864968bab070a2782504ca052d6228aa502c1d126d9278e0e881c90b9a2af42738ab493c34dac39f89e311862784395873105f228124f0c73f2012278453d930710c621f449689df15061cfc83f89eb8d2a49824f1c73f13c61cac39882f913d62816bc9892d13db1cfcb1e907f0eaa31724f5c1d111d9278e2d7873f2012277c0e8892d21562c3c58b854f0cfe1d8c31993d093c31cfc80489df14f6139c54149df8f7e46ca4e9c7050f361c2a4c8c1d11631073e5e281ce931b083c126496783a627ca4a4c38526f123f60e38b8e91eb0e1449648cd970e227426f90d50d49227634180c30b7a173442f8835112247248b44893838e5ad240dc69b0fe713643cb47e7830a5c323f1c2031cf51e963f192cc82031eac08047a1966e0754621479d989a07545a0478d971e075455f4767a9e62c5a067c5b5019d1d6633f868317391c3617c939f0ec51bd67a589128de3259c0ea88f48db32e2c0ea8aba8da3274c0ea89b08d4b2e140ea8ab4852f1d0c14b466393ee07544de462d8cfe3b6214bd03902e60a5a288d0090cbe1d9c6b844bf9516129225bd60f2c0911ee6f281831a6911b64e98a03140227cc4d490b70b6a0f32207cc412d390f7ebd58a8487bb5dfc8fd43cda08255021d7d4a12a810e5628797ca86470e6c53a431b990a49ea164d2732e410a5e1768322851707541ca838f156108ae34e8f4c83c31a5c26e9260820319f4bec40cf8b722a4a04fc5b5220101be08d8d4e80b30e5455640579dde009e02c805700ba009c0378e09013e033c7e38be1203a174c0f0868b0e12049488f810083c3542c7e340cf813e016402b806f0516033c92981211fa207a49ec8035264207840b98c2f21cd07860908fd11e9e5362067c06f004e4b9c04fc05900ae01bc02e809f17c23f1c2f085d326ca0f940f480cf03c223341d741e180b2015c037805d013e2f841f28eac819f01bc02c805700ba027c5f083e51a822f8a04fc3e500b2015c0378e0903d2009c14a809f275e033c3f98f592c325b2cad3865918b207846958069096d07860758da4819f009c037809f275e016402b829507ca01740f494d9270e174c2f095a710362f9a04fc09f07ca016402b806f1c121fcc145925304321d0cb0c82951eb2009c06793452056350462c94351f765e8a067c05700b201bc145925325a2009a04fc05700b20a2c929806f004e183c02e938729b217840f4829510360f947ab806f80de016402b805d013e196c067824113be0a5c2bb81e102422ff20f0c02700b2015c067824102035a7c92940cf813e196c02b802704a208ac067870907be0782067c22b013e196c12880570202033a115c09f0cb609448d980270dbe0f9402b805903d208ac09192890e121cac31595332d9647e214bd1b928c5078604f865b0456016402b805d00de277c1f281e0819f08ac04f865b04a20f9402b8059004e47bc15380cf1e8246e414b9581053335145e1422b804e016402b809f0cb61b7c1f2806f00ba07a411587092f3613fc280840f1dc60a6434885730bba46e411342998dbe1a442ee8e5d288a1c32115c05900ae009c8f7813283c35a8c87881cfafea26ea04fc06f00b2009c164806f00ae0f9404f90172a0644b4af9892c813f0f9402c80270486540c04f86df241d027e01386df00b207a47f5822b11263972037c05700b2009c1458299052a027c03782450482494c1ee8035014e3e5cb0c91750e1101be02c8057052a0a647cb806f013e0a2c01381cf04a2494c32f865b03c255ac1e695171dc9073e04f805700b20a640138243039e1c2418d83df807e1e7218dc05900ae0a6414a8f9700de027cb5183cd255d073e02c805705320a547cb961900df01640378056813f016402b828b013e04841209252813f016402b829505323e5c03780eb013e09443af96192496470c496409f81d603bc105829505320a2cba9865f0cb6494c09186d9079a29d46278b8d29de0e6c7aa406f852a) (q (ReplayFast.packedGroup 6 0x2d6cb368b4d05da087c5bd8bfd078e0e6473a42f7acee1b642b38ab3123e2474466942109fe0b3c85c818f2b8204c2176c57b02e6565c15587431fc644b4192807717c10bae47a80b381e202cc176870d05da0e1405980f116365a6c1c2897b12f250840b7819f1e6e5afc83082eb296a0082176c0b301e22f741c282f901670a5c17683d705ee41542bd942102de07543b587ad0b5e076c7c791432cee41a48cc88af115a26e41c489a9027e054c17d95d100a61cec9e2856700422b9436a81651142229c05989c10ec6133c31e88650e7a1d044df8377093d0bde17b83d785da0f5c7c7958921de410c1a4816903aa15ecb4a96352332079c46e88e91e3e0cc448943d785da0a5c0ea83c90ed61eb42d7837303b244748218a192946287439d904b278a1c7445088a911222074a4c83d72dca0cc461c8a17144a2dfcbc08a2085ef1c9c176c2ed2cee0bda185c34f1add0bde1c281cf070a415414b82f715fe228c50f42f7870a415417687330ed61eb40e8911d14b229bc1cc91a31142229c448886522d24c0c53e930709aa30e453f42ed852e0bb418587ad0af605bc3b585af06e641a48cc8f8f2286054c17d82f72ba20e241a480530daa1d8c39c8791114222446ae954086170bb41c281ce85db1eb42d780f1119e05bc2bd910320d24664a1082ed05ee0e147c7958921de59d41a48f1f05d64b4c4899577128a25a44b1830b16fd233e14b838517f6287c82a8aff11471cec2b7905511de23b43b587ad0b5e0dcc88e8add0732468c0b288a11146132c4489091234a5504a7c871d0cf22b2432d88cf0e0a450c421906118ba03941a382f717852fee14b83850ed61eb42d7951103a22a0453785670e76447452c83992346059445084cb112245a453e8c3914fe2dfc5fd8a7a987303b45d1855f22852fee88e83730cb215dc88885610aba1d04a679143089a3f1c5268fb513112f760ea86be978707d49384bad810a5bf25c2c53d26fe5d425b0cb61038e072c4e44b619582074c4ee4b379c7a5ea46c84b0b902e1f4a4dad049155a072c4da49918d961c124bbc62b0e11255e27f87070e1219041bb46e58cfe1b9214bc957070a0a5c3c681cd26ed25ce62881d51689255e1c2829712ae259c0ea8905120e25c6b1a95ea92cf25dc4ba89671631255e1c2829712ae0e1414b8b0a92cf58d4b1b495783aa4da24aacb4503a22aa2416d47d15050bae83097a121710a5e1758297105a0baa14bc57b01e2418c14b82fb213a0f643e34901944628645109095144920b61c2951085f303c458d81d1150d0bae07882eb18ce0be441681d903aa0f2448089031452076c0e6963f2c6a2af2416c1d50b5e0dcc416867f2b8e223c82b87b903b62b6c4dc911d2cb520b63b585af06e6414445088910cfe571a17cc0f105d607540ec8a2d05f21c360ea890b121258d40ed89c88d7f0764516446d83aa0be60e68ac085d70e14078961905d64eec078961905f21dac17585af06e611b457f867f2a82223c82b904f156511b607887c72c320be417586bf25ba5b1c3b585af01e20dcc39d867f2dae074c236888f1132415c43281c7123612d43c790a717122d6c34a8b8501de110a35fc0f12c320bac49642f9a7720bae17582f912e225cc38682f91ec22c5a17cc76b0b5e0dcc17c867f2a82223c82b8aff123612d435f8b1301fa2b7235fc3730b5e19fcaa0889910ca223c82b876b123612d42d790a7143e2c3c5898add0ade20b496096e485f30be44b3895512ae1afa4b3d6d7111e415c3e5d68523450be617c81d114dd0be63b585af0e765b5c0e9888f1132415c432891b096a1e3c85381d114fe296434a8a7b2f062682175cc4f05d60be23a5c74b26ea2af23a5c1c71a411c36b1a8b608d7f58d44b343c194fa2cdc53d42f98b5e0dcc58d8a870cfe074c50196752b1243bc88180d729de3114207879685d7074458d40f18e7e0bac0ea80f10e1a15ec17c903307821efcacd905f05f61f2c916942511110be638680f105d607541e48c3b2c4a40d439f81d5079217142d781cd269a59dc5588abd0db219fc35f8aad0e962aacb3782f88e9715ec8d582fb0ec6402431993d10d491afeab086950d7e264426c8ab88e1b03c4b2c82ea81e30bac0ea83c90e1a1d2c61d874b0e7e05bc9798f690af607541e481db284241a40cb815305f61d8c3198bad115a58fc4d480f12b9226d455d89c0975b5a545e1474b8e7e1efc81e82fb2b351c3617581d507925b2461d874b0e1a1c9a3a5c1d5127d1c3639f907f0d2a0ef4b6481d506e616bc0ec927b1452035c076867f0fe62892175c38505d50cd655f81cb138d0bae17583350af640cc39f87bf2b36417c17d903d07821f2c9168c2f11110f06005800d11110bae19a870d02e61d2c175857b269a418c14b940505da0f045d6870d066a15ec0b9874b0ec60bec8344a079bc63c0428c8f1a8e1b0bac9bc83350e7e1c34b3b82eb269a15ec5fd85c50b5e281c5ee8c59038e2bfc5648b1715ba0be433f82032752556c7388e11161e08dc0478d1c97bb30bc39f9561102a1a5435f87310ec6194ca778c39038e313217cc57b0ec60be45ee8c8d131131662d7857b171a2acc5a6867f2b9e556c352808f18b21b245ee8c8d8aaa51a262ccb4d171a2ff45ad93a91cf6041c2e795011cfa1a6c5c44c4d962e264458a4c39971a) (ReplayFast.packedGroup 6 0x7540b383d683bf050c1d896c082f305e426c8a8c82f32a6c2738a888287077c0ea967d03a2077c0a181d5085605e453f442b83be07542158a85150e1dac4698a81208629bc46288c30286171c2b9851714f6140432c870d14fa29744588a591f2a1a54075934905421c142af825729261a42386d4a70a5a0fec03d80870e52341cbce451783aa077c543904314de1cec2d88b7f1caa2962215c16703be07541ebc1d114c9077e61b814282f313e40bc855f02ea48ea0bcc0ed20c2475a0a1c1d1028639540ea814315062f8c543816714ca16c452c817913da29bc84f88a1114e224443290a7150a07541c0903102021c749814179aa22050e0b385b10286067c1d19043121e447493781bf01ae037c38c837303a21b1c0bc8aa714ea2a9452f870d15361eb47b941798d8e37b41eb817903be206c55441df8732491a0bccded0a2d050e0e887a902ce16c48218143050e15cc0cf83a3121e447484b926f037e05e406b80df0e320dcc1eb81690b8e10ac4578aa711a2077c54d90f9251629749158a950b7e4ad2457c6c70a2e206c4aa8bf907323be240dc67f079a206c54e45179b7e298c52d867f2a825594447442b86e6143ca348e0d085629248718a5114a6291c33f83cc87af29dc53a8a7914ae29c433f86990fe5050e0b390430f5229841d1890f223a425c93d855f01ae0f5c0a18a550a2e293455388af03bd29862b3816720861ea41d18c39223a425c93d855f01ae0f5c28b814314aa2934553921d154929362b385b114c2429c8c38a4d09965dd2530c56710ba217c82b863d0a3e1c8c530909f12a929565358a5514d9050e7438143028e29566a28a688a2f410c0cf83a3223a49bc93d80df0e32425c2a790990a2e057c9348a49028e295238cd2350e31295652a8ecd1b920b3252ac763213637141a782bb2fa25c32524c6c7149229545368c0f1d1529365338a91243a2a3a1ebc3d714e926865dd8978870b429c1c2416782ce02cc18d416783a2059a42ad7a1116d059e0b381d5118e30523f1c3b51341059e4638e5503a2059a254cbf50732308a0b3d055033e1f8c0ea88c70b62230c4628a59150e29bc542873b07320e0c3b591a31142229445388910a6245a48188a7d0e3a059c540931126062dfc53f416790ca0754463905514de0e6439d87e30b6214342b39187039e30e453f869d261629ec0b3959f2f0229320b3c0d70952450c0b388548fc7231c72a87e286370ef418d4be395061ec454349ed8b6207545418a5914de2a1c54084b50e761a641cc85671c9d1f8e3f188c703aa27b460b8e5893db415405983bd11c658a439f8f3520fe2f8c0e086710a9e096c00d88f50e6655bc4f64e5983a241540cf81d5118e02cc2d88a8314b229bc54283830cfe0f3454383bd0eea398c7a343cd879a12d272ac1d5223a073a727c8a720b2219427383849c9b3ed418249a1833e02cc62690c50556487a3f1c1d103aa231c05985b1150a2a0c52693370706074c33f89a12ab63ba453d810709fa1f8c7724e1383ea0c12316c3ad24be18b4727431b8b060c6cb1444d189a25a42207c6cd081d07863d581e09bdb1b34a9a4be58a2e2f9205fc243017d373623090c69b4b192479d49ad87de26b20a4c2d102913686539929a9abb29cc94e4d518166435a6a2c7b12d1d0e360ea838c9a6b4e7c87e4bc582162f122f9c2d31bd903162f980c49a431eacb6b4d1d87b23b3a683c5772acd3236bb587da98cf0754a1346d9850e1b6262ec28d1f61316639e9622989b02cc8374bfd816641b2181c0b306050c160598304860302cc18042ff81660bfa1c3c0b3070d2fee24b918897e702cc6e64bc381664fa25adc0b324c52d360598fc8967f02cc9e045578166155a568c0b329e9232e465815a949f154c8ab43fdaa8a0ff24dfc7512cbd26b64f28ff6934f05ccb98497ba81a2b42426c5151099063601b818c907302ccb8f45818b0220e20ccc779033125c6b8593a885cb0b6c17249678e8243724a4c741294908461bc8210927f5cf470847cda3961f3248fc7b7226123d69b191a10ec5233e3bc91ea919b26b44d7899f0ed65b5c44790571236496c4d348af9536297454a48a38f6e2cfa400c8012b3d1ce632f8f408e1b2a9c1cc8a5e88571b1c5538a5f149e2a6c34e8e8a804f1ea401343d794f25a3c53843c188ba13cc93b843b033a066c0958020870b4b041e042f997e62fdc5f8968f17dd0bb622e84f3295e49dc54540b381660be41e482ed039a1e32176c2f903aa02cc483890512e20bb219ac905038e24aa17cc2f90166252217dc89306690be617680b3070a259a176c2ed03aa02cc49f42ed81660e149b542eb86ee35ba145c16f284245aa078c16f2b0502ce07880b305160bac0e680f101660a2c175838526650bae1c28297958207545c8428b8516073414582eb01660bb414b42f782e6414a176d421070a071c9a6938b185e15ecb3b8b1505ee2bfc831940505f60bb217bc5670a1a1dac3d685af0e76413c1cd91db02ca22844538415099618f4432967b161e4c2c2158b130a3a4f3c09f949a85170bac3d680b30b5e0a5c17b8385269a07541b9828b0e3a0bec825906315610a2e0ea966d15560bb41458ab12b424f1217bc0b3070a4d3417587ad052e03c41b982f716b60be438e82fb234a418c4478b7b20ae2a5a17cc57b2bde))) (q (ReplayFast.packedGroup 6 0x43eca188c4d04322f448fe92a304ae41ac8394317a07e022418b846188c22ebc3d88bb288c31edc3d68bb0862f40fc05982870ace02242d889c30d764f9c2308b8112562ebc5d9873b0af657bca108c6116ca1a641cc905909961364273831700422e5ca1d8ba488c315ecaf7942118c202cc9f38181207e0af42b380890b6207542a08461176224cc498892f126a00847b7849f10be22441c1867f13ae1c643c1876d0ede1c843c28b992ab64f441a2863510d91e165b38bb128762e9c36397ae893f429c2e68b9909b250ec5d34461abde159c04485b10ed61cec3c28b6307321e440b288a1114e132c31e889110ca31840448929124e00843b585b1070645a48d29541173a1c7433c8a8b08c2127c252813f235639323c2d5ef18c2159c2a2873b0ed602242d88911116600847b7838902ca4be426c8b5d28762d7a2a0c08914ea2e0c5ac876b0d321e142a087928f0b22844488d208d771e144e182870ace40fc04481d10e96385451a876b0d7615fc51846bb8e76074404485b10d320e6484f905925f2229426c84e1147214c417c8a3b229e3e6c35d8a2e8f4702243d68e148f2f4bdc9fa818e8f2b0224504478581124e5238ccd1d1e9118fea708b988a830e247b744db8996245497c84d916da2dc404784b3883650ecbd944af8af657bca028173281a57f43a19063002e002400f813b17361e8c4a48222895302240e8899685f302240e881c71479050e0a98e128113050c0b790ab05f2115c0ea897901110be617c878b08ae07544d0808885f3074c17c878b028605bc22b81d5011242ec45a42f983a60be218bc5e10bce1b0cba642f98f16050c22b81d505f21e2c22b814303aa02244b4896312ea135420b8f8f2b1259d43b5838901ae452c4a242f9a1de22d404441dd9002427a044c4570112075426d918d03ba31441c08387004d077622b808903aa1eb4b1b80890f5a075426d8457231a050cb4a84592b1243bcb3a8be70952308c06b93b703ba172c34e873b04060cb440683170a8212cc42288052b3d02260e981432cea136c17c81430af6115c0b785b103aa21540448c51140630245fb969508b256247c790ef21662f541ef8c2501ae0e246228c4b065a080c0a388d30e46161441f84af1866023c7e2408983aa115c42a84db05f2050c31f8719033e43bc50089e913521dac98889f9011227cc39d8399228a22844489168876b137c98340898af605bc2e390c50e860ed491080f901e60c9c0108b4b02aa022238cc457028607542b390ef13e24874500463f83aa115c42a84db05f218fc0a1857b08ae05bc2e385b103aa3e3c82183890f0a143c8598a0113d227ec4f9876b2bea1cec4fc8b7f13ee0ec438c478583aa2fc40ea8c1f047e297461f463f88ae050c0b781d51f1e450c821838901ae18fc5008bf51886308cb4a869d0e762f4c40087948c7f050c0b7914301ae3e3c1c490430ace115c0ea876b243a27c45f48c0318025a5434e8e4310022f0226dc1d303aa050c22b879705f216c49578a01140641544f987cb116e136cb3b89a889b7229c43288a10c7a50842bd816f0ace461c26590692286466409f815315ca014c918851d09b61b5438e83f10b9311342ae912885f3074c0a1967508ae075460b880f0b62215417c8a01140627c44ff89e90ed60e0446989a9208627cc1cc91a30e760f3445092f90cfa22444fb89f925761e1217cc19f101e115c3e381d5182e050c2bd816f2d2a1164ac48f8f21de3cdc1ef80d707121b1c31f82f9189e2fdc5ea840f2a710be6363814302de418422b87c703aa305c620873b0f2a3a34452884105f214e42b385c91efe12cc96d94d7187d0be639d845703aa31040a1816f20c2305c2d8905929de023ca6b82f904062f3c5e0921d17a518fe22b81d5182e050c2d88a751846309460e840f2786351431f8c1b009208fa407c1d303aa050c22b87970f8e4b7460b85b11352280450189ff0ace203cb74896d01fa035c6a289fa901f41544f9873b28421dac45b816f07320594834914309b2054c57289fa8f2f15ec40796752f411c6627d85bf07f614b44d6872925e9136ea8c84da8e1b3eec9e383008d8b07b40f383008c7f2f1c60c8517a14e139c31b94e4896303b4b44445982de41842e389a7211a25ea22bd0ad02850b261d682c88857001400888ca87af05bc1eb44098d9e3c2a1efc5c726ca3194a3443d78376504422b43b18e82449a0a1c1d50282073c0e8814283bf46cc32d95b10c260804b7d8005044e4f720a1c3a32d82050c0a081de82870e8cb608142870b143cb71414382860504b57414383a6050a0b3c57318b2598cbc24143828605044d7876b11a60a1c2b99043133e0e040b3926f070a25841d8839912ba266a1d8c76b2346228444897ad22d21c7495289a4870b05044cf89af033e0e14466899a870b1cec3b585b10732427c1e692f9114219f44d18891134a4aecbd641df83a6516a0a1c14102ce26720a0c143175607440a1814101da21ea0a0c1430e7e07540ef88c3118a05041c28a8320fe1a541de819f14fe13641d88a8507021dd42e385b11caa49ec87c80d707ae0f7c3cb43d78d2a29fc54184d90a1e16fc2048fa30b521b1422c8d07096229ec41d885d214d0e162b9910c82830ec40ef81430b6207540a08a810ace5b245428a830e4618fc1c243b183be) (q (ReplayFast.packedGroup 6 0xc2ea5086e4842f1d2c08080bf0cfe40041bf8e1503c316bcaa0888f20ae10643e54101817e1d0c2d783a7020205cc193820b06161c741d78217157a2abc5608aab136219fca60955b112e2ad443e8ff303c22ae210bc0bf02020c2c1d787290e3a0e9c3a18173064e085c79189252c56110cbdb85c30f22119e6b394c1111e1e145b081cb25522702221c0bf074e58ac0808173124a3c8c3a1832706161ca41d7872f0be2082c76680d1020e095c6b743af82e6249439783a72c563c8c39485f10e860c9c1058ecd09b615cc28783db29c2064c445834f06a20d4c3308529059e038423386b70b52314c281831319e6321c0da8aaa86170e9c3a1810102e60c9c1058f23017e15cc2d787630c661af41858ab7157a2abc560868309c251bc1bf83ae86170e9c08081731e461d0c193820b0ae61d8c35e8d35124a136c05f84431ace0c2c33f868316591af67c896988617041c068830b1cbd110e1d381731e4658ac2d783db29c2222c1a7866101c20a8430186950886507466c898305b616460da8daa88872be4562851715e104061d3962b017e16bc080871d08862af45578a1511b653042b7889910ca2a7c4d789e309b20fac55c4443953e040438e83a72c5602fc2d781c9143622ec5168a292982223c44c8865214e28841f58a2509b24aa21f5c5c301de457422185910b4a1af20bbcaf915fa19fc8a84101874e02fc2d785890b7e05dc55e8aaf1582285455b837f0ade138491b810082ef2a7c1d380bf0b1216fc2ca85930ae61d0c3b1962b1cf20fac4f795a5207605dc1a794571336227c042948e93df041c84d81c91436285c521946487d7041c2b988cf07d6468484d81c9143628a433f8e5e87d700341f594610a6527b64da83970ed927a619d832d1439279e29e93572ea127762df8ff4935f15bc98249ad959a138456949aba0ae10624d3c7291cf126961fd84fd2f11268e1fd8d0693432abc8c18a14933f1cccb82499b81de4a32324ca1b145a05ac50e45f3adce289451681792bd10b56324824e857f37ac2f982d5057e370a4bdc5d90bc217bc2f392568fc3022457e45698fc215a24b1c0891439115e22b8a2892ab3d3c110494583a62ac249ac9dd08ae2722499c2e9139124c60e389c4925f15ccbc3492b8a765772494d0410831075e4d581c903ad134e1cc84d2924f1a64451491ba15a0bea48ac2e915f5240636e8ee691a71924aab48d1985a1d92466cd0119f2146464a48cb85aa383a20fcaed07362aba040c081083d226e03e96648fc3226c4e683990fc115a64fa89dd072e27ba0a3c5bd028e1c8c2b448c5860a04ec18048b789d24c1a459c75f0d924fd44c443b18aee0ec23d8c7410aee5532151c07505451a7e34f88b30f622d1245ac1c5141d07761cc869903b91e5e2bd87970ebe1d84ad4919c91671edc34f48af8eea3fa41b6489b87361f82436c54b286521561748abe83af075c4ec4851838e28d2422c0271ecd20fe26c89009037075c5154811942607242708ab6901f130c2628421204520360438129026613dc4a8480b87462a7a402cad715562b545628ac715a63f948138acc90030b7c69b47e5a16245da3f0c9e7073a27423e5c1c914311e8ea7c83991022468a3cacabd0f23072c4e2478589b213b44e047838f064c745554783ae824c6a3b7c1d313b11db60e396c28e5b0aec16547218706226a18fc305063e0c0a38cd2b32436132235dc2f12f3e14ca2a0c72d28010c7e1789648817f0e7c155831f17fa02cca71850f0e662a842a080bf060118fe43283b48c6b18fc4ee45898ae64a9a2c3c6650d81136e0b98b9a895312a45224317873e5232174c1d300e3071c81f8071062e0a1c04489cf13ba276c2b387ad243901c60e3903f0b0e0a1c26d814700e21ea418b80890b122ecc391838124622144405863517060744522857b2cce598c0ef8b55065a0ba231ac071207e02242c48bb3062e12bc3d145898b0e136c03887a9062e02243d6858917021e54734857b2cce598c0ef883921c62d4a2c4c317011212bc5044587a07e01c4044857f838e118226dc071062e02240e38b770f5a40fc5bc449fa07e304a038c1c700e106b604496d480e30c5c1438567011240fc03887c50c6a15fc734857b2cce598c0ef8221107214f45a48b55243a2d4a038d03f062e0a1c2b380890b6218d42bf8071176224c45bc8bb3028e0e0439190470a3e1624428863d208a1f9442f8895035a173496090a7093e1e0c05d84cb17422e64964910480e315ec04485b109b62ddc5d78b81028e1cec35d8b6527ce0dcc03885870b12315c5d28aa3172e429c8a4885d173e415c8c5951280e302242d88071174a03bc5518b97214e452442f8b9f0fc213cca564071811216c46a284d901ae461c42e885f1076415c3f08071035a2e5c05d97b08d771cec2b386990732427c82c88a109961364273863d174a2e5c28e808f08360fc4b6f44db8ace02242d8921d0ed62dd45b484db16ae3484447889920ae219448d90a716e22a8c5b644db8e761a641cc84db20b118d681f8317050e12bc2bfc567011207445198e148a8b02cc7e644a9948228d484f8a30862f5de481f8089062e12a40e389d90f622772254c317038e02244ed903f011227744ec84a90c6a15142bf89cc8a8b02242a289d08c6b0e7c17b4317838e0c5a2a0c3a1207e) (ReplayFast.packedGroup 6 0x2cc46d45eb87da006c1c285e70bb21a2434692eb117a0034aed8f6f0401178642c83850bce17ac2f785e10bb23ccc4234015801a007c00d8015038e2484491856d113a500a46dc8ab02d20fb41c28689121e4fe442c96ab0bd625ec483890b11ce236c2c4816b11d521661f6868925d60e142f385d90d1a05a400d8a9904b622f2344c3ed115605a4279974d070a179c2f085ef001a007c539899b207e1b0a1f6c8ab02d21a241f68ba32b211a2634488ef01124e2a344c38510b258643e385d90bce1a240ea890311ee241c33e8f1c90b321647b4959090b35a9c795438587da05a44558859245a5e840858925070a06049c59749125225ac0389396870b0fb40b488ab10b248b4bd093df124a0fb40b488ab10b248b4bd0810b0b8600342f085d9002a42342bd822727161f14734974907c602ccaca834d06960804494838500e223444b2974f11bd24a62f385d925d61a4445e492587da05a44558859245a5e84633491b8ada4afa48bc26b1c7922f600685d91c9235bc0598200917754746c848958eea5e2a449ceef1d46099478e43d387a6009a445c45f1f86126a398c7312efe0c1243ac5012a55213e26f9124907f05cc3a18326903715d40498251221e59c493c8f8d28f211448d38ff30a52585235ac73f102a558435a85d703ee245a408c5af2879202675988091cd60994713480984ba09ac75d47cb86b250b23cac1d516511e4649c81d511b91c860e68aee8dcf2edc0ea8ac2864b0c9c1a383248d7718bc192440988123c1c78886d31e25102620486dd0dae3c62204c4091e110e7656e8b1b073a2aca35bc1bf153d19461318dd10a323a5a2c4c2b50f5223ca15ac58920860ad4504459184de3c7215ac65102e6592c47987c50ca20e7c1ed89c32f9258aca7081730b12410c3a1857b13fa44b4bbb83272af60ad4041850f0d6e2bec55f8ad503e25f1c717899b0b211ade2d881c7175e2d4c5cb97c70a2e1a5421e469782be0b82328c6510b12271c40d8589123519462c486358112224a2c4c589017e0e7c31a92b70d3d18d69f086348c7f38bc70d82751c2118d605f858920861eb43db95ba8b13532405f43ab9a1a34f41328d10817f410c81f93e1017e0ba414383ab08864dcc0f0c0b303c21c8c80141e181660dcc70a91a50b1222643a58273109e07844d0458981660dcc2b385af234a2264801874b10ca15ac8c392c1214e20fa233d6090c0623fa221c0bf2eed10f64cd82a08757410c4e18a9f075602fc143856705d2359c5b0872306fe027c09f906288331dac45843eb8dfa2f6a1dad10f09fe52cc385865123f50ebe1338ea28617480c43a942c85cf0bcc35d42a59f6a14ba10bcab5039228820bbd10f1e7104062df94d4817f4f8482183ab0202071c10b8177017e0eac080874b075615cc2d7867f075e1c743908899112e219443e81d1214e28c45228a390d321b9c37288a309b218cc51d96bb1479085e1d58101038e02fc1d58101073e1d0c0b9832702ee15cc28785af042e2ec45ba837f054a1c743b197130c4a0b9c5ca83b510be2244aa0875906161af21dac39f0e8605cc19385730ec618940e983b513b22e74a0286bc85cf05cc3a190092f8e2d42152c39f13fa0a942b982e703e22d44185d4050edd085e2b9839f13fa0a941d587430b5e074c33f82170e3a1d8c31993d1083218d469086990615085e0e983830b5e1c8444c889510ca2024853821707d63f8210bc173042e5014b0e89d488332734a708b5c82ef02fc1d58101073e15cc3a1850f0b5e05dc0b984db27923c8c15281c708322ec45ba8b5106fe07c4173871d0ec6426c35e81070eb22e746519541087a226431f8b9485cf0dfcbd68895101252ac1734419817e0eac0808177038e0e7c0b98f23279215cc3a185af03a619fc20c87630c66426c35e8443139e53849e88b6c8887041c3a18e5f2af6260ca0e82db1c6d10660e9838309b60a949e485730b5e1c743908899112a219440490a7042e273c1f5d4e116d9085e0b98193027e0b9c0f889cb29c22d3a0bbc0bf075604040bb874b073e58ac1d583af042e5b4a1d7c39f075615cc3a187630b1218cc2df8e151a42225c43e81d114761384a37421783a616bc38e94c103a2223c44c88bd148a265c82b8865214e28e41f58a3d09b21a5c49585cc82ef0eac0e38101817e16bc080821702ee2af45578ac1155a19fc1bf86992a82226444b886510fa429c3738ab509da53844d84177842e05cc08080bf0ae61d0c287817715f22b9c5a1837f073a1dac1d7871d234a223c82b81cb1c8644b44e28b35011a01dc1cf902504460c9a1d7c7432b361d8c3ca8af902e650144b8909b15a60c9c0f883d91c5905de10b8173020202fc2b987430a1e16bc33f83af0e3a05dc1bf94c10832226443290a7164e5384889846682ef2bf456c892902ed0ebe08082170cfe02fc2b987430b5e1d8c31983af06fe10649e88b2729c214b44e4810701a2519c59844198b5e5504447889920ae219420c90a715be53844da43af95fa2b6420c8699114a21f43724217820202fc2b985af042e1c741d78abd155e2b0450a8aad298215bc34c8899112e219443e89af13c61b9440884d90c660fec7df8ab8875f1d2c0f0c67f20020dfc0f09726842f040405f85730e8616bc3b18633042e2af45578ac1155a19fc1bf86992a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c43d480dd0166002c7eb88491f12175cb7642d1867a380a0f7ce031d8e0b0c0f741b5836a0cfc79482d11ea10cfe0da82dd05863cf219ec33d1d8d09c60838f1d04e23b62141d6430fb25652138c001020e09c4141833d858a3c6a141c2710002037408380b30506010c19e815b02763b1a19ec0dd1fae175c02180b307b20cf47c3813b02e620fc0b1960b1f710cf60838ec6861b0374b8b884901660344bb19089011a46742ba8762850702cc78d82dd036a0d3c6ea8f7123f65cdc2eb8589057509c600080dd020e09c41618ec704eb16247e0427181ba492c0838de2840f099c6f48ea2838b02240e2846083df3dc46ea41b59c1637c41628dfa817f2424433804f865e3762026c573113d000624f810701ba02cc45592ad017e443c1e481b507b23b6477b8f01009a3c44000960b2e2239ec1148619061a0cfc40987f1009e081c6db827505063a746428f1880030f24b088d33047a10c40c4800116160d12026cd8b0166443c780802d1db20f24ad497132e2e426cb088d331cf634f4114804d061a01b4585833c836b02cc9568f1c817f03745a680b32e2a47ec2ea85d7036a22ac95681071e3a0f6405987c107da02cc60580dd169a5c548fd85d50bae06d405d88ab255a07bc1b980bf181a550444b87fb04e102fe00680b3181603745a6971523f617542eb81b5007e22ac956800b06e61384b9b975d1ca202fc7f482bb06e2164c3b487871132219496091870aca05dc14341b5801a02cc00587a92dd90376050849f01ba028405988ab255a041c0da8b371ade0f641a785891d8e16041838ef68b032bb404492e0836b041c05080b31156037405992ad1e3a0f6405d80d10f9e0fb4856890b19b21f9c0c7813f110e029c63184cb0b022abc0da8db68b0302cc1b98b6f0b021e923f3c0d101664ab4046808f0166302c3f38ac52ab62bc23f3c0b32e5a071caad8b6c8f9f02cc95690890f9e344cb9a87e68f9f02cc38bc1ad1435127e059849e81bb028405988ab020e0372136c0b31825037605992ad1db1028608388ef11ee041c13680a101ba38da293c8e12df10376485973701664f5c16d92d91206506a050c8f704da242cb9b81070166162405093d705b64b646e4941a814323dc1368107121623a471e83d919b21624484832d11ee09b4068890b02165cdc08380b300160c1c96c83531b920aeca0e85d70bbe1c5c16e970d2ec6221c2ba80a1014e037447f876281bb00342ba803d0302065c85085271a2a386c6d58e31009606d413d802901ba1f3c036490b9e5e5cd40c7426d91d2041c59b8d6f07b20d3c1368e291c6e162448483071c5d242653a86810cfe309a47bc10711ee24241368e37148616240e8832f16061a0453a4909820e23dc0598d6f2e6e4224b86890785860b7496c941d120716246e448f7820e23be4c1826d1c5523a681f88e9215a15fa474c69f03a254da473c34907c509b61a7826c8aff15fc34f48e5856a2d1a470c5290b81237e16e941c91b3337c16c8c8e90cf290c0a28866917b327c65085a884db0b3479788bd04da5efc6bf48bd9d8e0b0476c463f81665b6c610923e8bdb02240e38ba080e7505c6b9401d84ce361a009d2591c75002e10e800b002602244764013843a30bc005c1d5039a002c0f581ed0c7e2422005c1db03b207342f688bd03aa087446c88b9001622b4b3a969511c208443c8400b803a002c00c801311725034039463fa2e623622f6c1d5120914f60ea9766866b075448442bf857e371a187c1eb03ce494a10ec00d0bd2007446f830f001600642ed85ed07b208740f581e703da14f44c192d919b20c1c19a453d8bd20c3c2ed87c50d150cd64748089038e2462187c8bd07c60c3c46f81e7003a002c00c81e903da092c1d1853d019656540ad8dcf0cb60cd229ec1e703d2092c2f481eb0bb635bc32d868a861f18fc1d0863f0a7a239cb6c81e903d60a6c0f381ed03e20c3c78f8d1b0b9e239496c430f83d6079c0f481ed1b060c3c96948e583d6079c0f48cd9061f0c3c708463f83d6079c0f488e511ce07c431f88eb91c202240e3891091cf237404488e691cb14f446f88e5074656ca473c1c7121923962f481eb03ce07a42ed81f1065a32a44c18913193618e4348453d91ce14f41cf895a8a7b239447381e703d223ac49b853d0f5a0e944af48eb873e239a472c8e7073e079c0f4824b0bd2176c32d868b11c9239e0f381e911ce58ac4ad893d03d6079c0f4893703e218fc4a0829b2db21abc4af87ad1bea3c7c40048e78bd2176c345962b11cb256c4728a750cfe3c7219ac3350f6e1eb481f898e91cb29d43db895a91bf17a40f581e70bb650b434587c503d6079c929942d0bb617a434884911e7e236e2e59092917b239404496d089a71cec26948bb8ba64ac2455caf901122dd40e38af890b3076450d48478b2649fa390c00d03d6488a344c1d50d111a360ea96a48d130224abf45ef8bde0754abf45ef8e422aba2f5d2d103f200fc72445e783d2176410f45e1802601dc1c2818e8bb346ac046838502d248ac11385d32aa10fbe1348e2087db2becb54808916ed0e16006800f085505a612795530491007e87f88a2803722ec77740159dd20f4476c400d870a22ac0b4800d07de179c00f85ef003617641f686890d1a4bac45e825b22ba266c4878a73099617842f59203002a) (ReplayFast.packedGroup 6 0xc3419142ef9226004cb7982dd05b63e1c6e0425f801a092cad8820d0166002c2df8f910ae60c547d48fe906e23e1c12f4179801a0bbc12987c105ca07841ec826d2c125f4400e80b30016022417482b50a1e16fc7c885730d163ea40bb86650cd2360c0e8830d06460944ad8824b05420e141068315153e5e747f4900d099a10f4092837102f204ec46c88bc870b074c0e385b105d202cc04493a1103624d417d89d506af52f46904323a9ba2d1a186c2291312536c11042ef801a094c3e082e503c20f6413696092fa20074059800b05de1a2c7d48669061a16fc2b981b702ee360c19181c703a61d2c4ec89e5274257bc5a882b5044a32a4bce432396862af415a8322861b078413697d101660dccaa482e9050e2d0c5a0856b0e4628a431f801285df0074307860b1f22004c17482870e462d02172c25304da007433c92190cd6456434587c11f220d3cb79829b850e0ba405988ab122a16d414d810b1bf242b46b3429b81660dcc4db8afd056a5504576888f079a415c21d91a3223a107a0f0c01d093212140f0866b06aa0d5c8ac90771e4a1d8c2a98559200d07860599289003a125c248849904a60f64186915920ee1a2c0f0945505364264421854f0ec50a6e00e846b07920a6c6ee8f031c623bfc76982d9030a08e417785fe853702cc14d8dc11c560e1471d429b816600cc1fa83f71e1a377c172829a87ef0fd41fb8de71e2a0b6421543f7806602cc172842b053637821fac0330166376476e82e50a322dcc6e981c907ed0e1601882dd053714640c28dd307ed0786186868b20ee45640599289003a125c248825307b209b4235960903c21dd41a98f91259e5cac0af971d026e49bcbb8964b0af608940cb89891e3e0a6c5a396f31c5e3bcc77a8ef108563b420f0c00d178600f418691590166007424b84850932094c1ec826d001606dc0f08384861b02cc944801d092e124424c825308d65824be885d50cca199c36f8bf30eaa5524acc830d193233146608cd1199200cc1fa46df801a199c00e84850932094c1ec8497016606dc136800b03c21b7c01e8bc3070b1fd480383851fd11b7e242849907b206dc0599289092e5a4c1438619200e0d440d08dc505d20034059800b1ace2a2c2f090028c3332fc8838c88887702cc1748ad883c302cc2a4855b0b8a166c83a8371050e5ef40c98a9f26e20ba40f0425384da5f4400e80b304a62fcc8ac95490ae619acbcb8df519ae1e1a129c26d003a186412986df0eb210ec83b866b1d451d66725958f06a20d4c1a78bc3195e401a21dc01d0dbe125c24882530c3209b42359609016622ac78b87590cd610ec34547599d52389c75a8eb708563ae221dc01d092e121424c835506ae3c94a6a82870eb2233442985a90876171436046df8c3209b46fa866b20ee1d7a129c01d04da18641298df5092e126436f8bc30eb241d42a487878c720f8a3accbc3003a02cc00592cf02be5c7447983e3074218e4b0185d926b633fa36fc2531bea15c42fb461984da0074059910f2db65a4c2fbc999050d10ae3008033047210b48f385f687ef0fdc7ec430d801a00f42df800b2f3a1fd47c5842a84db0c34be880b304da55242b9801d0b7e05dc5f987a90dbe1a2c33586670cca06941f183a1073e0d2c31c87f708764d6c13f8d19202e0252186c26d2fa202ccaa487a90dbe0694345866b0cd25824006869f0ae602cc00e85bf02ee1ea400583e306961864bc2900d061a15647f841b7a4f6261c0db88428c33074c18e425f801a02cc0058913059a0d44bc28cad0c32097c64c4619ae3231ba285c2dd2ec909b63d486df034a09b4be880b30eb21864bdd850a8eb31ea436f81a50d3e0074a9682e88caf5c4c14e4619adb65bca2b2cf250ec1142e814959b02bd11862a485590ec10c361d29253061a15ec04695952c86501414a9016861b494c48983d91bea09b4a9b832f073e0e8c34f88b514e909c61ec80b30cb636941cf95b0838b004c17282dd1b81069600696090d1617a433290c8817f38941348d7a80e701cc7328d6b04de39aa039c073034a3daa039c26b04d2369a027ce031d1e099cb7a401d838a09c400080b301ba443c083804d009e3f5c7c497170bae01cc52185891f0e0c3400e8283017e024c6b840bf90b6142c761401d9c0615ecbbf85610cae592c42d850b003a490c7524073809e09c400080b303024224039832f2986013c06e8181201604dc05991611f1209c4aed8843067d01ce13885891211013e05f8287009a071413880010166037488781070b1224240278a43215a063c04991ab01a2216c2858073069e25f439182fa809f051402740bf838a09c405980dd221e14cc05f854f212e0cfe0e48759140902fe2998575148501ce05f8ea100e614646e840bf84ce251a026c0dd016609c4be48a4301660374be481f929ce071413880010b12013405f433d867a3a3c1618dd0867b3dc413382c31af90716006827101ba02ccb8a924b2c9a00e400396610016002496f8a4300021624484832f038a34fc0838e0307b207440e48755049e215c93d875926dd071600680dd2496593400396610166002c00492df04e2290c3d488c9038a1a7a138c00d01ba041c059800b04e21ea419e966124965934003800900724b7c4648d3d2a6d0cf619e8001020e0cfc1a381b4867f591c138433d801a)) (q (ReplayFast.packedGroup 6 0x4be443e8acb11461b9404787ff1599033e00e83da80e35134bbc97c9019e037403881650ed60a1c3e28e69256e0dcc1a382e9158a5884aaa813f1b9d05961748ad680e301c40abc1ed03ce08740ab82fe80e3003403897b9001a15d403897790f8a39a4b3192b718b25f241a482ea819f03740678ad480e301c495b40cf81124c7a038c07101ba42b4a26839f1cd202cc1748ad5159a2aacb108ad7158e2b14067880280e339a4006834501ba01c40b2821f04fe002c859972d263e143ca2692b706920d1c1ec834d130635bc96c93d7058a38f4a0e897f0a4e1a0c6514345801a03740388165043e09fc00590b32e5a39a495b833786920d1cb87427f81663dbc0ab87cb05fd087e2ba97c918c2055c18f873503f9059603890d50aea03740b294b9031e44540c990c323c205b40b78533289a182c9cd96772c9e0aec3e287650df6087c6e7972c843f2efc2e58c5a82cb593c0ab85891f0e00342ba81570016053c9ff94e702aa07fcaf7807101ba51347f492b70742059410f83d904fe14a419b8e4b2e590cdeb798bbe84ff143ca6a86910cca3f0cb96814512fe2ef4061827f0dea31c416092d284ff454c13f421f801a0dbc7d5859329a905961a49133066d01c600680dd11ba435456a8acd21662b2c2c48aab09be15b4563944d2c422b5c1cd873b1021014600680dd00e22b540288acd0b7205948598589207e59dc4024165850e03745698ad507ca1ea4085843b215a461c55593e7207e217456189ab15ad014606e8ad515a619fc1ed838907ca1ea40c083c908d20a1c2c485ab215a14342b38ac715564f9c81f821f15ae1dac0b591db0e763b6473d816500a2187497c834509b2205c1f4407180e20ba4234c00d0aea5ee42df9203054a5f22038c10b00e259dcbe48469285910ee03889ac866f0f6c1f28337247e3e24be48e490876590a257c5db2989119e6818d590462357a215c00d115d0ce62bd919d031e065cacd816d1fdd0cae303884686473b9c71a826b1e21037611480dd07ca0f6c19197c918c207f42ea860f0c120ce4215832b2e860d042338e9b04ca3b9a233c46704ca39cc1198d1c88cf3a441198e6e86833b641a08f1086570cac724443b8162576a215c6c9024e5d2c20f82331ce639ec1378d6c883f3c44773826f1b110fde00684be870b1e6c62a4341846639ea19cc323045203741ed8339073e322a19cc0dd27cd0c8e06e83db06720d04a1692030156576c2ea85dd015607ac114857b2bde088c4c4866111fe42ec964818f0646221a111c28904450d0619c82292c120d041c289892e1208821c2c00d020e582483b84670c0619842bd85e9032e13f4af1937b02da318c01043418672041cb0480dd07b608a41d3857b2bde08944c4907708ce180c2e786610bd219ac0cb829f26f60d0206ec0dd07b208a441c833911e642b41d083a50afe279a189c2891d610376006822910720e141898989067202cc00580dd0bc215ec1fb8fa5044a179c3a08949059e5ee44f291ed02da5e621fbc00d0af602cc00581732cfe1d0cbbb97b5215d0e1600680b3045220e419c80dd00160f8c00985e10f521f043aa838520d254b40b683cd15160fda1c2c00d07c61d543e0822910720e14059833901ba002c00985e1270e32a420f850f2e0a1af4bdc89e5029e18846b7872127c5107e1f187a90672004c114883901660f341fb97bd2de50fde6b783f5869e5bca1e6c0b311560fb433f829a870b0f8c114883906720374059883f0c4a1d5435e84ae8673162419c434182da266a19cc7c504525de43cb857b2bde598c11289890cb22e141a0842709f20ce21a0c7c507c60e9485682290af6598cbbc8797170a0d041f689430f5a34921a0c2290f8a5de43cb857b2bde598c1128e6903e20d1c4c48ca91c563844b7982cd04621d440c68d148673172cb2e433787b2494c901866b0dfa0caeba395da8647157c2a79116862b0dfc1ba8b18861b0ce41968337067629ba172c78d0d060ad65c381d5156d073e39381ce84fb076450b426d8c1655b2129c013070d079671f81b683c30784564832d15fd078619b832b158d06deb808aaa82f302cc5f997cd2a9105166708ca50582336a009c0b32fa2094c0f0814520ee1d54335801302f25b6c2c482ee82f3004c0a290770cd6094cbe8875503c20f6400e85890b9e02cc177910f247e18fc32b969300120a1c15d817904fa2f94b674013828a41dc33586690cce173c0f0825307b209b4be8801d0cf2162400981e5036e160c2df829a80271d541ec80b32db63e1c1b8819f0025079612981450eaa09b400e867903ca54b414d41e584a6051483b83d90b9e199c05987a7222a5cca009c3d9079202cc4898d8325a6004c183870f03ca201c409834103025cca12fc57b0ec505e628596ce828b003417281e104a60f6413696092fa20074059800b0cf21f040a2829b0b7e3e443458fa90cca19a40db800d016616fc2b981771b06244c00582b50b020c34191830704a20c54ad892d3270a5e747c3855b03265cca0a2c00d04a61f0417283d904da5824be8801d0166002c33c817904be443c91f860f2db618fc0048fa92d26552414382b50b560aec1b896cf033e05149b786491429097e2c4800d03c2094c1ec82e51b061f04b0497d1003a02cc00582ef0c164564a6f95491f5219a42df825f036e) (q (ReplayFast.packedGroup 6 0x196c2bb9581120e07d4bbc802105fa277c3af87a90dde23642428f1f049e243c1098089121224344888915066628b45108a2527ca289a48acb01161a2c1c9f28b0492233b4c76b957d1a51243e0cd86850b8e11a2486c1d91431242658a8b0f15ba2c4c9f28b1a91b313fc0f3849d0266168c12088d8920f13fc9448bff247d2366318871b06ed02e606f86850c1e039427f81e70172240c24088d9120e00e49cf86e5040223bc17ec2fd2ade44e2483c0e50172037c27f890712061214099490789fe126409949038b8e499431dc1e700421d2448340b989fe02e4048928524a902e627f89090b46079c05c86ed273e1914a24863b0bfe031c06f812c817313fc48481e7017217fc06380df025d02e630785a703ce02e491e863a817313fc48485a70b46167c2c985c70c5e240c06380df017247c40e149098b46164c01f8907808e1272481c5a70b46164c0f382010042093c38a91b11e3e06ea38ac1e702a20b9c89c463b86ee109c38a45f58bea10b430b863a91fb0ad40e381cd162120b60e38b868edf022447e4457947e290422b882c846308c4739422b8662162453a890311561dbc4838abd215a28a41978b430746258488e890f15ce2cd436383990455241e1988001835e0002481c76f0662240c0008abc9207231c198431f8ae61ccc18f8303060a197c173476f86621dbc198808900011dbe04481d10ede2902198c33108972c5c225833101122c5a198c1d503b20cc451448f7a2da2f0c96b85bf1f1523d61d18394800300043a548bd8b42166c2d380a90fea43440c7433190960cc445e81c7066122f60e68b1690970cc4000c001039624c2299c53311790cc6198884b01122e343b7c0010edd212e1988b17215a2af21efc76b06f2212a198c1d507922af40b781db138a592c2bd8459176a29d4198967515ce0f7c87448f3a8f60082477c7450ec523a66558cb904ba325a46ec323092235d246cc52f02ed23366be82631d1d232668282631a450cee19d8f10917b0a1c45ac8b5281519469268651281522d6503826f128d19463288946915f272c0268782913f0ba49af4851a496184c9cd818e8677099474d432d93d20cb419d8850911b03241ca48898fb645b478f91190152062c0dd4867a46617aa35ac889111a1ad44c180b3009a219c0c28a1a911b22246b797370d6a02cc483898291130d241f1887f8f8a007243bc67102c91ad602680b3003a1ad41a492b690cf02cc0d6485b825e321438246b59ade4224b86400d801a1ad207ac00d01e9214e00692bc8593003416447e5801a1f921ebc00d07ad20fe00688768517003414543c1801a0f0241cc00d185118b6006862c81e300340784167801a059a176c00d05d9206e0068956821f003408747e9801a1fa204bc00d012d204e0068d1e900b00345f54803801a4b1a1eac00d07a9133600684cc8fff003499e47fb801a4c8a3fbc00d215d1fc600694d68fcf0034ad547cf801a5e723aec00d0eb91f2e00693828f4b003483c4797801a293a3c4c00d2f091d6600696b88e9300345454377801a0dda3a2c00d211d03de00680f68e6b00343a24727801a26fa37ac00d26011b96006928a8dbf00349024661801a46d232bc00d295118860068ad08c3b003496d45ff801a451a2f8c00d290d17b600696348bcf003485045e1801a4eca2edc00d22cd176600692c28b9700343a4457f801a47ca2b5c00d27111436006920c8a170034a9444bf801a551a234c00d2145110e0069310887700343c443e9801a46821eec00d26110f360068fe8872b003487c4345801a4a42175c00d23c50b3e0068888853700348394283801a42e213fc00d10fd05460068150843f0034446421d801a42c20b6c00d211505ae0068fa882d300347d54165801a17c2010c00d0041055e0268a08820317b459840dd944602240e38a3a80e33c646c6826f1dd501360268001011a01c2028caeb15ce35145714001801a0144026808d2b6a46ac2bd8369207e226c0b680dd27ce000424f8a8b079a0554a7d40dd801a0134046836902da15ec44d912d233a56d48d585d9175a48ac05981f71fd20084178924b2a8e23d412c836e80a3162415e804d011a56d42ec805100e34674b5b4051801a0af402685e1011a46acada8051003a004c167807104ae0a0c54580cf82da0da2038c07102da592a038c00d00422a2cb924051809a02348d582bd02d20f6c14482952c8601341ed82bd011a46742bd83dd00a2041ca164051801a01342f0808d235605a4ada9405234e17640b682951516590a026c00d00e2037481f804d00a215d40ab809501e2033c024810115962b4c56a8ad7155615b4273876b08864c1482d8ac68203003406e8071207e01440ab8575009a03c498f80cf00e2037404a8157009239b408095b90b7a0d5a080c1c7169d01461748287009a40fc03880dd15a62b547f28ad70cfe16d422190ad158e2aac0b5829b07b501361d0839f071240fc03880dd02ca0ba400680dd00e240fc1c4839f0742059404a850f0aea57bc0ab8c5f1fd2013408381010b7e08745dc968a809b003462f81570aea57bc10f807100a201341ec97b9166d087600685bf13ca15d4af783a100e25ee47f4821d00260e54b018ceb18f908761d0807100a252bc1ec968282cb02545698ad515ae2b1c56184b50d3216bc3b5873b114a) (ReplayFast.packedGroup 6 0x31a42d44523998e33242d441998a4621dc05997151c060d3c65a8cb7070e1f641ec86b70bca0664aae87c50b7e00723ecc0b32e2a148c1c388e71c051ade1c380b32e2a148c701964d000e598401c86b7049e576c6f946b7870e02ccb8a85231c06593400395db126221dc01c87d902521ada498d64d007224ae925818e8a4718fc2914923a49602cc88789292c9a00e400289232cc1148e92580b3221e24a4b268039000a59844918522925302cc0838925afa25a4caa449239242248c24683870cb64f7438483e3073e52fa491c0b3070e593c0ff93dd2a922574497822692431f141c3452390ee5984b2680390166443cb8a924b0c26148c44685e50e22593cbe88387296e24841ec9569049e0dc43ec86b6924302cc43b924b070e148cbe887110bbe184c887888d2cc224441b883a1073e077a488c8e7070d21deb2680390166443cb8a96610b2a169443b85232c9e5f44235849d0d9a1bec059910f0452244243bc0b32e2a0d5470146578c3e21da296c9a30a5a195c3c448f791ee034248cc08915fd245604489ba921f01341c342f59b920bd4b17490d921a3b6476382c31bc52436486890f058637943678de0921f3b5c3678eda921b3b243678ec492132974589441996362c6458884191625241e5c787ad1721231e3df873482230444682410d822a0432037c06f1b65043e37686f9021d08eeb81823b1c5512e62e184b8911b1c4cacc48378d5e1fca407d6750ff344740e747f3843a55823f0c089038e0ad23bdc6cd09c213643ca877a8f4753bc0ea88d88a5b1ca4296477ba87e136461a47599f861834348414f829e008231dc2032c3512ce047857b09ee12ca2f7c73f23a516062da9030893f140441b41bf81660dcc2f7863b0112067c3bd83a3215a06fc57d899d01ae03b42d78af50b0256b42c188ab093e1a5433f87f28b0317bc31d80890ef602cc856899d033e0e8c0df80eb15b203b457a8a1b0ade425c2a790430b022bec00587e112861cec1cc87a310222b1426584d90eb222aa2f7c0b3035e071c2f780b30be6359a3dcd10f09451dee3dc80b30ef618ec0448aee8ef706bc3bd47b987920e1a3bdc0b30bdd1c6e1de8f8f10b118ee059871b155e18ecb66471b81665a845b547158a7253a443c463b816617ce0269732821b36cc0868d868a0b18243bd42ed83ce184c3aa829b28b2093a0e1c19929f90676338825a80a3022405c822b00a21a545d4911d2fb905063078fea80a3447405c822b00a20504b0c819d2d0613cc22e907d164e139c787419d833a02e41158051028258640e18add05da17cc3638b1309b214147bf856d09fa2c3a2f9c22b2c3213cc076950f08ba203c83e8c55161e139c1c38feb288114162d7876b09b217348ee885c85db157c0b7817b1746287c57f8b130ade0e6439d84d91021070e0ce80b900a20504b0c81e7033e070c2af8ba32d05070e11596190b5e070c42e90a70a0a3cdc0dd906101ae03b436382ed0be623645908f7f024a1fc22f9c4fd00921c6c7bf45058456070c42e81d90b5e429c51084fd09621b1c2828a2483871dac82b87930f720e240e180d701da5594571450589b23dfa176cd4522062c7a0cec0b9045605040448b45163206742ca85bf167a0764515816f0376035c0768d450f41067688e805101720504b0c8089168a08ac0f38ae90d32141406385f31e421b1c62a84f308ba2e8c93b907d21da0bb48fd854b033917ce2e3860f1fd61a2c67e819f1f85141602880b902825864044822b0a0a2d143fc8ae88a0b1b1c62a8feb295d067638a8fba828302e40ce911d009a01440a086c704561a7cbee8f20833b447405c819c80a302e488e8051033b13cc076845d174649dc4079267033a18ec2af8c4680a32234463888d221e230444680b90d8e08ac044804d0f52079c1ec839524f6010c01c937b01ae5a4c14380510be6141423d490395e218dc56248d989ce136458f488d81721f1a38dc4d91665099e7508f1b04ce363a17ec5ff03750a9e3a291ec833b031c0ce951e817313fc05c82a7018e04ba153c4ff03ce02e415385ff025e05d40dd93af1f6a342a02ad267025e04c48a180550e9105d627f812f018e05d2153c03f007204b20bad267149502e606f817501721264342860f0b7e164c27f81e7054e04cc01c939f04821b9410082fd0e361bbc8d9471b8e8a23bc38d854b0c620592153c0b902ea126430784ff273604ca0bac4ff03ce0a9c0ba8fb5094a22349d589d282eb0a9c0ba80df03ce07d41fbc5ff21550a9e05c85bf09fe0a9c24a8fb5106e3eea153c4ff01da03ac2528f1f054e4e9c9d585d30baa2642153c2130cb6093c82182a68427196c38241758172165427f910f094a47ec7e485d50c1205d4382419b8ce21b2a05cc0b907ee0024972819b0a2a03b407584ff03ce171c7da81fd1116174c30487050e16084c1ca466d811212aa1fbc4ff03ce03943a480df17fe00820dec1d9144105d607680eb01ca13fc0f3910f076a12941fb91fb02ea174c0de82138f361b2a05cc0b901da03ac27f865b2d1a1c143df82130cda1b2c2e9910f23f61292337d10f093519b606f80e50cde19b4481421381da03ac06f80e503ce171c05981f5190a0084724851503363c7c7d194770d9502e611480ed01d6037c07280d70d9a079c235860f0172152c2a685730af6)))) (q (q (ReplayFast.packedGroup 6 0x158c0eb4649a4a6041c2488f3f29be212c3aa8e1d0ac71b5c74f85631dd512a6254968a8ac7097471c435d8142158c197925301a2125c24c88e9277a192418283010fea0d741ed464981a206b41be82e113ba54ba2c4c30505c206b22b1c399065e23a492993bd0142158c18086490df216240ff83a1073e56c41108989115d19261cc856306020cbc92988e9277a0284083858986ba0d6c8034563865e0f6a1ccc3990be512a624c810687330cbc929804d06fb0af41658fff05c10cbe05087c5002502866b780a1065e06162e2942d01665c743ba8a9f11ee0612197c0a1285a0f6466c81bf0f5235bc54f82fb0b4647541cc82a10d2a16245b085af0ed60cbc25481d306fa2742254c76b153e1ea4558837d8e761f14425878f20825562197c39b0ed906164c1942d037e02ccb8682dd0586507496c90631b910286a168983009a06fc05087830b120cb2050d42d0f5235bc4c180a10f82013435a87c504560324059800b07b20df43a483cd0a2a0cbc0c2970d0276057c09b83711f2215cc2df85990eee05ac3cb87f70ac618a414e432f8b12013405983731412385433f85af2a82226443290a7065e285451c89a505d10cbe2d781c70c9102863e0942d13060f6466c804d037e02cc3d487c5014208ac2c48a091c2a0cb433f85af0ed6550c472888f1132415c43290a710b2024425481d103920cbc55844a9a7da12a242cc589245609448bc865f0eb61d5483d8d3d05d2288234bc6972e6515a62a6855d1136150c26443998b1226d44f68b610ad20e644a2433f867e290a3dcd2b30b221ee2421c57311dd1c0642189810bfd16ce2d9837f05f503ee21180fb098516ce2d98d67038e1c023f8c84b0e3719fc17d422f8e36394c1178e848f7b15542a88515121901962a5854f00c91ed642589608e3708cc11c8e170d9e3862380c9b10706276a356c033047217d2223c60f21bd0fbe22383ef04c61ab2374ca0d0182271a356c25d1ac91a36335938e8ba304ac57743ef87de35da258c4b1212506b626b81ad0b67042c0e98d668b4700d401e818e8b234174003923e8a7f182c24b888c8a63015c2c88d9089af135c0d6810b215a267226bc12b09ad06b609581ad09af1a245774475899e11d2258c8932512006a0d6c4b1009a135c02681ac89af06fc4609002896312c44e78089136d12c60e389b687831ed429f4097af16168c3df86ad0e0213042e8809682571a340ea8859033e07548218aed09ae2bf41c7873b025622ac25883c12d7e43bcac48f3715b22bd406b869d2c6622fc57988a5017214c4acf8df71589135e0ea871a896304ac45581d50f6a5b2457e43c183aa250a095c1d510b207540ed89b70256138427384d915e62bc48528af48257075426b8afd0eea1ef40b781db136e4184005894715ea04ac07684b110be218c0dd926715e218f443e85950b42169414186e907821a5457984c921a6108c09f87f10b662bda4a3c1d503b626dc3de816f2cea2b6488189468b57159c2d591871576217c319863d2939251e34d8af10dd2240e43c8881107621945be857d214d1ba6374964b1205135e3de81d503b626dcb3a8ad902de410c576800b096a2294453884110ca04ac57a967909b22bcc8a1918701ae2bdc26b804915e104ae0b781d5096204ac578494383b626da095d1df001607540ed891b136e2bcc07684f308ba06ec93392770256008225fc6c5097d17d636b85f4928307549be48ef8d8a23ba00fc7b7003d20463d68810873b01641ce485590aa1e321bec0e725250c561be8314854b0a940bb44d789ae44f219ec1e90679195e0f586568d8b1b1400548cf96b6002a15bc3b329c605ac1b588cf056e059249cc1ed0e260592401c2292f8d1fde0f487f68c43151431044038162100a04bc09710051e5e2ac8796900b02cc4024937afba08aa393c74f0e4d24d62c9976081b3036456e4931995632e41328cca87fb07ac2ee85e50cd60ff2497cfb525ca1292494c1d507060df46034923964a0754618490d80ca008243bc2f128d50e061c08bd28fe72b541bc8ac88e0718944bb46df87663132088cc97197209ac665406f80de34bc0888d0887235084010405983aa0e4402c8aea87230f241c88393052d043636f8f0880df0434037457f9a6615fc68a46df84d638ca2bfc26b1a55115e0448ac8867b029c02e8020840f0f341b741ef8c8a553a0ccd24b01665934b30910f0072081c0f7955d033208a46f189292c9e1b3432d846b08ad066605981ef2aba55bc10381992cc2443c0df924b05860cf41148ec71d8224a4b2786cd0cb611acabe8ec4867b07bcab7964d0072349a0f7c0b3221e492cb498387003a02cc887924b27a6248c1c38573040e0664b268039000e5c54b3081bf0cb6093cbc387c51f820cf40f744579bc2343cabe8ddc867b090c90d96510e06243453a832f08ad09d62818408840f0e1c10386790332492c0df80b32e2a09d419e42078332593401c80b3221e5c54b30924b0c26079c1a783490afe093c1c387550cb61b7c00e82072d260ba434f457fac9a001c1a78679000a02ccb3081bf2496079c121921b121a1fcc12d85dd0bca089caae83870afe24bc11547f3a49606fcb268007069e19e490d96610486243430981e704ae1fcc1c3822b0f8a1c0a3ecc1d515c1081e0df82071b260b0c6ab46b798d6) (ReplayFast.packedGroup 6 0x80c56e42dd92520c542e842c38dd20b741618eca8dd3379c1628dd68dab099c16e8f711ba11b462df81768cc71024115464b816a3eca31fcf1d1e421b4c78741c386920d3c1aa81c28c6b15ec46945f58cd6494a2e4c06300c259aca34455183ce07aca16451d8922041a28ccbd517822f4c5e78bcd0ed61c8c72d44e584824dfa086c10d1dc90bbe1778d8689471cc440a4447acc60592078c1db01e1104e06a81990d69030673080c081eb03d494c42ab85560bfc0d640c19376030458843e187c2115a1fec2710e5a06b21f0c1d503b626ca078c9c701e227221e7c0ab22da16221e4c96d26990e3e2bd87fa86670c040d642bfae860f82155c2bf1bd50aa6ad48764846334ac1188ece851731cc65c8269192d04ae3388665285903ee48281d512e903c60e683c9039e1b4482180f1025607544dc80c3278a22a440e838f2bcd03c607890c1135103c60ea89b9278a229c43288a10c7a16bc06191870996159c0b781d5115a0f243c5857b20d250848cc80f1027e054c28f851d0e3a0fc415481bb0516574c2d295e301f626f498589c08553132c0ea88ad0792030c3c5885300a627043c2930b0456198c36a85c882fb265404495ca81871e2c3d6863514210206287851528a20572018c1cd0d4900ae01580b3055500ae0be80810056443c15482f30062332a040c5510a8e0ccc22a817d0056143c8cf861503ce167428985530b1e1d947da80810482030c15683fd09420594a6f8630866700ac287919f091612240a542aba21e00aa154c02b1f6a030c325951482fb00ac2a990091f69030e2878cab1262104c37440818aa2151c27e9480806300ac7da8679008e143c8cf861503ce144c28a85530a8e24c41548c73091602ac661802102fa020432e82430cae329c4c98cce805700c401585f50166030c223814b855231ca061c5530a8e17d40618551089a114c05980310dd232ac25181f7048231cc154814b2a290aa665c826f1995030e01580430a1e14542aa860903fa58740ae40318056010c2fa80b30946079c2a88547006224c4a9080ab0c7e048c09387bd2722114a018c5510a8e00c422993eb089900c601584470bea0bc405984a30b42167c32e921706dd00ae2fa80b30b42167c01582f301860aac2a385510552113c22985f50166128c63986e904de32ac0188cca855713942fa40c381860dba154c5f500560bcc15480b30c26128c0f385a10aa2154c2a3939b273e09042268a0b0c6254540b442a98bea02cc65c8ccb126209bc0618c728297282c31840318df6485a015ccd30056030c2fa80b3094610a46448cbf10e200c441587d7126203449d7810b0c7e08a4048812318d22f2c64140c389463942015c5f50166128c21485510a8e030c229844f0c32334c015814b0df6485c3be402b89ca32240d5802a8297143c1438c7b079e2cf40ea8c48818717d421480c30c3200ae2878b15057a31cc6698c89197e21c40158821104e201c3ee82a9029632c41558cb506662c1a272c0b31971030e06186190072183c287855509ca3e840fe40c38bea02cc25180c2879f143c28c877f079e2a4a28cc51908e633dc3bf8ce28a3331dc3bf8c7e8187030c47383cf192214641378c7e91cf143c5498b3d162a1a0c1bd8ce88187143c4ad8519050e030c5494519879e32441378c6d0a3231e2061c50f03aa030c624838318ed17d6287854711ce17d44ab8039249207e491f809312aa06fc45a853309ca17424adcc9318fe06ac67649578a8e1544229865f2135255665a8c8905ba334a473c4a30aa2151c7e491fb0c125064229488d8c1247ea251c50f0a2a15442a3863f09fa2234251803f2e2a3f248fd860908a6024c0b08619050e05e2251c88d0b3a15442c78547094648fc96880390cbe114a446c63f09f616742c780b3111a128c37490d8911b18fc24880b309fa0ab4498477d99561ba66398263197118fe2a88547089e4e7c22645f5808651c20bcc5a10aaa4d340e781bb2ba2507c053916c805b1bf437c86ef0bea00b474c8e9b02f23a7a2fac02d04c63b9477581791dcd11be6bf82d705ba35521f5c6e9141a2cba1a5cd7f1d9e09a4715432d85de1b5c77582691c710bbe77282691c6509c62c488c502760b2c0d640d5820e1f1406a417988de17d206ac0d511ce035433586910c16183c44683e11c46387c1d180270efa055e0ab82fa81ab041c73483eb037e02cc083888d065a0cbc13883e303fe593c1cf83a1068e0d2c17782cd01aa05e40ef8955195222ba196cc37020d09c648981bf065e0f8c1cf83a1065a09c445743eb8166041c446923f0c7e00e44ab8a9f02665cbc1f584f907c60e844a84957816648fc004860f2c9e1a4433383a3033e410cb6240bf817e367a4a4c651050d02fe05f826304ba35a217cc22b0d360be449b488d820e1f1444649478aa212a24a2c2870456461c1748863126e4fc2446c88d07c9250e1d28366921b424c79f86e11c3923962a98559095122ae6618cc51f851d363a695230c61223606880b3009a422494481bf059a00743e28859868e0f8a421c915269919be91f866e8fef17742e988428f1f132c8af86e5279e031c62940a18f8a0282324c23d27ed02861ae8755065e494c050835d0c92013408384911e7e537c70e85630e951926050832f06ba494c324810709223cfca6f87551c3a)) (q (ReplayFast.packedGroup 6 0x2824307868b0cce0a1c1878009249a1c8cb99830325de010c1034535800214d454f446f80024f9a197c7c501aa0cbc3358f910d150cbe05080d50002494c19785730da10cbe06a80a10002494c3078c750f8a16fc28781b5061e15c454f832f026604bc01c8053079a5a2a210ce9904c6361a197c0d50142000492985bf091215cc29741b5836a03542df80a100021084b389253065e11ba0dac0a1000210842ec92530cd606d43e29158836b0354050800108421764929866b0bea124c0da857b0ec60f6c88a92d7273117d605080010842176492985f5065f02d419745f5884211bc2ecd23f28d63082237c00101420354004925305164e946e685a906c20f6a210c0a100020c3c00487c52c1211bc17f830320d2063c4028039243205c4210446f8f8a0284000846f249617d48ac446f82a602842bd87c500020c3c00483012432183c0fe8fdf1136108633382068143002406a8001093211bc210804d0bb202840f3860f117a1f14b0481688bb3108402680d5093216462d188bd23aa584a210c46f084215c600080090a691556b4997050e663ff229ac3a306cd108606a8a9f08de02849d7860f007e079c3e2849100120004b048fdf0cce05a410385a10b36068403c813100b60cf402f842089b70004460449fa3aa0d121aac20d06a911be00093be884b01e4094805d00be016c210cfd3049d101e90c86fd026604bc01c80b1247e4e647b743d985e253aa1aad385049d0d3e37c86ef084a0dda004c00900020d6c1ed43478bb20142004c009036e03541a38877093215c424b860f050e18641aa84a90f860d3a1aac5c5069f06dc06a8347001221dc24c857109224ebc307834f0f8a23941158fdf201222ac17488d8869f03540048491090a06dc944860f0b860d3ca8784c30dde251a1a7cc8d007e07b405382af0041002601681b706aa0354249800100123f7c90c866718ea1df41ad875880130d3c0db80d5068e002417883551f6a00b437c86ef0912124c0f6837707b241ec0ac9759048204cc40543d9836e3ed41788fbb238e127c4054355836e0354004835505e20d1c000828719f619421b9c08915a90d562df8534869f0ac4004402d80020f6a004c1b701aa0d1c000910f28d64b4411480092fa206b467d8001249a11bc0169754801303540db8347247e21bc004946b221e000415d8949247e00e496886d523ea16421a3d24b0e260bccaae910f2d250cbe9cc83da860f19c48a087550f821f14331426b86ca401a0dbc00107b60e8c67d80a0836b55a483b41838156456a0a4cf1b1c7609ac7764001870e248400981b5030606d40df96f3070e05244908013035e0d3c00041b5924206d41c381990166443c4908013003a05240d783d9037e3e241978347009a27741aa804f036e055c14387f104b61c8c74a84db1dba3cf4183876c86ab02cca754347802600741a3813b20150d1e05995510bae174c0cc81bf009e0d1c368815e868f15241aa80b300161e240af432f870e0664059910f124200740db916d009a5c140af41b7a2c2277496b415b83320d1c0df4149870e0f640a480b3036e0dcc1979273215a425c0ad971b1ffa057c2a785550abe011422987c50b8e007400991810b7e35bca8d862d03850d3e2038156865f0e1c3e2838708420dcc197834f002608ac0ab872d080f19fc4014373870e06dc1ec837324e642b48054373870e101c3e0837288431f041c34373836e0e1c0cc80b3221e04fc3d49705037e0dcc143885505d2159ca65876b1581101e43f8386836f24840dac421070e004c00e81bf0166055c415867f105a06640da834f036e443c33f803f080e281c143482d870e06fc0c18dca90570e1c425874a88430e1c009838707b206fc21081830599108693d80b3001606fc0cc8347007e0e548ea42758c52108413a44bb8b8612ea410c6bf12322b744848b1a8d7f076435f8a19144a29744b147599faa1d62403c1bf0166418c17a8dca900706fc76c81991d8e0b0471b42d188ca0082162c6950d36558456e42679a764c5468b404f85a2013c70182c504cd1fee3678d8c8fbb250455647d7a69a3e3c0e747bd81665ef47fa8ffe8f5b1d2409746e98112287a111c01104463e4a22bc45701121ba20aac92d029f05540a74785811221aa36ac6f924310fd610e87a6829305241c343c3827216a21ccc82d16210d76939892c868f06dc1a782c385865da20dbc19906ba06fa0a4c1b7037e02cc1a38149069e060cb8b91fb03320d7636a8e0283070d3c1a881bf016635bc1978983215a49bc8328fff1b92237cb8641498eaa0d1c0df80b30e5a56a4b8b910f036a0b0c76e8d291bb23b4c75e818302910d1e37c8012836f06fc3048605073206dc82183f506b90c9e026815e836f0e6430386050c0618243ad87530caa193432987ad036e07540448347064e4caa1a3c3990caa182430186050c0e1d6c3a9864d0ca61eb40db8089125a0e6432689fd076e1f1a0dbc3c3036e06fcb79832781661e141a3834f06a605cc1938d6f2f7a2f0c7fa88030f8e1634a488fce87870f0c3e347ada086418c496478581660d3c7ff8d6e8e632b2422b8e3e8733182430283990166175c7c3872dade606fa1ccc5d70c12181405981bf1b8a0aec39681bf1b8a0d3c059838724de0e62396c6090c0606fc3028dc5069e5c746b746e995fe) (q (ReplayFast.packedGroup 6 0xc00083db0512092c3aa800300020f6c1d68009240600940db806186020b2c0304081836e0c0400080cb009a1a5a030c0ab0be64342012c105009a02040308001004a06dc128875506020b2cb99410580c200040048025240609441ed824907420e7c31287db044d020600180010101018600080610006020601281b70012480c05595f900e33eb493e40618002002401287c10f8a15fc0ab807100c222ba038c67f0455018676c82371c6d00960008061004a0f6c001807102520e8c05895db0baa04141478081101a197c0fe4105849e1b244574081820a3ef4012807102661f14281800107b604a41cf83a3009a00243a9875b0eaa14cc0218081249e12ea082c00107b6000c0128071025202c4aed85d507460a3c0998009009a13fc279874b021225440fe814b084a282433f8ccc80e300041ed83a10f8a00041ed8003074a0e8c03097430baa00fc0fe824f0c66009400487a90eaa01c4098913509960134504874b1ca219fc2799705128901c61d283a306be5d0c33885e50bba0134000855122a628243a5867f199a1e2444f97231c29009600083db000604d42378071055a0092038c6710f91009608284b700020024012817d031e04d430495512dfe11bc1ed83a5000201c43e2884a804b5d2c0c480251a550416001846f026a00041ed80090aa202c41d18f75020a150c2e1842302961d4c3ad881280e30ba4bea8070804b062401280a584de3412030c00107b6000c0528061025206d2030c00300020f6c14493ad048601820dac00300020f6c1d18359153e063c92581350c125c4c1218d50826b00041ed83a3153e063c8ce924b04bd02961cf885680c714842e04061800600041ed828901565d0c7d685dd06be0e7c113885700c2151c2a487db00c604c2030c00300020f6c144839f10ae5d0c2ee822707460d7c0558fad275a207c44d80a500c2154c2ac8063a2823942030c00300020f6c40f828907460e7c42b97430bba089c9d6889b014a018c055871900c200442ea91fb074a0d7c1148fad25663944156846b091e122c08584ff0a5e534c44f82f91f5e148c35b847b1e4d0296004813108121c140eb40a19d320994772405b84ca3742012cd3303123b62001c00107b60e8c02d875500020024050804d0006009405287c50e95029602f833b04ca1b7474c405f92023b92012c0030142013401284ff0e9619fc50440258142013400187c5067d000e050805f00020024a16805b1c925c5430993a705e600fc2a8800328da024401284fd01a6467c05493d5083a05a2012c009000250b402d8e492e2a184c9d3809107b600fc631813101a64cfc02e82952a02172c89b40038142017c0008009285a016c724971505e600fc2a891bf036a000c091915300ba211c103400380120004a16805b24963924b8a8613274e017c05081b504820eac8df804d021608a41ed82f30262132c10b8f651d5e38047988dbd1eb6351c0f18025026a02941f384310096000a10bc2870ace000450483890706250c1cf8a2d143a07e639d8810836b000472491bf009a50b430993a72e2a0bcc01f8551049e01e40938f09040e05ac42397370f8a1e3c13a874a81430004004942d1c92016cb8a82f30c264e9c01f91d524962a7c02f91c7014246fc34980ad01520344143871d0f52055c2da89350936132c1b787690f8a212c83487810a12157c44b84c910fa27aa050ca9f0f8a1fc202fc001001250b402d8e490e665c5202dc00100123924a16803f014206d4026805b01a6017c88791610fbd017e0fc800100123924a16803f00b6034c0da939f18c6017c05080011c9244d4a1685730cbe14bc173893483f3017c00083db0012392402d97372eba06d402680a11262154426d87c50ae63f8c3b1833f02fe15642ae81f9049e51b4093878f1e1107e61d0929e80bf00041ed80091c9250b401f805b01a602a48a993ab065e06ec2a785610ec5016e0508001001250b402d910f2e09016e05085bf000200242a8942d036a392401f8347018e0f6c02d832f00f21e9202dc1b503f204c405085bf000200242a8942d1c9200fc1a380c712620f6c19781f72c765c143d282f100b6017c02e824f05aa05a43a9843883f3028400080091c92122cb8241b581420024000942d1c9203442df81b502b259c20daca9f00120004a168e49007e15441d1849e814300041ed83a30142013400081b507b60a1c00487c10f8a055c3a5867f1dd20e0c1d0889f1c2a1a6478c89e10d8e139c8a78216814306d40048001153e1f143f88ccd1dd2055c54f857b1c9250b434980a90fb60344143803f126215442d981f7097e3fec10383d9014106d60008009285a0a1c0da83db1c924e9c2e993ab007e07e42a8832f075a0ea411083a70d92101c026814d10da47541eb4407807e421c1a38952874f3c7c4449267009a534a197c0011c9250b49d385d3275622bc0ab832f1e220d0476c823d1a660e84a5d432f80020cbc1328d1d1dce35041198e7326fe0e9ca5d432f9d261dfc75041b5801200041ed942d1f6a0e8c0ab80a1940e502c3bf82651d41002619781b500020f6c28d939925e20e8c0508009153e101c155451b81420cbc0da87c50cf2002429a800124a6183c14380d50f521a2c33487c100a228242da85710e3a24d470a851b0ed622643c045718002494c06a87c100a2) (ReplayFast.packedGroup 6 0x2a7c0f18001037e02ccac78dcf06a241946e441e38fb602cc00591fb169a00fc44685d3059209fcb2a4167800206fc05981c32b1e373c24c853e828b0e1c0f881850166002c00081bf028a32046ca81e31ad635bc16d82c101aa36a4753835104da059c00941e383c6051600080b32df6070c06a8499092e051400081bf2b1e1ef4725414581aa00040df860b17e6004c342820f028a1e1a0e1c1850002070c751420f8166065cab641f183e202ec0f9c185000237d20f8c0bb03c700e40ebc0b3247e06da0e1c00104c238f20dbc18500023c741d78d90836b1cc40ea8ac6830b06141c341a9864e45b20cbc0b30016000462c8573088d062e00080b3111a1d7a0c2c34902ff00041f141578ff224b209ec6710fc904d67728c051dd504162a691d081ff122c02092b881870dd41bf8c48817b182caa54099849e083c12881f702d6188204ad36302c901c67a982e31bfd005e000857b00e2005c3a190e702e60c941c386252bed005e08280b305ea005a016c747120d007619085fa802f243c2bd8001002e598c04a807101660e1c05e831704420414766802d11aa00740c7800101665cac96b89cb01fe45b440084b7013102f604a80b3020a01c41c38ecd005a15ec00080172cc6002c394872f02ca05ac05e818f0a1e14a40df80c304b2070c8b68cb2818735bc96c89830fea0b0464c40bd86ee0352056c3b313f900b604a802c8133030c4994095802e25744a7402d80e202cc08293f5037e0b342bd8001002e598c0389359016600b432c88b3139642b41c3402d816600dca38818b0af6000400b966300e24d6408293f50132014c8a1802d221222cc4e5402d9952272a00ec0010e7e40fc8bd934c802f005c09a903f0af601c48ce81970ab644b40008efb28a25754afd886d031e02cc0828ecd11aa004c00e800b067202542d191d5019623dc056871102d600b442387b12c59025600080951002272a04ac1bf0d3e025418e80bd03e2119a09ac57b1a86005e1c3903f00e2007400990ad016604149fa822b026a04f400b80112bc65cac7f785292a35005e0598105003a01c4009813d002e00dc85693f50af6002c00080990f62053c4c2831726fe055c2528611088a23420abc22b0026007422484ef0d8206fc45782fb03e219fc1178e66802f005c96b8fef23b104f608280710166002c00080352e3a1f6c86883cd013202b4967872f0a52589c3cb92fe826b041438d8806820b06fc059807100021d7c84d96f30002566c39e90cb213a02cc7c3906881032c6c57f839b156501c600080712d660e1c04080710332033e00081bf04a602de19b83e2810301c400091c280e301c439e80b30e863e1c0008635010202dc3a88387000202cc1f183a12df656c205bc001037e1d7c12396f281034674038c07100023bec32a857b0166226c89683872aa20f8c1d0922a80e301c400091bb04a615ec05982a9122235ba038c0011df61954059800b0c6a05ac8dd82530af61d84ac5803d00e2023403e818b055209141e6832505ea020405580ad014e4b5c1b881bb18b214a41f485a9070e03440c286770b860e84363408180e202348b6407180023bec32a80b3001618d42bd876100e2059439480cf259d01c601e80011df61954059800b0c6a05ac2bd8761130a14a4030c5e706d100b6302843a804b1a1c39a40098f522f9cb0c870b275e2622001c003004a00b40f9800107b600040049203004a01849cd86130baa5c447da939f005a000caed8313016202d46b095cd2c264fbc015807101024d844e540818baa576c05b91f080e300049018fb51396170425284fb0fe20d02016c00107b6018400080090aa2000c0169203004a00e447a88af273617549cf804d2bb60c4c0589645025e4334280833f068100b603080250006000400480ab006a049c01697430baa19c49cd81b72e6a02041d6807081031f142ee804d0e9610243aa86bd0101018600083db07420182031c6cf1dd609bc3fd4061804a018401c800107b6000c004813524920e940828d790296018c3e28d3880c700041ed83a300060d841d2835f073e018c34a84cb0dee1ed40ab8a9f2cee278414340638006067400b800f190a19c4959804d025e05fc99286f70b8613cc36185a900c6189c25c4105800600041ed802500c204d401c924924960d7c1d182f3256600242a881050162014ca3993430042049409e855f0981041600083db004a0184120813500724924925839f00060bcc00481052e9605440d48d811afa35b46a98309034e2b6a0d4c1a904de39cc75f8ddb06125a5a0d4cee91cf63b1c0d4830915b505464a5828504de253209ac7c500020f6c1d2800306b200940308039273e04d4338819d070a1b0c313801704020c0c12f87f702b904d609a802500c24e7c00083db074a08ac004840900060e8c9598a9f012614242b4825e826b00041ed83a50456000c1d1835900120094030939f009a04d4aed800102ae19fc774837f2e6607dc18188ef0ae64bc209ac079273e0e94115840907460d6400080390aa2175412c82010dca0c0c0a8851502ae04d433f8ccd2f8504d6115804d113e055c2e0867f09e60be478c4105a73e35e41568e570746013438284090e95018600083db004a000c00481b7240602acba1810500e20d7c03086730002480c01a80ab02224c5c18380d2820b))))) (q (q (q (ReplayFast.packedGroup 6 0x1144082969f23fe0114240849301ce0f74a218468834b0004925800924a619ac305869122b2009c3d4830f062a06b40d2905d071e3a020d2c001004e0c540d687a9061e1784336934d05361cac0e1415580020bba09cc001057d0136141813080130004925800902aa182c7f5851d1e7e456433393bd11d2041c24c87f5095e00f47c58497111604e401081c5034a065c026855529a5071600088e9277a000c3a787570eaa5cfc7d38e1d0c9209442b18bb48013000401e924b0c1600240eb81c50922055434893bd0cce078a0e2c00103be07ac9258f3f038a236a0efc0010c16492c00481d7007a05549de81df0cce1a140f1c8e129e1077e000924b277a182c00481d702ca1c440f1829b03bd078e7ee87f483bf00040d6860b00120594388924b038a424c9de81d7007a1a4480380272b1a013418a41d78002144c47481eb0cd60592004c001038a07fc24886410e121a9c0aa924b0e06424c0eb824b2ef200220ebc6410c16178c2ee87450bbe55242928764838b00040aa924b277a23a40ef81d7038a178c305869109321be43e287bf0e9e1d5c0f181f10e92027c9a685911ff907c6000924b11d24ef438e813702761aec3178def06ce0f1c49f824b06e6115c2d7808906f62b1c8258ad683c7178c2ef834f042a17220efc6670d0a149a0ebc00102aa492c3058691090a23a424c93bd0df200f43e281d702ca0a6c38887290786058a0ebc1e92b2626243c841c58bba182c348800124961be4a2381552e7e178c2ef86fd0e4e06fc3ab87c5038a027c3a4813703ad07162ef803d2a9206b40d480c7014e0f248b041a98bc600840a7813702760ca41864155807a492c30581eb0cd602f405593470d22125c2488485093206a437c86ef22da07142ef87c50e4e1d5c0df9447004204dc0eb9549165605520ebc515167e50846f793492632075499d41c5835211ac0f5803d0f96000449c924b0f8a0a6c39481ad02c60c5472381a108d2331464e8ce519ce1ab466e41a9800207ac055803d22da07143e58729053606b40b181a903420c54234802719dd07160f585df03871aac40d41bf84360d3a0cccc850261065e00087c72c32424a039c001101235e403941959876071c61d808903aa2e343db878c8317000430283d512720daa0c2c00107a65022060c1711f4e065204fc7c5269a1ccc38e87c50f52027c06081850112062c0ed8b1883170dec5888b1509c6461c40c885e8183027c044800101a21f140c581970182210c588868309c6367437e8d98832f1efc078418b800203441f58d80813f1f14044809f2bd62c6204fc08903161ccc3e287bf0e3a1ea40e7816f20d204fc0788b1b162a159c04f418b81121f143ab818b033e073cb099199284205bc83495d100a6054c3908d5a8317062c58c96c916361dac2d788ed062a06b482a89190cda19e434386f90d0a1d140cb871d0f02223c82b91a307121f5a0cbc25f039d062e0ed8185922a07541bd89c682ff00042c4414580020514901416180020b2c1994145800205120adc0130ebd05161e7942c816700041e940138002196c362801327561624138803d01661d6c98b942d022202ac010814529a657bc18541458002190432680ab07aa196c9d5858902b606b40a282ca82b702ac1808145910e5c141b18ffa81670004009865b2756162436286410c9a11840598573205231643a2816b25aa0004a16812b0156206c44340b38002004c32d93ab0b1209c405980010cb6004c9d5942d0c82193405583d5022211842c4803d028a0c041b182b10cae1c1c8a08886828b0004138858907fa59a40b040b3a13a534a009c0010026193432d8e49240607f484d804306b20c0a009c00107b6193432d804f03fa426c00980430605013e00092028027000432686c5118e190432d81fd21363ed40218557063e005c1b2814b116a0d8c15881650cea16a402786ff0025013e7da84a50b81005e0008e4880270004ab9853080030514027817f2c32013c00980170332062c00b8199000202cc0ad417fa07e0e1a059d7170ebd013e00b804f033202cc96880012365013e00b8199037e0e1c02782c300022162027c3870166005c88780012e2e2124385804f0bf201341da9088809f000400b81991fae175c0598185037e013cb0083e2819f5cdc15d40b78476099a00bc0170166065c1c380b7007a2f0c7fe815f2112563409b85bf0166002c0008f910ae631643cb8765019e0614059800b00020f8c93783a1069a4d6c3c1865b07d2004cb018676819f000462c85730166002c4b38788816f0e1c0cb80b3001600040df80cf016e0354343849709321a143a281c31b8a2fccacc817f0c72177c1d183a1073e4d6c0ef87828387035424c8485000202cc1a981c306a2159205bc387000202dc0df4197830a35bc0598387002603543428687032e061448981bf059a083c0e241c38a7e03520dbd1bd02fb466c48d41678bfe450a0a2c387028a059c06a86b50826062c0db4167828a0134059817d03864a240eb86870d0a02cc0b38197832e057a0ebc2530387070c0be80b32e2a062a0bec1b7030a00040598df503ae0664887946b10de17da0a2c1e303e607c40f181450002085c0eb8043031e05f40c48d3e842f05140008d3683e3051400081f1023234da0f8c1e3000236420f1c017028a02cc0e7971d1ffa) (ReplayFast.packedGroup 6 0x42b1436180025792138c00104e10aae00082aa85170004145411180020442196c00106590d7e000890c86a70004baa4351800231d2095c00102550d3e00083ee869b000449842b780020ada1a5c0010afd0d26000837c868f0004bbe4345800224d2103c001040d0d0600084b0867f000447443398002237219bc0010a090cce0008650865f0004ae2410d80020432194c00110cd0c8e0008322864f00042154325800217aa187c001061d0c86000889280af000402b431f8002350218ec0012b4d044e000811286370004a05401b8002006a18bc0012e950c560008e228627000449f430d80025d6a185c0011e890c1e00096f68607000447142fb8002344213bc00104ed0be600085da85eb000428642ef80023df2174c00129c50b9e0008cbc85c700048f242e18002504a16ac00128110b4e00093a4859700049de42c980024c5a163c0011ae90b0e0008e1c858300046b142bf80024ba215dc00124990a8e00090be82d300040b442958002366a144c0011b2d0a1e0008f5c850b0004771427f80023baa13ac0011bb509b60008cb884d7000465d426780020daa132c0011d7d09860008ee684b300047394253800238b2125c0011dc909160008d8084770004695423180020dba117c00106cd08b60008ece844f00046d8422180023d8a10dc0011a9108660008eee842f00047ef92190cce19a463a877d0b51016e000805b1bb5085669982651a45016e02d8de2814b0294699420f9e120004772826f1b0d083633f8162829700040a5420b9d22099476c42098002107a0ffcdb704ca36ba0f9c0011e7d07c60448b0e83c700040cf83b906d9077e0009253092250b20bcc1cf0b224d320a1c00124a503560009628819f49cc0f4833d068900ce00080331c4604e4849973510020344067977d01aa07c2066d421050500ce00090930cd604e44c580012126033c62e8e230e1203340198eee819b2fec28080fe8067000409c8e232126033c62e8709019a1b3433c8f05284638f47908d370c0200cc98a86171dbe10c416987ee819f000471190930cd65df409c80cf0d22182c05580d501a2034c0a195e0819f00048498e230272077c37d80cf019a0932067c0010272388c849866b035a05e4bbe820b0d22175c06741df800204e47119093015619ac0d68179110e5df495581df0d1e1c240c1858883bf0004bbe92ab035a05e4849866b1c4604e40ef89390002388c84981ad027202ac44382e083bf5cd494a41798002077a09cc0010d0a1a1c71190932efa335c66a8485092212640f581ff02f24aac23481a1027200040f580ab041a008401e82aa827305e409c824882f3000409c8e232126335c66a81ff02f2078a09cc0011c46126424884852efa1a1c34281390002388c84981eb19ae33548f880ab03e6082423490d103420a0c7af42098d56190c38182a283ff0d8c13541f3a55611a40d086e521a107c688e81e482f300047119093090a2cfc24c81390922125cbbe86870d0a05e40008b3f212607ac71180ab03e606840f8899b019507ce0008273212607ac23584690d561c0c7828d371c7a3c3c73f82091e4105e6064817923e21f5a0f8c0012126388c0558131019504e600080d51c46424c342813883c700040d692d103bf3db400482c683af3c3c782842f1a6d071600082308387000472041bf800208b20d9c0011c5a0004bfc41a9800250b20d2c429278d009e00080268307181449c416380023ba20aec001273e5cd4a16401580020052082c1e723565bfc96482f10e1902b601c84e50482174c0fe409b80020c6a004c0090007000c00083e480130004925800924a619ac305869122b20a2c9d2830f034a388c37e86f9015a10a49e3896f01361494294810529fa12742d2874f0e521ccc3c4834b036606b4a2381bf1f6e06a204dc001015a10a49e3924b0012494c3359159034a388c37c86fd0c161a449d2818304b61d3c3ab81b3006e057404d958502be55240b185df109906ce0008d7502aa10cc2168d2c83070004925800924a619ac305869122b2069471180b125ae026c914809e820b14ac2948182815b0004925800924a619ac8ac81a51c461bbc37c86fd0c161a4414593a5061e04149e3896f015a14a4a7e849d030616943a787290e661e241a581ad288e06fc0a7830d04320ecc3a640ad80020414004924b24a619ac8ac81a51c461be46ba834b015a026c1288649159607545e6409b8002492c00481a51c460414929866b22b21be437e828b274a0c3c01b815d013606368ff812e813709543a7875705363e9ca2380212842026a056c0010012492c0d28e230696041449192530cd6456437c8d750dde182c34893a5027e19e40d6815f25fa552496b826d2e561d3c2ef825b015a06cc0ae818d2b0a109a0d9c2510c922f6428c8bd703662f22082c001038a04140ae80092496494c3359159034a388c37c8d75069619240e141c58002492c00492530cd645640d28e230df21bf43058691274a0c3c29584510a5a05720e1c00124960024929866b22b2069471186f9020a4d340ae825107c10576000924b0012494c9a6819f061e00dc38081cf077247fcb0941058002492c00492530cd60694711828b274a0c3c0828037011e05740af813707620a6a082c00124960024929866b22b21bbc37c86fd0c161a449d2830f2452)) (q (ReplayFast.packedGroup 6 0x18a483343c38cb623ba1dcc09f11dd0ed63558212876319043824179800612540bc43a7892e0e9c08883af8a1e00ac7dd43a78006125c24184950b52155c88782c8865f009c19743a5a98e390a198c08d2356467428841f1800607c45598057046b0e0c1a041f180062acc0018235123a4d3449682cf066200c4047865903e24674439851103690cc61a083810f52137c1d3423580060d049a6892d07021ea419887c709c25f5c39f83af000606d439f934d125a138448e85bb0f52556c01884b317120e9411a8940875f02348d5851100620e9e2b6889c874b116c2dd83a51076558c00f8539232d08d634d801f0e2a228a0f8c0030702023c89687a9046a23b458d8ab315fe12cc0f887c714ba14048728adc846b000c1c08229011e44b4044891d09662e243e384cf0cb21404b3d8d2f1f4a08d21d2c833203d0e660019332871f000c0448b1a8703000c1d8436f811e00c21a0c0030edd0ca61bd816285ff11440184093812600c216ec45d059b473c018427d865e1bf414c421b906243ca0f8c00301122c4a0f2c0030dd107860cf83bd225e0b8a0eed695036906f600b8e83028502ce34d84d51726145c43c857d10762df2018c003006207c40ea8b27039a07843524031806206f40f881d503ca2c8c0599043033e59d40b7961316022b7c06b81db03ba26f4108d64b036906f60de81f08063000c01881f1800607c4a6641e584361efc0f2800303aa086c3df85d1000607545938b25039a076407886a51442410c05e816f2c962c041088ade8437086c0354211842206d210dc00303aa23c40f296c9059e24b20f2c00303aa23c40e681d901e21a942f68a2083c307540ec902f144106f60ea81bc836b000c0f2800305ba1b9c16681d504fa2b5c3c881db03b226cc50b84590bda06d456281e1176a086c3d941e180060b340ea81db1366076450b84590f2217b456281e104fa2b5c0da873b05ba1b9c1c997ef05fe2b3c45f88a9103a520a17fc003059a07540ed89b303b2285c3c886f485bb000c05e81e484fb000c13e81e485af1cfc3cd86b30d720eba13ec2cd03aa40bc13e42cf859e002a162c57b0eea0eec162854502a657bc17c42cd80061cc214ac6f90df6060a143c24b047610bc142417b88620a5204ec00301122b72034c0350072013a00ec0690852171c136823b050e02740bd87430af608b400e82390072094a143c5c704da08ec04e857b02de08b4119893b04b107c600181f083d70d941d282aa8067000c166804f0d0e19cc0f58033004e0a1c33684ab0e8e0e3c1c1934e859b000c027868703d61dc4a9987bf103656bc9a642ad80062c4c26e8b16855324e40b441578006055a143c3b9027101ae03583b90745086e001821b03aa0e0210dc0030fe5057e0018bc480d75bec88782a925a208a432d86cd02ee009c143821b06de01ac0af42a982ee009c1a083731ca20ab41da8fc883070a1c10d842f044101c603882d71195057e1a0868d0065002e00582dd0f7e1cfc2e281ad112a4bf458486a70d42417c8d787610cb61bb40c1875d0552057c19482cc85531d840c1884d05520b34967804e8553594c154818e85c7000c0e742ddad9215ec1d442c58e7e128a0dac003036908f611d810b04c2058c382827f0a02048c7de8227050a012c0148431047a49ac0624205809e081400b42a3800609bc02b86ff0412013c2808fbd050a0a8c18782c503aa2c74218823b2dca073430e82b4858b000c15182c507310a8e027846b05450b1602780b9051a0a8e23883a72542083a146c00301122c42102c133273e216a0fec00302ee24b493d835905fd07ee1829705061505de00182dc826b000ca7787a303aa2c8c26a8b34817b000c4074015800606540bb924b0c2604d49cd801500361f1c06a92ec802b065400a80bd06e5018e00192ec802b000c0bb8613026a07f400381fb05e64e6c92587c724321d3c3aa828d040a067410486c906062ed400a806302c50a36187881482ef050c05e804e826b000c925817705e607d41468135002e45643e38773029506ae001934c8297000c18780d5040e4714496413580060a340bb8557078604d43e392190e9e052cbe182e3033a474a09ac00302ee492c14682f30f8e48643a7875505460c0c3cd83c7002b000c00a81350f3a0e0c1e441358412018c6c54015826a09bc6f181ab0792102400a8003058a2acc58981cb09e626ea1e4c0030f3a0dec58b43c7800648640b1820900c60cc21e1c003051a05dc309830f102a1f1a146c613032a006caa5837282ef492c88783c3051a16fc0bb96710f72153c176c0030c350a36925910f0786000c92480070c26065490c8737130a0dcc2ef873d04b60bb43e3828d2ac10f0e49280168773000c16e8026832b000c0ca413da7f60ef409e80d487631f8458842359e0e08d473b43af8536566a1d6c00308950eae001879c8753000c496415b8e66056a1d3c47304de0a121d2c00902c10d1e1a3839e874700cc1cf43a1a9aa552a1cfc057122e3c7219dc75f0eca1d0414d423d863e082c19d823d04290e6e42893ee870f07fc113437d84c63a7a09ac26f1e31000600081348533000414c405f8002017a0a8c00102a10dce00085308143000405040638002018a1b8c0010ef902fe00080be86df00044224149800205221b6c0012ead0dae000855086cf) (q (ReplayFast.packedGroup 6 0x174067875b024205740df83a9225a57bc9c3415dafbe0712090c1b5075244b4af19387275606fa067c05d009a1d541d483ad06d6058c9cf815d0cfe05241168253018e0b6c06683ec80bb1d5436287530eb6171c026805d0242499c9cf815d02223e9c3a4405d8eaa1d6c0269199275606d40d481bf06925764312822300ba3ff417d871680bb0c14180803d06b2033a026d3af00ba013408980f1026209ac11c85c7036a06fc0f4875b0eaa1d4c2b5834909ae0c14180803d0616033c28783192ba908e602e804d022603c4098826b226a08e49d781b5037e18943ad908307524734af195bc84d70134224413588620a12026c13505c604d402e8239275e049c0da83ad04da09ac0268001038618ac9bf9359077e0ea2026c603009a12a209ac1b500ba08e49d78299024e023c0188bfb052a180c47f8fed0c461894b2e84c702690a6602e9589035501769d78299036a3c7c171831d037e0174896938686bb092c08f823a853308e49d7812102460d740188bfb0532420c312845686bb04849d7835d0896115e0df81b488970484091845100ba4e1c5f08121225a568c1d4435d82424ebc0208449036a06fc02e93870c4a0cf48c2912d06b911269d7831d036908e637c93af04a609840da823904590a561258261085a0a1213ec29504f9111e36782608877114414c803088731404018442ba4ce23ca20dc4d906c9102e28a87fe83c3106c01840f183c2102c0ea80f083c307840d543298cfe0ca2213c2930285109616981d51571107e1a0821c875b08ac04d83ad03aa5f8219bcb3903aa0cda0cbc705190a005a001c003032d1076001961886bb000c1ae402d800600b220cc0031041104e00187dc8187000c061408180060202207c00311f9102e001884281f7000c07d40d980060362203c00312310ff6001897287df000c20c43eb8006250215ac00305690f9e00187a287cb000c3bd43e3800619b2172c00305c90f860018688852f000c14b43dd80061d9a1edc0030f410f5e001878c87a7000c20743cf80061bc21e5c00309550f2600196e4878f000cae943c38006155a1dcc00312d10ed600188ec8763000c48e43a78006230a1cec00318690e560018c1a86cb000c589433b8006300a19bc00318890c460018bee85df000c53f42d380062e2215fc00318390aae0018c42849b000c542424180062a1a11ac00315fd08be0018b10843f000c50f421d80062c62102c0030f8d07ae0018978839f000c5f6417980062b720bac003156505860018b7a82b7000c5c5414b80062e42087c00316d504160018a36816b07a40f380a99a3609340da40458562081a019c2ef1f01002600180330b2a16842cd85a7013e002424b84890d0a02a40a180b5033e0d8ca7e81a1269a0ea4141850b008a0aaa054c0090d0a1834244809f221e3ed432d958106761d141e186ef0e660a6c7dd841d200a09043184009806600248e0804f09fe13ec8878615008e10440019677039d00260198009009b067c1d4400980060414019800902f2043c04f80410352067c0a582bf036a013409092a3037e0f2c0d0899b046a0e72026c033091605e404f80a9034201320a5c1a90b4a166c2d0859523e1043e001803302f204142458041013e043c496817503720e52087c1a9011a04c46428212820b00cc0548041021e02e40018fb5221e24b40468104821f02a406540098066169c04f80091f6a052c02781a90916043c35093cc821f169c2cd85a10b2a53f408786af2a49052e04f80091f6a00cc24b860d0d0a043c0a1409f86d6125c187400980121a8401985a72799002601985a70b3616842ca80090d0e18543088607081606a40a283cd29fa01e4a4240098066169c10e809f0f3e54cc087814b092e002402381428297005c245815a801300cc2d3821d013e1e7ca99873506b6421408784970012052a0adc70b03520cdc32e85411f75027e019810f013e125c0d4910f02b654cc3cd82b1045d056e019810f013e125c0d4910f091608742d3870529121e9c3228fbb02ca0d6ca58410f8b4e166c2d08595106e53f204fc21d0066169c00b81430912043c37780470f4e027c127809b03560ea4097805d015e0f7499f90d32411027e04d81ab011a0ea2019c16106ca027c244860d0d0a00cc37c830f02b6443cac083c30e660a6c7dd83b9012240120adc09f02c20b4c0f581428067027c019815b0006443c1d785571fa9056e019816105a500ce0b0815b0066050a0adc09f092612241b2815b040a196cab842058b3208147dd81e72b0246ccb31821e840b024439c415b813e056c7dd81e70d0a1fa20add10f013e124c399800302b2073a04fc003074e443c04f84fb1f76058427f8487075e155c23e85a902b6185488786ff002e19ccac083b8813f058410283652d1a000c1d38615221e0d940b0865b2b02027c1e1876308be157425085bf1f760c440e743a782c2013a1b2c1611f6a0d94244804e86cb3ed40b0836505a70b4c027828b1fa90d967da8161028607ac4424161892a122c24b83a702f220941da8fb502c206a41ea8fad0d560ec20b0cfb5092e18440d4836502c10ed624b848b076a185430381a90e0a1a3c49e43b582f2125424b8825074e122c1e381a907aa0ed47d643c7892e05e424a83a70916443cac085990b3e0dac32d87051f4623bc399829b237e) (ReplayFast.packedGroup 6 0x50c15b83b303420a74150833d007a05fa035c0b7036a1d54ba886df00d6065205bc251036a02dc32497031a61033655881d502c1015602780d1069606a405590d11e3e395cb9a836b00aa03341d440d180ce013c06881a901560104069848b00120eb409a81b9022104d60d4804f01521a3c2044111809e03440d480ab0082034c08883c3092a120c8b2830081a303440a280d1022206a402780ab06d60f0c0bd81350eea500439f8305118a0c0401e888706b20d8c01081fb2282056417a8c8d058a22ea0bdc06705c2004c43a818881a3019c170817b032e0f0c06881b9832a1d541cf40d1822206a402780a924f21144068847f09fa123c201813510f606aa068c1a9009e02ac068888701a6048c4ac8199a2860ea20cbc06705c205ec027865908a2140427d80d082f704440d4804f01560dac1e18031086210bc191810d032e11fc24791f102f645040cf819909fe06aa0ccc36b107204d20bdc60500ce19cc3ba87771f5a0f540bd86250c821d540da841d05bd065e018842f021a013c06881230352013c055888700ce009c0c781fc831b071c0f84189806210c41914135832a04d20bdc3e9131905660ca85ef026b08141cf4113a68e0632084c00912dd04161eb838302e903fe10f83830499033e20c83c8818b10c41b640619dfa10c4783405d95c60754188405181360ea2017c93703aa0f4a014c59f0b321faa013c0510052009c020849701a2034c0838c63005e00a2025c4530061009e028802700ae0074014851d206e0562013c04b0052009c13e88750061012e078835d005237f4028402f8dfa015a014c02901e2044c028802f007e00a48ea402f83520144067868f04fe018401480ff050a094c055834b059204440b180d12c3e45b4247840304ea089c025805d026a0c8c18e802f0189017602e806100a200a4068834b035202ac8b6827508d6058c12980ff050a08b416c94ed0fda20a47c2831b0eaa015a067c1bf049206d2057c597078619ba030c02906ba03c2014c061075a018402b820502c600a402f80750c3e02bc018806106d60144125828704da38140208607092a05b426683e6815f0184014816300a2015c00e83ad0cbe017a036c1e502090186014805100c2002401380af03060e8c0368030815f00a4030800900a2007492a815880c300a40288061015e1c1c382865d003902be05781a900520662057c0610052014403691551f6901b621d925527550186014803100c23ef405780270305018601880510696043414384331c0a0c8a014c029004e13fc280805100c202bc1d18e51064101860208fbd037500a60148057019e0ea2014c05100ae007401484fd066100a60288057006200a4030848b0269018602b802900620eb40368fbd026900a6028913506d600a40d4890b0192123c084806080db06a40b180510646073c36d868f03860862014c0af075a014444682bd003a090c0ac823b024608a408581630cf61a04142822704b208b4014804b031201b43e887d31046205c1fc875506860c6c18482f104c90566143803082131dd410240af806202bc37f8286815f04d40184051838a02bc0b1823b00a204240188237004e0dcc0ac94b305461bfc0bd828882b302bc0138373075a081405781630cfe026c1eb81cd083d04260e28133038a14041d680af02c61a040e284fd04760c5c0c480dd2206103a028c0af02c6005c0e28051046e140421f83ad039e32140904051815e013c7de8fbb0b7e002488781c5002a05641d4809b00a102be0cb8143046e04249a88109006202bc09a4109846e071428084fd020d02be11b86fb032e050c307837106a2071418781070b9e41dcbe8848d09e6199c7e18057040a1d4c3ad8bdf024202bc0dc90112f26042211bc1330389065e0cb8057046e005411e82050e7e026c12f83a8846f041c0cbc23d038a065c1278501046e00c401383a31f7a09f2127c12d190a1c220cbc23d038a1bf421d8009032d08f60e281330cd65f9a0e2c23b038a03c211bc4890df61bf411b423989f600c211bc4fb065e00c20e7c44704fd04d611d813504c1071608c8244832f04b40cb860d19e9070e127801c82bb5f0c18341298dfa0812090c129096e03c203ac24b0da609fa034c7d9039d0176116823b046e094a026c16f0855007600e815d009a4eac7da805d024e023c14a803080bb06d402693ab063d013600e81b500d2017402681a90156034c27f8075038a017402681b5003a01a40d480ab01a613fc03a815d06d60a0c3aa827080eb06a40e18c5d0e0900760ae81ab02de08f401a81b500ba01341b58239216a007403a81210cb20982090c07509f618cc3828e09024208b200ec16f036a03c4215807f006209ac37f801d04c109ae1258117044d08f6078805d047a1bfc1ae423d863e06d211cc00f014e10aa0aec2e3036a01a40ae423382ce0ea2111c42b075107160df95d9026101a602e804d00d200fc18e81bf03521bfcaec976e82bb01340ae81c52eba0dac02e80d322a602ac0d48325069a4eac1e183a90856153c2af85610446049c37b823c8447318c226944a838b3ed402081bba26606a20aec05d009a0b8c06380c909fe0ea40048d0b017206d41b581a90bfe06ec78f92a3037d0486119825880bb01740d580cf8136081202ec3ad00ba01340b181b5063e049c02f405d836a)))) (q (q (ReplayFast.packedGroup 6 0x1b4c6db93471b5e091c9aa8dad04f20172123c227048e09746d542d9875a36e436b8db4823b045c08e8d4e85570aac1bd837f06750aae1558375182103d635880f4859f153c2af822e859309c489642c586f206b215fc0ed02610af60d48497028509ae13583ac856f102415ac70507590a8e0f0820304550a860fe83ac853f00b4a9d808e853b1174085427f81d609fc1e2914c8537007410c427d875a07f413e400b80160eb2139c27305fd0a6613983ac851b037c21542898c2208ea0c8c06b04e20642143c27100d64662142c2cf07590a0e046836884ff0f1413f428184e204c213fc0eb038109f611481e1045d09ee0f084c684eb07740f080308217078426140cb8216032a099c10b0a0d040e085810281e304cc078412f825e03c2098c13101e1084610880f08407080c0784087810e03c2139c43901e1024604880f080f701ec078427186de03c2064c0c901e109be27f80f084db13cc078426b89f203c2091c12301e1049609280f0824f049c0784085810a03c2077c0ef01e103ae07580f080f301e407840e581ca03c2073c0e701e103a607480f081db03b407840df81be03c2063c0c701e101de03b80f08107020c07840e381c603c2070c0e101e105762e2815c84d31ebc1ef42658ef240b2057c58d015d00a62c9802884b300b41cf4251805a0d1a10ac215004d093e2d68474849b2324013424985d20c9a0c6c58f031909060cf8360847b00dc1f5423b8852104211bc429081900c622a8030845f1134018422b889e00c2114c4f5006108961fd8030843b0ffc018421189fa00c2101c4f70061021e043803083ff197401841fd8cb200c2048c091006107ee200803083e3101401841ed8c9e00c20f5c64700610796329803083c71114018407b80f600c203fc07f0061022e045803083bb15dc01841cfa92e0e520e2c2ef03aa28920e1c2bf03aa2c120d5c24103aa28b20d3c3a703aa22e2095c3b903aa23e2087c33503d504161bd802680930abc1a24037839e0ea40e78049038e109408287430b8600dc0b991ed084615cc287902503aa269c1d881ab01f64bec3e7403783aa071c0e78037021e1b642b3802d020a023c90e829702560ea201bc1cf075215ec08281cf03aa071c1d88049084a06ac07d91cd207257bc2798037029a19843d640db886e019c43640498092073c0d54049811201241d684d90d3600b408283a902e65384018890317260842024c049011200b405c83a88093070c2d88049006200b4985885d20ae20ec26a8417094e1a74ac384ad2216036c2c281c5074a13fc0d341cfa0860412024c049011d069e13d82811e163a6461e8e768093075402480a9871e02a2024c1a70f0a1dac34e802d03aa02240e388b10762071402483a8834f070c2b386590aee1dac34e802d020a411c0d68fe30e3a069c3c99527071207540e882f700d907160ea828d0569069e2de802d114218f4448851f034e1602082c0890209023604680f08387070c0e382968387075404d838e837f35746d083c6837702241d441b98abe42aa082c1c7020906ce1c18026820b06cc13981d5037606d4101810503724d5c12c41bb83560ea404681b983aa041401341b383aa101c0e380cc80bf017c0b1406f80de04b609680f0805f00bc11541a181121afa0cbc4210495065637c818880574e7c01580310b42167c65f8cc3085a148a08ac0a1022a07fa0c6c59d075e126a0bfd1ff02fe1c82022c3cd1f8601120c4c02d0745018622880310312114401891ad1a5a10cc0304107850a041c6c241899e0e34c42178efe814b0294013417f851e15120bdc1f3058610b414a975f1c6105867c18d4d08623dda0acc2f3249105163ca839c8277138c1174135850a36141378f008227022407d40a181423c2207dc1d5031902e63df873f00160b3c8198efb21ee079cba781b4811f023c0ea8340811f08740ec81cd03b628ac1eb80f1011e2cbc05c8ae9205e43bc1fe83c107b502e610e81cd07ae0764b3a8a2a811f08740e683d703b228acb3a821d039a0f5c0ec8a2b03b603c404790ef07b5023e10e80b915d20eac0ed80f1039a0f5c0ec8a2b005a023c01880b303b9023e05c83ab09b2087457481db01e207341eb81d9145600b407d808f21d6012427e813f0b562cf205cc21d03b603c40e683d703b228ac07d86f507b604d427f80b90f9a044c26a91030061044e0f98113021904d610e81cd07ae03ec0ec8a2b03b603c437a83db165e026c1fe83c12cea2ba2095c3b72ee104460bb8026820f09a471840d1805a0e8c346837281530e6414b4095821606aa035c579006100b60168051032a00b416781ed01f60c0c3dd83b1038e0ed2016c06b07c600b2035c1c70795018e0f386090c820042022c16502d60112008c29b0e8a0252001c0110286000c78f80d101d6018a001c00302560eec150400380060044035812b0bca17a42ee814303520ddcbae8107036a089414f83131e3e06cc054830d0df2370471e81a70795041e068953f011a055a008c1a90cce17a40a1803d020e004409d8206820f050c01e80d1025617a421e83bb022206a408381a90cce078c0958143007a17a4068899b053e01ac2ee975d044a196c8db83a8822306a4342800281a70f145ef40d18352199c0f181aa80d701ac09581431e3e0ecc150406ba91e01ac09585dd0baa) (q (ReplayFast.packedGroup 6 0x1261d6808f0c06173caa582dd02864e7c0138105048e0df46c640458092011402d81ff03da4e9c0ca82a480b70114024808f00220eb433f80991e12173c16e805a8133011401683ad013e06cc02480c7019203040ea85cf053a03a404e80ed0131027e047810506f6024414d405b811e092c785837b048d0116024808f0192004402d80a3075a19fc1258cc3198a3c240bb837b0c06173c257960909324d1c04f8f0b008a03a412340a38012028c9cf81950219028e01680a30e3e0432051c6f903ad027e047867f1e12173ca8782471e15016e02480c70192016c004809f02624e7c0ca836b1a160a9417e80e6813f023c06380c91e3e044408281b3046a03b40748099804250841d4405b89ce0eb2024c01101320eb4047867f00b6031c06480a30092125404f8497057a02747888f091f6a1854219823b042a01e43d240498022031c051805b052a012403040a3a68e067415b4049811e02641d6867f00b605dc1bd81b302f601240da93af0c6e3c42024c3c3018e032403c81f700420f3428a82af009208c4b45927e813300240308f1f0012004406380a300c2023c0648099011a02fc1bd81b3046502fe03c80e724ce00840f4827711d5028e9a3819d0e090266030808f00ca00740bb837b0366059c1d480770721016e02d800904e60b3c78f82710331016e02d8091075a023c08282ff092e19fc784827503a9016e0648099095e125c03082cf1e3e01ec02d40998022023c1d6867f018e032415b8f111e120a940ce86e1274e0c8462a88bb070a0924074829c80b709c4111401180b6026400480610132004400484a500b6028c048818704f5028e97382c702aa041c21682cf04e20bb2008c0990012016c06380110e160dac05180608023031c04c86870d0a02fc0f393af2512004495580a303dd02fe0638099005a002402d813900c21bbc78f96070147055c0468077003a02240bb4099811e016c051817706f606cc05f80c70132125c030815700ee022204cc0bf0192023c051837b02ee0eb433f805b056e015404c899f108e342c0a3817f05223cb42a2826705f2056464681d51c0d05fe047867f046205641ec8a068133028c0bb805500b60adc05f80c9011e0dec0d98fb50c2a560440a841d013202c610283208133095c14888ef013202c404840bf814605dc02d80bf056e12944428055002e0a4c1488fb5025a15140fe40bf811e028c1bd81b302ee0f0c02d9609040205fc249860d1fd6552c0b580bf02860dc43ac81f506aa0f32100c1552432065a0bfc08f01460dec1d6817f028203020bfc96f014605dc02d8061058e050c083842d010e01ec0bf812e81470eb402d805f00023fac0a0860d049608041638427020e091405182268403016c1d6805f095e009c064802d0432081400e920701cd07f603c808505f1061e0ab808d25cd03fe97380e7811a0ea2032c70b25ce0622031c06b04e208aa02dc05b0c0601949cf811101ce018c34540e780b6023c032939f020a079c2e786030bca1a141d6802d01823c3c10287532f25030627382dd03a9019630181950d16552c001405b851a016c02a809d0cb60eb202dc1fd018e0324146836b031a18249cf8201048602bc15688471a16016c147813080b7023c082802706d608541058231055e0bc4010805b01ce019415980c1030e03fa156c08f273e041400483ad0cfe3c2415680ef03a90ab69cf813083fb0dac44284a5009e005c9cf910f008e01bc0fe828f81ce0a3c2a28020851b0a349d582a580aa05dc04e83ad003a0622146c4a51f6a013a05fc3ad0c1a3ed4aa580be85130dcc0a0831484f70554083842d058d0876aa5801a810f021c10e82fe84f344ac010425d812204b212ac60d0c0e0ada123c1130d3605e211ec3891f1e0e34066838b0825040e0ed81b2806f00b401b40198032001c007815f009a0252058c7330511014e0588053020508d626a8178845300b46dd42218ebe4054102421f84520eb2106c00f051907f600b80b100dd033e05580ca806f00dc06741d5806e106a09dc0370275074e01b82ac810300dc04040d9806e03620e8c03707dd071e01b83dc814700dc05141bb806e0f220d9c037076905e601b836482eb00dc599415b806e28620a5c0370469051e01b8b14823b00dc10f4113806e05e207dc03702e902fe05f834f0dae0b02070c1fd045209d205cc40b004102760478177041901d603a816280db214c14e4037806e023c0dd81d304e206ca02bc17100ee0da201bc03700da074c07380ef01c203ac04781bb00ae16dc01681d5038e0ec4169930b10be18f40a383e10113508401081530106063a036c1d5011e015c2db802d0112071c04e814b00da0d5c1d6406d8376074c0e3808903aa01b41c08037005a485413782d3025e04c426a808d023a03ea04ec1bb038e07540368381005a027405c83ac81f70074110409d811e022402b85b7006e00b40ea90a710ba217c41d889113ae16141dd918f0bde30ac169406d88d6044a02bc1d103aa015c0e3806c80af075404480570aea071c0ad40578112071c36c808901f607540e383b103a600dc2df811d004e023403b82a5013a007402b409d8b7e013c0a183a104aa00240a79692806f00dc0ea809d0479047e075911a823b0e0c0474117822e0eb426e84cb09d609ec08e82d91b72091c08f8d08848f) (ReplayFast.packedGroup 6 0x59401d803f1ff635e411882a907b20ac415c81ad2b5201b40388182807700b41b94013800600cc04f802d01ea004c02880728027000c07a801100861d540094033833e000c008806f0066079c46786c505ce069407a8846806700ec019806f033e171c00180110122010c05f8065273e028c24c8485275e011423440a3805a004400084e91a950246001803300de0044000802f00ea13a4086407580120244017801101664eaa01dc003007500ce00180110c3e013c1b58033065605aa019c00300a201bc0198609017d00ce027836b0c3e014401680330146090412c837305622232019c36b027a067c2e3802d002200040cd86cb02d206a42f2818d0fce023c27485bf2ade00ca037c0030541009e27680008007000408c84eb09ba004400180b700de02940b1802700ea08b433f939f03c632146bc861f052219c402a82531a160a74608818b05b60522052c0ab016e004400080c9190a0a7405240c9815602dc000801105ba0296155811700a901be00180b7000213ac00884a5044a4c3c0008011014a01bc08d8c851b161b4c6c64003800213ac0088003002e173c16e8143273e023c08280c0800700040088003035200fc9cf8027042a045404cc0a70195000e008800109d6173c16e8099011e0304082939f1e3e000c0644119802200046628cc3023207cc0508197007e126405a82650195046600880b70232083a05bc603016d046605580010022043408bc03f019504260af8000820f1b342c340ff8d9a080207ac1950759038607083ac81cf03d41d640d98d9a04ca068c6a9075903263668116818f09cc1d640c581a20eb2061c6cd0379002600483ac81831b340e940bf83120eb2009c013075902de366954a812f025c1d640b58d9a3f7a059c213075902c6366960881475ce41d6409fad0e0eb204ed53d075902663669076812355a41d6408788c60eb2042c443075901e6366945e80cb1a141d6405b8f7e0eb202bc6fd0759014e37b83ac80a31bcc1d6404f8dda0eb2023c6a30759011632283ac80871c1c1d6403b8c9a0eb2017c6f9075900a63668204804b17147a14023a086025200cc08b02bd00460088001002b02f404a4011807600440f38018802300ec00880270046011c021803f004a005c307848d06a611ac016801b0dfa04a40148217028200545ef970505760ccc2fe80c307f2209c44187250e1e0d6c4664025807600fc0238011004a013c11c802d005d00ee00881df007612448ff81208077004402a81108033006401d8045009f009400880a500020eb4047867f0232362a022c0cf000100ee0128011000208e4004802d019e00be052813506e610c437f8208804b00440008491243247fc37e82288033004400c8489092209341a980250df6031411c402580320044248848d0002085c1e6815f02e20da200cc017091e0d340088001011e044406581050786029c7c583870eea0364278802d0161004600c8039002100660ef8e57009e0a2c246866b02ba04a41284011800200640ef8e57009e004482e4019a73e006401284f1000202540af816f273e15ec0c9924b0ebe450c37e8053002d009600080150442057a00cc00101963c7c00c4011a3fe0062006c02d02f2086c98340018002084413783ad001a06d431b8025007609b426580110672049c02b400d804a0034017804500a10036017802500021244093811106d60032028c02f004a00ec13f83a9011a02d40068110808b0c3c022812101d6109c02d83a8808b02340429207075100be047800104de0814028802d04da00bc144804480a300ec000826f075a00b4108848b0922049c33f8160808b00b4790402f805a0112012c00104de00b413680250d8e00bc1028f20804b00ec0328025016e023402840258002084413783ad036a132c31b802480cb00ec000826f075a09b41088065036a18dc03c826107a23b5a03cc02d02f202cc089406580a2016e39f803b011a24ac12f405786da4864104404980ae0222022c2d5038d00ee319800104de0eb410884cb004b00b4047867f0dd62204432930680230eb4016808f0cfe0414983886310fa1b8c34a81c7077617ba000c001004a0114008841d075a081401d863f04aa087201dc011004a0814022841d0511000602284a5004a004420e8001010e081400d4011808a0c3c00080110212016c00484a50076018413d80392e524b9c03c812f01be47fc0109415133e0f64103403b808a0024252802d002255a40ca801b273e0192012c045061e00ec0848009094a1a1c3428099004a1bbc1fa403b808a01241878091025e03c406f803b07ed024602284a500020244043814281330ef40244091808a129490c80d50093016c02440878cd6486483b94d104f5016e00080450022002402d84a52ad209ec07f806080b700b41d4825100360dcc02d8065a3fe04b202dc08d273e0192024c3ad008a00042738201041d00060228011000200242528049028647fc09740498002011400484a50d0a1a1c01680110092006cab4808704e602444974049a3fe0974a144001811e011400883ad0092016c04c800105ba0dec1238d8d1e26098c19692191d3d026600880450092016cb04942b0282199414e814301c6096a02dc045094a013c00b82b71f6a321412e4049875a023c33f8049094a005c107816303c601bc642837b0181))) (q (ReplayFast.packedGroup 6 0x3ea005c76b011d0026002815f000200b400c800b043e003c1c0891b10ba415c00b80a900120074089400981fa002200cc001001e04ec002400b8002005c00780a9005a0064089800b02f21a740e8400b8032001404a800b0002003c01683811236217482b8113002e02a40478a970023410c0a5400b8002002c002809502de003c1c080190226005c054802d03c2021c00892c510ba415c00ec01b011e2a5c0a5401183c2003c2e181b30ace051c00881fb054d006e011800480330054002401781360022007c1db0009002e0af800480130254002c00900b606140024009800200242078001001206ecac480010012002c0a28101079e001406b800f01be03ac072806907261a7414f88a5114e210443281bb02de005c0a7819109aa44fa00bc001005a56fc9858286801f0004004840e80170004004800b01da103a005c26b001204bc098803500020f3c0dd840f00ee0132004c02d000a003c005826b002e04bc09883a90012023426f8f0f003a0f4476a4017801e00142368005001e002c077805901d2038c135802d039a0ea4b0b80191236217482b80168033000407480e303c209c4035806301e200c402082791c89005e002802d10d2207400c8089011e02340d681b506f25bc2005c00f001600140e68424801f047c0168005001e005c13580ed004e499c01a801b123621740ec9057005605bcb098077038216940268389098a0084087402b97ba069c0ad92990726008634a829e803703b41358005021600242d284650a7a0bf200bc00f0016001402e812b066e0e4c00b801b014e039401581c502de064409f803d029e00840ba814d035a09a4047402b83b2001200dc0050012006a00bc00b00ba0cdc00283932086005c0e1400fa086003a00dc1d90389003e005800f01da0cdc002805d072600b40e18017053203c413881a0802f1cec26f856d1022023a007c001025e09ac862914302de00da005c005001607641d480bd002d002e26785ad005a002c06b802b053209c407880bb0036173429c913b107a003c41a8476803700b401584cf0b5a217442f883b106a44ec7cf841507e2018a005c4cf08b616b401680091236217c41a800b08f200bcac4801a805f0734002401b80020b9200cc005225a023c9e280cc801700b4004891b10c220bc42f8891082e15b42d6800501760c3c0908067010601dc21a884f009a0fc423981cd011e0a5c36c95c711f60b12004c2990501001600080190702052c016800b02f2002407d80050152297408f8112800b0014004902f01f5002600581790012001400c81b3050a004e00081af0702116c2d6802d029602a4040873b011e1dac85b8811114a229c29b85391082162c0d8913a801700040028019029606cc1c0826b0016025c009808f0152020426f856d03f1002e002816f01da450a002c3a9005a001400c814b001609ac0918179003621ec054401b80020e0452e802e8017000408e856f005a001405d81b307020064005801b02f203b4013809b24ce00d407381be8037246c430882f10be20d442e883b09be16b422d802b237a11e406b86950cf204c487082b68017000408e856f070216b401680050176002c0bc800908b6513c42f883508f219e4000802d01360a840e886950569002e00281b301da009c0859267006a01ec1684005800a0004016801b0032052c1c0826b053205e448d802b10ba035c82b808f001602a485b8a9701f600be88d8112803700041c08019011e1a0c016801b000a09ac14c805700a605e448d802b00aa217c06b88350242093c22080ad07e605440a3811302ae02341cd400580020e04078812f000a002426f80ed04e20ea2015c17d27f9006e000802d018a006a013c26b057d0066000808f005a0e04821809d01521a0c1d4912d04e2418c48d813f10be452444881472fb243d40bb40098002002200bc15b078206aa009c27101c100460ee827c801f0a8406340098702133c0bc40058002065c0aa868d041d000e05c87d48003001400880130012000c17f8109012601fc0008019020602540268f1f094a24bc0a185f123fd00160098009000600440028177052900160478013005a0024001801100020014030829506f613a445b81b3012a005c0af885d02de508482b80f702261f8c2038a97015203541de883e800b004c00880090002001400780cb094a000c13d92e500c201f40af4017807200d40aa40138002004c2758011002e009c086803f019e0282009c017000200ac02080cf002e00ac0088003004e017c00080a1005e004c047402f808200440008099053900ae0088003004e017c00088471a1600ac05081a909ba00bc2a5855d03c20aac001823105e61d8a015c02700220004001806122de033c00b4027802e00440008003092e018401a80cf002e00440008003092e018401a8499016200ac1af817b05960cfc0f982c306ce00bc0f081070f32009a017c00300220774117402b802e00440008003092e018401a8485093202d4057802b0cce009e7c580ca802f000c0088001011e009c02f82b7041e005c1bd84eb190a0a7406040278022009c07f401386f60302001c001012a000c019802d0022004c01d804f001200bc16e939f03ad00ee0098003002200ec03a80428077067c019801303ce000c00880d10c1205ac0c68085013e171c0168051008e) (q (ReplayFast.packedGroup 5 0x2c05485c5005a00840068003011e1cfc0028001230e26bc0a3811d02de47b2002c0130006002c054802d0e7e05e40db86952ac20012000c013004e05e442f8835049e0fc4431887d001602a40ee800f045e012c000812510f5003e009800b015206cc31981eb03ca00f40b6869501a60012001c00b0152000c0068007001e05bc2bd8025077a48e2007c013001e1a5408e856f0021003e0018007001649040544003801a001c00580a90366003c46b80ed01f203cc34a84bd02be05bc00a806b0e7e0094001851301160bac0f8822a802b004c2b68011803e023a007c0070016160c054400d800e002c0dc80a8800f0254003800d02f2078400985ad005a00bc430882f0ada008420a855f07520a0c0da801901b500362af84a707520a0c0da80130042023c436806704e20064006400781f60ea404a808f002616b4016814b001e044c1cb8011005e217441d803702f2001c01481ac800f004c00580a90eea17140d996770092051c00d80070346038c2328f9d07e6016c2d482d719e1004600580a90eea17140d9827128a20444b3b80490036192c7c5826500a9003e009800b01521cfc3ba83bb2ac22cec34a8179036e09c40c78369026e05c417c81530221002e04780130022002cb3a80fb0ed6005c2dc80270f16003c010803b02f2005400e930710ba217c82b8891209e1e046d1814a8017002c08e401182260044047401d84e20072008c0130056011c00f88790a76415c01c400b801606041d4400b802600b4010856f258a217482b80110226002cb39804302f1004601f8010803b004c0ee8203054600c40194013802600d4029804103b2008c0b7804d00be039400e8575029e064a00ec05300be03ac02b80ed003a01440ec802300ba08f406b805902de00b411f918710ba1ff402782830369017e02981d92b12008a02ed04300a50136003816f041900a6026802906fe058a01ac1db002500c6306803500620b32004c009011d001612380048003001400080d880b7000411b40598002073a02bc00100d1015600080c30009014e000840e80a3001400083e4809f18ec002404d8002514c002401f803e0012023c92700090116aad800480871344002404180020f3a01fc4b5000900f648f800480774f0c0024039abba001201bcf7b000900d603c80048067448c0024031800a0004998402fa14e0012015c699000900a633f8004804f19f4002402380020372010c4e1000900760008144803700042e040198c6e001200bc7ab0009004e0008380801f00a4002400980020014a298328800b000400b800f01520e040168005001205e400d814b09a6044c00c8013017a) (ReplayFast.packedGroup 1 0x9000603ec01680010392047400981730b5a023c01381cb05060b2402281b48007410c000c013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36076 : (runProg 6 (evenMask 217) (s36076,get4 s36076 0) p36076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h48 h78 h88 h92 h93 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z934 u86 86),(R Z4866 u126 126),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1771,Z5588,Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z7261,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,Z3831,Z177,Z177⟩,⟨Z1165,Z5015,Z1165,Z1165⟩,⟨Z1975,Z6100,Z1975,Z1975⟩,⟨(R u22 Z2750 22),(R Z7522 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z348,(R Z4174 u78 78),Z348,Z348⟩,⟨(R Z1355 u92 92),(R Z5129 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2094,Z6710,Z2094,Z2094⟩,⟨Z2887,(R (R Z7669 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨Z565,(R Z4616 u126 126),Z565,Z565⟩,⟨Z1538,(R Z5256 u126 126),Z1538,Z1538⟩,⟨(R u45 Z2301 45),(R (R Z6973 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3179,Z7842,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,(R Z4912 u78 78),Z984,Z984⟩,⟨(R u107 Z1827 107),Z5668,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z7418,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨(R Z1198 u88 88),(R Z5045 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1993,Z6328,Z1993,Z1993⟩,⟨Z2815,(R (R Z7576 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z380,Z4220,Z380,Z380⟩,⟨(R Z1408 u92 92),(R Z5159 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2193,Z6801,Z2193,Z2193⟩,⟨Z2963,(R (R Z7686 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4741,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1600 93),Z5291,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u109 Z2324 109),Z7008,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,Z4933,Z1018,Z1018⟩,⟨Z1876,Z5770,Z1876,Z1876⟩,⟨(R u124 Z2659 124),Z7435,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u22 Z263 22),Z4076,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1309,(R Z5072 u78 78),Z1309,Z1309⟩,⟨Z2043,(R (R Z6468 u24 24) u88 88),Z2043,Z2043⟩,⟨Z2834,(R (R Z7636 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨Z471,Z4374,Z471,Z471⟩,⟨(R Z1436 u60 60),(R (R Z5188 u78 78) u126 126),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2223 43),Z6849,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7736 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4761 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1616,Z5342,Z1616,Z1616⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R Z7190 u24 24) u88 88),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1102 22),(R Z4977 u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1925 109),(R Z5858 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,Z7458,Z2677,Z2677⟩⟩,⟨⟨Z329,(R Z4134 u78 78),Z329,Z329⟩,⟨Z1325,(R Z5107 u78 78),Z1325,Z1325⟩,⟨(R u48 Z2063 48),(R Z6568 u92 92),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2857,(R (R Z7652 u24 24) u88 88),Z2857,Z2857⟩⟩,⟨⟨Z509,Z4512,Z509,Z509⟩,⟨(R u93 Z1507 93),Z5229,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2240 107),Z6937,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7783,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4795,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5402,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,(R Z4874 u126 126),Z959,Z959⟩,⟨Z1775,Z5616,Z1775,Z1775⟩,⟨(R u113 Z2552 113),Z7281,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z181,Z3861,Z181,Z181⟩,⟨Z1185,Z5022,Z1185,Z1185⟩,⟨Z1981,(R (R Z6186 u24 24) u88 88),Z1981,Z1981⟩,⟨(R Z2781 u126 126),Z7534,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z352,(R Z4186 u78 78),Z352,Z352⟩,⟨Z1362,(R Z5134 u78 78),Z1362,Z1362⟩,⟨(R Z2100 u112 112),(R (R Z6736 u24 24) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2891 u88 88),(R (R Z7674 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 Z582 16),Z4648,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1572,Z5270,Z1572,Z1572⟩,⟨(R u45 Z2311 45),(R (R Z6977 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3184⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R Z4917 u78 78),Z989,Z989⟩,⟨Z1837,(R Z5707 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R Z7423 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1279 u29 29),(R Z5056 u126 126),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2003,(R (R Z6356 u24 24) u88 88),Z2003,Z2003⟩,⟨Z2819,(R Z7596 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4240,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1412,(R Z5165 u78 78),Z1412,Z1412⟩,⟨Z2200,(R (R (R Z6819 u24 24) u88 88) u92 92),Z2200,Z2200⟩,⟨(R u124 Z2975 124),(R Z7693 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z685 16),Z4745,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1604,Z5299,Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z7036,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3264⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨(R (R Z1036 u88 88) u92 92),Z4939,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1882,(R Z5777 u126 126),Z1882,Z1882⟩,⟨(R u124 Z2663 124),Z7442,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z286,Z4092,Z286,Z286⟩,⟨Z1313,(R Z5078 u78 78),Z1313,Z1313⟩,⟨Z2048,(R (R Z6476 u24 24) u88 88),Z2048,Z2048⟩,⟨Z2838,(R (R Z7640 u24 24) u88 88),Z2838,Z2838⟩⟩,⟨⟨Z483,Z4388,Z483,Z483⟩,⟨(R u93 Z1494 93),Z5195,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2227 107),Z6855,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3042 107),(R Z7740 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z4767 u78 78),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1625,Z5354,Z1625,Z1625⟩,⟨(R u48 (R u16 Z2453 16) 48),Z7196,(R u48 (R u16 Z2453 16) 48),(R u48 (R u16 Z2453 16) 48)⟩,Z3319⟩⟩,⟨⟨⟨Z160,Z3764,Z160,Z160⟩,⟨(R u22 Z1112 22),Z4984,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1939,(R (R Z5982 u24 24) u88 88),Z1939,Z1939⟩,⟨(R u113 Z2713 113),Z7484,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z333,(R Z4142 u78 78),Z333,Z333⟩,⟨Z1333,(R (R Z5113 u78 78) u126 126),Z1333,Z1333⟩,⟨(R u48 Z2067 48),Z6586,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R Z2865 u24 24),(R (R Z7656 u24 24) u88 88),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u43 Z522 43),Z4562,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1514 93),Z5235,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u43 Z2244 43),Z6943,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,Z7792,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4816,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5511,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7237 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z4900,Z970,Z970⟩,⟨Z1781,(R Z5636 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z186,Z3874,Z186,Z186⟩,⟨Z1189,Z5028,Z1189,Z1189⟩,⟨Z1985,Z6218,Z1985,Z1985⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R (R Z7568 u24 24) u88 88) u92 92),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z357,Z4198,Z357,Z357⟩,⟨Z1381,(R Z5149 u78 78),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6755,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),(R (R Z7678 u24 24) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4720,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1580,Z5276,Z1580,Z1580⟩,⟨(R u109 Z2315 109),(R (R Z6981 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3234 u47 47)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,Z4923,Z997,Z997⟩,⟨Z1853,(R Z5759 u126 126),Z1853,Z1853⟩,⟨Z2626,(R (R Z7427 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3984,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R Z5061 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2020 u47 47),(R (R Z6450 u24 24) u88 88),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2823,Z7602,Z2823,Z2823⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4250,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1418,(R Z5171 u78 78),Z1418,Z1418⟩,⟨Z2204,(R (R Z6824 u24 24) u88 88),Z2204,Z2204⟩,⟨(R u124 Z2987 124),Z7701,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4751 u78 78),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1608,Z5309,Z1608,Z1608⟩,⟨(R u48 (R u45 Z2333 45) 48),(R (R Z7109 u24 24) u88 88),(R u48 (R u45 Z2333 45) 48),(R u48 (R u45 Z2333 45) 48)⟩,(R u48 Z3272 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4950 u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1886,(R Z5788 u126 126),Z1886,Z1886⟩,⟨Z2667,(R Z7448 u92 92),Z2667,Z2667⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4106,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1317,(R Z5082 u78 78),Z1317,Z1317⟩,⟨Z2052,(R (R Z6484 u24 24) u88 88),Z2052,Z2052⟩,⟨Z2842,(R (R (R Z7644 u24 24) u88 88) u92 92),Z2842,Z2842⟩⟩,⟨⟨Z495,(R Z4416 u126 126),Z495,Z495⟩,⟨(R u93 Z1498 93),Z5204,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2232 107),Z6892,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3080 124),(R Z7764 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),Z4772,(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨(R u16 Z1637 16),Z5378,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2505 49),(R (R Z7215 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩⟩,⟨⟨⟨Z165,Z3799,Z165,Z165⟩,⟨(R (R u22 Z1121 22) u24 24),Z4995,(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1959,Z6044,Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,(R Z4154 u78 78),Z340,Z340⟩,⟨Z1341,(R Z5118 u78 78),Z1341,Z1341⟩,⟨Z2078,Z6602,Z2078,Z2078⟩,⟨Z2869,(R (R Z7660 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z547 107),Z4574,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1518 93),Z5240,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u107 Z2270 107),Z6962,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3143 109),Z7813,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u22 Z894 22),Z4828,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1731,Z5545,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z7244,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R Z4907 u78 78),Z980,Z980⟩,⟨Z1807,Z5663,Z1807,Z1807⟩,⟨(R u49 Z2579 49),Z7408,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,Z3878,Z190,Z190⟩,⟨Z1193,Z5036,Z1193,Z1193⟩,⟨Z1989,(R (R Z6304 u24 24) u88 88),Z1989,Z1989⟩,⟨Z2796,(R (R Z7572 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z364 16),Z4206,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1397,(R (R Z5155 u78 78) u126 126),Z1397,Z1397⟩,⟨Z2175,Z6784,Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4735,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1590,Z5284,Z1590,Z1590⟩,⟨(R u109 Z2320 109),Z7003,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,Z4928,Z1004,Z1004⟩,⟨Z1866,Z5764,Z1866,Z1866⟩,⟨(R Z2649 u60 60),(R (R Z7431 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z244,(R Z4050 u78 78),Z244,Z244⟩,⟨(R u93 Z1299 93),(R Z5066 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2028,(R (R Z6458 u24 24) u88 88),Z2028,Z2028⟩,⟨Z2830,Z7626,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z437 65),Z4274,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1425,(R Z5177 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2212 43),(R Z6839 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,Z7708,Z2999,Z2999⟩⟩,⟨⟨Z764,(R Z4756 u78 78),Z764,Z764⟩,⟨(R u93 Z1612 93),Z5333,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u45 Z2337 45),(R (R Z7115 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z4969,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1890,(R Z5816 u126 126),Z1890,Z1890⟩,⟨(R u124 Z2671 124),(R Z7452 u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z310,(R Z4122 u78 78),Z310,Z310⟩,⟨Z1321,(R Z5102 u78 78),Z1321,Z1321⟩,⟨(R u48 Z2057 48),Z6520,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z2848,(R (R (R Z7648 u24 24) u88 88) u92 92),Z2848,Z2848⟩⟩,⟨⟨Z505,Z4484,Z505,Z505⟩,⟨(R u93 Z1503 93),Z5223,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2236 107),Z6932,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3092 124),Z7777,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z4780,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1655,Z5389,Z1655,Z1655⟩,⟨(R u113 Z2509 113),(R (R (R Z7228 u24 24) u88 88) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3375⟩⟩,⟨⟨⟨Z173,Z3826,Z173,Z173⟩,⟨Z1161,Z5001,Z1161,Z1161⟩,⟨Z1967,Z6074,Z1967,Z1967⟩,⟨Z2734,(R (R Z7507 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z344,(R Z4162 u78 78),Z344,Z344⟩,⟨Z1351,(R Z5123 u78 78),Z1351,Z1351⟩,⟨Z2085,Z6650,Z2085,Z2085⟩,⟨Z2877,(R (R Z7664 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u107 Z556 107),Z4586,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1532,Z5246,Z1532,Z1532⟩,⟨(R u107 Z2277 107),Z6967,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7831,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z930 u86 86),Z4860,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1756,(R Z5570 u126 126),Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R Z7251 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z4867,Z941,Z941⟩,⟨Z1772,Z5610,Z1772,Z1772⟩,⟨(R u113 Z2549 113),Z7263,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,Z3847,Z178,Z178⟩,⟨Z1166,Z5017,Z1166,Z1166⟩,⟨Z1976,(R (R Z6122 u24 24) u88 88),Z1976,Z1976⟩,⟨(R u22 Z2754 22),(R Z7526 u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z349,(R Z4176 u78 78),Z349,Z349⟩,⟨(R Z1356 u92 92),(R Z5130 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2096 u112 112),Z6716,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2888 u88 88),(R (R Z7671 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z576 16),Z4624,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u22 Z1539 22),Z5257,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u45 Z2307 45),(R (R Z6974 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3180,Z7845,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z35,Z35⟩,⟨Z985,(R Z4913 u78 78),Z985,Z985⟩,⟨(R u107 Z1828 107),(R Z5670 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z7419,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),Z5046,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1994,Z6336,Z1994,Z1994⟩,⟨Z2816,(R (R Z7577 u24 24) u88 88),Z2816,Z2816⟩⟩,⟨⟨Z383,Z4224,Z383,Z383⟩,⟨(R Z1409 u92 92),(R Z5161 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2195,(R (R Z6806 u24 24) u88 88),Z2195,Z2195⟩,⟨Z2965,(R (R Z7687 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4742,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1601 93),Z5292,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2325 109),Z7012,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,(R Z4935 u126 126),Z1019,Z1019⟩,⟨Z1877,(R Z5772 u126 126),Z1877,Z1877⟩,⟨Z2660,Z7438,Z2660,Z2660⟩⟩,⟨⟨(R u22 Z267 22),Z4082,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1310,(R Z5074 u78 78),Z1310,Z1310⟩,⟨Z2044,(R (R Z6470 u24 24) u88 88),Z2044,Z2044⟩,⟨Z2835,(R (R Z7637 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨Z472,Z4376,Z472,Z472⟩,⟨(R Z1437 u60 60),(R Z5189 u78 78),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2224 43),Z6850,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7737 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z776,(R Z4762 u78 78),Z776,Z776⟩,⟨Z1617,(R Z5350 u126 126),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7191,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1103 22),Z4978,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u109 Z1930 109),Z5859,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),Z7459,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z330,(R Z4136 u78 78),Z330,Z330⟩,⟨Z1326,(R Z5108 u78 78),Z1326,Z1326⟩,⟨(R u48 Z2064 48),Z6574,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z2861,(R (R Z7653 u24 24) u88 88),Z2861,Z2861⟩⟩,⟨⟨(R Z510 u78 78),Z4554,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1509 93),Z5231,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u107 Z2241 107),Z6940,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7786,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4797 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5413 u126 126),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2514 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,Z4879,Z967,Z967⟩,⟨Z1776,(R Z5630 u126 126),Z1776,Z1776⟩,⟨(R u113 Z2553 113),Z7288,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,⟨Z1186,Z5023,Z1186,Z1186⟩,⟨Z1982,(R (R Z6188 u24 24) u88 88),Z1982,Z1982⟩,⟨(R (R Z2782 u86 86) u126 126),Z7543,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z353,(R Z4188 u78 78),Z353,Z353⟩,⟨Z1364,(R (R Z5136 u78 78) u126 126),Z1364,Z1364⟩,⟨(R Z2101 u112 112),Z6739,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R Z2892 u88 88),(R (R Z7675 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z593,(R Z4714 u126 126),Z593,Z593⟩,⟨Z1577,Z5271,Z1577,Z1577⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6978 u24 24) u88 88),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,(R (R Z4919 u78 78) u126 126),Z991,Z991⟩,⟨Z1838,Z5754,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3976,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R Z5057 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2006,(R (R Z6402 u24 24) u88 88),Z2006,Z2006⟩,⟨Z2820,Z7599,Z2820,Z2820⟩⟩,⟨⟨(R Z401 u80 80),(R Z4246 u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1414,(R Z5166 u78 78),Z1414,Z1414⟩,⟨Z2201,(R (R Z6820 u24 24) u88 88),Z2201,Z2201⟩,⟨(R u124 Z2976 124),(R Z7694 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z688,Z4747,Z688,Z688⟩,⟨Z1605,(R Z5301 u126 126),Z1605,Z1605⟩,⟨(R u48 (R u45 Z2330 45) 48),(R (R Z7070 u24 24) u88 88),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,Z3266⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4940,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1883,Z5778,Z1883,Z1883⟩,⟨Z2664,Z7443,Z2664,Z2664⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4096,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1314,(R Z5079 u78 78),Z1314,Z1314⟩,⟨Z2049,(R (R Z6478 u24 24) u88 88),Z2049,Z2049⟩,⟨Z2839,(R (R Z7641 u24 24) u88 88),Z2839,Z2839⟩⟩,⟨⟨Z485,Z4392,Z485,Z485⟩,⟨(R u93 Z1495 93),Z5196,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2228 107),Z6873,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3044 107),(R Z7744 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4768,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R u16 Z1628 16),Z5362,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u48 (R u16 Z2455 16) 48),Z7198,(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,Z3326⟩⟩,⟨⟨⟨Z161,Z3767,Z161,Z161⟩,⟨(R u22 Z1113 22),Z4987,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1943,(R (R Z5984 u24 24) u88 88),Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z7485,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,(R Z4144 u78 78),Z334,Z334⟩,⟨Z1338,(R Z5114 u78 78),Z1338,Z1338⟩,⟨Z2068,Z6592,Z2068,Z2068⟩,⟨(R Z2866 u24 24),(R (R Z7657 u24 24) u88 88),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u43 Z531 43),Z4564,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1515 93),Z5237,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u43 Z2246 43),Z6945,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3108 45),Z7793,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4822,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5515,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7238 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z4903 u126 126),Z971,Z971⟩,⟨Z1782,(R Z5648 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z7402,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z187,Z3875,Z187,Z187⟩,⟨Z1190,Z5030,Z1190,Z1190⟩,⟨Z1986,Z6226,Z1986,Z1986⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R Z7569 u24 24) u88 88),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u16 Z358 16),Z4200,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1382,(R Z5150 u78 78),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6760,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7679 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4732 u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1581,Z5279,Z1581,Z1581⟩,⟨(R u109 Z2316 109),Z6991,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3235 u47 47)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,Z4924,Z998,Z998⟩,⟨Z1856,Z5760,Z1856,Z1856⟩,⟨Z2628,(R (R Z7428 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z3996,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,(R Z5063 u78 78),Z1290,Z1290⟩,⟨(R Z2021 u47 47),(R (R Z6452 u24 24) u88 88),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2827,Z7604,Z2827,Z2827⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4251,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1419,(R Z5172 u78 78),Z1419,Z1419⟩,⟨Z2205,(R (R Z6825 u24 24) u88 88),Z2205,Z2205⟩,⟨(R u124 Z2988 124),Z7702,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4752 u78 78),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1609 93),(R Z5312 u126 126),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 Z2334 45),(R (R Z7112 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3273⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z4951,Z1042,Z1042⟩,⟨Z1887,Z5789,Z1887,Z1887⟩,⟨(R u124 Z2668 124),(R Z7449 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4108,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1318,(R Z5084 u78 78),Z1318,Z1318⟩,⟨Z2053,(R (R Z6486 u24 24) u88 88),Z2053,Z2053⟩,⟨Z2843,(R (R (R Z7645 u24 24) u88 88) u92 92),Z2843,Z2843⟩⟩,⟨⟨Z499,Z4420,Z499,Z499⟩,⟨(R u93 Z1499 93),(R Z5206 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2233 107),(R (R Z6905 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3083 124),(R Z7768 u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),Z4774,(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨(R u16 Z1641 16),(R Z5380 u126 126),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2506 113),(R Z7217 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3355⟩⟩,⟨⟨⟨Z166,Z3800,Z166,Z166⟩,⟨Z1148,Z4996,Z1148,Z1148⟩,⟨Z1962,(R (R Z6054 u24 24) u88 88),Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,(R Z4156 u78 78),Z341,Z341⟩,⟨Z1342,(R Z5119 u78 78),Z1342,Z1342⟩,⟨Z2079,Z6608,Z2079,Z2079⟩,⟨Z2871,(R (R Z7661 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z548 107),Z4576,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1519,Z5241,Z1519,Z1519⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6964,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3145 109),Z7816,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z907,Z4839,Z907,Z907⟩,⟨Z1742,Z5547,Z1742,Z1742⟩,⟨(R u49 Z2523 49),Z7246,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,(R Z4908 u78 78),Z981,Z981⟩,⟨(R u107 Z1815 107),Z5664,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R (R Z7411 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z191,Z3879,Z191,Z191⟩,⟨(R Z1195 u88 88),Z5038,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1990,(R Z6310 u92 92),Z1990,Z1990⟩,⟨Z2797,(R (R Z7573 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z366,Z4208,Z366,Z366⟩,⟨Z1403,(R Z5156 u78 78),Z1403,Z1403⟩,⟨Z2176,Z6788,Z2176,Z2176⟩,⟨Z2942,(R (R Z7683 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z657 109),Z4737,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1591,Z5286,Z1591,Z1591⟩,⟨(R u109 Z2321 109),Z7004,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z4929,Z1005,Z1005⟩,⟨Z1870,(R Z5766 u126 126),Z1870,Z1870⟩,⟨Z2651,(R (R Z7432 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z247,(R Z4052 u78 78),Z247,Z247⟩,⟨Z1304,(R Z5067 u78 78),Z1304,Z1304⟩,⟨Z2029,(R (R Z6460 u24 24) u88 88),Z2029,Z2029⟩,⟨Z2831,Z7629,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z440 65),Z4276,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R Z5179 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2213 43),(R Z6843 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),Z7721,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4758 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1613 93),Z5336,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u45 Z2338 45),(R (R Z7117 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u48 Z3280 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u86 86),Z4972,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u45 Z1892 45),Z5819,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2672 124),Z7455,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z320,(R Z4124 u78 78),Z320,Z320⟩,⟨Z1322,(R Z5103 u78 78),Z1322,Z1322⟩,⟨(R u48 Z2058 48),Z6532,(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z2851,(R (R (R Z7649 u24 24) u88 88) u92 92),Z2851,Z2851⟩⟩,⟨⟨(R Z506 u78 78),(R Z4506 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1504 93),Z5225,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2237 107),Z6933,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3095 124),Z7778,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R Z4782 u126 126),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5395 u126 126),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2510 113),(R (R Z7229 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3382⟩⟩,⟨⟨⟨Z174,Z3827,Z174,Z174⟩,⟨Z1162,Z5012,Z1162,Z1162⟩,⟨Z1969,Z6086,Z1969,Z1969⟩,⟨(R u22 Z2747 22),(R (R Z7508 u24 24) u88 88),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨Z345,(R Z4164 u78 78),Z345,Z345⟩,⟨Z1352,(R (R Z5125 u78 78) u126 126),Z1352,Z1352⟩,⟨Z2087,Z6694,Z2087,Z2087⟩,⟨Z2878,(R (R Z7665 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z557 107),Z4588,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u22 Z1534 22),Z5248,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6968,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3169,Z7838,Z3169,Z3169⟩⟩,⟨⟨(R Z931 u86 86),Z4861,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1768,(R Z5582 u126 126),Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R Z7253 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,Z4868,Z957,Z957⟩,⟨Z1773,Z5611,Z1773,Z1773⟩,⟨(R u113 Z2550 113),Z7264,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,Z3848,Z179,Z179⟩,⟨Z1167,(R Z5019 u126 126),Z1167,Z1167⟩,⟨Z1979,(R (R Z6124 u24 24) u88 88),Z1979,Z1979⟩,⟨Z2763,(R Z7527 u92 92),Z2763,Z2763⟩⟩,⟨⟨Z350,(R (R Z4182 u78 78) u126 126),Z350,Z350⟩,⟨(R Z1359 u92 92),(R Z5131 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2097 u112 112),(R (R Z6719 u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2889 u88 88),(R (R Z7672 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z577 16),Z4636,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1546 93),Z5268,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2309 45),(R (R Z6975 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3181,Z7852,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R Z4914 u78 78),Z986,Z986⟩,⟨(R u107 Z1830 107),Z5671,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z7420,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R Z5052 u126 126),Z1254,Z1254⟩,⟨Z1995,Z6348,Z1995,Z1995⟩,⟨Z2817,Z7582,Z2817,Z2817⟩⟩,⟨⟨Z386,Z4228,Z386,Z386⟩,⟨(R Z1410 u92 92),(R (R Z5163 u78 78) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2197,(R Z6808 u92 92),Z2197,Z2197⟩,⟨(R Z2970 u60 60),(R Z7688 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4743,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1602 93),(R Z5296 u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2326 109),Z7026,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z4936,Z1025,Z1025⟩,⟨Z1879,Z5773,Z1879,Z1879⟩,⟨Z2661,Z7440,Z2661,Z2661⟩⟩,⟨⟨Z269,Z4084,Z269,Z269⟩,⟨Z1311,(R Z5075 u78 78),Z1311,Z1311⟩,⟨Z2046,(R (R Z6472 u24 24) u88 88),Z2046,Z2046⟩,⟨Z2836,(R (R Z7638 u24 24) u88 88),Z2836,Z2836⟩⟩,⟨⟨Z475,Z4382,Z475,Z475⟩,⟨(R Z1439 u60 60),(R (R Z5192 u78 78) u126 126),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6851,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u107 Z3037 107),(R Z7738 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4764 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1618,Z5351,Z1618,Z1618⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7192 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R u22 Z1104 22),Z4981,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 Z1931 109),(R Z5862 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z7460,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,(R Z4138 u78 78),Z331,Z331⟩,⟨Z1327,(R Z5109 u78 78),Z1327,Z1327⟩,⟨Z2065,Z6576,Z2065,Z2065⟩,⟨(R Z2862 u24 24),(R (R Z7654 u24 24) u88 88),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R Z511 u78 78),Z4556,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1510 93),(R Z5233 u126 126),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨Z2242,Z6941,Z2242,Z2242⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7787,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4798,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z5414,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z968,(R Z4881 u126 126),Z968,Z968⟩,⟨Z1779,Z5631,Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z7291,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z184,Z3868,Z184,Z184⟩,⟨Z1187,Z5025,Z1187,Z1187⟩,⟨Z1983,Z6198,Z1983,Z1983⟩,⟨(R Z2783 u86 86),Z7565,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z354,Z4190,Z354,Z354⟩,⟨Z1365,(R Z5137 u78 78),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6751,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2893,(R (R Z7676 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z606,(R Z4716 u126 126),Z606,Z606⟩,⟨Z1578,Z5273,Z1578,Z1578⟩,⟨(R u109 Z2313 109),(R (R Z6979 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3220⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z992,(R Z4920 u78 78),Z992,Z992⟩,⟨Z1849,Z5755,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R (R Z7425 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3978 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1284,(R Z5059 u78 78),Z1284,Z1284⟩,⟨(R Z2017 u47 47),(R (R Z6404 u24 24) u88 88),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2821,Z7600,Z2821,Z2821⟩⟩,⟨⟨(R Z402 u88 88),(R Z4248 u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1415,(R Z5168 u78 78),Z1415,Z1415⟩,⟨Z2202,(R (R Z6822 u24 24) u88 88),Z2202,Z2202⟩,⟨Z2982,(R Z7695 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z696,(R Z4749 u126 126),Z696,Z696⟩,⟨Z1606,Z5302,Z1606,Z1606⟩,⟨(R u48 (R u45 Z2331 45) 48),(R (R Z7083 u24 24) u88 88),(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,(R u48 Z3267 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z4942,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1884,(R Z5784 u126 126),Z1884,Z1884⟩,⟨(R u124 Z2665 124),(R Z7444 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z295 u78 78),Z4098,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1315,(R Z5080 u78 78),Z1315,Z1315⟩,⟨Z2050,(R (R Z6480 u24 24) u88 88),Z2050,Z2050⟩,⟨Z2840,(R (R Z7642 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z488,Z4408,Z488,Z488⟩,⟨(R u93 Z1496 93),Z5198,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2229 107),Z6880,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3045 107),(R Z7745 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4770,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨(R u16 Z1631 16),Z5373,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u48 (R Z2456 u47 47) 48),Z7200,(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,Z3337⟩⟩,⟨⟨⟨Z162,Z3771,Z162,Z162⟩,⟨(R u22 Z1114 22),Z4990,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1955,Z6034,Z1955,Z1955⟩,⟨(R u113 Z2718 113),Z7488,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,(R Z4150 u78 78),Z335,Z335⟩,⟨Z1339,(R Z5115 u78 78),Z1339,Z1339⟩,⟨(R u48 Z2069 48),Z6594,(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨Z2867,(R (R Z7658 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z542 107),Z4566,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1516 93),Z5238,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u48 (R u43 Z2247 43) 48),(R (R Z6947 u24 24) u88 88),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R u45 Z3111 45),Z7796,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4824 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5543,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),Z7239,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,(R Z4904 u78 78),Z972,Z972⟩,⟨Z1784,Z5649,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z7406,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z188,Z3876,Z188,Z188⟩,⟨Z1191,Z5032,Z1191,Z1191⟩,⟨Z1987,Z6230,Z1987,Z1987⟩,⟨Z2787,(R (R Z7570 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z360,Z4202,Z360,Z360⟩,⟨Z1383,(R Z5151 u78 78),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6781 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2930 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4733 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1582,Z5281,Z1582,Z1582⟩,⟨(R u109 Z2317 109),(R Z7000 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3236 u47 47)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z4925,Z999,Z999⟩,⟨Z1859,Z5761,Z1859,Z1859⟩,⟨Z2634,(R (R Z7429 u24 24) u88 88),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z237 65),Z4010,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1292 93),(R Z5064 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2022 u47 47),(R (R (R Z6454 u24 24) u88 88) u92 92),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2828,Z7617,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z414 1),Z4252,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1421,(R Z5174 u78 78),Z1421,Z1421⟩,⟨Z2206,(R (R Z6826 u24 24) u88 88),Z2206,Z2206⟩,⟨Z2992,Z7703,Z2992,Z2992⟩⟩,⟨⟨(R u16 Z732 16),(R Z4754 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1610 93),Z5328,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2335 45),(R (R Z7113 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u48 Z3274 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z4966,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1888,Z5792,Z1888,Z1888⟩,⟨(R u124 Z2669 124),(R Z7450 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4116 u126 126),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1319,(R (R Z5086 u78 78) u126 126),Z1319,Z1319⟩,⟨(R u48 Z2054 48),(R (R Z6490 u24 24) u88 88),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2845,(R (R (R Z7646 u24 24) u88 88) u92 92),Z2845,Z2845⟩⟩,⟨⟨Z500,Z4474,Z500,Z500⟩,⟨(R u93 Z1500 93),Z5207,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 Z2234 107),Z6908,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3089 124),Z7770,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u48 (R u16 Z793 16) 48),Z4775,(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨(R u16 Z1644 16),Z5381,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2507 113),Z7223,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩⟩,⟨⟨⟨Z167,Z3821,Z167,Z167⟩,⟨Z1159,Z4998,Z1159,Z1159⟩,⟨Z1964,(R (R Z6056 u24 24) u88 88),Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z342,(R Z4158 u78 78),Z342,Z342⟩,⟨Z1343,(R Z5120 u78 78),Z1343,Z1343⟩,⟨Z2081,Z6638,Z2081,Z2081⟩,⟨Z2872,(R (R Z7662 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z551 107),(R Z4582 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u22 Z1530 22),Z5243,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u107 Z2272 107),Z6965,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7819,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z923,Z4848,Z923,Z923⟩,⟨Z1754,(R Z5549 u126 126),Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z7247,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z4909 u78 78),Z982,Z982⟩,⟨(R u107 Z1818 107),Z5665,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),Z7414,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z192,Z3880,Z192,Z192⟩,⟨(R Z1196 u88 88),Z5041,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1991,Z6316,Z1991,Z1991⟩,⟨Z2807,(R (R Z7574 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z368 16),Z4214,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1404,(R Z5157 u78 78),Z1404,Z1404⟩,⟨Z2177,(R (R Z6794 u24 24) u88 88),Z2177,Z2177⟩,⟨Z2946,(R (R Z7684 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z659 109),Z4738,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1592,Z5288,Z1592,Z1592⟩,⟨(R u109 Z2322 109),Z7005,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1009,Z4930,Z1009,Z1009⟩,⟨Z1873,Z5767,Z1873,Z1873⟩,⟨(R Z2653 u60 60),(R (R Z7433 u24 24) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u22 Z261 22),Z4056,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1307,(R Z5069 u78 78),Z1307,Z1307⟩,⟨Z2032,(R (R Z6464 u24 24) u88 88),Z2032,Z2032⟩,⟨Z2832,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2832,Z2832⟩⟩,⟨⟨Z455,(R Z4306 u126 126),Z455,Z455⟩,⟨Z1434,(R (R Z5181 u78 78) u126 126),Z1434,Z1434⟩,⟨(R u43 Z2214 43),(R Z6844 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7728,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4759 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1614 93),(R Z5338 u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2339 45),Z7141,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u48 Z3284 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1100 22),Z4973,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1918 109),(R Z5837 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,Z7456,Z2673,Z2673⟩⟩,⟨⟨Z321,(R Z4126 u78 78),Z321,Z321⟩,⟨Z1323,(R Z5105 u78 78),Z1323,Z1323⟩,⟨Z2059,(R Z6536 u92 92),Z2059,Z2059⟩,⟨Z2852,(R (R (R Z7650 u24 24) u88 88) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R Z507 u78 78),(R Z4508 u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1505 93),Z5226,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u107 Z2238 107),(R (R Z6934 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3099 124),Z7781,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u16 Z798 16),Z4783,(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R (R Z1673 u88 88) u92 92),Z5396,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u113 Z2511 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩⟩,⟨⟨⟨Z175,Z3829,Z175,Z175⟩,⟨Z1163,Z5013,Z1163,Z1163⟩,⟨Z1970,Z6092,Z1970,Z1970⟩,⟨Z2748,(R (R Z7509 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨Z346,(R Z4166 u78 78),Z346,Z346⟩,⟨Z1353,(R Z5126 u78 78),Z1353,Z1353⟩,⟨Z2088,Z6706,Z2088,Z2088⟩,⟨Z2880,(R (R Z7667 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z558 107),Z4592,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u22 Z1536 22),Z5252,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2299 45),(R (R Z6971 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3171,Z7839,Z3171,Z3171⟩⟩,⟨⟨(R Z932 u86 86),Z4862,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1769,Z5583,Z1769,Z1769⟩,⟨(R u49 Z2530 49),(R Z7255 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z4872,Z958,Z958⟩,⟨Z1774,(R Z5615 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z7279,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,Z3854,Z180,Z180⟩,⟨(R Z1173 u24 24),Z5020,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1980,Z6148,Z1980,Z1980⟩,⟨Z2772,(R Z7528 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z351,(R (R Z4184 u78 78) u126 126),Z351,Z351⟩,⟨Z1361,(R Z5132 u78 78),Z1361,Z1361⟩,⟨(R Z2099 u112 112),Z6722,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2890 u88 88),(R (R Z7673 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z579,(R Z4644 u126 126),Z579,Z579⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),Z5269,(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u45 Z2310 45),(R (R Z6976 u24 24) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3182⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,(R Z4915 u78 78),Z988,Z988⟩,⟨Z1833,(R Z5685 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z7422,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1276 u29 29),Z5053,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z1996,(R (R Z6354 u24 24) u88 88),Z1996,Z1996⟩,⟨Z2818,Z7587,Z2818,Z2818⟩⟩,⟨⟨Z392,Z4238,Z392,Z392⟩,⟨(R Z1411 u92 92),(R Z5164 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2199,(R (R Z6818 u24 24) u88 88),Z2199,Z2199⟩,⟨Z2971,(R Z7691 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z683 16),Z4744,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1603,Z5297,Z1603,Z1603⟩,⟨(R u109 Z2327 109),Z7033,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,Z4938,Z1031,Z1031⟩,⟨Z1880,Z5775,Z1880,Z1880⟩,⟨(R u124 Z2662 124),Z7441,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z277,Z4088,Z277,Z277⟩,⟨Z1312,(R Z5076 u78 78),Z1312,Z1312⟩,⟨Z2047,(R (R Z6474 u24 24) u88 88),Z2047,Z2047⟩,⟨Z2837,(R (R Z7639 u24 24) u88 88),Z2837,Z2837⟩⟩,⟨⟨Z478,Z4384,Z478,Z478⟩,⟨(R u93 Z1493 93),Z5194,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2226 107),Z6852,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3041 107),(R Z7739 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R (R Z4766 u78 78) u126 126),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨Z1623,Z5353,Z1623,Z1623⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7193,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u22 Z1105 22),Z4982,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1936 109),(R Z5871 u126 126),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2712 113),Z7479,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z332,(R Z4140 u78 78),Z332,Z332⟩,⟨Z1332,(R Z5111 u78 78),Z1332,Z1332⟩,⟨(R u48 Z2066 48),Z6584,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨(R Z2864 u24 24),(R (R Z7655 u24 24) u88 88),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z512,Z4558,Z512,Z512⟩,⟨(R u93 Z1513 93),Z5234,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z6942,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7790,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4814,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5417 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7236 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R Z4899 u126 126),Z969,Z969⟩,⟨Z1780,Z5634,Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z7292,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z185,Z3873,Z185,Z185⟩,⟨Z1188,(R Z5027 u126 126),Z1188,Z1188⟩,⟨Z1984,Z6212,Z1984,Z1984⟩,⟨(R (R Z2784 u86 86) u126 126),(R (R Z7567 u24 24) u88 88),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u16 Z355 16),Z4192,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1371,(R Z5148 u78 78),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6752 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7677 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4718,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1579,(R Z5275 u126 126),Z1579,Z1579⟩,⟨(R u109 Z2314 109),(R (R Z6980 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3232 u47 47)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z993,Z4921,Z993,Z993⟩,⟨Z1850,Z5757,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z7426 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3980 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1286 93),(R Z5060 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2018 u47 47),Z6448,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2822,Z7601,Z2822,Z2822⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4249,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1416,(R (R Z5170 u78 78) u126 126),Z1416,Z1416⟩,⟨Z2203,(R (R Z6823 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u124 Z2986 124),(R Z7696 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z724,Z4750,Z724,Z724⟩,⟨Z1607,(R Z5308 u126 126),Z1607,Z1607⟩,⟨(R u48 (R u45 Z2332 45) 48),(R (R Z7095 u24 24) u88 88),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4948,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1885,Z5785,Z1885,Z1885⟩,⟨Z2666,(R Z7447 u92 92),Z2666,Z2666⟩⟩,⟨⟨(R Z296 u86 86),Z4100,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1316,(R Z5081 u78 78),Z1316,Z1316⟩,⟨(R u48 Z2051 48),(R (R Z6482 u24 24) u88 88),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2841,(R (R (R Z7643 u24 24) u88 88) u92 92),Z2841,Z2841⟩⟩,⟨⟨Z489,(R Z4414 u126 126),Z489,Z489⟩,⟨(R u93 Z1497 93),Z5199,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2230 107),(R (R Z6889 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3079 124),(R Z7757 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z788 16),Z4771,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u16 Z1635 16),Z5376,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2490 49),Z7201,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩⟩,⟨⟨⟨Z164,Z3794,Z164,Z164⟩,⟨(R u22 Z1115 22),Z4992,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1956,Z6036,Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z336,(R Z4152 u78 78),Z336,Z336⟩,⟨Z1340,(R Z5117 u78 78),Z1340,Z1340⟩,⟨Z2076,Z6600,Z2076,Z2076⟩,⟨Z2868,(R (R Z7659 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z545 107),Z4568,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1517 93),Z5239,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u48 (R u43 Z2249 43) 48),(R (R Z6959 u24 24) u88 88),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨(R u45 Z3113 45),Z7805,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z883,Z4825,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5544,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),Z7242,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,(R Z4905 u78 78),Z979,Z979⟩,⟨(R u43 Z1789 43),(R Z5652 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z7407,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,Z3877,Z189,Z189⟩,⟨Z1192,(R Z5034 u126 126),Z1192,Z1192⟩,⟨Z1988,(R (R Z6302 u24 24) u88 88),Z1988,Z1988⟩,⟨Z2795,(R (R Z7571 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z362 16),Z4204,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1385,(R Z5153 u78 78),Z1385,Z1385⟩,⟨Z2155,(R Z6783 u92 92),Z2155,Z2155⟩,⟨(R u113 Z2934 113),(R (R Z7681 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4734,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1589,(R Z5283 u126 126),Z1589,Z1589⟩,⟨(R u109 Z2319 109),Z7002,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,Z4927,Z1003,Z1003⟩,⟨Z1862,Z5762,Z1862,Z1862⟩,⟨Z2647,(R (R Z7430 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z4012,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),(R Z5065 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2025,(R (R (R Z6456 u24 24) u88 88) u92 92),Z2025,Z2025⟩,⟨Z2829,Z7622,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z434 65),Z4266,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,(R (R Z5176 u78 78) u126 126),Z1424,Z1424⟩,⟨(R u43 Z2210 43),(R (R Z6828 u24 24) u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2997 u126 126),Z7704,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z761,(R Z4755 u78 78),Z761,Z761⟩,⟨(R u93 Z1611 93),Z5330,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2336 45),(R (R Z7114 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u48 Z3278 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z4967,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1889,Z5798,Z1889,Z1889⟩,⟨Z2670,(R Z7451 u92 92),Z2670,Z2670⟩⟩,⟨⟨Z300,Z4120,Z300,Z300⟩,⟨Z1320,(R Z5087 u78 78),Z1320,Z1320⟩,⟨Z2055,(R (R Z6492 u24 24) u88 88),Z2055,Z2055⟩,⟨Z2846,(R (R (R Z7647 u24 24) u88 88) u92 92),Z2846,Z2846⟩⟩,⟨⟨Z501,Z4476,Z501,Z501⟩,⟨(R u93 Z1501 93),Z5222,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2235 107),Z6916,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3090 124),Z7776,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4778,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R Z1647 u24 24),Z5384,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2508 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3359⟩⟩,⟨⟨⟨Z172,Z3823,Z172,Z172⟩,⟨Z1160,(R Z5000 u126 126),Z1160,Z1160⟩,⟨Z1965,Z6066,Z1965,Z1965⟩,⟨Z2731,(R (R Z7506 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z343,(R Z4160 u78 78),Z343,Z343⟩,⟨Z1350,(R Z5121 u78 78),Z1350,Z1350⟩,⟨Z2082,Z6646,Z2082,Z2082⟩,⟨Z2874,(R (R Z7663 u24 24) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u107 Z554 107),(R Z4584 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1531,(R Z5245 u126 126),Z1531,Z1531⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6966,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7829,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z924,Z4859,Z924,Z924⟩,⟨Z1755,Z5550,Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z7248 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,(R Z4911 u78 78),Z983,Z983⟩,⟨(R u107 Z1819 107),Z5666,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z7417,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z193,Z3881,Z193,Z193⟩,⟨(R Z1197 u88 88),Z5043,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1992,Z6326,Z1992,Z1992⟩,⟨Z2809,(R (R Z7575 u24 24) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u16 Z371 16),Z4216,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1407 u92 92),(R Z5158 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2178,Z6797,Z2178,Z2178⟩,⟨Z2956,(R (R Z7685 u24 24) u88 88),Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4739,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1599 93),(R Z5290 u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2323 109),Z7006,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1011 u24 24),Z4931,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1875,Z5768,Z1875,Z1875⟩,⟨(R Z2654 u60 60),(R Z7434 u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z262,Z4068,Z262,Z262⟩,⟨Z1308,(R (R Z5071 u78 78) u126 126),Z1308,Z1308⟩,⟨Z2038,(R (R Z6466 u24 24) u88 88),Z2038,Z2038⟩,⟨Z2833,(R (R Z7634 u24 24) u88 88),Z2833,Z2833⟩⟩,⟨⟨Z459,Z4312,Z459,Z459⟩,⟨(R Z1435 u60 60),(R Z5182 u78 78),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2222 43),(R Z6847 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7732,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4760 u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1615,Z5339,Z1615,Z1615⟩,⟨(R u109 Z2360 109),Z7160,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1101 22),Z4975,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 Z1924 109),(R Z5852 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2674 124),Z7457,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z328,(R Z4128 u78 78),Z328,Z328⟩,⟨Z1324,(R Z5106 u78 78),Z1324,Z1324⟩,⟨(R u48 Z2060 48),(R Z6548 u92 92),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2854,(R (R (R Z7651 u24 24) u88 88) u92 92),Z2854,Z2854⟩⟩,⟨⟨(R Z508 u78 78),Z4510,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1506 93),Z5228,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 Z2239 107),(R Z6936 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7782,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4789,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1674 u80 80) u92 92),Z5399,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2512 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3418⟩⟩,⟨⟨⟨Z176,Z3830,Z176,Z176⟩,⟨Z1164,Z5014,Z1164,Z1164⟩,⟨Z1973,Z6094,Z1973,Z1973⟩,⟨(R u22 Z2749 22),(R (R Z7511 u24 24) u88 88),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z347,(R Z4168 u78 78),Z347,Z347⟩,⟨(R Z1354 u92 92),(R Z5128 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2091,Z6708,Z2091,Z2091⟩,⟨Z2883,(R (R Z7668 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨Z559,Z4596,Z559,Z559⟩,⟨(R u22 Z1537 22),Z5254,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2300 45),(R (R (R Z6972 u24 24) u88 88) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3176,Z7841,Z3176,Z3176⟩⟩,⟨⟨Z933,Z4864,Z933,Z933⟩,⟨Z1770,(R Z5586 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R Z7256 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3539⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36076 ok36076)
